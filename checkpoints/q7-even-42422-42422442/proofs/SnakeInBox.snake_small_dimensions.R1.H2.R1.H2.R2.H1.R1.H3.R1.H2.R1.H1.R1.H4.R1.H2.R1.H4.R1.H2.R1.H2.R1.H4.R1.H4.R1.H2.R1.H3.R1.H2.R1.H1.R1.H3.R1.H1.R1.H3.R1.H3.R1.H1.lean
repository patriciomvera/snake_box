import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s38587 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 846766893926055972) (lf 57349)) (node (lf 1384489) (lf 109955994992668) (lf 1384489) (lf 1384489)) (node (lf 105015911309471) (lf 9150539929242110165056) (lf 105015911309471) (lf 105015911309471)) (node (lf 1597603) (lf 8781316788803793485836) (lf 1597603) (lf 1597603))) (node (node (lf 92919001325701) (lf 3162479) (lf 855777391849898026) (lf 92919001325701)) (node (lf 59927477723173) (lf 94568603549726) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906181) (lf 1004407180038225934) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052578913616040) (lf 9002866868873060663308) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1220629) (lf 1597486) (lf 1062977062656868400) (lf 1220629)) (node (lf 837769598262853778) (lf 8855301938875533361192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16175079633) (lf 116011093688368) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074449) (lf 8781388850795878055956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 8264916047727113371672) (lf 9003083092232709718120) (lf 1302559)) (node (lf 8120639513) (lf 1080980466318344238) (lf 8120639513) (lf 8120639513)) (node (lf 761931) (lf 8707601867903835865096) (lf 761931) (lf 761931)) (node (lf 134156258083004) (lf 91270202982438) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1597587) (lf 3440961) (lf 9002812838871671652388) (lf 1597587)) (node (lf 57727112224777) (lf 864793387331960860) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362575921) (lf 9150666034429723279432) (lf 4362575921) (lf 4362575921)) (node (lf 16443613413) (lf 8560027917512914272268) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 864780748853870616) (lf 1044928579018096682) (lf 13624270987)) (node (lf 846771849111306380) (lf 7379562407478526738462) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921925) (lf 14161281072) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 1071944681774759950) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691241495) (lf 1080971125838446656) (lf 8707718984583891894322) (lf 3691241495)) (node (lf 4094107669) (lf 864785690750468140) (lf 4094107669) (lf 4094107669)) (node (lf 8117540287063797563540) (lf 1099000916571226162) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852564565) (lf 801722100888240148) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843072142) (lf 7600923333064909127704) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105016045559979) (lf 8265006136212335362102) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728715) (lf 855758700152225800) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 107762877497392) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 9002866882067200196644) (lf 13221568645)) (node (lf 32438747504683) (lf 1080973869248479260) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734143692805) (lf 8855446078252865290324) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911015) (lf 8781415867995595816972) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 1597468) (lf 9003074050948594499626) (lf 1171471)) (node (lf 25841409253391) (lf 8855364983772758523934) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1004407181514620964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143666995246) (lf 1071934784022183950) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10330573028832560988168) (lf 14228414548) (lf 1098982770468175928) (lf 10330573028832560988168)) (node (lf 34638307680295) (lf 11543347244) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 6051162634893771505672) (lf 1728711) (lf 1728711)) (node (lf 2039929) (lf 855765297222058004) (lf 2039929) (lf 2039929))) (node (node (lf 417827) (lf 116558433779736) (lf 417827) (lf 417827)) (node (lf 9224227824150619963546) (lf 8265006138411358617658) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 7231970428395444469768) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 882808891795603516) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 7010564480006927826982) (lf 11208417415)) (node (lf 33538393350187) (lf 14227767324) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893165191) (lf 116009215295500) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915977) (lf 9002812825677532119052) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026907785) (lf 1080971124227833896) (lf 855787287454646320) (lf 14026907785)) (node (lf 62126769446959) (lf 954855485616799784) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 116009885696042) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 855771900063236116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3959660571) (lf 1008889885857382424) (lf 8707908141265799938108) (lf 3959660571)) (node (lf 1107989974220062870) (lf 1008908577555300398) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120967257) (lf 666607515399782408) (lf 8120967257) (lf 8120967257)) (node (lf 2056427) (lf 8781587009179482718228) (lf 2056427) (lf 2056427))) (node (node (lf 1026915284114751620) (lf 92362064068636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559213) (lf 7822320312737077985344) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 6272532573176966791180) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 7010510435711887654948) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1044925280483147812) (lf 1106053)) (node (lf 57727112241189) (lf 131948911902748) (lf 57727112241189) (lf 57727112241189)) (node (lf 105565935583390) (lf 123158187999296) (lf 105565935583390) (lf 105565935583390)) (node (lf 7852597349) (lf 87970325856268) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261243017) (lf 3252619) (lf 1062942977795948586) (lf 110512261243017)) (node (lf 90673421238057828838834188) (lf 1116979577059917854) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906121) (lf 738671708319547412) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 8707800028486463782924) (lf 7449960491) (lf 7449960491))) (node (node (lf 5704491029) (lf 1008906383028650038) (lf 1099008059235991600) (lf 5704491029)) (node (lf 8929061901273685835922) (lf 8855337967672552390696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 116012436029488) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 6936723450620822208532) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777367054) (lf 1008889885857529880) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 94300641436780481776779288) (lf 15033172014) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1007691) (lf 7674593206973476683784) (lf 1007691) (lf 1007691)) (node (lf 7584096321) (lf 93469226172458) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1044925280483213348) (lf 1409359877)) (node (lf 57728185999369) (lf 12482723868) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953567420) (lf 14227767372) (lf 12953567420) (lf 12953567420)) (node (lf 16443547813) (lf 747674507178983436) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 107213926793244) (lf 7231970447087142141994) (lf 1155085)) (node (lf 1062952877763625100) (lf 8265006123018195828766) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 130852622024787) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 6936714440123032567822) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282175639) (lf 927851487487967304) (lf 9003056040948131495986) (lf 12282175639)) (node (lf 7852204053) (lf 11543101484) (lf 7852204053) (lf 7852204053)) (node (lf 729159) (lf 127558314950712) (lf 729159) (lf 729159)) (node (lf 16712114389) (lf 882786895388868628) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863954585) (lf 9150449835259330035736) (lf 123705863954585) (lf 123705863954585)) (node (lf 138001394393267) (lf 1008906378532192310) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056347) (lf 1062924286098276360) (lf 2056347) (lf 2056347)) (node (lf 3178765) (lf 130852622024752) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 8707908128071660404772) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 116553870311452) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377215173) (lf 136353669906516) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 846753699786522636) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 1080971123556745246) (lf 936846584397054000) (lf 13892706443)) (node (lf 61026049810447) (lf 9150593953745941037086) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 1062972118612672548) (lf 131405532684431) (lf 131405532684431)) (node (lf 131957436268774) (lf 8560136005003482988558) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 88520954912905) (lf 1117015865977405536) (lf 1071984262045827128) (lf 88520954912905)) (node (lf 93696104730989123407757334) (lf 8855446056262632734764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023647) (lf 630578718380752904) (lf 2023647) (lf 2023647)) (node (lf 8121032761) (lf 1098959680723943444) (lf 8121032761) (lf 8121032761))) (node (node (lf 1466531) (lf 131951596797976) (lf 1466531) (lf 1466531)) (node (lf 4362575931) (lf 1008908577555447866) (lf 4362575931) (lf 4362575931)) (node (lf 1827023) (lf 8781496930589865377800) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 1071960076145508412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 1044926379994841126) (lf 40133852209157)) (node (lf 24741897609229) (lf 16643981340) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 1004396184787566604) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 936825693676175372) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 936836692953890952) (lf 11544059948) (lf 1062952873400696880) (lf 936836692953890952)) (node (lf 11215908654132681343016) (lf 11274666024) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 62128917192777) (lf 1004407181917274154) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194665) (lf 1071944682177413140) (lf 7584194665) (lf 7584194665))) (node (node (lf 12550660251) (lf 6346391613663047041048) (lf 9003083068043453907004) (lf 12550660251)) (node (lf 3825655833) (lf 954868679756480558) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 765699906710355976) (lf 8120901657) (lf 8120901657)) (node (lf 16846332141) (lf 9003074038853966594068) (lf 16846332141) (lf 16846332141))) (node (node (lf 88859811120685952419553314) (lf 92364077334556) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356244527) (lf 109964048269376) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990885) (lf 720657313635139596) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 6567806592340562624548) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 801730897383931940) (lf 1597573)) (node (lf 31338833174537) (lf 864791188308672540) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356260921) (lf 927851479636213832) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 1062937482385784844) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3187075) (lf 6936777505910978658346) (lf 2885787659)) (node (lf 130303739125925) (lf 7822239229252087496734) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 950352989795991572) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 666610813934665742) (lf 15906726059) (lf 15906726059))) (node (node (lf 954846693886673028) (lf 13087719478) (lf 936846584397103154) (lf 954846693886673028)) (node (lf 7852204083) (lf 8265096200508301541416) (lf 7852204083) (lf 7852204083)) (node (lf 64327135043605) (lf 129757338239024) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 765693303735009300) (lf 1990771) (lf 1990771))) (node (node (lf 88521357582479) (lf 8264961083723387158552) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576115755) (lf 7084387493895012302902) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 6936741458422261956616) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 1044928582776586282) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 7010609514903689986084) (lf 2483134469)) (node (lf 128104447385737) (lf 954868679756480540) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953551008) (lf 1117024657037197388) (lf 12953551008) (lf 12953551008)) (node (lf 7047274535) (lf 765688905688498188) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474035109892) (lf 107215269134364) (lf 8781496949281563050026) (lf 9887797112474035109892)) (node (lf 61026184060971) (lf 7600959365160463040542) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827885064449117683724) (lf 116009482977316) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726061) (lf 8707610878401625505806) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282224791) (lf 13423370312) (lf 882808885621522488) (lf 12282224791)) (node (lf 7852040213) (lf 8264979109117012951084) (lf 7852040213) (lf 7852040213)) (node (lf 581655) (lf 1062965523153518652) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 1071938082557001748) (lf 2023543) (lf 2023543))) (node (node (lf 12953329817) (lf 109961363914776) (lf 12953329817) (lf 12953329817)) (node (lf 105015911276699) (lf 116560447045686) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321741) (lf 7010564463514253410312) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 855781796473192498) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3473749) (lf 6936741474914936373286) (lf 1105927)) (node (lf 129205167022219) (lf 622620) (lf 129205167022219) (lf 129205167022219)) (node (lf 1026930679425286276) (lf 136355548954736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820840) (lf 1044912086343614476) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 927828394254614662) (lf 819747502097350696) (lf 1098976173398310960) (lf 927828394254614662)) (node (lf 91276186993368266130636814) (lf 136350046027806) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8781650092566125265038) (lf 116009617195046) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407344877774) (lf 8781713106670514438158) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 972865490711134356) (lf 16107724912) (lf 7674728343549600366652) (lf 972865490711134356)) (node (lf 100617327796375) (lf 131952938975276) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023575) (lf 6124958618387998687240) (lf 2023575) (lf 2023575)) (node (lf 1121531563521933528) (lf 8560136008302017871892) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 95119098552453) (lf 864777994168942620) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094124061) (lf 113262180548666) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600517712) (lf 8781505937789120135176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440927) (lf 1062977066146562152) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 8707709970787567370278) (lf 9740205152082650513412)) (node (lf 59926403964941) (lf 92369580261406) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 122604942196748) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 7010609501709550452748) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114359947853960) (lf 107214866432046) (lf 1098982770468175920) (lf 114359947853960)) (node (lf 11216124835161333678120) (lf 100066832859176) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 132505178595529) (lf 1062965521945559082) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194609) (lf 6567779561946705330196) (lf 7584194609) (lf 7584194609))) (node (node (lf 15944730714125) (lf 6715371531134182948888) (lf 9003074061943710777406) (lf 15944730714125)) (node (lf 66524816023607) (lf 1080973869248479278) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368537) (lf 1062937482117349384) (lf 14564368537) (lf 14564368537)) (node (lf 16443613373) (lf 90170691354660) (lf 16443613373) (lf 16443613373))) (node (node (lf 127005875314855) (lf 11274616860) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356146207) (lf 1116998268757835840) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990887) (lf 666609713886167052) (lf 1990887) (lf 1990887)) (node (lf 3375405) (lf 7231889378995314442276) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 7674647265562168016932) (lf 1204363)) (node (lf 26940786647049) (lf 954863182198259740) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592313) (lf 113263120072776) (lf 4362592313) (lf 4362592313)) (node (lf 15906709733) (lf 6567779557548658819084) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3211649) (lf 8707664936990316838954) (lf 11476770955)) (node (lf 103915460010125) (lf 7822257243650597011486) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772278987) (lf 1062972117538930708) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 747685508603494414) (lf 16846250155) (lf 16846250155))) (node (node (lf 116558434312324) (lf 900827140743299136) (lf 7010609522600271380530) (lf 116558434312324)) (node (lf 3422855189) (lf 123156577386536) (lf 3422855189) (lf 3422855189)) (node (lf 134704738771093) (lf 1004407182454145074) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315699) (lf 7010528441314304147476) (lf 16846315699) (lf 16846315699))) (node (node (lf 105014031999119) (lf 8264979098121896673304) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558541550665754) (lf 7379562420672666271798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810587) (lf 8560054936911655288840) (lf 1810587) (lf 1810587)) (node (lf 3326211) (lf 97867272699952) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 8707709969688055742500) (lf 4630814725)) (node (lf 1044928033423917192) (lf 12885426204) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663171) (lf 8855446074954330406990) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 7010528436916257636364) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121271134789636) (lf 123158389325852) (lf 7674728333653995716650) (lf 9887797121271134789636)) (node (lf 34637904994319) (lf 1008893184392658974) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028331806735) (lf 122606552809508) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676909) (lf 855761998687109134) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759285257) (lf 1597516) (lf 1071960072789655608) (lf 31337759285257)) (node (lf 11363716799950965997588) (lf 8855337969871575646252) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1827033) (lf 1062972120357503038) (lf 1827033) (lf 1827033)) (node (lf 16712130743) (lf 7010564470111323176980) (lf 16712130743) (lf 16712130743))) (node (node (lf 1008911880453079192) (lf 8265069170114444247064) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 138001260109995) (lf 136351656640566) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241755165) (lf 855758700152291336) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 127554087092280) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 936839987327270950) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 1117005965339246620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 122604673761288) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205353373736) (lf 6936777489418304241676) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10805698697) (lf 1008913530189774888) (lf 127550328602672) (lf 10805698697)) (node (lf 35737416622125) (lf 864783491727212584) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 116009885630506) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 87970862727188) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269787) (lf 819738698689249304) (lf 8560226102284798001212) (lf 1269787)) (node (lf 855784546461073558) (lf 1008906378532012078) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 7674485120582419595272) (lf 5973385289) (lf 5973385289)) (node (lf 136905708339416) (lf 7674701299961603538964) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 774711505958748292) (lf 1008893184392282140) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738221912093) (lf 131953878499386) (lf 35738221912093) (lf 35738221912093)) (node (lf 1013431976714698912) (lf 8781587002582412951560) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195173) (lf 747687701318516772) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11342520455) (lf 3244397) (lf 8781713119864653971494) (lf 11342520455)) (node (lf 33538393350157) (lf 7600833264370896437278) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147973) (lf 1062972117002059788) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 8707709956493916209164) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013707411) (lf 123156241842222) (lf 1044949469739221040) (lf 12013707411)) (node (lf 92487031319406406267060242) (lf 864783492532666408) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16174948559) (lf 1099000916034355242) (lf 16174948559) (lf 16174948559)) (node (lf 62129454063665) (lf 7231862348601457147924) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478164998020038606868) (lf 8855193843688383250456) (lf 8781695128555888640080) (lf 10478164998020038606868)) (node (lf 4362543129) (lf 136347495530542) (lf 4362543129) (lf 4362543129)) (node (lf 16711885001) (lf 6567779555349635563528) (lf 16711885001) (lf 16711885001)) (node (lf 137455329968316) (lf 1062939682751217700) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 1035927981128999074) (lf 11543085084) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 34638307647519) (lf 8855365002464456196160) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925315) (lf 7010429357724455305228) (lf 1925315) (lf 1925315)) (node (lf 3440943) (lf 8781415881189735350308) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 855774093315014692) (lf 90117)) (node (lf 26940786663461) (lf 5100650524) (lf 26940786663461) (lf 26940786663461)) (node (lf 864796144299327646) (lf 116561118134336) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8929278100447367282850) (lf 9002677717688710758412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11342651529) (lf 3285391) (lf 882798990016774186) (lf 11342651529)) (node (lf 59926403915789) (lf 837756396002197534) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 1071979316391034894) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 7674728317161321299980) (lf 1925227) (lf 1925227))) (node (node (lf 1946361877) (lf 864791194952532022) (lf 1071984262045827120) (lf 1946361877)) (node (lf 1089973376620322978) (lf 9150449844055423057960) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1080987069898670280) (lf 122608163455024) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856721) (lf 9002749779680795328532) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960965571011592206) (lf 9150359763266782461976) (lf 9003083094431732973676) (lf 10551960965571011592206)) (node (lf 35737953443865) (lf 14227767342) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 747672308155727880) (lf 1007709) (lf 1007709)) (node (lf 8121098337) (lf 846768000148668454) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 846766893926121508) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 1008908577555300380) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362543153) (lf 131954818023496) (lf 4362543153) (lf 4362543153)) (node (lf 15906676933) (lf 8707601870102859120652) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476885643) (lf 878307490654584856) (lf 1062942977796014122) (lf 11476885643)) (node (lf 1062952877763674276) (lf 864777994974527518) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 14966587440) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144620) (lf 6272631653468280750094) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10268893331) (lf 12886237248) (lf 9002947954557074407474) (lf 10268893331)) (node (lf 7852236857) (lf 954857684640055340) (lf 7852236857) (lf 7852236857)) (node (lf 9003002018649834406036) (lf 116011093688376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114419) (lf 81367618945044) (lf 16712114419) (lf 16712114419))) (node (node (lf 8191210140077751713934) (lf 7822284261949826400280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001528627387) (lf 9150449851752004452406) (lf 138001528627387) (lf 138001528627387)) (node (lf 1728667) (lf 882780298319101960) (lf 1728667) (lf 1728667)) (node (lf 3227913) (lf 114359947362352) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 8707745998485074772004) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1117002666804314140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681079912863791333380) (lf 9150593983432754987092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 9002776796880513089548) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863667727) (lf 819744752982736926) (lf 97860293378096) (lf 43433863667727)) (node (lf 61026049810471) (lf 113260301500446) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 1004417077119418404) (lf 131405666967755) (lf 131405666967755)) (node (lf 110620845065368920025317422) (lf 7010609502809062080526) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330573028832560971784) (lf 14228676692) (lf 1098986069003108408) (lf 10330573028832560971784)) (node (lf 93694038668630720082395158) (lf 113261241024556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023635) (lf 6124949611188743929864) (lf 2023635) (lf 2023635)) (node (lf 8121131113) (lf 882786895388934164) (lf 8121131113) (lf 8121131113))) (node (node (lf 1351843) (lf 8855446045267516456984) (lf 1351843) (lf 1351843)) (node (lf 9224218816401005428890) (lf 105565599039546) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778319) (lf 7674692286165279014920) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 936852087324147772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 846767993437749286) (lf 13356032135)) (node (lf 26941055131661) (lf 1080987063388209180) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777927) (lf 950349690724188172) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915945) (lf 846753699786588172) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14027071629) (lf 1116985077504344104) (lf 882808885621522480) (lf 14027071629)) (node (lf 62125695672361) (lf 1008898681950552104) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 122606955462698) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211025) (lf 882793497827508244) (lf 7584211025) (lf 7584211025))) (node (node (lf 3959676955) (lf 1080947480969052184) (lf 8781695117560772362300) (lf 3959676955)) (node (lf 9076653868811560468630) (lf 1116994970222805038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 6936642379230459625480) (lf 6510288921) (lf 6510288921)) (node (lf 2056379) (lf 8707908119275567382548) (lf 2056379) (lf 2056379))) (node (node (lf 1368103) (lf 819747494782369820) (lf 1368103) (lf 1368103)) (node (lf 105565801365676) (lf 8265042170506912530496) (lf 105565801365676) (lf 105565801365676)) (node (lf 843843) (lf 639588116658765836) (lf 843843) (lf 843843)) (node (lf 3211559) (lf 7674593222366639472676) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 1062939679261065252) (lf 1138821)) (node (lf 31339370061863) (lf 136347495284764) (lf 31339370061863) (lf 31339370061863)) (node (lf 105565935550622) (lf 9150666030031676768320) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047258181) (lf 87970325921804) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793297612932) (lf 3408249) (lf 1071950177184907306) (lf 7379454317793297612932)) (node (lf 90673421238059478307602444) (lf 10603577374) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262142083443769540) (lf 950349691261059092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 8707908114877520871436) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 1008913531129298998) (lf 846774590507515954) (lf 117108257235091)) (node (lf 4094107699) (lf 109962437656616) (lf 4094107699) (lf 4094107699)) (node (lf 1990867) (lf 122609505796144) (lf 1990867) (lf 1990867)) (node (lf 132507124990160) (lf 7231871355800711905300) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 86441664369572064459407374) (lf 1080947480969199640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 1117024657037197358) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 8560036922513145774088) (lf 614427) (lf 614427)) (node (lf 211114286514240) (lf 93469226237994) (lf 211114286514240) (lf 211114286514240)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 1062939679261130788) (lf 2483101701)) (node (lf 92919941079177) (lf 900825483422728220) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115624304800) (lf 1080987063388209228) (lf 106115624304800) (lf 106115624304800)) (node (lf 15369543845) (lf 747674507715854348) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932939) (lf 13086605340) (lf 7674692304856976687146) (lf 42333143932939)) (node (lf 26941189349415) (lf 8855301933377975222302) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 1004393987374891044) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148748914294828) (lf 747675606690611214) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 10671546515) (lf 1008916280780783688) (lf 8781713126461723738162) (lf 10671546515)) (node (lf 4093943829) (lf 7379517379178834346028) (lf 4093943829) (lf 4093943829)) (node (lf 974937) (lf 129756532932664) (lf 974937) (lf 974937)) (node (lf 136905641205973) (lf 936830091722620948) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12953329823) (lf 105563317338136) (lf 12953329823) (lf 12953329823)) (node (lf 103916399583387) (lf 12214435894) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956932425629850) (lf 1071931485487235080) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 134151156957232) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 8781713118765142343716) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 123151745384476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117111478853765) (lf 9150666047623862812768) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 855760899175481356) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10671480967) (lf 10940039198) (lf 1044932977064558640) (lf 10671480967)) (node (lf 61027123585063) (lf 123155906297886) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297862) (lf 1098994318561935396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913796814) (lf 8707709957593427836942) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 119307817394325) (lf 15033720928) (lf 1071986461069115448) (lf 119307817394325)) (node (lf 105015642841255) (lf 9150593961442522431532) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 6936606350433440595976) (lf 1826967) (lf 1826967)) (node (lf 113643491687329514818043960) (lf 7010609506107596963860) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (node (lf 35738222026797) (lf 1080966172667117626) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826975) (lf 7231979435594699227144) (lf 1826975) (lf 1826975)) (node (lf 3522845) (lf 1098981673909780540) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 7231970444888118886438) (lf 40134926082057)) (node (lf 59926403964965) (lf 7084306415907579953182) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 116007872364556) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 1062926485121597452) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114358739894408) (lf 13087637548) (lf 1071960072789655600) (lf 114358739894408)) (node (lf 91882494649641645491191848) (lf 7084369471799921393704) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12396716473473078771784) (lf 950367284923760682) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129722695761) (lf 1098966279941685268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550627475) (lf 6715326495137909162008) (lf 7674728344649111994430) (lf 12550627475)) (node (lf 8120639543) (lf 1008911876090232878) (lf 8120639543) (lf 8120639543)) (node (lf 15101272277) (lf 87970057420808) (lf 15101272277) (lf 15101272277)) (node (lf 16846332093) (lf 765702107344224292) (lf 16846332093) (lf 16846332093))) (node (node (lf 88859811084653856798556166) (lf 954855485616750620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356244511) (lf 927847081589702720) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 6051198665889813790732) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 765702100364902436) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 6936777502612443775012) (lf 1138823)) (node (lf 57728185999399) (lf 900819985864507420) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356260913) (lf 1080973869248512072) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 1098966279404814348) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3219847) (lf 7010564482205951082538) (lf 2885804043)) (node (lf 103915460059277) (lf 8264961087021922041886) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443769480) (lf 122605479002132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 6936642382528994508814) (lf 16846282987) (lf 16846282987))) (node (node (lf 116558434312338) (lf 1116994973108994106) (lf 1044932977064607794) (lf 116558434312338)) (node (lf 4094058533) (lf 8855392010868080934952) (lf 4094058533) (lf 4094058533)) (node (lf 102762974726248130400632900) (lf 130856849883184) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 6567806583544469602324) (lf 16577896691) (lf 16577896691))) (node (node (lf 105014166282391) (lf 9150404799263056248856) (lf 105014166282391) (lf 105014166282391)) (node (lf 67624193450027) (lf 8264979114614571089974) (lf 67624193450027) (lf 67624193450027)) (node (lf 1810643) (lf 7010528434717234380808) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 1062942981286101034) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 7231970443788607258660) (lf 4630618117)) (node (lf 92919873962120) (lf 1008911876090232860) (lf 92919873962120) (lf 92919873962120)) (node (lf 565315) (lf 16107044940) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 6567806579146423091212) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121270128132100) (lf 13086851100) (lf 9002857878166480322602) (lf 9887797121270128132100)) (node (lf 34637904994343) (lf 8265042151815214858270) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947084) (lf 122606552743972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177957) (lf 6936741461720796839950) (lf 16175177957) (lf 16175177957))) (node (node (lf 12282159239) (lf 113262784528460) (lf 936852081955274808) (lf 12282159239)) (node (lf 11363464596172407341076) (lf 102266124582956) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 974871) (lf 1062972120223285308) (lf 974871) (lf 974871)) (node (lf 8121147447) (lf 1098959680723877908) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100813465) (lf 1008889885857775640) (lf 15100813465) (lf 15100813465)) (node (lf 105015911211163) (lf 9150593966940080570422) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321693) (lf 7674647250169005228040) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 1098976176351641650) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 91263223595046) (lf 1006706695)) (node (lf 837764100167843978) (lf 954876376337989660) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412670170696942895236) (lf 1004392885984198664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 1062926485121531916) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722761) (lf 878301994170105896) (lf 103358120001584) (lf 9597722761)) (node (lf 91277957943850287122169894) (lf 94569274638376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092016033906830) (lf 122606686961702) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 738678309751390228) (lf 1974385) (lf 1974385))) (node (node (lf 972861642219094152) (lf 16644333688) (lf 8560172059089269456956) (lf 972861642219094152)) (node (lf 135801968418983) (lf 136350985551916) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002143725928598) (lf 639585917098639368) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905708437736) (lf 8707709960891962720276) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 125905692598437) (lf 900806791724777500) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064438813) (lf 116560715481146) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976714764496) (lf 7674728314962298044424) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473695) (lf 1071984265401319528) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205152083657170950) (lf 3342697) (lf 8781496947082539794470) (lf 9740205152083657170950)) (node (lf 33538393350181) (lf 6715389548831227346974) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877828) (lf 950362884863918092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 7231970430594467725324) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1204243) (lf 109962102112302) (lf 936856480001851440) (lf 1204243)) (node (lf 11216124835161333661736) (lf 7084387486198430908456) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027448521) (lf 1062972119015325738) (lf 14027448521) (lf 14027448521)) (node (lf 62129722499121) (lf 738671706507608084) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 33537050976269) (lf 7084306412609045069848) (lf 8560226106682844512324) (lf 33537050976269)) (node (lf 31339772715033) (lf 13422362670) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 6125057697579801018376) (lf 15101272265) (lf 15101272265)) (node (lf 16443482301) (lf 846766900637040676) (lf 16443482301) (lf 16443482301))) (node (node (lf 127004935774343) (lf 954857684640038940) (lf 127004935774343) (lf 127004935774343)) (node (lf 34638576148527) (lf 12885524544) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892547) (lf 6567707499954620760076) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 7674611236765148987428) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 8560090981101837107236) (lf 1335435)) (node (lf 57727649128485) (lf 1008906378532012060) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362592305) (lf 116561655005256) (lf 4362592305) (lf 4362592305)) (node (lf 16443580645) (lf 738667308461096972) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3277185) (lf 9002812842170206535722) (lf 13624254603)) (node (lf 130304812884133) (lf 8855274911780210950174) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197963) (lf 122606553661476) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 765699907113009166) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 107215269232704) (lf 8707709977384637136946) (lf 1237015)) (node (lf 7852154917) (lf 9150666016837537234984) (lf 7852154917) (lf 7852154917)) (node (lf 134705007206549) (lf 1062965522482430002) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056519836713138) (lf 7231889370199221420052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191075032088930599054) (lf 102264782405656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94905178124558541550600218) (lf 864791189114060854) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827019) (lf 8781415865796572561416) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 10737877040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 8781496945983028166692) (lf 9463472261)) (node (lf 127554691580040) (lf 927851479636181020) (lf 127554691580040) (lf 127554691580040)) (node (lf 1613893) (lf 9150593980134220103758) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 7231889365801174908940) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988683) (lf 131954482479132) (lf 8560172049193664806954) (lf 11610988683)) (node (lf 61027123601455) (lf 1080950779504328734) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929465414) (lf 950362886474530852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152620) (lf 6936777490517815869454) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330428896601853558792) (lf 13826023502) (lf 1098981670956531768) (lf 10330428896601853558792)) (node (lf 1499191) (lf 9150485875051465343020) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 1071979319612260414) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 8707664924895688933396) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 113259898847256) (lf 303139) (lf 303139)) (node (lf 7010609527555859234970) (lf 864793388137316410) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305045) (lf 936823494652919816) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 129753110380600) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 1044926379994775590) (lf 11208302727)) (node (lf 1053944578863022218) (lf 13825064988) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893181639) (lf 950373879711924232) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803303) (lf 7010564465713276665868) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026924169) (lf 1080956277062172707) (lf 129749620293680) (lf 14026924169)) (node (lf 62125695688749) (lf 900812289283047464) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 122606955397162) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 801728704534691860) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080612379) (lf 864774695634042904) (lf 8707800054874742849596) (lf 2080612379)) (node (lf 1107989974220161190) (lf 1116992771199516718) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901717) (lf 720657313366704136) (lf 8120901717) (lf 8120901717)) (node (lf 136905574121688) (lf 8707718968091217477652) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1026915284316102818) (lf 1080950779503951900) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4094009373) (lf 136351925076026) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976446263456) (lf 9002947931467330224136) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227941) (lf 6567788577942053109796) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92919001325703) (lf 3260781) (lf 801734195516145706) (lf 92919001325703)) (node (lf 59927477755949) (lf 7822194193255813709854) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147913) (lf 122606285078542) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 8781496932788888633356) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013723795) (lf 131954482479150) (lf 1062963868517138480) (lf 12013723795)) (node (lf 102816619585683) (lf 7600923341861002149928) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353737) (lf 122607492284464) (lf 132506252353737) (lf 132506252353737)) (node (lf 7583965233) (lf 7674584206371291693076) (lf 7583965233) (lf 7583965233))) (node (node (lf 10478164998020038606860) (lf 9150341748868272947224) (lf 8781713142954398154832) (lf 10478164998020038606860)) (node (lf 8120705081) (lf 622638) (lf 8120705081) (lf 8120705081)) (node (lf 14564270233) (lf 738665109437841416) (lf 14564270233) (lf 14564270233)) (node (lf 137455329837244) (lf 1098968479770247204) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1035920284480454790) (lf 100059182383132) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691405495) (lf 113262583201856) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925283) (lf 7231790286609372577804) (lf 1925283) (lf 1925283)) (node (lf 3178801) (lf 9002776810074652622884) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90119) (lf 3227955) (lf 882795691481890852) (lf 90119)) (node (lf 31338833174565) (lf 116553870065692) (lf 31338833174565) (lf 31338833174565)) (node (lf 105565935583414) (lf 8855446067257749012544) (lf 105565935583414) (lf 105565935583414)) (node (lf 1876069) (lf 738678309214519308) (lf 1876069) (lf 1876069))) (node (node (lf 13490135177) (lf 3342703) (lf 936842186350526506) (lf 13490135177)) (node (lf 59927477723149) (lf 864777994169073694) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107668971721) (lf 116009215361044) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 8707745985290935238668) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 878307492667850806) (lf 1099005860212703280) (lf 46731190542357)) (node (lf 1089971177395601554) (lf 105564391079976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 696403) (lf 116011227922480) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 747678905225494548) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777399830) (lf 94568200896536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524816023593) (lf 1080987063388209198) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 747672308692598792) (lf 761883) (lf 761883)) (node (lf 8121098305) (lf 855775199403425830) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 1089541) (lf 3547567) (lf 855774093315080228) (lf 1089541)) (node (lf 57728186064937) (lf 1080966172666970140) (lf 57728186064937) (lf 57728186064937)) (node (lf 11806208975238779568176) (lf 136352864600136) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 8781388846397831544844) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 10939990040) (lf 1098971775351849002) (lf 13624500363)) (node (lf 1062944631225090188) (lf 7600923336363444011038) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 122607493185586) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 738668407435853838) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671562903) (lf 13087801408) (lf 8707908135768241799218) (lf 10671562903)) (node (lf 3825508373) (lf 1008900880973807660) (lf 3825508373) (lf 3825508373)) (node (lf 9002984002601856041108) (lf 122608297689144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662549) (lf 846758097833033748) (lf 16443662549) (lf 16443662549))) (node (node (lf 10805829785) (lf 8265006119719660945432) (lf 10805829785) (lf 10805829785)) (node (lf 103916399648939) (lf 105565330604086) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056395) (lf 936823494652854280) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 127554087092272) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 8707800041680603316260) (lf 11074117765)) (node (lf 90068884532267570048622626) (lf 13422362652) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 97926681115941660810297348) (lf 123159530176596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 801717702841729036) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593105863866925062) (lf 878301993499017246) (lf 846774590507466800) (lf 9961593105863866925062)) (node (lf 34637770743823) (lf 8265096195010743402526) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967695) (lf 1044957720103157796) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 7231970431693979353102) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520954929301) (lf 1080987068958376032) (lf 1044949469739221048) (lf 88520954929301)) (node (lf 93696104730989123407855654) (lf 8265096202707324796972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728663) (lf 6272523563778688778248) (lf 1728663) (lf 1728663)) (node (lf 8121131065) (lf 1062930883168108564) (lf 8121131065) (lf 8121131065))) (node (node (lf 1368227) (lf 9150593950447406153752) (lf 1368227) (lf 1368227)) (node (lf 9224227823600260169882) (lf 8855337977568157040698) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778271) (lf 8560136001704948105224) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 1044938478381236284) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 855775192826708006) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 15033171996) (lf 59926672416811) (lf 59926672416811)) (node (lf 8486430125394151096454) (lf 1004392886252634124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 855760899175546892) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14027071625) (lf 11275624488) (lf 936852081955274800) (lf 14027071625)) (node (lf 62126769446957) (lf 1080956277062221864) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 950362886877184042) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584210993) (lf 1044923084413141012) (lf 7584210993) (lf 7584210993))) (node (node (lf 10671579283) (lf 1116976278524887064) (lf 8781713131959281877052) (lf 10671579283)) (node (lf 4362543159) (lf 12482723886) (lf 4362543159) (lf 4362543159)) (node (lf 8120901705) (lf 7674512142180183867400) (lf 8120901705) (lf 8120901705)) (node (lf 16846315707) (lf 8781695095570539806740) (lf 16846315707) (lf 16846315707))) (node (node (lf 30239724216359) (lf 864783491727163420) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 8855337980866691924032) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 6936615359831718608908) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 8560036937906308562980) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1071946878650023972) (lf 1204357)) (node (lf 26940786663433) (lf 376860) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015844192414) (lf 131954281152576) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047258149) (lf 846764700271607820) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3424633) (lf 1098971775351783466) (lf 1138699)) (node (lf 103915460059301) (lf 6863008537417445982238) (lf 103915460059301) (lf 103915460059301)) (node (lf 7969930299079227113608) (lf 738671709124853780) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 9003074034455920082956) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108257235077) (lf 1116992774085738550) (lf 855781789896474674) (lf 117108257235077)) (node (lf 3825623077) (lf 1080956277062467624) (lf 3825623077) (lf 3825623077)) (node (lf 1728659) (lf 127558314950704) (lf 1728659) (lf 1728659)) (node (lf 132507124957392) (lf 8707610881700160389140) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 88521357615247) (lf 10200924184) (lf 88521357615247) (lf 88521357615247)) (node (lf 67624193466427) (lf 16107044910) (lf 67624193466427) (lf 67624193466427)) (node (lf 1007643) (lf 765686706665242632) (lf 1007643) (lf 1007643)) (node (lf 1729448235124916288) (lf 846770199171924010) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 1071946878650089508) (lf 4630585349)) (node (lf 128104447402149) (lf 105558217064476) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115624304800) (lf 1117015860944044108) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892455) (lf 6936723446222775697420) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 100066497314844) (lf 8560136020396645777450) (lf 42334217805837)) (node (lf 34637904994347) (lf 9150449838557864919070) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939109294114947140) (lf 950352990869733412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177963) (lf 747675607227482126) (lf 16175177963) (lf 16175177963))) (node (node (lf 12282159251) (lf 1080973874818842696) (lf 9003074055346641010738) (lf 12282159251)) (node (lf 7852236837) (lf 8264961094718503436332) (lf 7852236837) (lf 7852236837)) (node (lf 729111) (lf 129757338239032) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 1044916484390125588) (lf 16443547861) (lf 16443547861))) (node (node (lf 15100813471) (lf 8265042148516679974936) (lf 15100813471) (lf 15100813471)) (node (lf 138001394393259) (lf 113261912113206) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 801715504221143048) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 97867272749106) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 9003074047650059616292) (lf 13221798021)) (node (lf 102815948431499) (lf 131948912148508) (lf 102815948431499) (lf 102815948431499)) (node (lf 1026937276696404162) (lf 131956428636256) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129453998121) (lf 882782497342357516) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706439) (lf 13087522846) (lf 1062947375842476080) (lf 13892706439)) (node (lf 61026049777679) (lf 9150666011339979096094) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 1099000915631702052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957436268750) (lf 8781496933888400261134) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 720660063086346376) (lf 15033983072) (lf 1099008059235991608) (lf 720660063086346376)) (node (lf 105015642841239) (lf 123156845821996) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 7674476113383164837896) (lf 2023623) (lf 2023623)) (node (lf 136905775554793) (lf 7231970434992514236436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3020234789) (lf 756691601501437980) (lf 3020234789) (lf 3020234789)) (node (lf 35738222026781) (lf 12482871354) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 7674701293364533772296) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 1071961175657136190) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061028098481635332) (lf 3211625) (lf 7674692302657953431590) (lf 9740061028098481635332)) (node (lf 33538124898317) (lf 8264898036627138740254) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535120437257) (lf 122604942131212) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 1071933684510556172) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114359947870348) (lf 100066497314862) (lf 1098981670956531760) (lf 114359947870348)) (node (lf 11216124826914795126824) (lf 8264961092519480180776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12396716473473078755400) (lf 1004417077522071594) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695729) (lf 6272631656766815633428) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12550627467) (lf 7084261376612771282968) (lf 8560172060188781084734) (lf 12550627467)) (node (lf 35737953558569) (lf 1080969471201902638) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 801728703729385480) (lf 14564368585) (lf 14564368585)) (node (lf 16846266557) (lf 90170691289124) (lf 16846266557) (lf 16846266557))) (node (node (lf 88859811120682653817520134) (lf 1008898681950502940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356211759) (lf 1008911876090331200) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876131) (lf 6124985642184786214924) (lf 1876131) (lf 1876131)) (node (lf 3195179) (lf 6936741473815424745508) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3227961) (lf 7010564478907416199204) (lf 1204359)) (node (lf 57727112241161) (lf 100060658843676) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592317) (lf 13422395464) (lf 4362592317) (lf 4362592317)) (node (lf 7852564549) (lf 6272631652368769122316) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3416479) (lf 7231925411090868355114) (lf 9597722763)) (node (lf 130304812884139) (lf 100066161770526) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443753096) (lf 1004406080929234964) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 7010429358823966933006) (lf 16040943819) (lf 16040943819))) (node (node (lf 954846693886673028) (lf 12483584058) (lf 1062947375842525234) (lf 954846693886673028)) (node (lf 4094058517) (lf 116559507521576) (lf 4094058517) (lf 4094058517)) (node (lf 102762089264516544363790356) (lf 134155384815664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 765693304271880212) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014166282383) (lf 100065759117336) (lf 105014166282383) (lf 105014166282383)) (node (lf 94902964506261946789871642) (lf 9150422830154240180278) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810635) (lf 7231889363602151653384) (lf 1810635) (lf 1810635)) (node (lf 3252619) (lf 1071950180540858410) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 7674692301558441803812) (lf 2483200005)) (node (lf 127554691580068) (lf 1080969471201902620) (lf 127554691580068) (lf 127554691580068)) (node (lf 1614019) (lf 16643981388) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 765688906225369100) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121271134789642) (lf 116559171977244) (lf 8707718980185845383210) (lf 9887797121271134789642)) (node (lf 26941189316623) (lf 8855337962174994251806) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 950357388916310052) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 78069084061710) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6715326495144419672198) (lf 123158389325900) (lf 1044938474622779448) (lf 6715326495144419672198)) (node (lf 11363716799950966112276) (lf 105564659515436) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 103367511432038938879508502) (lf 1071979319478042684) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130803) (lf 801722101290909716) (lf 16712130803) (lf 16712130803))) (node (node (lf 123708011454617) (lf 1080947480969445400) (lf 123708011454617) (lf 123708011454617)) (node (lf 138001528610987) (lf 123157516910646) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 9002812823478508863496) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 103364830920760) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 846767993437683750) (lf 2617319431)) (node (lf 1053944578930204834) (lf 1008919572671741980) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1026937276495052932) (lf 950352988990685192) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751456828358694338600) (lf 1098955282677366796) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10805698701) (lf 878307491728326696) (lf 104457765847088) (lf 10805698701)) (node (lf 91277957943850287122137102) (lf 819747494782418984) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 122606687027238) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 747685509006147604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972865490711134344) (lf 16644595832) (lf 8707746011679214305340) (lf 972865490711134344)) (node (lf 105015642742935) (lf 837769590141796398) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 639585917635510280) (lf 1777753) (lf 1777753)) (node (lf 136905708437720) (lf 8781496937186935144468) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 125905424130181) (lf 86866519113756) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575917) (lf 9150593969139103825978) (lf 4362575917) (lf 4362575917)) (node (lf 8302034753247350751392) (lf 8560226073697495678984) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3490079) (lf 1071986464424575084) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083657170948) (lf 3178861) (lf 9002857875967457067046) (lf 9740205152083657170948)) (node (lf 26941055082509) (lf 7084324430306089467934) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135164195684672269221896) (lf 1004406080392364044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835670185) (lf 7674692288364302270476) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10134659219) (lf 10939367470) (lf 1044942872669356080) (lf 10134659219)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 1071979318270083114) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584161873) (lf 6936714443421567451156) (lf 7584161873) (lf 7584161873))) (node (node (lf 10478020865789331144716) (lf 756688305382555672) (lf 9002947964452679057476) (lf 10478020865789331144716)) (node (lf 66524279136281) (lf 123151745384494) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950553) (lf 6272631650169745866760) (lf 16711950553) (lf 16711950553)) (node (lf 15906611389) (lf 855774099891798052) (lf 15906611389) (lf 15906611389))) (node (node (lf 127005875298439) (lf 1008900880973791260) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148511) (lf 7822347334334842257472) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892515) (lf 666609714423037964) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 8560054952304818077732) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597579) (lf 3375425) (lf 8707664933691781955620) (lf 1597579)) (node (lf 31338833158153) (lf 1116992771199516700) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738222010417) (lf 8855446071655795523656) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241477) (lf 6936714439023520940044) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403045515) (lf 756694357796782104) (lf 846770192461004842) (lf 10403045515)) (node (lf 130303739076749) (lf 9150422816960100646942) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 116009886548010) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 87970460073998) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080579607) (lf 954868685058244672) (lf 8781496953679609561138) (lf 2080579607)) (node (lf 7852154901) (lf 131952670539816) (lf 7852154901) (lf 7852154901)) (node (lf 134704470204565) (lf 1062972119552196658) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 8707628896098669903892) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104918) (lf 7379562404179991855128) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178115550791936065562) (lf 7600923349557583544374) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2056415) (lf 74770549178376) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 103364830920752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 9002857874867945439268) (lf 10000343173)) (node (lf 127554691563656) (lf 954873077803057180) (lf 127554691563656) (lf 127554691563656)) (node (lf 46734412161093) (lf 123159127523406) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 8560054939110678544396) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988677) (lf 136352529055772) (lf 8560226092389193351210) (lf 11610988677)) (node (lf 61026184060943) (lf 10603823134) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 1004406082002976804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 9002812826777043746830) (lf 1957999) (lf 1957999))) (node (node (lf 10330573011789929414664) (lf 1008922877850550356) (lf 936853181466918968) (lf 10330573011789929414664)) (node (lf 31339772796967) (lf 109962706092076) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023641) (lf 1062972121565462608) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 9002812830075578630164) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 8265096191712208519192) (lf 319523) (lf 319523)) (node (lf 9224227824150620029098) (lf 7600923351756606799930) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843421) (lf 1044909887320424456) (lf 1843421) (lf 1843421)) (node (lf 3473689) (lf 134151156957240) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 1071947978161651750) (lf 11208351879)) (node (lf 1417261) (lf 1008922871206674460) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 1004417075240370184) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 8560090967907697573900) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14027071631) (lf 1080956280485314600) (lf 130849266139184) (lf 14027071631)) (node (lf 35737416622121) (lf 92364077383720) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412361) (lf 950357389318963242) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211049) (lf 87970862792724) (lf 7584211049) (lf 7584211049))) (node (node (lf 1946378259) (lf 83567984214040) (lf 8781587031169715273788) (lf 1946378259)) (node (lf 1107989974220161174) (lf 12214255662) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385241) (lf 6051198663690790535176) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 9002866873271107174420) (lf 2056315) (lf 2056315))) (node (node (lf 8412490009117514285188) (lf 1116979577059786780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559227) (lf 900825483691229248) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 5460875833932270125068) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 747687701855387684) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10268778629) (lf 3309933) (lf 93462246850602) (lf 10268778629)) (node (lf 59926672416781) (lf 8855211861385427648542) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 1004396184921784334) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150634525732254580904) (lf 9002857861673805905932) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013756563) (lf 136350381572142) (lf 1071971067906097200) (lf 12013756563)) (node (lf 133603213631667) (lf 7822284270745919422504) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101206729) (lf 14160429104) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107241) (lf 8560027921910960783380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663780156267462668) (lf 92369177608216) (lf 8781713156148537688168) (lf 85837127663780156267462668)) (node (lf 3825541145) (lf 13825065006) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 6936714436824497684488) (lf 16711884953) (lf 16711884953)) (node (lf 137454792966332) (lf 765703206855852070) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 8486322021408760414342) (lf 102258474074140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405471) (lf 8265096213702441074752) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990851) (lf 7674512144379207122956) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 801730896981262372) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 936838887815643172) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 123151745138716) (lf 22542605918217) (lf 22542605918217)) (node (lf 864796144299327646) (lf 9150593972437638709312) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315726437) (lf 765699906978791436) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490266249) (lf 3482023) (lf 1044928579018031146) (lf 13490266249)) (node (lf 90673421238059478307651596) (lf 1080950779504082974) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 122606285127700) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 8560226075896518934540) (lf 7315742763) (lf 7315742763))) (node (node (lf 5704458261) (lf 900827140072210486) (lf 1071986461069115440) (lf 5704458261)) (node (lf 1089973376418857106) (lf 7600959370658021179432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1745107) (lf 122608297689136) (lf 1745107) (lf 1745107)) (node (lf 132507124990184) (lf 747678905762365460) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551960982613777399822) (lf 954846689523777560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 66524816023577) (lf 1117015860944044078) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 6936723444023752441864) (lf 680011) (lf 680011)) (node (lf 8120967233) (lf 1071947981517602854) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 872488965) (lf 3178821) (lf 936838887815708708) (lf 872488965)) (node (lf 57727649128457) (lf 1116994970222805020) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691421857) (lf 1080977167783411788) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547845) (lf 9002749775282748817420) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 7010609518202224869418) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 7822284265248361283614) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 14966587448) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429734148749316948012) (lf 6567779558648170446862) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10268893319) (lf 109964249628744) (lf 8781695112063214223410) (lf 10268893319)) (node (lf 7852204069) (lf 1080958476085477420) (lf 7852204069) (lf 7852204069)) (node (lf 9003002017000365523092) (lf 122609505796152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114405) (lf 855765297221992468) (lf 16712114405) (lf 16712114405))) (node (node (lf 106113677910169) (lf 8855301930079440338968) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399648923) (lf 109963377180726) (lf 103916399648923) (lf 103916399648923)) (node (lf 1663131) (lf 1044909887320358920) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 129753110380592) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 9002947946860493013028) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 113254932774940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115943859833552900) (lf 131955623329876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 76969572433932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480971) (lf 1008895937332641822) (lf 855781789896425520) (lf 10671480971)) (node (lf 61027123585067) (lf 116558836432926) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 1062965521542905892) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058063) (lf 7674692289463813898254) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520954929289) (lf 1117015863829921888) (lf 1062977062656868408) (lf 88520954929289)) (node (lf 93696104730989123407855638) (lf 116559775957036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827015) (lf 630578717843881992) (lf 1827015) (lf 1827015)) (node (lf 66528306077753) (lf 1071938082557067284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1400995) (lf 123155503644696) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 109963645616186) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 8707709954294892953608) (lf 1843423) (lf 1843423)) (node (lf 3473693) (lf 1062952876890751036) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3490145) (lf 936839987327336486) (lf 1122313)) (node (lf 33538124898341) (lf 16107044892) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 950352989259120652) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 882782497342423052) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 87970460827784) (lf 13087604776) (lf 1044938474622779440) (lf 87970460827784)) (node (lf 62126769446953) (lf 1116985074618056744) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192781) (lf 1004406082405629994) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 1062937482922655764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671579275) (lf 10200776728) (lf 9003074060844199149628) (lf 10671579275)) (node (lf 3825655849) (lf 105558217064494) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 8781316786604770230280) (lf 5973286937) (lf 5973286937)) (node (lf 16846250171) (lf 8781713109969049321492) (lf 16846250171) (lf 16846250171))) (node (node (lf 88858040197222780681601030) (lf 900812289282998300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244535) (lf 9150485886046581620800) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925349) (lf 8781289767206029213708) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 765702099828031524) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1098968476816900132) (lf 1335429)) (node (lf 57727649128487) (lf 837769590141796380) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 882793497290637324) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3449251) (lf 801734195918815274) (lf 1006739467)) (node (lf 95119232770189) (lf 7084369466302363254814) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 1004392886789505044) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 720657313769357326) (lf 15906726091) (lf 15906726091))) (node (node (lf 83572884127876) (lf 12215148598) (lf 882803388063350834) (lf 83572884127876)) (node (lf 3825623061) (lf 11274911784) (lf 3825623061) (lf 3825623061)) (node (lf 1744981) (lf 129756532932656) (lf 1744981) (lf 1744981)) (node (lf 132506990739664) (lf 8781397857995132813332) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 105014166282395) (lf 7084369463003828371480) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064487979) (lf 16643981358) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608356753915930) (lf 6567806576947399835656) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 882798996190953514) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1098968476816965668) (lf 1409392645)) (node (lf 128104447402121) (lf 927847081589604380) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953567392) (lf 15033172044) (lf 12953567392) (lf 12953567392)) (node (lf 7449944167) (lf 8781397853597086302220) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652997285959254020) (lf 107214597963804) (lf 8707709972986590625834) (lf 9887652997285959254020)) (node (lf 26941189349391) (lf 105563719991326) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344237589254090412032012) (lf 1004396186398179364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 6936723447322287325198) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546503) (lf 13423108168) (lf 855787287454646328) (lf 10671546503)) (node (lf 7852236821) (lf 100067101294636) (lf 7852236821) (lf 7852236821)) (node (lf 679959) (lf 1004417078730031164) (lf 679959) (lf 679959)) (node (lf 1117027414004498644) (lf 1062930883168043028) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 123708011454623) (lf 9150485864056349065240) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911276715) (lf 8265096208204882935862) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 6936777487219280986120) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 846774597218435122) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 765703199339659302) (lf 7231862348606289805445)) (node (lf 129205167038635) (lf 136347495530524) (lf 129205167038635) (lf 129205167038635)) (node (lf 954873085387358340) (lf 136354475212896) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500509225) (lf 936825693676109836) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892837519) (lf 92369915854888) (lf 1071954575231434800) (lf 13892837519)) (node (lf 61027123585039) (lf 131951999451166) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297806) (lf 1004396186532397094) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957436235982) (lf 8707718964792682594318) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7969714099905612644488) (lf 16107462768) (lf 8781505966376422457404) (lf 7969714099905612644488)) (node (lf 135802505322675) (lf 9150666019036560490540) (lf 135802505322675) (lf 135802505322675)) (node (lf 1630359) (lf 8707493781512778776584) (lf 1630359) (lf 1630359)) (node (lf 136905641238745) (lf 7674692292762348781588) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274378863047984037892) (lf 819741997224149020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094124077) (lf 9150512904345811009594) (lf 4094124077) (lf 4094124077)) (node (lf 6510288977) (lf 8560145008904202862600) (lf 6510288977) (lf 6510288977)) (node (lf 3408159) (lf 1098982773421408318) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205143286557491204) (lf 3228009) (lf 8560136018197622521894) (lf 9740205143286557491204)) (node (lf 59927477723179) (lf 8855193846986918133790) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259970569) (lf 116007872430092) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 1098955282677432332) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114359947870344) (lf 102265520603182) (lf 1062953972912341040) (lf 114359947870344)) (node (lf 11216124835161333678124) (lf 9150404808059149271080) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709085573321) (lf 1044951123436044330) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584194641) (lf 738671705970737172) (lf 7584194641) (lf 7584194641))) (node (node (lf 837756402512576650) (lf 86871619387416) (lf 8560226103384309628990) (lf 837756402512576650)) (node (lf 35737953558553) (lf 12885426222) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885013) (lf 846764700003172360) (lf 16711885013) (lf 16711885013)) (node (lf 16443613405) (lf 801730904363253796) (lf 16443613405) (lf 16443613405))) (node (node (lf 100616656707719) (lf 1080956277062172700) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356211743) (lf 1080969471202000960) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 6272559594774731063308) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 7010528450110397169700) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 7231925407792333471780) (lf 1597575)) (node (lf 31339370061861) (lf 927841584031383580) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356228145) (lf 8855365006862502707272) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 738667307924226060) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3383707) (lf 8560090984400371990570) (lf 10403029131)) (node (lf 130303739125901) (lf 7084387480700872769566) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 1062965520469164052) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 8781316789903305113614) (lf 16040943787) (lf 16040943787))) (node (node (lf 116558232961156) (lf 13087752250) (lf 1098976173398360114) (lf 116558232961156)) (node (lf 7852236851) (lf 8855446054063609479208) (lf 7852236851) (lf 7852236851)) (node (lf 102762974726248130400632852) (lf 122607492333618) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 6936741465019331723284) (lf 16577880243) (lf 16577880243))) (node (node (lf 105014032031895) (lf 7084387477402337886232) (lf 105014032031895) (lf 105014032031895)) (node (lf 94905178124558541550665770) (lf 102266795671606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056413) (lf 7674611221371986198536) (lf 2056413) (lf 2056413)) (node (lf 3318163) (lf 1098971778305130538) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3539273) (lf 8560136017098110894116) (lf 4630683653)) (node (lf 1044928033423917192) (lf 1116998268757737500) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630403) (lf 116562057658446) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 6936741460621285212172) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136196747268) (lf 116561319460892) (lf 9002866885365735079978) (lf 81000834017453136196747268)) (node (lf 61026184060967) (lf 109961766567966) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 1004400584444756004) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 846754799298150414) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 1335372) (lf 1062952873400696888) (lf 1253401)) (node (lf 11363716799950563344404) (lf 8265042159511796252716) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1777875) (lf 1062965523287736382) (lf 1777875) (lf 1777875)) (node (lf 16712130791) (lf 6936777493816350752788) (lf 16712130791) (lf 16712130791))) (node (node (lf 15101075617) (lf 10201169944) (lf 15101075617) (lf 15101075617)) (node (lf 102816351084699) (lf 131953610063926) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 846751500763332616) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 104464342564920) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 855775192826642470) (lf 2617368583)) (node (lf 1053936882281627786) (lf 1080977167783411740) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1630279) (lf 122604673695752) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 801717703244398604) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14026924173) (lf 900827139132686376) (lf 114354578456624) (lf 14026924173)) (node (lf 26941189365801) (lf 837761893560336424) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523156041) (lf 1004407181648838694) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211053) (lf 765699907515662356) (lf 7584211053) (lf 7584211053))) (node (node (lf 972865490711117960) (lf 83565970948120) (lf 8781532987974186729532) (lf 972865490711117960)) (node (lf 135802505322663) (lf 864791188308672558) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 6936615357632695353352) (lf 6510288981) (lf 6510288981)) (node (lf 1121531563521933528) (lf 9002857866071852417044) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 125905692565637) (lf 954849988058529820) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575901) (lf 123157785346106) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764448) (lf 8707800026287440527368) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178789) (lf 6272640672762163413028) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10268778631) (lf 3195245) (lf 8560226090190170095654) (lf 10268778631)) (node (lf 59926672416805) (lf 7379472335485979164702) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877768) (lf 1062965519932293132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063176) (lf 8560136003903971360780) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403094675) (lf 116561319460910) (lf 1062957271447273520) (lf 10403094675)) (node (lf 3959873587) (lf 7379562412976084877352) (lf 3959873587) (lf 3959873587)) (node (lf 15101206735) (lf 1098994318964588586) (lf 15101206735) (lf 15101206735)) (node (lf 7584161841) (lf 7010501419716539875348) (lf 7584161841) (lf 7584161841))) (node (node (lf 10478164980977407000588) (lf 8264898033328603856920) (lf 8707908152260916215888) (lf 10478164980977407000588)) (node (lf 4362543145) (lf 131948912148526) (lf 4362543145) (lf 4362543145)) (node (lf 15101272217) (lf 738665108900970504) (lf 15101272217) (lf 15101272217)) (node (lf 137455329968348) (lf 1044925284241702948) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 819747502366670982) (lf 1116987273641295900) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 34638576082975) (lf 8265069192104676802624) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990891) (lf 6936642381429482881036) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 8707628904894762926116) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 8781451909986754379812) (lf 1335443)) (node (lf 57728185999397) (lf 12214255644) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362575929) (lf 123158724870216) (lf 4362575929) (lf 4362575929)) (node (lf 15638241445) (lf 7010501415318493364236) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 774708756306296856) (lf 855777391849963562) (lf 11476787339)) (node (lf 130304812884109) (lf 102265185058846) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053955576127045770) (lf 122606956314666) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 846764700405825550) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 954870336271843392) (lf 9002857882564526833714) (lf 3691192343)) (node (lf 4094107685) (lf 136350717116456) (lf 4094107685) (lf 4094107685)) (node (lf 9003002018649834406084) (lf 1098994319501459506) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131093) (lf 9002776801278559600660) (lf 8121131093) (lf 8121131093))) (node (node (lf 8191210140627843104910) (lf 864774696439644184) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105016045559987) (lf 7822284278442500816950) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826971) (lf 846751500763267080) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 104464342564912) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 8707718976887310499876) (lf 11074084997)) (node (lf 1400875) (lf 1008916274136809500) (lf 1400875) (lf 1400875)) (node (lf 55531042054213) (lf 136353267253326) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 8707628891700623392780) (lf 16040911047) (lf 16040911047))) (node (node (lf 94567463469188) (lf 1335324) (lf 9003056036550084984874) (lf 94567463469188)) (node (lf 34637770743847) (lf 8265069173412979130398) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 950363985986175012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 846754799298215950) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10330573028832560988180) (lf 1117009268907638868) (lf 1062953972912341048) (lf 10330573028832560988180)) (node (lf 34638441930791) (lf 1008900880974053420) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777815) (lf 5460866824533992112136) (lf 1777815) (lf 1777815)) (node (lf 1117028513516142774) (lf 846758097833099284) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 352291) (lf 9150539907251877609496) (lf 352291) (lf 352291)) (node (lf 9224227824150620029082) (lf 7822284280641524072506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810645) (lf 1098953083654176776) (lf 1810645) (lf 1810645)) (node (lf 3522841) (lf 855787294031331388) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 801731996895559718) (lf 13355835527)) (node (lf 26941055131685) (lf 1117009263874179100) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503843527) (lf 1004384090159480844) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404841) (lf 8707664920497642422284) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805682313) (lf 1080956277062393896) (lf 134148203675696) (lf 10805682313)) (node (lf 62125695688745) (lf 927833887449923624) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434569) (lf 1004400584847409194) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 846764700808478740) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946378251) (lf 954846689523630104) (lf 9002947960054632546364) (lf 1946378251)) (node (lf 1107986125593821334) (lf 864793387331960878) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288969) (lf 6124985639985762959368) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 7674728321559367811092) (lf 2056435) (lf 2056435))) (node (node (lf 1026913085091496068) (lf 10603446300) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12685107373) (lf 7600959383852160712768) (lf 12685107373) (lf 12685107373)) (node (lf 876645) (lf 6124958620587021942796) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 6936723459416915230756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11342520453) (lf 3342701) (lf 846770192460939306) (lf 11342520453)) (node (lf 33538124849165) (lf 9150359766565317345310) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455598217) (lf 122605076348942) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579047833768) (lf 8707718963693170966540) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7748434236364146507923) (lf 1335342) (lf 1098992666072973360) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 8265006128515753967656) (lf 133602945163411) (lf 133602945163411)) (node (lf 16174948553) (lf 14965735472) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 8707601874500905631764) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10478164998020038557708) (lf 7822194189957278826520) (lf 9003074085033454960744) (lf 10478164998020038557708)) (node (lf 8120639529) (lf 1008922871206674478) (lf 8120639529) (lf 8120639529)) (node (lf 9150593986187708924056) (lf 8560027915313891016712) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1126034063100707004) (lf 91270202916902) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1035927981061849222) (lf 105557411610652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691372703) (lf 8855392024062220468288) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990819) (lf 8707529812508821061644) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 90163711967268) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p38587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c6cb8797234607623cbc28d246502de6eb81c30c52076c0ef8025008a01340248d4d1ba635943cb80b70d0e36223cbd2451bad02de6eb8611095610cc352887910fa1e543cb882b0f5e111c08480b7012236269018d96848b369410082451b66490c6dd830b061e0c448f691c71b8635946ed8d9704ba074414c829b245235346eb87eb0fda1a1c3c887930ff621d43f19241248a0bac35283650bba181c0f48dd5045a3622922c6f11b491f963ca87e4a48709146d9924304ba36ec8e3c1c3061e0c446b291c71bb5490e1228db31b4a070c91b8d97239e08b46dd8dd506160c3c1888dc31aca376c024862903c20a6414d8d4d1bae024430386ed0d0e09243f5879110ea1a94920c4ab237e374a91bcdbb23db070c185830f0622370c6b28ddb051a471e024862903c12c8628c851d0aa6123c02fc43700be132431f8464848b36940e18b211aca012407c9237231607842f4861f0c4a18a48c383071baa375c6ed86ed248247b412282ad04ae471c04f8dcd057235628f6c26504f647b46cb424584020bac3fd87910fd609146cb83a5246748cc6e142458d0e0912920cb211aca070c024923703c217a43148ddb01f20c1c6d292331b860e7c6e684171b7548de6dd9241164235940e19237230e1c546ed832307be370a91bd2371b2e09741008da5055a48a43f587910ff6490c14d8dc3083a0ba2346c68d0d1e16aa921d2371b2e0ab491487eb0f221fec920825d040236946eb92451b860e7c6e68417248549166eb825d0402369420e92438de20baa914c25d24523692156cd97055a3692920d2371b2e09745908d6501f236940e191f90602376c6dd83231b860a6414d8d4d1bae024434382490fd61fb43c887930ff61f8c91e82ada39e0ab41a58dcca47b36ec07c81c3060e1c642fe8301009208046d2923d247f08b41a58dd51b9a1bb420b82eaa47b0cec62d8c5d1b12079c028805700463564050809d0b5616fc08b52379642359407c81c3051a370c91b9235a3f248d291bc28d1b86074c1d783b9076e093412792370e2a48d291dc2eb24731f8444887faa46f370c0fa92359bb648ce1918dba83eb070c8c380f90092316c62e81f5087216ac28d811683eb180c01181f50c06008c39e923182660d82590cb211b2e47ac901c28d240548be1908dbaa45b00641268306a3d7070c8f5520f808a35340058da5038609e413e8dc31bae0e94907522b865236ea913c1c30c521c540f0800d06092c8659092271b7548a612182451a9a1a1c14e8dd6a44f097411f8da50642370c14c829b1a9a375c048868704921fac3c887fb10ea48941168dd50c0e1bb43515225840236948e786f108460baa590cdbb06420ca46e18b211bb5090e048826304852c866d281c30c520784006804523f235341cf82631b9a0ab46dd841707ba2c82911c8930fd94886004800b03f617bc12b46a9a3ee374c0e181db0d52076290fc69104ad48760e1800b03c1486e31492178386485a90cc1c303c1485e02281e0a3c7070c8f15215886a01343158450a42710d4026862b08a5484621a804d0c561152907c69104b148360e1861f03b5482e44887eaa4131a4435d52078026095a902c53f06c1480e6dd83211b85480642f87aea3ff16fc29151fd8f5a47ee444882aa3f31c5418346a9809235940228d4d004a002c21981c30bce181431286291bae376c2558511088e20ac3ca887904ae365c34382710d5147de0e1804d0c5607728fac87923e722243ed51f18d36029412c51ef81f21c541d28306a3d747ac6dd51ed874a370a8f5c321061e0ca46e18db31bb60e948f4c6290e2a0c1c00681e08f531ea441380b70212111a8f3c69704ad479635287eb112221d28f1c39f23c30c04181800d0bd207828efc5bb0ad617528eec4ab17e1475e0df8057058207aa8c1c8970f9946063118776a2871c543974dab870a0dc41c389709b37366c6d54dd1a3ae11bc3a491429b37366c36b917e9b57366c8c04da180aa18c40f54d9b8dd21b748c149af97ce0de44d74d939b26366c6d082c71b55366e15882ad1ba1364e6c68d9b0576364a8edc23b0466187c33b51d9814a16aa8ebc7490e8636fa8eac6030d8e1aea8e9c09f0d22096a8e8c6410d161b4241ac8871069473e6c48da50556365a340c5c70ae613f42ea467f8d02179433f51cd841e080c6bf51cb8b8e15d42eb44818b9246b223cc48108f2154a8e4c6970d95471e0e483af060e17dc12a51c58d32095a8e1c7670eca180a8e0d1a1034612560b38022891f125429d848ea37f10d428e862708a946f634a86930b5546ee2bd8152a37315ec0aa51b790c6196644a884c8caf19642ee8656a36b059c05351b3909e223c3e251b18f86225443151af892e12ba11cc1c3038a08e28d6c45b09a11dfe3b1877ea357360c6ce82131b4d1b3e34b825a8d9b1b3c2f786cca3531f3444b87b6a34f15f40aa439982c20f441cc41578d3616aa0a6c1570a7e05321dec3ab014609621ddc3bd0b520eea8d2c6870d45468e0058256a34304ac0b281a2a33f186c33b519d8b8a056c8c9519b8d621ae4301519982d206728cbc2f7068d465621984e909ce110a8c9c3ef231d464636f86d922c1264e4c9837906d22e8a4c9c9a906ca264a8c7c1210309463604b809b0b55462e2fd85e7231301240f0518781f20c128c2c1bb039d) (ReplayFast.packedGroup 6 0x1dda8ccc5cb23314b1e1e38430a3330ff48cc52038a0e480a962cfb51f960c9c7b952c38b521dea1a3c7d1068e4b064478810a57f219495ec88f0f754aee39b87350c054ae628085d2a56f1d8c3bd52b5823e0fd4959528f8b82058c2e88861112e04741fb928ea5234a443e652b38ac617040b191a903094ac6021810f003202fa957c2c921d54ab62838522883b3edc20e8f9ea557141c28f52a990d2219a921c68b0dfa490a953c161079a05e2952c13f254705e4950d25f0f714a7e0ad811d24ae06128d4d1a9027d4a762de877aa53704249345299820a49a62829268a2330bdc88c52978afa054294ac5570a0a0474083818524da145a949c369068d4a4644b8860a51f1f340c2528d8afa49923e4c8690f9205e2945c167018e066a938c55d0a0a49c2944c867250f21a441152858af219bc3ac52838cde1c3a940c4010262466293fc5c724d549f622d8492a4f717141f58163030949e617b8334a4ef213493ac8951061499e2be9266a4e704240bc484f911e213a938c517027e49be42688950f7149b642688950f9d49ae2ba925ca4d3145c427888f0f8a05e2933c1a7024a0542932c12902a1498e39187270c05498643487d4a4bf22543e1525d8b7a175a92dc7cd112e207292cc15b233a495e0bc92558f9a225c3e05253824a46628efc5c723bd49462b78754a49f158c2e841cf8072073a8f3c09923cd1f8603887e111221e7a926c6450c86154a925c6970d91376e0e286451bb50c1e2fb85fb01fa0c1a924c043017d491e30c8678a48b187423c867ca487186435d47db8fb6222443c86a28fd7071c04c829304b10a7e14f87eaa4831a4404c829704b1091612287d89b6718ec6d9523f814616aa8dfc1c9237d48f62bc8552a46f15f40a952078c821a5c90381fea46b1a4412a52338e2e1d523cbc1c90f2d48be07c830183920c02915c6350d9148a604982c1048d48962fb920f83920c1a901c5bb0a4547b639c85790cea1d5a8f4c09f04ad111e21984ab088d1fae02187eaa3cb463405f482d90be20b28f1c3b70fad478631b8602a39f10cc2888444a38f07242f785f703fe005418451bf802600640ff85f10611462604780ae9bb7018c0fe475b809646fa3a9c7530a7a1d6a6ecc34b23c5375e3288dd58ffe21be444886e9b7705b40b580229b6701740ff47ab91261eaa6c4c61f2431359634586ba8f1f1e3c0034d5980ba095c2f781fe98bb0aec1754c5b8b2a1df2590c6e10ca120ae34c85aa8fd702fc3dfc7750eda46323d7d23905e11ea60e191888f3b026405f479582821e063ce87be8ef31de42cb87808f27018c2a947918c6a19ea354c6350cf1115621a84548c0b1a8c175838f848a21da156c1c3008a0a640ec41e18d0e06fc04884ab03c1092602e81fa848b224c3fe41f58c52076e0e181da83c3479412340b7838607d4122838b03c21aa412e824903be00341568ddb016e47e4148829b1b66365c1c78dc2855b07840e1824903be01246b280451a9a009400686a904ba468c6e9843303ea09141c58615063a0cbc6d98dc306020a3414d82ad1b2e375c3d780910956091c90587a884931aa43148ddb0492353414c923284931aa412e81e10c4a09246cb8da50c3e37546eb86ed0c52376c3d781d70c0a17948d18dd3086607d40e18033012212ac352887510f21e443ca87eb1056091c22391cf0a1e14440fd8d65002a045a354c6a903c307d4122838b03861e4c6dd91c71b6621fc6ed832903c121fe0e191e883c3359402480f903c217a418347ed838647823c9cdbb164236cc0fa82450716070c3c98dd70536370c19083231aca376c3cbc0f923f11e4e5908db310fe365c12e81f5048a0e2c0e186870f2e370c14c8d4d0122316c6ed83291aca03e418082ad048e1fac3f687910f261fec3f1923c98b721fc6cb825d164236cc3cb8dc3053235340488687040207d4122838b1b4a070c38a8303055a091c3f587910ff648fc9124b219b760c446ed830f1aca07d412e887f048a365c1c78dc305323534048829b1bae1a1c6dd83911b9a07440e98da50386316c62e92411b1208b46ea86070dda1a9443a87910fd6091c15782b11ab2376402e864103fe0d541ab8b2123da1cbc3ac857d023147b638791eb8bee1b226c4cd970d0e473c12387eb0f221fec912487f851a370c3cb92371b651e6e3cd887e8f2f1e5c07c91ec8f2f07d4122838b038648d21dbc8910fc107d60e181bf0382365c6d987971b7636240e9828d1b860c841918d651bb603e48fc8715049a093c1d783b9076e07d26c4cdbb038236cc0df8d97038647ac6b2804901f207842f48629060e376c1d283231b851e5e0df8d9703861e5c12486250522076a3cbc1c11b6606fc6cb81c304ba483c0ec4249816e36243cb8dda848b36940e18245049209740ed81d90c4a01146eb827d1a99092612281c3049218940ed81df053601246e191eda45e3592124c2452346374c21981c31bae02dc6ed860f0f5e36243cb8d9723da077c0128045009235346b2809109561ea49058248a3db091405b8ddb1b121e5c6cb87af1bae183c8d18dd31b4a070c2f4861f1baa1bb48f68d4d0532370c18b832f1b6635948d2918710ea0ab43c887eb245147b604884ab23ca09228d1c1c3009a18ac0ef4d89816e376c0e181d9009248ac6b247af816e376c6eb81c30d06)) (q (ReplayFast.packedGroup 6 0x2cf4597855f0e7229ea3e6c7cd07d22ca23e6cb3d079a16cc2e0855f11d623a459482dd084a208c43488670ba213743e68b42a5b32cd41688ad326064b62992d2a7263b4c642125303a60615cc98247cb904a1f2a981d32526062ccc5a6856b263a4cae4c28b3d168e01ac994c5b7020a4c9e09d92a1254d4c962bb93048baf16f42eb53238d5a180a98ac125034a02140a7530d8b7a4b7a96ccb3526064a965a78b4c86db0db498a480591122012934c575169f16f495c4b3b8b6e15649344b278e721d624c1c085234d1f360d281250b96033c0cd816502ce4b948d345d78b8e06b496c451f8a0a1452168cad305a2056c3e685c70b7a2cd42eb85750ba613f41bb851f023a2d0459e83d7020616e4327c5672549147e98689848893147c22486ba8baf4c8c5698b35261a4c743e685bd164e175c2b9867f0c9e2cec5a7864d21b1193e99187cd0b7a2cd49868b270bae15cc32745d78b8e2b4c2eb85d301ca13f433f864f13062cec5a7806b0c9a369a327c67f15a64c743274b27964e2b4a991cad3166a4c3416887cd0b7a4ae42b5931d130a2d4c5a3811d020616dc990c71f24e14ae62e392b8a63b0e141c18982a633497c40f4b398f0a2d42327c7851672193c86c447788b211da935c5c7036649aa986c7cd243f15dc8c7c5bd0b8e4c723e6c7cd1699349e2b791fe8f9b1f341688b3515a6349c2b189849a4f0f5c1bb85b302b6261408e810325491f363e68b4c967f16e459f4a7d8b6e49a23e6d30d0f9a155c56982d1166a14b4295855f14f92c8e2be875494fb15f41bb8a7d165e1ce40948b3d168e141c39485bf0a3e1d5c5a0847d08f219bc69384e716a129f61eb83770b660fbc92c930f020247fc59147cda61a15f41688b3515a61f3439c8a7c94ff1d6431c855294fb16cc0ad83d714f71d5453cc71d0e524a6c5a347cd8afa16cc0ad85c506ee0f5c597919324b21f340808109112e47fc40e9315164529de30c860294eb047409f45238a0e16fc2914969810a13fc077484d8b8a0fe48c748358af6021407880ef012a02fc0238043091a1ef62a7814e85a32b4c16885c70b7a487c53a884d24d615d42e9837709aa06cc28084f709fa25a453e8a7914ee040c22c806b0ace193409d8477106a1ef2426c2d1243e29fc2de931f12d229d45698385109a4c62429c86910a521362b485bd0b8e4b7c2808a770ba601ac2b58a7b0a0a16dc082813b0f722254426871f0a2d4c7e2e38577263b06cc2eb53198f0a29f20a1c5c7028520fe44b883ea43f2cd45698377166a06b42de85c725b22b4c5938f9a90af071c90f4143835a49aa09dc1430a5a04ea169c5bd0b8e06a442b42d195020b44169930ca61f079498a834925c22072684c58d0b0605e2169cb4d15a62cd40b485cb261e100497d928102621ce498c80dd019e032c06c878916a226144758b2916860b7498d8d091b4a01ac59e85790cde0b4c386531b89b22d0298cc4010e7204c497d835d06c207242be87890eb22d4432d8248a61f2cd456983c7261e0ddc4c28b2f1652158c081811f262a04fc988d2bd104147fe28391fea61f05a4569930f26214c5e282855b02121c7c2db8516a62b0b741f68424a61b2cd4982cb4d26071e1c5a94811834a4a02407c53f0aa21d523fcc5ab2592127a3ddc7370cb61d42169c5530c7e1b4423291bd0cde1dcc3a842d18ec62b4c9818b3516a62a04474816905a2100497d92810782027c12b80dd16521a5c34882dd07ae1c2c87490e521d61b645a842d1966a2b4c5a6930d130a05a42d98763165e1eec1df83c105ea08fc594811f0ac60e0c2e082dd07da07941a1880f1022225c44787b710c21fe40a0924f05a20b4c03584d501821af425c8b3d09022d0a3ddcb350b664c344c28ad307062cbc08f931302d2172c3b183e516521e2498281e516a206543dd53138e3a1ca45a391ad820649c23ddcb41023e158c2d985c111d223ac3bc877b0d661ab42c985bf168e1414082813f0f6e1ee43dd8897112a223c407884d10ca0d241a18515249e1cc417a843d09aa136438d8b3d168647548d6530595a62cbc59481e5166a0b744c2838311d24c1409781f71f014c165698b2f16520794982530d82d223a43b181252626100497d8739077e0f041b082fb26194c4e5698b35261e05a4988c1a515a62cbc59481e5024a4c164749304a61f0b7459453078ef24c1c3aa51ff8e5247fa593c2e705ba2c9a986c09f00ba488412485f300454b6e2ae92daa61741c42548e2ca6130b747cd51aba0b608a48d553078d661ab495d52538b96069492953058b96066c7bf805d03ed4c0e59a878716994c062788480a5ff04140bc52fda54204fa97dc5cb026205a40d152f982c20f440818178a5ef042c01152f58e4a180a1adc1090b6e1c7c934435986b215441ad52f3823a49c2978c1290ae20542977c5970b320efa940c5cb25014bb62e38856a5d702148dc52e98b8e4b62973c65911154b9603e80770045206644a8818a5c7141421e8512a5c3225c40748578aee175a29ac89710ae14d2291c5710a454b7e2e384fb0ae6174a96ec3131ee121164438844a5b7041409f525d8b8e49728cbc73306d6465a96cc5010bb14b5e17b8398a5ab142c2d552d38c7619ea968d18d00454b3e27c84d0a59b1ce43aa52cb8cce4b2430152b787ba4ada964c6ad0ec2) (q (ReplayFast.packedGroup 6 0x1c6a9d0c53b0a9e054a9cfc66d0c054e762e888630cb24c5a9cdc4ff09254e662a88154a72f04940aa5393a726145a9cac51f272719649c8c8630ba14e3e29884bc8eb719bc249848f0a9a1d6c952538d87ea058c99a538b8e6a0c0a9c4c43b0a3d4e1e2de8680a70b1d8c3be5383a57e4a7a9c0c04708a14dfe3388752a6734ce428b537d90761f1a9bdc6750cda11429bcc015021d4dde42287d289234a642485375a4de04ea9b9c6850c0e194c352937190ee21b29b7c16903454db600c810ea4ef49dc289536ba37a131c24f536988b613329b3c7bb26cb2d3c3bd536388b212f28e6c095017d04ce09991cca6c315d42e9535f8a76174a9aec11d02b6060a9adc43d0a3e12b49acc83b10a12ce62da843d1672147a9abc56b24b9463e239918f09594d560958022a6a7066c0b48404a6a3189c228534f8b7a17629a6c6bf09814d2e2ba85daa693461412282f2a68f125c25e5345825603fa9a1c64103fd4d062dc810525b610f4927533f8b7a4cf62b985d2a677187422844bb8daa12ea99cd26f027948c60f79230a66f16ec2b585d2a59f01343159218a597125c25d529f8b664cca94dc7290ade1d4c95592ad0cda4a5294cc54d0eb14a560258450a51f16fc95552758e521d4a927d26f0a3d48d62bc8675092248b62a68756a4531874226522191361c32903c373249d47fe01e80410a41475631086230ea2153424551cd825a008a8e0c65b259536862b891fe8893141c2244d598b5e4a5244dc68b23a9225e2db929a912b171494f48938b6e4a62448c5cb2381223e2b1928e83c309c40f0488d865e49d2444c5c9259d073e30b81ce910f071c6ac4885838e48d2441c1bd2451111e30884469103071c9034825841a4732221c01b2459090e10a8da0837f06fc12142f9838e48820c3c5c5030d079e0de81e68383070417c41eb837a07aa0f4c1bd03d1091e0df8246849706fc12544338866110a222c433088912f62e184bc8a2f141428b45138a0a144a0c5c5c50315060e2e28182831317140c444c18b86130225dc5c3097512fe2e184be901b209440647a391121e8a40ac889102920a644988288fb3224c3ec4877912621da41dc88710751fce44387f290e7223c4464809911e20223ccc8950f3120e644a8838900f22544034859912e216240bc897102d1fde44b87f69037206c442485f903621ca424c81b109120be40d882e8f6b217c3da47a590be1e9242ec88311351e3e448878e90b7224444047b391221eca2c7c85d0b1d216642c858e8f33216c2c740078f32001a0f6c631037a07b299ac121030b17140c253338ac617462e085d0a6630ebc997c2550bee094c996c019241d4cae092819ca32717148c953298afa2c9a98ac57b26294c9e0db92e89b6707146d951e9838e47a2124c1c50491479e0e391e6a3a7071c8e953238c52450a8fcc1c923f14c8632091c8a38b071c8e246cf838e1b3a0efc1c303bd113621a844c88a710d4229471b8a161c6a1dec1c7077903fe28680fe83bb070c0ee41d9838607620fec1c503f907fe0e281fe84a7071c12945d98b8e17622eac5c70ba9174e2e385d283f707140fd41f9838a07e20fbc1c503ed149e28385268a43141c29045258a0e149224fc439093d113e21a844e88a310d422844cd8b9213322edc5c70bb5119621b846484b7071c12d4255838e095212cc1c704b1095e0e38256899f172426744cb8b92132a268c5c909a1134e2e484d286130724184430583920c12181c1c90605461e0e49186a62704a48d341a18b9606820cdc5cb033506762e5819c833f172c0cf52fb88024bea920c1c7248147c60e391f0a343172c8d0530f8eaa1d4c3dd87352595068e2e581a2a6070f943e152e788ba154a96cc45b09e6124a08ac0150229493e08f81418ac617040a092bf249d4ace08e92b2a54b15e43378750a51721a40115287820e4c8293ac3290662408a8ffc15102aa042c97248698b964a2a41ec869107911d622c91af08ea463e93a8838967f04a40a94b39a4ee11ca59bd2e70e95219e06380cb00451f36951813a8f87171408e818485cf16dc08292a685a31f3459a82d115a62cfc59c82e70ade219a173cad3166a0ddc59a8b3f15a60b443e68b33079a2cdc5a88985169a0b9c92e87c3084a0fac0d68a808f87207c44a87c325f216e45a04b3f967e463c2bb8b4ca31f2cfc8c78b4c96732ce45a94b4f8ec21d7c3014b3f966a1f3459bc78916a11f3696c87cd0afa15bc59a8ad305a2219e2bc88669067223c41945158a0a041495391b30a2929e603583832651219e43383831309219e9958b328f9b4b6459a82d115a61f34986886714f22d3253dc60324c61cd43a84a7986ee19bc2d98b3302c20f344c2856314f22cbc1f38a7a94f31ce453c875094f719bc08f93130ea21cc49878b2893071acc99148678f9a4c3496c8b3505a22d343378b33079a16cc5938b2f130649644338a809307040408491ff168d219e09281a513051f3696c8b3505a22b4c3e6837710ce29ec59a92d915a62d3c1bb8b37130201ac9948b4523fe040409d87b9112a1f0c59f92a694f72cd496c87cd15a60b441bb8867169e2cc2433cb330b662cf44c2932b00d647fc08093268f9b2b4c1688b3525b21f3495247d58faa4a1c21247cd86ee2ccc43383cd0f9a10241f1912e90cf0f340b085b307ce) (ReplayFast.packedGroup 6 0x1ec01154b5842a3f627dbcfb7061a3dd2a59c69704a9202e08f87c98ac6515219ac3350f92202aa57d4af2966433412f901ca96709941358ffca963006408b54afa13241ec13b8fe8a95b16cc08187cca95707341b39010a95352a4a55902106523bc2a55c327064a3cf2a54d1171e6a0cc48085129864e3982889d4a922521d1488954a98e921d0c88b4e5d9cae1d2472e54a5a94a386412f8e44a94f156c1ad54a584d2098c7fe54a39c6641eca50c2751fd1527e31281daa757010c08b45858b7202b40be417f8c824eaa0bac1750b0a05faa4ec5bf0d661cb43bb549b8b021742a4cc07f01e1525e3398b44a92b1c3c2628706a9270124293549180920134290548f8ad204faa45d2ab29164ab2a46d19b0ef9522e025810ea91313fc3398492a90f1fec1784891a34204bc0d188910b4e1184266412f8a9e04bc26694858936008aa41c4d1099e153ca40c5a7034551fe2b68492a8fb095c34b86910e1551ee15a8f86a8f317bc33b54778086011c2904495a8c61252a3ad16108de4552433c25923e220aa24ac86728c606840cf812f092951ce03f80790045504e0229412a7074e0c96d5471810e03baa37c85f0fbd51b60d583fd085951ae339870ca8d3118406684cca8cf09dc7f754658bee1cbaa1dc08728755126a32944906320c547b954659db63ebc1958f6ea8c70594095819ca7b74f6c219546189fe03c29a2c165268949e62ab85b30f9e460c92f865910c205dc28f84a70ba1214e28b885324f1517e3069348a8bb4c5c08483d105ee510aa2dc27505063cbaa2cc65300e2515e3d28870a8ab040c2d992fda5fa4be225fc497097d514e3c189c8a88f1adc3be4813a88e204c9c6535b82d60c129aac12f26a912ee272849709764d6aa28c4f70bb1273e08f811d139d513e3998a1e906720cc3a18472966f156c59b8516a35b16dc08f91aca89b056c3e1544b8d6e1de2a23c121288d4ff62fb86baa4c3127c2d54813a4c2204a0c5d3fd03154f3e2da843d279d512676f83131da5511e1fa9196a88b145ca21c85306695106a18943f9caa09a4846543da3e61eb2a1dc67309fe123aa1cc6b7055150cea19943b287241fc13f8e30a877097c13a82731c6d50e613382691c9150cea1990011c2e09b47f35433a866385413c8feca86f097c13b8273215d50d6133826b21d150ce13182611c3950c612f82751c8550be8768e5504da423208ac009022950b6024942b8c524862a14c3f51f614bce2d792f2a8471584a1154278d6e0a8a8d4c11d23521f0aa12c5b5092e2ce4374935aa847156c2b489bca84316d428b541f8c7218dc2a9541d8b5e145a93cc3cf24f1506e2ab855d0ab226b2a0cc9bf0ac6310aa0bd271169d4d662da84b326b2145a938c61b24e150563c18acea827189414e9218a823033c0cd540f8b961032a06c11f027d502e21e851ea8131ccc5da54078016095aa02c4f50bb14fde14b885698f7030c63d53e1849e180a429c85310154f7e1759223a4461ff25a2c45b09e2124a595c5b302b64efc13c817694e746c49df437386e62d1a4bfc4d9111d226608193f686e72cd40db83731309046694893e88227046400681128f171d4c33893de86e727e44bf8b3506e62d4c0d58a810e3e4f821b9cb3513f22d144bf8b51020a1d045a683730e724a1459e81ab150204749f0878b0e3a22643a987ab0ce2501ca024373966a06ac59a89f912fe2d145a88741020a29cc54093e10f161c7444c87530f5619c43378ad3280e04f496d806b06e62caaa03c15b0b6e1edc3dc92bd2306497c32c8865030605dc28f85d1011e00cc25380b2a80b2b4c035813ca7ff15e4337848aa7cf18ec0ff53e182b604142db85171126212c1e3918326074c0c2144b45966a06dc5a2526d8ab24d6a6acc18524da145a5a2cb47168a4f9c5a64887813e221a5a2c9f912fe2cd40d58b45169a17044c28a8102b64f8438e8893078e4fac6ac53e18e7216dc3aa857927f22cf459984e9111e2ca25a2c1ab168949c630c8778968b2d1438e89850b6e0414539927106d22cba5a2cb4d130a16dc0828a730ea64f845a283c7165e2a049ff8b32968b1d4c9f081050b6e10a41f28b2f15022ccc0ad8185256a1f3c3e8918306e6196495e886115a604f42e88b45280713a459e53e18da61d8c1ee92b70ef22cbc54085990c32056c35d8b410d22139c1e093e907ca4f82a00c69704ad4ffe1fa8894a7fb4ddc26053fb8b2a174a9fcc3dd07f610a29fbc369027d4fd604c8256a7e74b843db53f1808211529f7c4390b554fb60618182800f217c00353eb87ca10a29f4c5af0ba14f9e3c18b52a7cb10f48a853e38aa2068a9f0c86123064cd29efc37d15a54f76310868b0c054e268fe8432a46b19d43ac4b4580ce04e49c4923494e7047c08e81ab14e525fe9ee897f0ac62d129eec55d0aae26029edc82f0fbd4f6695692ab0eee04349ebc62308a14f56399836b0e954f4e0ad8184a7a311942a953cf8a264d6425a538fa71e060a9e6d183030d4f2e313844ca7931acc22853c7825205529e2c45b09954f0e4348da0a783162425953bf82b605e29dec07b024e48da9ddc49710b14ee62be93b1276f15440a853b5808e4ece3138452a597116496553b18afa4ebe3388758a75b033401153ab80ba07fa9d4d2910ba14e9e041814ca74b020c0aa53a385fa)))) (q (q (ReplayFast.packedGroup 6 0x38d2acfcd731b4e4024103905aa7ff10d421b93fe9dd3567c3c486032b2e2494ad48ee8ab5b15f428484370e7204a42a94ee98da610d4008802112aa2304a7d85b31286045c08495ad27261b8c3648ee8ab5b56b41ee8edf06463b72ad6c0110042483c48b83d11db63b7c18d83e124323b4aad4c603124a10d44aa88c129f6250cad495acab5f0f440b08178ab5b4fa4431925f0b6604249c981ab03622334453811d277e56ae1919382ab53139c49c55a7a53e46c497c55a5820e040c45b4119823206126acc10902b63562acec3d72b39568e21a94faab4315e491a559f929a180aacec1090b6e4962acdc39f241d566616d9088ab2f1e0c4a65595923610f448f5593927224c421e8942ab230e1ca47449b8192126c26644bb88b216e42b3843d020a147c59c884b107e12eaac7c6bd0c921c1a28ec5bb0a410e5e28e8452872b0e5c2c68394a73f198c9cf48938aba224a689c6350d26180a63fc09f2801025604a8cdb1a260b2463f558daace55ec9fb8cbdab1a32f46738273195d32f61308cbcab1b340c659826719b555eeabd958d04e60a04688558d996609ec664558b808e56263118454ab0f17242e595858012002c0684d3b859234eaabcc25304aa002cabc55838b3a1df29fbc09927ed56060e481c7078555fe6598d1104d6336aa84c0572a11090e0de8242aafb17bc12b4cbd84be32f2abdcd331a0609dc65e54d7808a535aabcc5e703b9327e64f8c9aaaef011c22a4ca38132094a64fcca304be327aabac61f2ae701140ee55718a9614e4aac815099e733cc634826b18f133ce134828319e555be6328caf04e23322ab6ccff04fa34b2ab5c63b03f1559eab38c6d18ea09cc6325567aace32cc13c8cbcaad3086c13a8ad2aacf09d413f8d02aacb058c3e155618c3e5582ab1c14903715586118955f807e0772aabc22f2aad55763ee87a500d9556e03887a50fb9543e2f786ba98b3098ca874c578b3a1dea629cc5918a632cc10e8c5698a7088c10b8c5298b333fc65c821918b1556606f8152aa9b18ec0fe55498b965534aac9549155d5566aa68ba483c318440f055578c76016c0fe55558d0e091aaa9c64103f155465c78b8d0f062e22aa7c05d03ed552e06c843099ab18ecaa54cab868a32ac66a8cff040a0874aa74cab868a08046598cb90416088c655953d18a533561008203042e086466a953d18b1553e100834519a654f462b554780b607eaa9fc05b03ed025604a953eaa7b016ca8dc63b03f533d62ce8591288d320e029807098fb039438642c7aa36027ca9e8232858b0b1463e82cf19e90b1616382c51905335eaa78cd70576551a66bccd71a0d553e6418d3b0572344aaa6c5cb2a9a2e5c1f58a94aa9b172c1f383ef153d552e0fd80170c0554d602a9534aa930fd45e15547859e0b2c63f951b19a5335e15e82b71902546c66b55458da21c1aaa1c64103f555063ec87fd05d954fe67a82af190554f62e485cb00b20342a9dc5c90d9954e63708ccf8c5e194a04ac5c90b960ac415b82bd199e31f402e809501a154de02b82cd2a6b18cc0f555338d120ac4049950caa63037c11e552f8bba1784302552d8d2e1904368552b8b921a5c31a86d0aa53037c1195527813e1b3aa92c15b0b6605da9f4c55727d1548e0f586532a43217c3f4551f81260abca86d50d05d154763208248aa3717242e58d29813e01740684345868a34a467f821b197134362be8758998b0c84192903c868b0d14686821f19650d1610b822519890d0e1a285330685546610d82211b3947f62bc857d011502c6019843323fa02c2a8bc02b23095456031805d0999543e048950ea9ab1a2c32086ff29a9544e0189184aa2348542288041047911fe23f9214aa1f1a2415882ed2a1b488c123550b80ae18c4a84c2b505da48e40f555078bba1784352550580e2540e41787a6984f309c79a832b2021309e18a83131de5305e22c84dd0979066638a8304832306640c8842e9827305c60984dd184d5406192830f1ff953fea7f8325061e4072a7fd02b063244521a6c0fb069a0c12608c4e709c213a46084c1789b2138c60b54fd8996036c26954fb8ade16fc39492aaa9f31b1c22f84caa9ef120c30e804108a54f3e2ac93cea9eb03dc04e80228a5314a429885d125220612a79c57100fa04340a754f19c92400414190e8a9df095412d8099055153b6020861d090611427eac6910c4a0a4435d4fd39faa3ea43768fd2a9d70a3c02280bea9d30a44a4f54e78b7e1152a5ac00f003602fa6c1c6230c4e1de26b9cd830436083c1138d729b0752d411082091b0552d6a5a8d76a9cb403c13f8e54a9c7538c856903704be439aa71d4e304c209cc7fa54e3a012099c84354e1a9c240dc73b827521cd5386a708e5104e63882a70c27f04f24022a6fc78314355376104820f2001536e37e9246a9b3007400880bea9af18940ee54d5898a1b2a9c9c5572725534e3a48e62a9a31d2484e41198aae0462a67c3d1112d53360da925c901b1c7c40654cba4e219e2a64c6970fd5060e9d48182a98f409489f94c5a8263992a61c25f04ca098c80891152826395a8c0c5bf0e5a460495554c1a1e20e4486854bfa18643541c8907ca97b497c0ba54558ac20e0408e9454a723497c9c8480da62e042442a880d067152ee7fd904d04ca403aa5cce27209a09f480754b78102) (q (ReplayFast.packedGroup 6 0x117c2a9458587b61612b57c3c707be161459a56ad878e4efa8d8d1b1277d2ef61e88bbc90b3139c42c53998a7a4e62b55c3d316695aa60828516ad4f02a40ba56a587b62cd2b51c00f003e043ab50c17f047514161e9817a8947128c2825637a55a149c2b6921497bb13a42738bdc97f313745fc4239ac6e08e2b4fc38106fe25cab4ec0f92d37012408b4935887a24d21cbc04b072d5a661418fa6ad2f08ec119866b24315a5629d84ccac37586c5eb569385da48e40f3481b90361fa2b48c129080d4d46290935125595a3e02481d8ad1b0fbc50f568b8af60434027568985fa180ab43c1fb06bd0d8e0e481c506c54ba62de92e8ad0b056c08191a8ad071c949d14417841a54d2208c411082e3e72b40c4131f7d59fe0838a60acfb07240e383baacf70124b00567987b205eab3bc0430221062e26f84590186062ab3ad2a114e959162a6853d0ce65912b39c3f716dd0ef634883bc97c3138c5f0418b87ee1afc0c556718d3e56a4138827d20f94d3622c934cacdf020c0aa823d0466049c9f3417b8b7202b40bd566d88120d72b35c5eb0045144e8c6849e889710f428992ca809f112c8ff94772922013a965c4d7259512fe35e84beacd30e1c8d453cda79a2072423c4ff0e1d12fe25f87cb108d599e2ad871f02b604241eb8a7ca68f13649a34513ac86144a5e2c43d1789144e2ad85b50a25599639e92e6acc747fc0a956618c461132b2fc4f5266d1eb63f287acacaf4854b2b8450acbb1a6c24f565ba2a212ac73a52038ad6480ab2cc4f51685595e31182a2acab10ec25856538d3e12c2b0fc56b28ee587ab28c1f106bd19de30c86769693090c02a87e0964b2d2417082e516492d265c282d91691593e1f88b8880f301e4011564d8e5a4ab2b25c3f107de2d62b24c4f3090157ce26d80c32be501e609981ef00f20334b23c46100c959160438492ac8721144285641808a5802b1fc381134958f689d832b205d309e613902322160c6479f563b8c8208eab1cc5f30bfa1cfcaf556378bda17d433b56358bd617cc33b4db3846636cc11e55c78be610dc2fc84392b8d58ce147942cac630d841ac873b241d51860429460ac5f113c22692150082187411e562d9b061132243c4870cfd58ae0249604ab3309043509598ac5303e490756278bda17ec35d5625997a4632b11c1f703f201849265621a71a2bc2b0fc56b24064d4428e561d814a096a9fec5e927f916063488258896b070c0e382a0896312c42c084b4ac37204c5da5619a1a60c5486156178a7a14fc1af5615847a08cc31d919ea67711f499d56138c4a077ab08c53d0a7e0d72b07c4f7093d35c67dd8ee7027235c28a5c35906c204b49075147a1b6451c370914aaaef189cabb560d861a3ceab05c5390b55582631086230a4d581e38e9392ac0b189490c53ad81924eb219cc8090671580e8d1848eac0318a40ef55ff97ae0fdc5c455fd85461d84a7755fb87ee5592357c6af0c05481629e920490b313645fc44a189422162afcc45b093551962f39464abef1924247439b84820e6a224c56d089157d61f783eb172d1e663cc8a9eabe71afc25f44ef8ae613bc93e55f1a6ee12f29e0c58327814a1e2da9286abdf402ca1a9088abdb09642f39218abd710dc2848552a97752ec26c8a3aabd302ec05e8022a977135c2718a54a2ff491c30c950ea20b52ec882827704be4302882d10904d6423285fd10522fe099485f55e79caa14446f855e58bce17bc33e55e3824603faaf0d0e3200a0a0487b55df8a6e15140a853b78a7a4eda69fcded1a7e08346f855dd9bfe37ac13b8df0abb707240e2835eaa17150c285920f06bd49de87190ed0a223c9245ad0e321ca129487447bd8a761ef23ccc3eb2a15141628285b50f3122be45a88b7004522b645788ad004501d693b847280e701cc0008074918b04a49d248c391862314011536989e64da2a38c4ff28e1175627b85d50a7614fc26695d98b4e066aa05c5b52815542e1f38a9499ab071466a51d5841e542a44cc11f113102862ca80a09673156459c4c138c324752399c5690e6530466088c12aa33087ca8c53938b5e4e4a662c329198950d612f9434a833508ca0c53bf8b664efa1cbc627072d536e31a94daa9d70264a7541cf813e094a0ddc1bb039d111e0198446a3df07248f755d7820e158c2d785170f87212c8c187c2a72b155c2d79394aba70494ae9451d8ad61472a66c577299957562de9360a90b134426784612909574e0d39198a6d716ac050c0a126d51cce39983750e9557460b4819a982f0694092815510d24b9220ec497182d104e20e841108263e6aae7d1371cc612ac89855cd89a6140a826d04d2b9a0c8c196902aab9b44dc8b38327207141368a6904d063e459aae5c0830cf545e62b585bb2555451621c85f9086e17cc27b95caa0ef451487c820b20ed24fe2ac8565127d45de8bb90f90db645e2ae5c6c909955726a548f49061a3c0aae3c6c909a5567e2d4877c9ae713fcada48259ae6567c4128fe50432362aae2c6710475570e1f08430ab830ecc2d555bf861a56f6add90a304ee41f2addc25f04d6436aadcc7cb02f956dea7782a29ab316dc6ac49338ec616aa494d0e31d8a0abc854492789aa4ffc49384d909c624a2493c93309ba249aadac435086e56ce042857b091956c6492878712a956a67238e6b04ca) (ReplayFast.packedGroup 6 0x475c2f08882a17307aca9086509b2f42e42378d96af471adcb4057a189c64fa2044c08923710b5616f86bf05a95e7ea1982a116694dd61c1810500d64dd2bcec1b726ad5e6e8f88691247e0962bccc30d22595e5e0e481c707895e56285920e80df20bc3d3806eaf2711bc05845138a2616aa5abcb571ed92d7e1388fe696af3e241348e08950b2d7c54283f516ad5ace09196b2af2346f4261849eaf1f16f42e9578d8f0a2cd291ec67b0cf21ce491e5191af1a46448ac86d522b55e368ae91630dd64592a1ad78d286e50d483f578da00240e41328fecaf17157408e815b02125c448d483231ab15c0e2b785bf0c6d58f610e82111fbd2236b81888d2c795e261969010af0f0c5c189510ba2160c441939012a217408c18d910aaf0b03e48c383fb241d4f1636293c4ac0713fc3379603104949ce2db9272835306a4ba557838afa48d292cc3d70b664962bc0c0290c1211bc28884452d8e1952bbfc3a5241d5df615b86c2aef71ce41ae5779a51a4c4c01e8116ae6b5cd40d05777822e054abbac73902522c8c68693b106c20d7432d81fb002a47e2bb9c5b925f15dc627385d0a7e705841e9839aa32f465c9f98898aedf018c0fd576d87da109492d81888c6f1dec3a987550c6e2d3ab40c76307be1df297ec10306f24bf299ac3650faa4cd28ffd1ff26a1104e30c875288235a0420984111f695dae17587ff0fca54dab55c3cd2d555826b048527255a15b49c057698c760922bb3d7671dbe3f2c1948fb4aecf5d9c76e83231dd55d9e190832f1f79114e30e8452aecb12942368432ae9715dc2ed574984ba1aeab21c319063a3deaa3dcc3f17f61e1c61e5353ae965d1cba487831811120e24196429d434d4c2054e999d323ea4a3d8ea09d333a6415e82cd1efd3a6674e82b71d315d8e37286fb0de245eabb0c2912ac15d7e7ce82031f055d768719033040641aabadd75b006a00e47a6575b9dea00dc81947ef818a1ed43f7575983d60014123540d86de5032babc1ad270d06260618121031120d60d8973b1069590e30e867ca67b13f499e44bda816590c25e5755824a055460b975381b65d460b2819aabe33b749178fac836b06d49765375a6ea502a2eac4f70ba914a606183f1030e14a4af8574f824e0694065819aae9b1264269574b981e31443c48c4eae933034ba3c7850f0e3132adcd5b910a95d1607b816eae87565c4a24a498b5e16c42d98a48ae8313649c9573f83860714119537d89664df40be573d813e096a0c1c15b0ac216cc0c153918ac216cc9c893beae7706c4ae15739963e3ee658c878316393dde7dc8f76aa07182c23780732a0610cab9bd613054e0762b9ac57d29eb05540a88059007a53d2b35c1c32cd6077ab99c03f2e63187c0ef572fa74e020c3d48232ae5b14342838116ae571c5418152f58b7e527497a8776ae53014cb93c02700e15b6e303863108e21bac32954f18c16090c21988290fc54f8e98b810910aa1f2c0ba513ba9e25b6a88fd36b27c5013e2b6804ea22f1a6412c43138626408488f831f222d0c4e189903d061a44ea189c30b062640ba82fc2f706ce417ab92c0410c4e1ca422a56d18e6e1cd430192632da15c36146970cae4700bc0b980aeae4312acb8fc08f01655c7602b82b503d55c6e7ff9029041e3f727bbcf6d1ee208947bb57199de60c7481754f1ae3253c413982751cf153c6b8c8e5304fe53c2b8cc281050609dc72456dbae325b6c70b828529e15b6e13d96daae33402c71182792071378e6f182bd1cd93ee6b8c821b042e3ee2b8ccfa5043e3e6ab8bd24d27a15c56207837b13255c4e34c8254ae23040c44a53bb8b8616c49dd570f81ee043a2eac0cf0baa06b42ca8599099a153c0cd570d8742094a912c00d00160e94146922504b15c2e013860709565c262378432ae0f0ebc367570585225812b81cf3f1e920cb4779570182120f6c6fb56ff87ba5bf60d88430adf716fc39492b6a99f0584a67534b8a024d2ab7cc69b04ad5bde08291a8adeb06c446256f3820a2252b78c1290e72576ab77c365084959163379328abeb1e246234799abea1e622eac1ad0ba902862d380a0982715e4609541d8aae5072ac8c16b2b21587627f9644a7471cec9d1540b8ab2502a8e3c69b2c3946fe1a583af237e471c12d47f9a7de1fe2a12c4df28494f662df93d8825f04ac097475b8af21d6a9a0c55d26814ce62ae933888eb135c23a44bb89b612eab76c6610ea15bae2b7872925994a6629d9298add3190492556e787de2ec2b72c6670ead53dea7b804108a6189c3ab56e386d24bcab70c37d25e55b7e0839392adbb19bc3a956db84fa3872b6cc7370eb15b5e30f87a8adab0e7c1b056b585f60d72969c61f045a4b4a5fcd6b517f22f92b5ac4e92d695b4e9cf823ca40f01ac90356d18cce1d4ab67c38106d6263aafcc4f32bf11976334865cad871584b614b9187ee2e4232ec65d0c054fbe28493eead9b052411d56cb825259b2b64c5eb0bfa1cbaaf1c50b0e5d564617d95e2a71f0474ac8458d907e460c2c68589271d5b1e414886cad8b07c48a556c3870229d2a4dc7d323062114430949b09795b062e494f925ab180c8e192d4ad7f192439956bd81c61c3ab5dc77d0ef61acc39756b988be2222979c10725e55ade08e928787024a1a5fcc4e917f15ad62708bdead67151409392d0ad63))) (q (ReplayFast.packedGroup 6 0x2ca4540878b07f22d2c1b49288b02b172c1fe81690b560f0405282568f1710ac4c283691652158c54083f90f155aa62158b4d2d52261274ec5bf0a0e53ec3948d270ea6494421a861d00965a8c2a487370e6a5c3c3018b4f1d39604e5a6898508620f7421596a993f22ccc405c369101557c617b95f0885710ac59752dd9f5a4b747da442b88562a048e7c3ff13e706ac217442b969a2cbc2158b472dd62ca44f993f9166527ce1fb898516a6158c0c083810f17473c4fc442b881e143c2d7837330221e2c8eb8b33130a10ac1e389f3302a507438e92cd0af2500cad389f8885710ac1f298111666058c08e956502321f3c32c96a90e3a4b342bc9403a8062d42b54c5af0aae5aa44fc478b881e143c1b9878b130a10c4207850f06e60f1c4fc811313e6056c76e88930e8a2d4a3c5c40f0a1e0dccc0983c7022626144f99815283a1c743c5581590aa1f2c9df89f88f171e2c76e4399902e0e62c09c40f0a1e0dcc218581187ba0fec215580f8b7e15bc394930ea8bb1c7c1b5945ca8874c5c1e88109288535660908d58b01b04249c9580b86f23b724f9c50f13e560261b48facb00f16cc0ad93a91099210e1b79806906720cc4215807823e60161739803a5424b6ab84c02d2e1160060d893a4afff41a410d9052affb06c4217418987f20622888c2f706ce4442bfdd0551d6e0b0483f4475887a11d2227c04b089d5fe60d9934aadef056c2ae96f6afe315e43378b44afdb158c44c5367a9f61ca42df8d8326cd20d627f88349b13362454057e9803a00840b793eeafbb0f441ad57db8be219f2bc0d49f03ea1de29e6d3cd08491f362d9810302c20f443e656f3836e5142a90c5b72de54afe3c28b52a51326044fa8569239d475e5a98b510f062d328e7c10315023eae0ad91a89f47140499b4fa1884a4a249f44f99a4e61f0492f92e1102e207c1a18395055610924f9c107020627ca7cbd2bf28193e462d885d09f1f16e4b884e9d8d1a1dda74dc4dd27d136264098b32905f014c237807128ae195a1a8c4cd0da100debf8803706a220ba3f7c04723c90b2630e93808497024c16484b90fde092a1a8c351006e0994bf18fa086a300dc13297f106a23db2037c053005a1844236806f2ec90d461a8803704ca3e9401b82710d3e5f6c6b5c25d2fed35a62b892aa905f09947b64655a76e34321a8c35108d611bc01b827104ca38246b48d6a86a320bc01b827104ca5fc41a88f6d055a38221a8c0372fe20d44012802d04021844138826504ba3db46b5942b045636247d58f7f1f361d1c318952123ad0d4601b827104ca5fc412e86550c623db47048f7f008a08aca158f9b1f560ca418892171db23e642f480f9230e0d4408b810f0ae2055232ac2010c2200dc13882652fe2097474e8f6d1c1236240228d6b28563e6c7d587472f02195474d8ed89d3b080474e803723ae3e3c43887a5040200dc13297f11eda3dfc1158c831ad53e3e10086110dd2194a74ec6110fc65fa43f44d899c12034c74e4d6981c23e8a417c03704ca09bc7ce40379f165fc47b5869f04ba00dcbf68f9703b201241948ed6806f5fc47b597f91f1e1844417846704021a7c12e97dd1f125f6c022942b1f2e485c30f8f910dda1d1c32b886d105200dc76b8d89010e35a201bc037239d5fe6bf88f6b2fc709749674e9b90da20a46c4482fafe23dac34f825d2fba5f6c02281d904ba5fc47b5869f2fba5f6c0228f8928563e5c3078e9b1ad2080441787a90c3e18ac7c88f8f08de1bb46c4882d10e25f8c32b4d89805a11bc222850f022e0064924482fafe23dac74d8d691dae20bc90a8f8e905f080412e97f11ed61a7cbee97db1b1220bc3d38f8b027201cc2378f912fef187c90b4d8980520974bf88f6b0d3e5f74bed804528563e5c30791cf08de36247c84e9bafe23dac34f825d007e55847c886072fba3e24bed86ed28563e5cbfb820104563df47c586310e8e194443583b72e3a034c74d57f784ba5fd601f81d8aa47082431880572a455fce17f8602afe309dc1358f88afdf1d8c3bb57ed84ba18a490b97ebafba5f6abf4c82910be10cc3508652afcf18c485c57e580824f5a183c3a7060d5486a908654afc71d1c7c54e07afc6381c12f8e04afc709d41318f6aafc3098c7c64e0d9c1a098470356c7ad8e195abefc3a90e32483abeed7dd04fa09c47c457dd9f26098c7d357db9c1238441328e06afb3020c8d343cb94a20f2c4db8787243e30ba1e5c3cb157a056c2b481032cd20fc45bd43cbafb2175c1e557d98f0e30babebc1ad25010f2e3c28c3287370f2c1cd44918af2124291ac5790e7248d2be3d7c72815524e0269492afab0f84a2357d38b6e04141f583cd11295f4604180e6897b125c25e57cf87b20b6421257cd820a147abe5c5bf1a4e1ca4a7d877700964f5abe4c3dd28d95f1e425883f2595472e0db91caaf8b0df43e457c38b6e5aa28ccc1af233214fcbdf41778b6e04140bb57c18cea5e9abdfc1af24b95ef62df85aaaf7715dc2de85d30e5253ec693810d26761d4abdcd18327a55ede09281a52ba15ed60d9974aaf6715f460b57b1807e0532ba9c125034a21a4ba992e4af5f155c44b57ad84fa371abd5c5790cf55ea60919296a607056c98157a78af2124abd2d02520ca080c86a44c5898a1b32b84c60b2e115d66319868905865d62441c3b72416) (q (ReplayFast.packedGroup 6 0x24f2457c4350022008400e801729f622bac10c36f3009607e17b83e72219606e21a80110042043c28e57bf82b65e369518a74ae2f1ce4b8b57338ec65ccaaf5c56f0e7257aabaac5710a415cce2e5816927dd57261ee8763086a00442fe80210bd61dec087851d0e5d40bea5495c9061e0c6481757178b8e15d4af5567584625ccab35c7390b9604c4af5565f8bfa18042f585f90be63ba28fac6850c261a8c8fa9516acb3596413a826921015966725825f1c71587634891e8ab3f1664acf4d898ec63622a2ecbfb0d7e2dbaa0bc22d2d1d4d9e2d995a6a5af2f5c1f48b88a223505c3be5077839a3ffa833d67502e93f8e1bf838112f93626977877c9a1315242a1869b04a60eac2d54b7da9225cc2357c6b50d5d2dce14683a52bd92d5637982f291db23b45c24a0587a24b5c0848d0894032804501843d14092b5e7238e1b04be38d256ac107027d23bead188ee91eb3a7408948cf8ce21c1a0d4c1a9119e2e242ea97bf0bae2df42b9856b171a2dcc5c18b7b097628320d4c1a91319233e0d488cf131923be2b7936691db1e0c5c648cf919e0ff4506811f06d21f245b248cf87fe2d720d4c8cf0a1e04940d583fd07fe23fc47692bf0afa4a5c0d48155245e01f4a9f88ef11e25d5447a8ad51fc65cc4b00875291eb444457448f18042045a477c12502aa54fc03e8b5511e22b5cbaa83671fc6435c8339731041e41da476c3fd16ca0ffc5ae8b8f119e517450648cf970606ac092886907fa0ffc2e5850729e615c4c00815102aa588c085922f00ee59ac47a8da111da23bc98288ce91f30d9c6c448f5886a53ecb1c48f3909e145a0d4c1ab024a4bac47981a92c3923ce26a812503564bac2ea80cf0336169c0b284cd0a7610dc60b88f311f2138c47a41a989aa06a2b0ecb7316fa13745c453f19afa08347ef53e7a9fe3d129d7c23327ce08f29c7c1ff23b54afe09297d8a527033c4444fb78ce21c3a5a8c20521b120c639c883096871ce49d74b29823e0bdc94948318aea4eba239cfb71f6110ae092840503390d6e8f19516836b0d6c2de81b5267a2cf20dac9f906b610ac3a08831257e2d442398b432cbe2d1c0da83870baa2a04b0e8b2890630d6cb8b8830836b11cc1ad85bd130a10ac3a0835b0aee06d42e98b35257e59645a8483186b616f41ad85d906b611cc27b8b4288e7606cbc68459085615941ad89f9271e2d443c2864b09be2cd423981b710624d5c32c8b4716820414a05538f93f2606cbc6842b0aca0d6c2809337168e16dc08297cd10aa1e049f8938f0bae2a029f8d81b026e0d6c2de850127e1606e4c2921f06b55e361ad981b266e4d5c280842b06b62d440db978cb037606c5a3581d8b7a4c9ac0dc43d16814d2e0d6934a885710ac5a9580d82b6225aba0c379020e29d2313c57525be13ec33792850b761d4c2a68626ae4b13d4aea5717836e2cd2b0ec3f12ded57c608e9340a8075244a1553f186b64cdc1b985d8a72307140e18234a63716dc97f5307adee107ca90442b93f210ac5a0462789165e9c31393f0a5371e4cb8b40758ab210f426b845900e910ae1ad95d5085614045a8442b88560d6caea85bd05a249ac27b84fd130a2d0c59e84bb25362d1a597c36f235923ae0ad88928cc3012c99d442b86b6103c93f94cd1d3a0dca1adc42b06b615f43308b23101e1ce439b88eb11d22cbc98d81b130024a5c9758ad306ce4c1c08083dd2be22cca983c753260e49c433d531b8cc227e41ad8b4d166a0b443c4937f16a14c161b382f720be362680882032185198647488eb1b120d6c21592630e6e3434330857d20b22d34a0189f906b61ca438e8b4d301a2d1a6c4c35b0e521c744fc8b4d1b1212645a38b4316820424ba0418582b64efc92a8184a5e3155ca674d8986b61ca438e89f9169a2d1c084941d0cb2218c6c4877316824bc45a884e727254bc64fc835b169a10acb7e82d127625874bd08b3c9b132d344fc871d06b61ca45a38d890212507432c886310aa1f2c2ab876125e216ac0ac930516a21ab43be83c7112d4c164fc8b4d0b6617442738b40a5e31d845a689f90b6610ac1ad857d0a8a143460b8a81277e17441e383d70efa2cd435681b125d6500a6c4c109283a196443185570b6617245a1931b0ba1173e2be92850cde15343a9848b2e4a124a1adc5cf16660d6c4fc45cfa60a2cd4b7f842a86b74c1459a842b03622d3497885cf16a60f440b0835b168e10ac2b8838b27222cbc1b582f71b123eb4092922f02a14e462158129169a4bc49758b3d09c62d02978d305166a2d3421581b12dfa27e41e383dd16a62ccc2b0816130362a04409939106b62cbc08092f1168d606e9828b3508565bf41ee8b3316a606c421789f911d623a4092886907fe3684597945d168d510e38f944282af055c1e2581986be605e117953cb02b0ffc217581382520d7c1fd8796ad531c548c353dd8252551c0aa50598e6e196c3ac4fe39fc6435c8338203204d3f8e82c900704163f8a82cc205042e4162944c70f27ba1c328ebc11d277e2d2e950813c900f201c3dc478b9b3a36141018d7a88572d342158b35130a1e245a8878b168e4c144fc82d1020a4dfc338871d27261354089837907ae3cfc3b8870e8f174c14a7d8435169a1e24474980f16a110ae207842b30260dcc28385bf2d521d8c1ee96fb0efa475c4c286ad302a) (ReplayFast.packedGroup 6 0xe0e08b8023024e36820c3d46306023ec20c1c0c307e2061a08cc8c10706253449d841d0232060c26c8938830716cc2b0815b0ba2218448080c30306163449c852f277520c60828df71be209cc6f54383919a20c4845893b0b7a4c3447b81b529b24c9c28088b11236246405684d70705233620e81191062233446085bd261a140498f9337079624c44538943023a0e1c9a048cd924e1072418c9511062233448b85bd2116107497685bd0e8257244924917922e2542466c951119a245e3c2841c919b249420e88cd0f062542466c1b7129920c6acb841c8233046448b8831129a3d7c46648e7a27e106c86d48319062233246bc5bf2e6520c620e87412b620464be48916883b24ac466841d0b7a20c2451c1b7270d20c646b883112aa10742ba893b0ba6239c48f931f0a0213f445189211162246425d891a91cf568c4aa48d792aa472c20e48abad0206d2418c955083a171c45595ad127620c449c88a72baa13f4c0d86d311ad20c62e395ad086a004400b88a712a260ac41889391262239c04584d700d6140499b95931ba524462e384390a1216f449948ab915624427f9c15b030d3a560da88f78b7a5e8a455c9551d2a22ac21a94fb2b3a23da74ac8c11276030c1f7840f002e007449580d112aa10d4008802129f6045c2058e950212609220ec41d12993e5e01b8fa69ebf16f4b99492b883a25540a1894c883b255449d8435002217e401085f31fe6172c49c84d921164afc49598270da21074940966b25f656b42b7810f01ba229cac995a51ebd10762d884d9304e24c42af85f3002e24440ff841d034a17444538f97118110762d884d9304e24c42af89010ba2218441f841d01823a627cbc1031f2d4afe84597c91249422e08c89169fe73fcc4955085810a46ea7f9c8cd12763fcc4aa502f844a087c6bb4ff3b04e24c42af89391f22218441f841d018624027f7c1032d5a4c0a47cc55f259620fc47c4e9b8aa24ec2326c3e527a511de3268476940b0414a0645878a025d2a29ac11d02b64fb2184c5870a6904665028309125604626b9c5b325fd24ae2e686018bf217f430085f30bd623c208cc309125604646b994cd12a22304c0d8011004204442de88a7128604140db86812c6a24c43258ee49ae75d0c184ce9b129a0c2449d88c1114e16cc49c84d92b4d0c264608fef12760c246b981610ac22334498890108b213741fb80c32936061a184c92b239e04942e581192c7215c408c892b03620e2c01085fd0612004401085eb022e5b249d381df11f53fbe4a68e9bb03a24aa68bd0b1211609cc7fc493fa15642141398ff2925728144958925127e1e1c986894c98f7069409292ea940b04644aa492b925624fe4a8811912aa1e14492492b924a0464495893111821404bda9337127e24e445389430b7210f428a49458d6e06d2495c1191173249445c89278f0e253245cd5b11291147628e942d22f1062e0b1818a870710d499b95951d05046608c8383127622e4453894d1182569c26e84e11262609c4a8490786d20bdc88a48fba05e52a4188831b2e3123e64308f9091e33ba44a848d9a9f6045a45dcee911752326b2c90031fde098c70f48c38a921d52456c31302365e24885411b86260c8c88541198afa0e0c08c893b003a005c49281b1125622e446c88f9124e5ff408d8bb72b5a59ac46488fb01a231ea08dc3e503620044010801d0be6005c6b9892d120e22b42af84dd11e2046c09288c3127b4ea49e948f1836210d4008929729f623c2493c57d2dea249c5db48f9925604644928951124e00442f581df067617cc00b81fd071600842fe830905ee239c47c905e926b0c947d648d987060464492892b03620e2c2fe80210be6005c4a2842f124e24b4184890b03fa236400885eb03be4c12496c57d0e724a349ee98132599249e2be93b10aa2600245cc927117216dcc11492b8706597a493c5b30b5e22ba1c1d26b023224ec21a838329f616f4aea89271146247c99e85011162246425d8920924f06dc93f48d79182250c4a884bb12610e0e08c927f036e246a08cc383023249ac453411982322532469c1a5257d046646988cd11ae0e2c1f581630f12249cc1280110bfa00842f5811927d2048443189110cb22544ad6873927622c8c90781df11ce1c741bb941d1a2e0c6465c49279276135426e89272b6a24b246bc383114d234e2e583830f1260944a888c1114e249cad693e91222218443183e7102e497c5024383b0525c5c2e58383023614b408f88c111a6242cb3595eb0af224f449585b7126a1452469d8292e2e23042fe86010bd617e42f98ee9304a0b9c92f886327d2249c4a84383870622bc1c198292e2e608c2b185b325f90e0e2fe86010bd617e42f9893b30525c5c774855d11a659ac2bc88c1079a058444982e7020a16dcc02871d0f8a497c28a8383257a218c3a9813d11ae19c44a28e9b1259235e46c88d708da4fa2469c55d0a1e17f430085eb0bf217ccc1497171dd20044010801d002e608446988b9115a0dbc49393e910ca4af4ad2813e91a70f340b08893300a1c741b7838326fe234ab8bc137303660b4b8b8942b04322ecc108bb6ae2f173446098212e2d60b62e6811f2e2d60ae27d93feb0532334c1297d311813e4626c8f90b04f13fc9ff5825886a53ec4a15823886a608ab8bc94d122204c4b8b5823a9f6))))) (q (q (q (ReplayFast.packedGroup 6 0x59ae8d9940aa6e71b549b94dab867e0cf48634aef95de25cc6d5897a95df2bbc575837516052bbe1b78dab15dd543e3a4882ea30b18341109184a8471794a874c41983a10f462052798e461c6a5a4c02716911f86084927880530154121847100521f8214dc62505361ea2911c265055e2d4491182eca8335064a1185570aba27121cec81707393ea637886d71f5159a63e0852d2f713d767308e810722390a79ecf5d1e3e0e4479e537980124de2b2fc109288959760f88360acb3042408189a2a6db002c9b6528bae9e4a2ab1ac56f2c161cac3a8561f820e28c2a5dc381020e1c7c7a4511da23a431415882bd2975582e30e861b255546c608091b0abd70c9480a548f8702523aaf3c1612fb957260d8812925d542e602b8631056a42e2ae3d2e5029d57060249730a0d3040c83455b58eb234342ba81b8ab530fc47c755a785425696a1981b4ab370a8ca1a81b4ab131894310888c965344ec0da452b913214ac59454bb9d765cf4848549b902e2072691cd9f042a439a67bc50d2f2933c62be92cc99df25e44f78b132a4229ba675c3ed1719142632f850883d30adc0f44ce5857a0bb264ec2b719393376308878f8db61a1425586a48a13071c28585090f1d29de65d82171a451e3e3488a768bc7083caca41bd80ae06f41db878f0bc65c72146c28d19b9338614681b499bb0e84a594541846a24cc56940418a0e150429b95892cc201042494cd98c5e18241128747164132b61159546993b082c19e81e98c6607a2648c29b0369319e13181b492eb52ec65689752cea52ec656850b0a0e150c29b8c6719ee18a43ac872e98cf25d464e949b19220ca4670497592ea338262ac4ab274525d667294bb195a566c648897518ce011414c942b065233da4bad4bb195a141c9088cd918aa25d467794bb195a3394acd8c910272088c67593a3095633c4194877119ed25d662a94bb195a566c64881390a6e15140a98cd90446569466e822d18ce3394a5d8cad241a468c14d8ceb19e212ac4ba4cdd99ca569c1878cdcab4f142c28685430a8a483cb6a8304ab4b52ec656861f19ca011414c9218ab470edc20b559784160cf45754ce5a97632b4283850d2d363394acb8ce0ab37141c286969aab2f0c8464855958c625c72ac9c60d041218c4329555581c20a9220bc2b7082d51eea3d8c3509b2313a9d4c46f275152eea5d8ce0aa170104ac455038076150429b808b01c2122aa78c2a5036952ee18f8325064e0c346728c9119ee3374a6b8c670a1652ecb1454d780865cb2a5dc3df0ee206d41418cf0a953142c286959aa937141c286803d02920442a44c5372c1551fe319953710361b0aa31c2611cf1511e12e82650f5237baa12d425288e38c41378e48a88f0a14138907ea84b394c844826d21d15016b3895a904c6428a9f6d67121b5388e711827504fa098c7fb4e23a7ba388c12f8e3ea7bb099413b8e14998f09d413e8cc6a5c70c9cbcc48ad915a2fca885c5e50bce1b227abc88d073e23ea781c55925c526be23589ae998b165426548ad879630d2446c88d1e06331477a83271ead0c4e456910b062522b6bc388ac9e072234662831f06463c0a9edc1bb1b0a45521dac3b52b81478639d91e0a7b3579c7264ad795ae381e7038fff04c63faa703c27504d241f25abce0716ad4f169e291030dd2441a9e2c6d70dba4402542c79915094eee2db978aa75300b4a7853a3805a540a82dc45920b5374e01c8dd280eb16d403a530583625f42981c55d2f994bfe30897649fa714347e94b5184ca2d425b9d22516e54bb62ae97c2a58f12649e252bf8b7a50127d2c7651f494516ae38118877b451408c40a18b42028214ac295077949b614e94d6814b0294b2e51cb814a5be28d5c2490bde47a2845c3dd2d5d41e6462966ea0d315a4b34505b8ab25092829c57127b13f962e694ba9fa71514a854fd18b6a49b27e6c56314e93ee604394889f4b1cecb414f9f86f65a7a7cac5bd288d3e1e2dd961e9efb01240874f5f820206123c9d40f03fe01843c94ed1845e551a758c7370c763432159c2532966095400982b30bde07fa49ec5b312793a6609294f3092938be09081849c0b1d949d14de7a276377e15481b498bb106c62e4dd38c2e4f6c0dd4d9d80b6550a6c5c0472b1651fc9eb4d858c2646125a8c2af012655521d3c3a701fa47e2183c3072379250e13b827d1c0924ee106820b0f1524e6815893584fa386a109c213126a46ac11282231b1524d61098d8520a6089c8344213842624d4106820f1b7924d61098d9d042a4362109c20b042608446d34933926a24ccb8d820b0426402249ac9352ffe085c10f905a926b3f747ec82251fc924ce101820916a124c67778deb1dfe09f40da492b9bea380c1888df2924f184ca8b491b9fa6246c36d86e11fa1246e7d386d51f4924667dc8b1a922f0f840e7891707c2067c0b38252922f0f840d481cf29663a62466c8cd20f20af475848cd856e0ad476848b191620adc15a8de6916338bc15e8dde87fb3f6480682cd1d490b2e18c893485670ff41598f871f0a0aec7bf42b385960acc15b8fcc85973e7c1658fa887fb0ff474c88b1119a073c96383e10b1923364668f8705623df2466c2b705563e52458cf7f1f520b0c7c48e992b86073a2c6cf831f3a0adc7e44587810648da297c1b30b0d10762be81a7272d) (ReplayFast.packedGroup 6 0x380c7b492411e3d5d2ea648feaabd7179c2f489e9a65a09624f3c9e713d627b44f49467820e4e5281fd1411e820cc48124e1f997e387a79ecf3d21a9387e85095eb2006330481f827d28ce387c8f880990b5606acba255ebabd60c3486355eb84ee0c3489054c786fa3bcaa60c3e1036952fea33903f04be42d2a33c26528cd505e8f8825504a651940519794a71748fc129514ba1aa44fc0da827d04ca3994651909ea227435489f82772049428685095eb1e714286186830f1ded3d76a168f189e7b43c418890c693f327e479e8f5d0e8a53027aec25f04ca098c8508311072245c47ae941320814286889874520423f2e116920c9e7b3cf43a2909a9e7b0c34188830f1ff63cf43d4962b0e92187c85f49f9a97e530c852908f21420c7418d8f15282e3faa483c42707ba0f844fc8a29120e452c7e581b112ce4e2c50f974b14d20e04a6394beae97203cbbd54c793f2109cba594c384be0994a6182630722531aba5c42706b227e4852908f063a0c6c78a8feb2f165a3a9c5c2f72e960da4833d4c3211d3f2e8a583dd07c227e4bcc9067245e03e47e58a612dd629a4bc481370702043c0218ad6a0cf419cbcc83dd2296241c1f089f92f9a2984be18a692fa2259c083938b0aea15e45328a4514a24e5621e84e327294e2e966938b0ea95f466788716af870f844fc890722965e6483397c32f9b349c2df8a690a4e4ab42b8856d12ce0e049c08ad6a0cf5e648a583e113f20f742f49629241e0064006906714c2349cb268a690ae2259c05f838115ad419ebe683dd0bd258a42f3914b120e23041f089f9117e419c534875316465a6c30c896713e2041c1be91b8a0cf0f742f4962920cd5f361ee85e9060658a429e87392c9a5f0c5345799a296241c46083dd14520f844fc88bf084e4b3c3f697992c52483c006812d243207642f3969b2f1629a41b0853d0a4a5f0e53090678362419abccc3e107ba1fb4967914b120e28a44fc84270bd21cec3d481db2f160d8429f97990a4a2982bc5c22d141a1d4c1208a692f164282bccc9072f31452e1f083dd2296094c00c977f0bee0952bccc129101e419c53456e186060c042fb801904b1452e48383dd07c2094c005914b2432179c12a514b91f606c49b6490787ba0f844fc84270ee61dac3b8914b120e5b8413b825f2f6a5e6450657b9a3f2006412957b58396428c192830d2f0e1e5ca5756e193f2072c51484272dc22834bcc94af061a52fabccd1f104a6073c12a94b30146519466b97958a0e16aab70c79723f2006412995bb9cba0c94788826b1e5d3976add907c920f452c53487710ed61dcc1f083dd120e21fc72e978b1ffd39761f083dd0ee2452c3b9876b120e21fc534978b2f29241e2138a69120e27e472e96e12f165e54a15800b008a094ca02579593f240ac13e82651c36328c7f5578b87025e260d88966adc328a4b7090031ffe32c4659839107020c3c7f389671dde47c40d385ab01465d12b70ca2913f250b4a15800b008a283412993ed04820c3c7884e5d86b227e472e96e104fa3ff486181f5045a1d2486556e1a22a40743a481f5045a449272ec35913f23974a578ca31c3139760fa942b045a011472e4907945227e450f972b06d60bdc483974b2f1209f4a1580451cad452e3b883dd14520f844fc84270e521c9c530914b143e5cac17b89072e9609f413b97890f52485c6f98e5b020e5b82ba5c2f7218e5d2c861490785ee448448396e0af130bdc80890152e970da4b70c3f512ce069c4ef514b8e5229843b8876b0ee61c741ee83e1084e3f2c8a589f1036206dc0d5896714ca5b844ef56c59ffe32c47778cb32a024b761d385aaa2971c8c39c914b0e5229844608a2913f222fc96e8a0d04825b14ba5835d10fe5e1c0838967246e08bc99457879e3a3c4413b8eecae9704a4098896713be041c1fb8f18ad8b47c40e7869704a6335c00c80a323f216ac2a2977aa5bb1c9c391926325765b128dccf231e8a099478a50678a1e0f84207837312ce0f741f08107070252ec791877110fe3d1413b8ef29f97143c0d881129f5f3bac3b88ee69cff0e04081856920cd387e73f82771c3d0cb631d9547065924f608e856312790cb60949313237219fa18bc3171f5e0cb43cb92c49f5f5d2c18bc3171f963ebcbc3831f06463dbcb3d8fb29f970c34188830b061e3f2c7b9967b1dbd0c5e7da8fad25ba0c5418b8edd2cf63ef2bc3cfad1f5e0c8476d5767acf65d96b3a8752a3d717c48f552c5a58a3ed47b983251dbd4b169628f7106563b72962c31f06423b4a196d2c52eca0cb41918f70aecb3ef418f8f7aae975d2cbb391f9001a5802ba5c0492c5217a40ef5743822623eab9ac1b100fa0532814d029043a088c8045029a1b208648145733834e0494b9a932aae3b2c8c0dc54b78af64b6238bc3032e561c5c5915089a96e0532729ce23201642241348e52ae372b5ca4f93ecae334a6c1af571787ae0f2451356f986ca607a0b6c257239609540b685aa97232b5c0da4a8582b6529a3ccc799150a2e441f983f9152d2e465c88a8ead5f463492450a1a14a1d0c850511f8a86447a86bd0d72d5e4344186900ead5f0c9c1888ffcad5b39141888e54a1af437c7ff831b2185432686490d7062243fab26c5bf2c995a7e2a191bd25755a6e9cf8752ad0745e494a9202ace30f5c084966fa4e6)) (q (ReplayFast.packedGroup 6 0xa241208d2d191e32346448ef72c123bec3df83932b161becbe68ef90602483c30a85fd0e7648c401180250076357423682f10ffe47ec21985b9094134b63a28d2c9c2b01bc3b687710eea0f741c88cf7126a241c1f08ad719f65e643a2922f1de6385405697d118693bce1ee839107c201bc3ba8cf7126a2b5c3b6877119f65e643a287c91c3f0904696c1b102263a745c748c980de1db43b8877507ba0e4467b893507c204044648ad72f3233ee71382631ff5232648381030212040403787710eea24d43e4960919f60ca44648fea99f701bc3ba81010ee258244838103021224d43e48ffb119309040d8898680df0f741c8893507c201bc711839d197223244fc83292ffe441266fccc904ca32ba464c797119132e67f58265205527e6bc382651dfd2326b1480f90e324eac2df8776873b097cade8277064e5ed4860406f872224d41ee806f2b7a56ec1938797220901be1c882f5126a241c3e4842707ba0f1c8018fff20163f9c1388393304206c4464806f0ed61d7c8829629073923261c882f5126a241c3e483e1078e1dcc958839d220901be659900b07ba0e4467b890707c21ddc3cb8eef0fde040c06f80d501c640146bb8ea500de401a1c8c9350f92109c1ee83e1298232e446489f919be1dcc3b595bf1c3e0e444ba8caf1fd60c3cb57978699bf435c88283110636530c7f549f9884e1f2449a94c11972232417b813d07c21dc447d902d0a72152c2a480df06ba1d5411989f91771232656b88c9061a0c441c88fe71ff61dc47114cb9a98224d4a57877111f6435c65c902d294a52847194cb999be097c65b493587ba0f841298255003217dc9078c93126a06d2649c7730b7e2ccea5888fa926b0f741f0888504a6026400c82550bee483c59580a300165c4c8f88777126a5cb42d54b2b96562ccc6324935aa0224d46638b2b0b5524d649a95dc991709dca7f960d27cd317e13b8e5f061a39aa599cb3304ee34741868d2c966733fc1868cfa965755b45958cc904fa32ca595c30d0506347257ac8fb02264db42df8581222e1dda4bec75f265a445a479d41515a11f2648381b112fa23cc0d587c907ba0f1c74e8a8193362f6c54f93bf25425b0a4bec3dd020606c44cd4935b042388cbdc94ff04ee386c1878e1891e70f740db8bd68f930f840da87c903620f744cd47c9827a0f741f081370206044c5e9855d11e63bbc779838117b624d43b887c926fe3c043728bd8926b3bbc77f88670de2233c5ec48f387ba0f841e382e3047e5e1c8f888f319265404be287730ed64b72479c5b704ea09dc0ba8f450f8a0c9c47942e387ba0f843ba87710eda23ec67b97c504ea097c171924118be5e6a433ceef12623bfca6482651dd91f2609e83e10ee21d4c9bf866d1ac90b8e78a83271e3d04f6171813d07ba2bd2171c1b107ba04f41f08b33039a28a483b8c8b05c6044cb108bd90a0e16fc49a8cb9303504f6540890702c20f841e3886715a606c44be8103036e06ac3e48b1914e23f8c1b485b326ce158c08e8b2b163e2bc43e28e9d0e724af44278b15027a224c98186fb0e3a11b458e92a51615219e0d88866a98f15f438e92cc9dfb507c33e486790ce2a041f081b51917241c1ee83e1039a0b8ca2a89c9191604244e085070b7e349cc118cb9126a1dc43b696092f362b5a645c907039a51540d5896f036e271c17189c9114e22941ee83e11de6322c59582250446608c3e28efd1aba3a74427865b0cce037c4e0941d169e24c43ba9798a8ab040ca634935a05624d413e86bd1c363506071870a90cf2a0421383dd07c2350400c850d01f203dca2a98270362044c2df81b5039a530c65c88671fd5609e0d8962182263a74c1154559a8203d407c8907084e0f1cb10810b28aa3a747f18b1eac43058458a8113294e49cc0d38b1f0f8229c4bbd91832c4151566a08907021625f43e4c1b703562c643e48a709a832a0448383e1302606c40db81ab021e044c74e8043036a35044be8b1914e2515458f47c9823a1f226a0c1131d3a350462998230b7e141c0e6827d303640aac11c37d06fe272a6a0cd411c3608646a44d41842e088c6a04a81920e0f741f083c715015f1679183271e655406a8097c51e460c6486157c5864a0c3479055019ffe54047775077839a3ffc7f1837d13963a744e0811302123bba540c1b12f8a06ac540896f14e20df483b57c5836e06c40b097c5036a05ec05687c730421fcc07192b1304e0734c118fff06fa271ac13c97d020639fc7918eef163e0c9c74e88931629608e0e68fff200e0a2c7f1837d09c6139c34f89cb13624a0c4e457c5936e2c3c617811d2f89608670b8e47061a0c9c1928e451caa1e5c6f8502d8eea535c8165113a1de09ac8404e1f9c3e444aa58c00b2961607e04c9248a8831ddc1ee83e10eda5e6c8169440996b0c4465a57d1add65f44089502d8eda0f84b5749359ffe40ac8168934b0371db4c0d4ce3b03e0f743bb981b18e24904671581fa9ae31bac0dc3dd07c25e6cb578ad6b0270524c02c03d021d33f613e8cfca5bb33dc96e423f847e097cadd57ffa3f25f7600c97cd801a02faba5c65b24c540b67ff902d20560994ba5439d82c20c9c1948eef1dfe05d4132839d0f815f0e13e902aaf330c9c1948eef191e37acbcd979584c63bb2bc5c3311e46097c78a5789864a3ccc13a827704be) (q (ReplayFast.packedGroup 6 0x9ac56b825d10cd0e7678c8431085e097478f83fb039e0e74069803d15ae09ac3ba87710eda219e47d8f3519ee5e64729439d885e0fec78c825d039e3c7c27c8431073a03241ff800d02de004400780f10086219c3b88f5d1ee25e2c852825f21bd3d7679a8ed31eb70ca47bd4f35864e5e22433c5c904ba04f4a4a870b0c6a54745a78fd326d61dcc8828329064e219a1cec011001e01fc11980f106ae0d2c0f880431c06540409e94af073a0c3c4fc4f1f87fe3c7c64784f91e6a485ca4c92189e6b187c3129494991f561490c96050c3e3c7c383870f01b608ec0f781f101a2323c3684f1fa93e48340ed8707292a17942f386d09e33570c0da4f158a0e5ef2780c26b03692b9e8e68b5695c32d5c0da473b93c22b9c9f18ae085ff17fc39d802305fe1c6a77dc7750ee21db435986ff0dfa03b407792b10076582422a80bf0026025c04d808b2a0652242d5854709153be615681d91def00fc0734e038ee21db47014ef39946094c0e780ed01ce004c00584ff01153a0627c84cc9cbb003c00f81169cb7042498b91b30b09394e67d900e9c071c6c4c1413d827a380a718cb4f25e9388e2be905924c65b44591492dab9210bc0e788852966328c12a8707260a17bc49695e49c3f005400481169c2f15f49668129251a1e5cbbd4e15821216dcadc93169c23430c80882772229380e72e8ffe9abb010c02288fa99f315c421942e3a97e0b8a62ad4b12e892a060ec968f2e69250e95d8754901300dc40988091f4d241e01d80be902700dc7c9480984be3de2403c3dd07c2221403783dd07c232e465187c98f92250c7bc82751c211f267b696991c1117ae037842e84d7388c135452784a6073c213c0a303350d06069819a80df06c40374333807e5584a15875280df0ccc08983e106720cec48383dd00de1fb40e58427078e363c293899b17a60da48d6880d1e823cd438e8bdb06821d4c7e58f068a4f0ce419d890706660f741f08d8f022601bc3f6842705ee3ce479a83f306d22632199c339120e0f8403792cf03960f741e394fb0a3a10cc2aa85710666266c5eb810303562a02199c2f70a4e271c1b481031132201c19945279016272c40981ab12dd10ce2df8393a59e1f2219cc3e1036a0f8403792cf07ba0f1c4838393172e058419c942d2dae012414d8c550ea62ee4a538bb1251e15c49b689952bda0e045af433982c210cc19c8bb1294e49cc5dc87c5109e149c38e8893283a2654a668bb48a4f1d4c9068675174e502c5d5433988664b3c0e585bf29f61474292940317722ed438e85710b662654ad7838106721f12219d2cf0212040c5d889950b7e15c4a018524872706c448383e100de4b3c1ee839310fe34b42928d8f191210cc21383910a4e3c542f58bdb03562b441fb8b8e8a4f241c1f0806f259e0f741c9887f1a5a14946c78c89084e0e4440485270bd70e044e0855b0bd520268dc8f232826098c6fa45eb9382579c4cd452797b609045c745258b7e149a1c9c90700de109c1f08359072617ac6ae8cf92c2214943b987712436500c6c788c88a4b241c1f0806f259e14946c7880904c63c8479983111e45363e0848103138133e60948cf902a5357601f822b03b117ae1f0842700de4b3c0e1942d00921ea42f581b102264db42df92ab026633e629e835c98ab0f8462a439387c20f740378cb90726486c68a8c5583624ac21c9c3e107ba109c0378cb906b23f2c1c9822b18aa50b414d8cf916be24d41889099191b09f483d4c5587c201bc1c98201259e34543b88b5f191a040c1879097213238cc84a8c551b1d345668a8f15214a0c748474d159a2a3c7c187909a872707d4b47949f072624d468ac32906223c4a67fce351bde0c3c7194cf9997238cc5af8ce3862224d2646cf1d1e2209f46f74935a11a390c13e90c0901301bc1f0893504ca32347a28f3b1bfe0c4490d8808991b1dc4a09892a9193232413182711e5d23266f882651bfd20267998e0304ca504c7b4443380de109c1ee83e11972323467184331192202467c8d5d061e486c72d4c8d9972109c43f8d2d1aba323467f8d14991b38546464d5d997233e46ae8e15a16e0ca478c4d5d99fe2022696c7a90bd258a268ac26304e23c9c14d90ee99ff33fc13190d5065243c267fccf9065243c47408265282645c267cd4c52295338e646909306220c3c7ae90b6997309541298c8f8bce4872646d14b110a427a644d5eb244a48625afd40527d924d67918f211be20c4490d8f32919350b414d8f3d04ca1282404cf271bf20994a098f5a8f93500c95546158b665c42250d121227e0c448b8443384c609c479e877121dd0e462198fcb06b221fc1c844338e721d4c3ac887f0a7e5dea1c9d4052e350e4639c880f06c10cde34586fd245509ae729826b05062d7a135ce1704d638c2171d11320050a26bee8300827b56f465c406f87c206d449a806f027a0a241718ad719fe3ffc816978a85c70a2409e89350f920c9c1948fe71dde1d1470f4289827a01bc3b687710eea0f741c88cf721be403c68a94412f1104f60378771126a0f7409e825f0512429467c9789205a50c2144c13d04ea097c037876d0ee21dd4198832719c60b8a09ec06f0ee21dd434f83dd072233dc17a81c90f92241c0b0813d0402109c1f0840f078e232470a80a901c605d43e087c50f8e20243f983370666) (ReplayFast.packedGroup 6 0x6ac19d8339130e1c7463ac1131119261ea0c898715a22af44ef8ac707b602b49f14987930e29a452889e792ce5adc530498782b60f6c44b83db189230a44e080ad1cfd25fe12e83db02125c0477a95691e4916a612e85990b46167c2d4959f2f3650cc04b97cd02dd2336a1a813d064208fa44dc6ad110a50cc06a94d9296a226cb5c86029163056c08e980302ed223eaff8aca902b271c5328c4525da212c8c1944d15951a565248695102a22c44478c29170630dc4bf8ac6916325bc4db898d1376030c7c892911fe5223e976884b0cb2460c431956515863e4455e481594b6283452889df09b2223c4b3469593362f4c514810527262f4426c8bcc8713306c5638c2909c624f218ac4f9244107a6a1781e91cfa098c85941e984f2098472141338cbe2d3a002c1c30676025419c86950d6e33d4acf87790c520014b5e80d501c602ec05e870b03be18d4116867127f23f4c01785bf2faa46f42d28b4f0da210dc740402f8c52077c11681c32d925194991813323c20d7a002c0950d2a1adc0b8833b06721de431481c3036e0a9c01791a32cf65804004800b001a0044012898701ba13fc6b38ded000a02be3678706800b0cec19c86b71bda0a9c12e840f0da61c0412d85ef0d0657940fd87412dd602bc00281e9062a0e240478d47042238a21c4ceab0422354a18aceb5011e391a0f4c1e90712023c18a8d3e871335541068eac83d3088c1058d43011e3542002c0b305e607a43ff87e5102a00141c4810313cd001600288cd011e22c40f38e2a919b355475684171d8102ce7008c751e4502be05788cd016607a617987ff0ffa1f9443b8e9103d23772466c0b3119a35841068f06919b088c1058d5e8167336c79140af815e380472c88cd05de1ff43d580b3062b398c18a8e56919b233445880b30f621e6c35395cf09560c548874e59861e0c841118dae815f38041799239015d380663a9618815f0bcc3ff87fd102a1eac7368ddd0712040c0574ded87f636226b3d3f923f1261e387870b18d218d434b83fb2d1236220b8c0e52cea1c3a017c33b012a0ce434a86b7054e4fe48e382010ef218a438e959f19ea09740e181b7081e1b4c63480dd09fe13e490a8119191e1c1c116865f0ce23f4c5a785ab0b7e044ca3294192646096c0468ef705e61ffc3fe87e50f5621dc7368ddd03d200bcb9180af02e2359c44b8103130d359e187911c83d337b40f48d67056a3a5a6f6cf0d1e1633747874d6783d2079c02a8d669bbb044c72c8ddd1bda54dc7004e59861e0c8472c4e6d9d2202cc4588e2b1cda54d46a44e919d223c1ca9b8f46816700bcb9195cf01653bde0898cdb21863c8c18a90d299b7044c63accdb064231d266dcf2506163c82647c6970e0258ec3684c6981d6549c3854695838602540d5833b0672103c967978127f232e434a86b328265814b15800b001a004401f816f18d203ac647958719be336c1b985070b7e10cc292936b0a7a14fc43f870d1f960d7a66dc1c3081e0cec19c93f919721a5435996050022337cb15941319b61dbc673942f19fe38fc13683231c8d38fe86983291e4933fe83f832f1e21339e6738cff04f2427478b8329216533fe71a8e370646390a673c26304c2398c6fb83291cf9337e2d294f9169d336e65c877b10fe324e6498cdb04c609847318e59061e37da66dccdb04f233fa66dd09d1e2e0c3c8484c9399b6324c83f907b062a3c4266dce47193f39141878df0992709b48698f2518eb0c3c8624c698d5a1acc19d8095067210a420784f90e06127c11d8357069607c44c18b4f0a161c6c3b787250b560dcc4fcc9f91a0631b41368cda93f327e4673827918d127e6131826118e91a56bc081c30ef2486ca15887f0c52004417f83730b7e10cc3be853d0a7e59445a742ffa84a0bfc34a826328c51a5617f90af04f238fa17fc27b04fa099471b409585fe10c41f080951df20ffc34a807f2ac2486438787070bca179c3dfc4f90da11a561ff80ef01ce13e490b85e50bce187caa243ffa8263bdcb02409588620f840da8095085e10c41f082ff07f60ffc34a87750ee21db435986ad110a1efc95888fb19ee0d2c1198c9f1eb91efea3880ed10ce13e4381811326da5d1424f951129124aaa34ac431012a10bc1f083fb0d2a4cc4651825329665c4c57a8b2b19261c1c33894168d2b0254217843107c209ac95883e104d6536409e83fb047e27e4192830f0ee61daca5781c929520d2c1d38715046608d4070866b0cbe1c2c3018695237a337cb624095885e10c41f082ff07f63bcc0da8f1f01ce4ac404a813d13f208fc18797ff295d08febc3823f0f7d27e68828f3506521efe4fc8eee812b0bfc78f80ef08620f8407392b109f210bc1ff83fb1de61dd43b8876d1df61c0c47d8cf7069624cc57480950f7e5f340b787f89e3f10c421783e1036a0fec7798f1f1012327c5ab92b111f633dc7aec7750eda219c8c689069e3f10c421783e1036a0fec77987711011394e8fc835e95cf0ad4828439d8eda219a17fcf19085e0ffc17f958504ba3c7c1fd81cf04ba2b9a17fc42f1e32097478f83fb039e0bfc359880885ff3c6412e839d239a0bfa718c1132d4638c217fc39d1e3210c406480cd09f21724217825d1e3e0fec0e783ff04d603c43ba87710eda5fa417f88672d465e14099898311361cf4c0c870c90cf)))) (q (q (ReplayFast.packedGroup 6 0x22f47818cdf14be141c2df816c8967158c25b811914a216c47f28f91092e06d44318839096624f4509974b14d1284e87c827922b124f687f827922bd16b61598a51038e158c159828d085a122426a84ff09f2142405286ad03563e4443091832dbe2984477893d13ba4e34513450994b2291c51d88ef0b62294c2e891b71e051226216828d0566158c04a80050ef21c7424484d509fe13e407180e5036a046489d85090e0e19244548a910ec21df42d685bf0ba221944398a130e665b7c50aca3d14be481c33889ea942728545098a1700ea2862548c7790c52071c301865f280e0772454c5f7280e50aa284c6970ef218a412b800b191e0772244c095038e103c385870f1abe1a5c63f927123ce03acab0913b06e622a46a88602885b10c4146c06f07ba025421781cf085a0a341ffc3ff0e0e5584a7580e6885b025415983dd000a5b8457a877109120e041b4837d143a278c338842c8913025403783dd000a5b8457a8771036a3e6c244902b27ce09d49588e6a8913025403781b504ee3dc2216c707110208d2159c095056610b41ee8884885b0acc04a842d11091196ab086ad038e11ec04585090cbe260c2328d5106e615fcab3855288f7558432e848908f6142c6a885532ace0dca4f9c0950b02027c00e800b0026490435686b3038e4aec94289f30e0619c404580ea93e71d643a985370a721da43b7979a90631dbca44442d85661ab421684ff09f2029449e85630b6613542e8886123065f2404a840f022610a421883e504ae4fdc1b9944d00165814418493d8ec602542df8a9104ad10b61598095085a06d4356809527ee16fc2838763122f095c005816d2c0a559a216c09505661ab4207891704ae002c00c809f022203b41b99605085920c655e8ac7015a20c248bd3f7056510b61ed81031dea3c9413a8df6856702540e38005081e0acc48b8b1107ba1f0c3bc8595085a1c2c3878d5f0d2e31fc9388cdb1c62180c38a825723ce002c4f9442d87ba1de420784d5127a0f946c4842d244e038c5834b11856616cc2b18095162201bc59484d50ba22184431918324be3fba594c70b18fe53240764b1185660254a59870b09aa4fac49e4b07a2760dca4f9d42b22760dcca244917812a245a159c0950566245e2df87c323e2245c03789f32966094c77987070ce62a4600580a326da52249a849f3812a245c03785bf0f861d8488b876b0fd64db4b1b89778f9206d248bc5bf0f861de43be872d222e002c04c921916511f0e1ee938485670254159877907ba1f0c426d4b30e0d1f0e1598779022601bc1ee8095000a0e243e181051dce3b640da827d04ee37a4bfb8ed28f872a444058a98871301bc1ee8095000a073c48b95571946039a159c5b30ac60254002871d07121a5c38584d50ba2218c4328659257a4bb43e181ab2f9227cc15981a88f8722645484389812a0e243e1825528da2b1a3e1c3dd04a90e2638e8095020a4e4c26a870b18fe0e241ee806f0fd603b21c4c71d020a4e4c26a870b012a31fc2d98005071210c40d58b068713041408f933900ce4fd40754095800a1adc1f087790e3a0254a3688f72d0216fc289889b12ee2c1c1c487c3158d0e261f086b70ef21c74326815b0ac62e0c1fc9807109a0e2426a87d12506211c43996bf18912c1e3bc871d17622a54326c11d25da212c21491830c9925de0028a1f0d6e0f843bc889b0e3a2984b7189de9137259c002899513821c742ab898d12de0fe46ac45138e3a001428947c386d246b2289cbb517122b2c62289c714ca056c1fc87c325d90ff65888a6d13da5bdc4bb43398b6a3c0a04ac00507c210c40d5840d0851001619d80950672001428985bf27f20ff42d486b72bfa5f522d4c8852e261df21fec005012a0cec19c942707fa52d4ad243fd9a821ab4359833b012a0ce400294270356354c2898d5127f216fc283860307fa1bf46b394330b521da446643fd9a821ab4359833b012a0ce400294271136354c2898d5107fa1c3407195a487fb180c381865d0cbe18ec0da943301be03549c08d551bba0ff468b893f063e350c6ba8ff11d4611b410884b9160d0ff66ee826704c2350c1fe8d7704222ba26eecded1fda345c8288eb3059a37726f6cded2076350c6be82c32c7a2ba26f6c25f2ff641546eec20515d135566aa9023213a097c8694d559aaa41f41398fea9aab099c1308ffe9a830cec04a8339000a509c44d8d530a2635442df87790efa1cb43b08d410c063554ad24d678c6a19042a04d5f8e1618d43874d5581c65af431a870a9a8317d40da86d11a8244ea44dc4f90676025419c85130b7e001444d87790efa1cb46a98cdf039206d4a579435061604f26a9d4d92b49226e19d80950672144c6a893f9000a1acc44d4d518b7e1d7c392877a9137226c0da4d439fae3f641308fde9a7f34fc828825f20a934fe1398267209d336e21b8e810231261e9b68019001616fca4585250ada4f5a466d2b12c1116a635686b30d6e16a4a198cbd27de16aca5a918d062a127a289c0050676025419c840f0a260dcc35b9439054602ec071870b27f21b3a289c005012a0cec19c825d27f2044c289913b19462332289c095130e044c19d833927f2001428987231119144e12e8885286652d4a6c8cbd035616a435686b31136260c32d90590ea614dc3b4876f0a25261e04a81b7000a) (q (ReplayFast.packedGroup 6 0x4d611a823d00b64d0c63e40258862023409a8629243200fcbc092cf004a00240029227285a08040a086d304764d0c0ff870d0c5a0374059840f036a1224344827904c2378c71e8d451c76543c6f046898b82098c32ec2b11cf5170685882bd1d6504d6bc0808d000a1de409a804d27ae13fc043946b2d4203aa09ac7792c5604d22d6c763078516a6016882e826b5e04a1d8779011a149421884290ea606dc0d5857f0b5204d40049604826b0504002934303fe1c3432184f9081a1d8c95b85910b26166494d83c301f604d22d4c7792f02023411d807f2c09144e21c8cda8a13421c728826d21cd12b68718e4d04da420a244c4ad04c609e48568d91091242a2256c4ad04c238f46a284891c7512b66a58e731cee1226237860b044e194c18acdd505e10bfe13182792159092e6c890b103b7105c82840939a9639ec20b8e2c811b02340da9561038649c40a0800503b6486490b92cf0cbe19c4006801100920bfc4c18d51012607a46738cff1c7e09b46f88e4727b2351c09c8745137d024e0cc8c92811b0504ad283150282103c21880d501be06d493886d31aaa09bc37e808d0496400481d8fed206a35f475482b10446014c04984b905e203143da8800849711a4125825f064a4ac4792424b9a2e41fc6c88eb3042e014c01582bd05e21ffc3d1807108ce11b49c090a8811b0c7c23d808d1fce40347528d770d12014c1e7824a811b09847fc8d751d46088c02982bd09720bc43ff87fb0f461ecc062808d0006492403681391dd911ee49f8261200d11a6855825f21c911967b98f8d04be3e72216c4370872132c08c4315862a0e26071843086e706d4137d43506e609bc130827b1fed09be805826f1fcd0dcea1a9437050257ba18ac70302820c2617f81b48283050418a838900de06dc0d5877906121f0c2df851286130c5404a884d06120c541c4809501c6479c3854309871201bc3248095081e0c241b983150ef21c740d581b70282001489d956118d213fc27c83fd085a0da423d442d937a26cc4dc807513590ff61fe842d1c8e09ec735442d850a09e486d43fda1a6398c13e913687130c5404a800508620f74a598707071210c41ee840d085d0c5604a80050d5a0c54218825707ba1dc400597052dc22bd218ac095110a02541fe85bf06290ff60378429075e06ac356809504ae00640028013026a027c00593f7036e1acc14681c7081e04441fe842d0e061bf432f867101d65214301976108d21192216c6ad012a095c00583fd000a004c3599219085911ee50d8baf0c9a2a4a216d3af046a0394440870c87fb1ab404a806f0852095c005840f06e6004c9fb83e5035606dc3598141000a07dc0ee847b0c9210b44998aed06d20ff223dc06f08524fdc04a840f06e61ab412b800b0d66077400c8111075e06ac0028013026a027c14681c729c21c0c075808b0cba11ec234c71311f510b608989bd12fe2582146c4370872046427c828c862b1f0c356876307ba4fdc12b91cb06290c262df8095061216a21ffc3ff07a20f3c4fa43ff96620f6c5114309af3a050404a800500de3a7418481cf2dc210b41b483751662288c5e480ad296632e465183ff16c110b618481cf165a286c5d48bb3015a0e04a598cb919462d641ffcde330410dd617b980886135b844c88999130225844d989c505ee02b41b58ca31cad05061848141012a00141ee96e100de52cc0e783ff07ba2bd2184c09502820f74a5981410ee21c1c0a083dd00de10bc1c480050819050604a840f061216fc1ba8779085a0504383927108620dcc071913b2f0222a4338872e828302540a094b2885b0254207870b18fe479c07580ed02e22c1a0a0d7c906ea1de418485bf0282226a1bac095110a025418485bf0ede1acc1ba921902263d5c21443758d5a0254a03430986121df49fb83090efa025435691cb04aa095c18ac0a329120074005877d0d5a1acc0e39219036a559c48b92d50a0e142c82c96ba86130254159c7632e25062604c890682830acc5288005012a0acc21681ab143e158c2d8814113be298418485d110c2460c0c48a5b062a2914b3f939483130624506430989c61364522831514b50a3645e84ca8283025424481410e3a16fc95b89870b0105061598005143e0254244869f000a10b415981ab139e158c146944f06ea29442d8830909fe0c5452d84d91f22125c0a0886310ca019c41c8873095a1ccc21d95f6862b13fcafc947c861314241ba85630b8216c42e88141148a21844318865107221cc399846f08d20c24256428d856629a41468489062a192435686b3038e16b427c8119014a4aec21489f30eb21d4c1d98763106116b614682b309120c5432485ad116e1d4a49ec53b245922f663f91cb099922de04a870d18fe001444086ad04ae479c009800b01d650ac11a808a8b5b1ab435981c709fe29a447793ff0af24aec952926308ba12cebd3848baa16122a18ac095091210b40d5828d056616b418a84b313ba22f44fb86ad038e5b8c52f8d510ada197421993f729c112ce35686b3038e19bc9ff857925761d6218ac5ad012a1224356869f051a0acc0e384b314a2025424482b3051a0c54284c4e314890c562d886ad0d66158c0e385090ba2218c32c893d11de291478188b70ac616c42e888630cb21acc9038f0313d628549bf8723062924f62e481c71486) (ReplayFast.packedGroup 6 0x1d4c37e8f0080cb06443c580cf0a2613e41f186b700ca2244a4180bd0d9e03ac01f82a480cb06441f186b7034a1e2c06784f90baa172c0c988d100ca0a640b880ea82833c8c86f831d218501e67cf837906ee25ea032c4050d9e1b1436383e30d6e144c27c82a501be02f4af4810f00f251a423085950b42169403283570696154c2aa87770e3a498c97a870f0c9254040a0892f126f24fc58f492f85ba24565c48787171d05065e18915181229244568c03028226aa48aca37299e3002468c6b709f21c2a3c5c191137a06943c588d1038e070c1ef81b504d61dc4b5181c3039223ea468c1c703860f8c35b82a48f1706940e181c50baa037c3c582370ce2248c4a5889d8f0e254a3c5c0cf0baa1e2c97d892311ca22944a581c5117e24dc48a936709c61e1c497960312a51e2e3c588a106ee23441b4889c9143240c1b488a08f175a8c0e181c503925404472878b127608647ee49bd819e13e40768191019e26f42a781311d02169c0cf840507be52d24dec0cf033657440d085a7080a3a042a695da9373033c011812f2bb251a24d6cf9f132526465f48c0317e6261e27193ce927f1e1c58c492dafba4eaa433cd3f0406081c3444835906a219c13982751cf9219ea7290ec906b40f480782791c4d20c619590ed04be42ca23dceef065e403a234c93f08f6099c234447b88f640d234ac7130e7d0a2600296fd03230a241f080050362064434a81b51012607c3e447bf8f7e25fc13b92e28f7f0c3418894b88d2b064414483e12dae1ea48c5870f0e0e17943df419187c206d400281b105120f84b1586ad0ee206443b690532962095c9248b5685130f741f0800503620e7434a87710eea1db4a4f8289125a04a4aef973502a214e48f2886703690a2634a86ad07c21dc400283dd106a1fac14494c107c20e740d8949f130e0e74a4f81b11062264412f8f21066243424c8d49f1edd20d634a83e10ee200141ce949f106a23ea4c3d6431da60c6c77549819bd65e547774835a9820f7434a83e1000a0e740d8949f2dc22d5a34ac005073a0f741f081b1106a1c1c34a94c92af225da4bfce191ffa09f480e469592fe20d43838695000a0f841ce81b115020534aa980e104d615024bfc695000a0e741ee83e1036224b4540897e906b1a54002839d07ba0f840d8920d106a24b44bfc14d01c23c0241ac0050d2a13e408c883507ba071c0d8842f029a5d4c2064835800a0f841ee839d241a53042bf96e1051209aa40ac5e92fb51a56002839d07ba0f840c881b10e1e357c59486950cfa17a41f0920d07ba05349db9817102a04a41af920f2fba3c0240ac3e1241a0f740da83030afd1a561f0920d07ba4a3438b81b50aff15fca57439d83624e9a0c8c8350009025634a8814800b0254002414187024a1c0838533166d001600281b4811b5294a514025a20a0644a574005804a02341ee8141000a0e743b8972b04d652bc958857f827a0c3c11f439d8afe009404683dd028200141ce92b1245e5294454cad71152435a45bc6b329f64aec02592a527ad0e76012808d07ba0504002839d051223ea1cec26b0eea0e722bfc025011a0504037857f16ad22a6186831119f515fe012857f0ee205041ee800525625f741808d1490633fa484d83311e2515fe046802507ba0504002826b0afe0a24a57457f811a050413592b12f0e0c3c09e4191862204f2046c025028202340c8949f1061064601292cf287602341ee800500de4ba40a0842f11520024005803f009203c407384f910621c0c3b8823b0ea614942bf940f01a207fc0c8924d12ea32846338c609153009404681412c0a20c60378209afd606d2046c025000a011415692172826187c383870f01c202fc00993432d2d0096012808d03fb011409ad60528561de2046c209115200140468025026a20c44bf870d116e07f4412497f81c63db2418c025071222a4104808d004a04d400281b5116e35dc0a08fe7200209bc35994e30e1a20c423d8f6d036e0354752897f15c62b7456d84d9091e2b7c22d8d8a92ff0b04aa98d42916f037c7b648a9841202340a08005004a04d40da94e3081e1b4c45b88a901c2034c3868ea32aa6350c483c20f11370ad444d48a9916e05040468025036a538c104840f0da635d448388a9056a3a8c06a8f6a9153089c4544907811a05040028025026a06d41048d430712241a45bc141011a00940028135036a538c104840f0da609843da8d7d116e350c483891781c63dca483d5530e1922de11382ab11531ebc121489b8f5e5652104c141011a00940da826f0d66538c104827304be226c2339381215211ac237893f01c2364244dc005011a009409a81b50412097c139814129c61b4c44d84ff0e1a22a4aa98d3e9153086c306959310d60edcaca8eb301a63644015882e913702340a08005004a04d40da94e30412086c12f82730c1a09bc35986d3270242a401c889b0e1a554c69f882f2b26364443580d3076e5654759489b81c63e32104c02507120504002808d004a04d40da87b50d1200aca7182090c1a09bc35986d30e1a20c44178d3f03fb19040fe884d8012004c05f483188ce11c4237938121e520be02a863128b11ed606f8430841308241108d3f2a7e1a266cf82671b1912263048743217104d6046800502690cae133827306563c4209ac135086100960a080252b49))) (q (ReplayFast.packedGroup 6 0x225a50ac34305560e524eec5a303352716953931906d926fe0b083cd07ce49cc92f881f2ddd25c616e881f0849067e62489c1138a1e540cf878716fe2b140ad83f120d1067e3ca89c5033e1fc247bc6b50cd61c3a0cfc387170626fc56388f712e20fc40cf81b4937f285c4df9069158d27163f88005138a175c4688c42938b1e543f885d70f0e31124dfc3e917a520f61bc9684906f234462247f5a63205d23f8cc4718921e143cac005180514d6af993770a6919a6101903481d303a40358795106d0a1e24c869c800b298400296ff050d0cb60938154850f0a245e98c47000a06c4a668c291706311427389dd065a570c5d88b47031702b41e986a104820b6c14387f10fea205c41e93c11389001653080050315170e22e86d08b1f357c36841af8d6a19a4387418b831628548cc89c1142a16f40db93872de64d3c26a8c1b186e2b1c6238b8314324ddc4df418b942a062c2eb8bd3142a062c0d785bd0d02306c61481af0baa30dc3668161269e16e451d84970b8613546238b830d7e4b2c6548841108a163c41c8fa9278128ee0d780ad1e31062e002818b142a16f4b798c3683172f4c4e08a15036e4e1c5638c1b188e04740c58b82942f056c0b08a98942b29844e08005142e5f246148c45158e28ec5d8856317062854c034a49815a06d251dd3f9142d28665c18535186d285e5308bd313823114614800526ce28562738c469427134c2ca85a50ef514160b0850493ef06a4b9949f5825215f49898739251a34343aa879730310e6ea4d839a93730d7c4dc801503f527ce005825a8bf717ec011432d8afa4b34391832c93d70214ae5432d8e724ca4094857d03625bd494b8e17065a5e141af49dd988e1e0c62449cf86de5f3a4e2c3f327e526fe061934c937315f482c93b1137126f630f86290ead26e60fd954700125dda4d6c4d3023125ee08183791e8125c608e83f127a524ee95093be91a3300c466c78718912286afa8c02911319bc04294b688ef1264267419fa4b65f3a0c9d6b52ef1064605283b4825f0d541ab929a81d3159c035847680cb13e4067851300ca03a40cf81ab032204bc49d8193114251cc44486fd0479222606784f901d602a4230869f0a2617542679301111252142ca85a5093214ec02385212b12180c3bd871d24c61c5461380b308462644b1f8c069143071c450800f09f203ac44fc6b7017d064e0e1941328e603aa097c0cf0322067c0d580e900ca144c27c812f1276064c37e9553113e23344b8419389f2033c49d81ab0a26520c444818f0326376c46688d1113e25c6446845f0332309a468c4f9019e144c444854d0a76133c24c85a50b424c04a4185cb0c323bf446887549277043cc09804301d5234620295812e9523360e188cd2c25228606f95a6825f033c230812e8f7b1adc42644618d8e5ae2097c06501d206443de80cf25f604c428984f9025e222474086fd0b2a16942d381a308c2227c3bd88e525121c4c729446183f60d2c004810f2c2602cc2118c26825f0194074819f03221ef4067851309f21184098854d2bb6008c22d853b019e4bec0d588a103f61d541af8079241e17a42fb867d04b623346aa888d0a82604c09748cda93e00fc09747bd833e06440d587bd0d6e2cd2450d2fb23f25a1a44fc933042600fcb0947bd80ca03a40cf81910356033c28984f904ba527c44f86c70dfa51f4a198d5501be21343de81fb25f6209422f489fa93e06ac067851309f2172ca4184cf2602222438681930b42126429d854d0c323bf43aa87292e96044c0e495db1142309a3dec25d293e1604bcf86fd03f62094472897315b22794579802307b6040c12080431e2d06460cf80650f7a227c27c870b119a033c27c80eb125e1b140c888d1036924be0229730919b037cb3a8de6913f1ef40cf81ab01d201940678513119a037cc0994732cea44ec15481c9113e2cd41bc8c26919b019446688e98386071c13782a311d1233606784f901d61ef43358513119a08b40979216919b033c27c80eb00ca2334468c25d04de472c8f384ce919b1ef433580cf0a26197c5a784f901d601940da95e918b651a20c8c0cf0a2613e415482a32b6e037c0e392fb032204ba448d6592c3e256a3dec4f90e1d067e06784f91122067a3c5d2630ef1067e03280cf0a2613e44dc878b0a9e04c474085a50b4e067cac0828908091e2e27c80cf0a2626e4032819b0b4e3a042a681a12bb610c475040e980ca033c28984f9034a04940cd81a10b4e3a0407489b90862169c740854d2bb63a82074c07d29e603a49d587bc80cb033c28984f90f1601944dc889181de00ec076473b8a2651cc0774667a4c64c3a22fc45f06f20d944b8445f95d60da44b9412f819e03ac05e95e9025e591a0c8d5531bb622220b8cf41204a0c64886406580ca033c27c83df02e2095c8e586c5099d05c603283df034a06443c580cf0a2605c406f884d004601141ef884d019e4bec9d780a907be033c97d83c70a2613e42ea845f0d8e1b14aa981b50cce1dc43ba86fd24922334412875315de3d5c81f873b160a24fc1f68bb88ccf4bec3b1813d0e1e26b4ba58667101e5b44301936f073e49e222fc0cf0a2613e422f417180ca0f7c06792fb034a06443c5851309f203aca3997f502e2117ea418889073e153422f8e030e1505c636386c502e226b45c84171a4c6) (q (ReplayFast.packedGroup 6 0x251e0ad8161153911de0ad894712923fcc0c180c1187613e423086030d8a11da2e7d0e106df108c89742e786de30d216ac57d20b204a439c89b885a3153404284ff2f4d04ee09d82d105aa49ac173435d87420e941ae42e792e21ce467892850e3a173c0ad89cf0aae0f5c1738cf0814f01dc06c80df00fa4b946dd8251093a029a4e7cc1f02120f5c59d45cf8b9e2b2a4b8c3d71722173c0ad89cf2b3a49cc5788b5d24be0ddc5d98970939f056c2ab82e726fd173e0848abd272a2adc27f85ce9087020c59f45159d36161a09dc2d505a2273c421813b02b649a45bf85151335210e571813ba4d225bc421813b16fd210e54f896f10862a524e7c2d505a2273c39c9285140a056c5718ba8940b273c39c928514f228124e7caed139e17345294a798a1e103c338937f0226042438e8a790e7256d476e8419083e3b8476f83df07423ebc01b81b494f329e4576cae32b3a265253cc96f165e2a52502c96f14e22af49ba8ab6939f2b2c54a8627166125de082836285a30b544bb82d0937726ec5cb83e916b926fe1b2837715d926ee1f683e716c912f622c84d7097925de287840f12ee253e0d281250afa05449cb8e5d00fa045c010894e92ef143cbdb897b0232234c0d281250afa05449cb8e5d2ece034c06d8e230d5a1c2c4bb86970549253e3fb8b5a914f195ca2b807285a30b549a582d086c759ac0ba42d185aa0d8c16848a585ba1e061e6932485a30b444cd89c702c214561e6855705ce0584b6e8ba885cf1c7444b42d1914a229c09dc3d70aba0414287811305a21c74976889310aa19640b0878110c62f344a78f9106f219bc2bc8bd10276019c5a242d18e72157408285b7081e4dfc952894f02c20b9c28a89bb24be4e544318b0b0ba20de4a5684a7094a0b4435b87791bfe3cbc14c82191dfd0b461f182d12f02073477a49bb961e29e460a494f979a4e545e348a78aba16dc1eb88a702c2210c28a8893175610f438e96dd174d229e0828b9706de2f32452cbd702c20f344218893176a1c7439c894e86c70d8c16a48219be2106c6fc436382120d8c4e388a5114e208439c92fb2502037406c8b3d136e4e544d848218aae0f5c084850f022616dc4ca8365136e4e544d896dd0e3a4e4ca2284d905ea273c4dd43638212143c08989bf10421ce4098840125f64a041b180cf01b2035406e8119167a0f5c502939516712cf63378579254a124c38687230c7e4a2259ccc1906f2136459b8dfd015a2cf2502cb7b06f22cdc5a082d91e4520861eb89bf0aba042428781130b6e20849ca836f174e0de4b6e871d2dbe511426c82f5175a273e9a295f900c90dbe08f8a0506de2b7c9c187b9094e52f2410cbab0212143c0898a05257a20845bd836f07da273c59b8b40937f0424287811307ae0de44df92fb25022e2406a8c2f166e2d3405682d91be12cde1ef8f3e937f04245da8b2f140a1c743dc8659185e502cb6e8c1e929f4a949bf8b3685ab0b54935894f137e2e52561ce93057a3d524dfc2d524d62b0a4a7c14305ab0b544a789be92f7033cbdb494f929e2ce45ca494f929e2544287897b0fee2edc6758b1117b22edc0d288d32f6e2c74aa78b5985ba07947bf497b87ae042462685570b6e143c08989c906f22d645db897b17b20b9c28a83e9299e4d9c3e6925f08da1c7440f8c23084a47b4621497b93920de42008baf12f5310e16e8b1c975f106c7914b59940a047c3dc938315be497c0ba8a17894e30ca4dfcb8d05ab2ebc16a8c2d0f122b2c5c883d707e2531c50b42d5975e0b54616878907ae0b845eb92d702c226fc39c927324be207c212837716464ca458c871d0cea533c2ac8c1e937f2f5c4df8bb48fef04942e5857d034a305c5ac816528210b566168baf0f1220445da83ed07ae0b84b77881d0fee234cbdb8b190182033c0f282d518792ece1f883ed15292ebe5d78bb30f122b8c5654c2d8f122e225d9cbb3175e1e241eb8bd717124b5c173837905c24c725d9cbaf0212143c089878917122ecc1eb82e107da28145e4d3112ddd2ece5c48bb505c24bec06786cd187a1afc7984baf8f12271a59ccc4d159e155c0ad83d72b3a2ce444b4b9593922b8c5674b7f96fe271a561d5d50212050c27e84f71586056c5d49307082a2e525d4c9b72ce226c25cac15b0b6e05e43e292bd0aba225420c8a74958725bc55e8ab709762b0a598c96f157a2cc455b4b91959656745da4127824e01dc0aa4b7f95965f4c5eb4b6381ce46d403f947326aa5d425b0c553249a5dba5adc1250afa4e5c94b807d1cba101424a4b59824a15f439c928d2ef231ec28680f92e312ce6a638bb6966f2f5c4e38c1f14f22c62571c15b0aba0f5c571419382521ce40c94a058aba2812598c11f06de4d02596c45b2b652ca61ef944a96230bdc0b0836507ae3e62583c673108d14a624b84d90a512bd63e7925f2cf230b2577c41f1f352bae22c84d716712b7656e8b9507da2d8a571d741254249ca544ca8907d22a7256fc5b725b649bc9814add87d20f9c5ad4adb9d6e4abc83f4ac580fe4eba54cc60b2171109e3679527084d2a4e00a812327a1296652c8fb495230a8cb2082a686e70a8c1b94a5f84d653c252cc4231f39078615581e094a7143c089840f0372294c4b5810906ca3b72529c105301528ee37790e4942f056c50b4a19a9de566a50bd2732cd2) (ReplayFast.packedGroup 6 0x1c140808179030a497c29688630ba2229458f8083292e309427188ac914b16cc1bb88a48e0b141c2b8812914f213e42e485bf255a593442187251306180c36292c71dfa1c12524c0a715a1281609293c288ef26e4502840f014e29243b1949d1f4a294c19a81290ae2141c23b85b32b622274568815b0a5230fc27c8a790c06260c362870a88ef26e450280a7149216fcbd181b5122a1d8ca4e8fa514a62b24b27847702b62bd253cc5c90e7a5ac2294cb8f0a5230d2529c33510222922152d47729220a92524c335140a26e40538a4915a22ee40ad919d07de1f3c2df97a324be06d4b3c83d9014e46748c1881d16f20b64b774a498ae2172c0928169034a21a449d96392e9e53cc4a992f69043125c4104a058276029c6244343824a069443495c6866b029c4e58343014e313c56883d702060cd21a1c0a7139604ec053819f1372103c1eb8379020627042d995b1113a0d0c5ed9367254e135492f881f122a0fa421297cf05ba2d4c58f86b7160e23dc6af870b184a2d3c97a84dd0d8a30fa1a1c0a702060de41eb813b033e16fc2e58507137205a43b197a30b5606d448a91cb0276029c0cf85070b7e28141a18c34940b1d8c0b485cb07ca0fb41e08bb925024bec06380cf01aa273e3fc877116bd0e6e0b0839b2f9d27060538c4e937f0f7c0da49b9814e103c9a949ad886e10e44d6494187d62a2249dc125034a054245bc7291a4e16fc9648763116e1dda487c3ef2669232e5a78f94918f16e4bc642d18e5233c2145c7290e7215d4901917900964cdc99d8750814f029c14597bb05a1193e086933a85a33a74145c0a7051604ec93585bd0a564cf456383d702b6270460d811d02060de432740a785162504053856f0b7e1ca469394fb25921eec21a804b05a21ce4678872b254a4f2471842d19a4e040416888c724b2243c16a48c791960b56a7d8435301d0b4669394fb0e52103c74e937f137e468c16a964b05a2101c91785fba282409418d910c86db3f3c7ba831b1f610b46394876320a619bc16892a485ab53ec21a88c7301d029e4a0828b02760f5c1b685fb0e724a149d896f1158e056c6228c290b66103cc128b151836388c1bb855f09c6029c2e891b105a917ee5638c4507ae27046c78335927626e216ac6ad0e724a1499481290afa4a340a980e501be53dcb3a870b18521a5cae782a507c5029e678871d1c461ce49d881290afa0b5417a82fb2ef230a42dc83350202029c0a9436d988a17ec56383d71762467492c91830202207428a8b1506da2e0a2fdc5b3158e5b9c2fd89c0937719c44a7c0830475250609d8941129d26e61bc8fcc92835bac4a0494f82760a2c4a08d270202253c3c48bb724b22b3a4a7cd27081e2b2c4a78407245e2ed4b7c8bd6929f592c0ad87290b7e1d8c3bd83c707be06d44a78bb7164a4cd24a7d64b05ca4cd45da4941881e228462248ff823213e4216472b8ade1cacb72482189ae4d8a3fac3bb26b60f022fdc3d72e2114ae2dc8c28893706b49ab42d391ae0b4a23cc49b00c90d0e05687f52f9d0a2e0a1813b304a0d0c23c85070ade1ca469394fb00960b4c1458e9c85a7349ca7d804b0b7e141c169801f0bf65a8a23cc40f185211e45e9852b129e2702295c40f11420de49b387cd09c613640338c1b2fe230da23cc941304a05a423c88d3034a1fdcba78b1503ee2ec45ac8b8288f327042b1837902260f5c6c78479281a2ec4940840125f6035459b8a49104111e63dc925f02ea02b459b8b46868760942e58c45129630bc3948d270b7204041698bd7079a4a9c3e0925f25c2207c23c812511a606940858cf1163221a474c92e5176a26fc91783e505ee10941a1820d1ad911e661785b91a4e040495387c5257a1f0497094fb00961ca42df856f0a0e271ca45852b01ea2ed439c87512c6a11e422842d39a4e1ca42df85070b9605a43b182d30ef61ddc1ef868d116e11222fdc125034a21a42e581690ec625ecba785ab0bf6127a472c125034a4f0a295c3e70a551256b7895ad1b410b9e26681188517234c0d28cf105150b4e3b197ca8517172c20784051376588c24a8f85121e23fc0f288e482770a2c90f82d302762b4457189ca85a70a2c2ea97570bae0a2c09d840f05a631444e588ad187e12ec612420982d206b42ea85c70b7a1d8c92e85d90a6e14fca4495d110d2583c05280d70d1a5a04104428b82760a2c2db840f189e2f6c2ab8109254e1f1492f884f10c6147c2e8843b09aa0b9c5688ae3139622b4a3d9395165a3092173c13b05162f6c5c78c4f07d22c445dc8131081e16dc08492a724be218c9a985570ba25c5c17389cb034a21a4a3d80cf0fe75d4403242e787d2155c2db8109254e1f14427851f0876497c43185d102c204ec1bc94ad0f0211b416e8c2528762c7a145c2e7139e155c4dc813b0b6e103c568810907ae056c1f893bf112e4d4c3e287c724be1c7442787f3103e218c59488ad0a3e17445a980ad094a0b64be7832705150b9e1eb813b05ce28144088bb8940b0b9c4bd813b081e273c9a98109140a2d4c594947b2c0d281609d840f06ca273c4dc83ed05b251ec7d042e782760424287840f1396044c1738bb92502100497d80dd019e03544108a0507be51ec7a74a0582762d4c0568c3485cf04ec4e7810905cd273e09d8c4e937304ec5c749718b324b0a4a4c43d1841)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b2a0b3d64f1595032e09d849b2e8e2434053849b029e04dc1c280cb0d6e04c409d838707ae24545eb894b129a0584a53819f0b7e059c0eb8b070412307c21381ef019e053c24d83cb027507be09888690d6e066c2d381652b3e2d8ca39873b053257a438081ef046d075e984893e82cf053c09b80a709360e1406583d702762f5c0b094a7033e16fc283894d1296245496b86b70b960e1c17d8425160e082460f86bd02ce063406e80cf237a163a0b3c385093604c48d081a302ce019461e81d70f8220fc1ef41d7829e126c0eb44258a0a24fa17dc49b029e04dc053838501960f5c09d8bd702c2529c0cf85bf0a0e25344a5891525ae1adc2e58387032a063c17d842505ba24fc5838c1f041246f429983cb8886210492f9773079514ce35b84f908c223dc66f92f488871af461e83dfa59630ba104c14f027615a41c387070c92197c33583cb169e16e43bb92f925fa1c743e2853304110bee40f925f0936053c5eb81d7a5f216e461740cb8d6e04c41ef8763080205a497d92812cfa0efc1e082fd05f6110c127867901ba03540659439004607440eb86030e7a1d2c1b08cd50e111f4eaa380ea8e0b086c7b9438582761e1c1c2849b17690e161c283e7029e047c09d8569232d0e1609d8787029e0e1c09b849b014e103c9a98bd7176a2ca4bd1871d0b7e46b40cf414f921a053a1b8c3e51fe50d1e2b888428307367c872846d21c505e61168708829f0f5c24d813b2e8e126c3e98371093621cc1a387d302f2593c5c4894d1296056c094814f0276103c2b885bf10860dec080810b070a0b645a686b72f462c1c2048c1f2c62239c0f795e91cca0f2c0c184a9187a13e489e43858936103c21290d321aa207c204925f07be0e840ba8b4d0866381a0bcc49b163204ec1c2849b129a252c0ad8b892c9e0b749e684250186207c61e925f0f0a31340bc8371927631120bcc13b014e1c1408081790b720f2a0e9c1d303690d1e3e9814f093604ec0538bb52812592c1b8881d068e0bd42079353122a102c16c8b4d0d6e586c1ef8d888ff302149cd47d38936053c56546c1af4606d233cc119019e144c8a2450585ba43520a7c90d029d0f660f5881b0d810e8ea698e76829f126c09d9747029e21cc09d837b09360e8c96b8bd7171204ecbe7881f24be14141e543a382d2126c5c482d907b204942e581a512f6494c4348ca11f3a0e841d18f970ee21dd43fc4187a7ae0aa20a7c90d10e6053c0c343cd8b6e04ec2ad837b0fa5053e408849b17122f5c96b814e8397582c33c414f82c20f3424d812502760deca538c450ae216fc0d288c5127e0f2c16e85b90f02040498a91ff029d061e43981cb027604940d2886909360f5c0c38b93121624240b094a71b422ec20c3c1a50936061a225c44b10664b2a0c3c40f080a2f5c96b81868397126c09d8b4d2e8e04ec24d8bb506e25e8c1ef85bf188a0f5c544880d0152072ca1c4a8982760f5c9f14873921a126c4e347d38e3e597a3a5d51d06c114ae2db852a8937126c053874b12761fc4297819e8e9704ec3c285bd263e1d2c09d849b014e067c38f855b299e2a7c2eb8bd88e9704ec24d80a7033e156c2db81090e3e0f5c1bd944505ea20340e5811327c63cfc7a483df0ee206d414193e6841321cc3a541838306030c10487d28937126c2dd931e830f0bdc0c34a5385b25db2463c83b0961126e09d878509360f5c52981031f4604ec2b48387159e0f2c0ad88c694a73e8c09d8785139129262b585bb25565a0c90a861d046d23368e288cc946309f45aa497d8c665df2422c5a1108901e6207807887730ee44be4a1584fa4f724e2c2152db52706149981e937300ac8c249558e6a49e24a9c5b72605250601692fe9277599c09d4913800a28c2487c047267513c627892c68143166c050490d8f0e04ea053c741014d23f6394970291c75cfcb6948cd9a12095a452c54b2d65227615a976a908b1654bc8429fa9ae0a7a40cc60d2a4514a69fe877888ef18bc9b9433589720b34a3f4209908a208209dc13b014e0cd4104819f0aee4974104813b014e0cd40d9819e868f04841a3919c84130cd499b8501066a4d5c0d9833526ae06b410480a72e2e14a2104c335266e0cd490f8477081e029c4c98335041213f45dc8ad1233a1f4495e8818903b056c48748199396309408e81030ace04fa296c10b2b2111de19a80a7027616f423b931f033d11de1eb833508ee14b47d18529814e2e3c05389cb0a5220641708379014e109440e9183289a2b4240cc0a7186256a4566452d814e30d40538b8f08ee272c19a80a706f2040c2968c5105c222741f48818913b16e419a80a70f022066beb8bda8a5b175c19a452987e22b4223bd21f066b27042968335103204940d288690ae2029c23b89b91276042c03281190a52244c6d0452990320cd40d28125137221a42b8893b0216019408c8529014e0cd447e8da08a53029c19a88190a5215c449d8477034a04944dc88690216019408c9717274a029c49d81010b66305c48689c511c5206623b80a717b6029c23b9717128e14a456e891517722b448c9836505ee4cd43e787d110324b0450a452d8276029c4664529814e04ec62483350a5206940948869014e103cad8889d1b4114a623b80a717b6029c23b8941066a5c5c4a385710b6626e42078a49171e25544a98529187e) (ReplayFast.packedGroup 6 0xdbe20d836e91db23b45c54647a4c64aec3ac853b0c8d12e625c80d50b812bb62ba875895c70004a758ac715c612e406a82b114112b8e38580e301ae0ac42188a5913fd2b76113820d20dd2b361058db69593088c83142eb9b2237246c382ab05d61ffc3fd87e524165d62562cdc91b6e361c64e8dae93fb105c15b923a93f727ec6e28223226927ee11382251b6d25366c88dc716a2355a2e0cebf226e488c84e42b18b820ac41578ecc918f42b48b092231d9121c685682b122c5000600088c710e1000646390010002367c10e90d2929709dc8b049178416408a463cac70002379c463894b2072245c7ef94dd206e53b481980e10e16253481a4917918e252c0008917206e0894811494b958e00046f3821b0406252c837907129da41ac070870b20da25362528a4c9297000410b821b226a245e00082012a79231e00088c71afa088c81148c78002086410b8db689034fc410c82031b0d000624080011b3e21c66f3885b81be3e723f1c0e11b3d00062408de700021f6c06f8f7304ee3f1a000c7e30e162b1c2408de70002216c6be40018fc600043858ac71bce216e06f84b98862296451a40018fc62b1c2408dc31b8e372442d8d57057a12e417687ff0ff647cc3d98d850002000c062485b8902379c06a8d6e908354dc76247e38902379c07180e11add1f6e6be82771b8d1f5e15b82bd1d5d1b0e34287da8903019cacd84810fae06d43f191910d86439480090e921d6439c238802b0c26210443887a5105e01c44be8053118e3ada361d19100ce245c4a59039206e40d434286070c5e11c4a9c886b076e216c20b897d118e3aa415e84b90d85252e033802b04ee456c8b084710c1a54e4417887112fa1e946418a0f118f08f48d547e38fc6379a416c46708a1207e23788c68faf120412e87d7200243a487593c523e91f5e56384810e0e019c11e89ee8903566c6f380990fae1c2c240881f105a439487490eb0db2252a416cde70fae120440f81b50e162b1c41689169277456c81c802b00e2119c23682c922a920b615b8a08903f379c12e882d21ca4004874881f21d520b602a8ac7127645948ae903b0056249c3ee882d0f4a2504038915708ce0b2249dc417056e0edc3fd82ec8903379c3eb870b2b36026424090e5200243a487586d9127609744a5c0bf149a011c49fc4a521c524ee87590e5103f1b648fa44819bce1f5c385959b01322b1c240881f017e011c4fe481f836a282406a82d9086228d2240cac704ba24ec4fd848122ca252c81d448184ba2b1c6f387d70e16566c4a6893f12960b248ad8ecb0902207a4a6cea9057a28224a5cac71bce566c015893f0c26249c16487dd08ce1e94641894b1d7d24ee12e8ac7129a459481d8613005624ea4a6c25d1299295e06a8f82929b2b1c6f387d70e16295c8fa894d226d295e811894d884628d43ecc0d50861091648782450fb1245e8b2827720751f5e4a687d70fc72a243ecca9d036a09dc48b47d7921e0974122900121d600ac9ed87d7076e54dc06b8eb6848b097452b86f104ba295c06b87d91d9a40ec15a82ed005609149ed47d9882e1f8c1db87d90ff6249c6728ea894af459481c84170056478c9ed494d929a243c06b8a8913fb2b1cacd809914ae40cc81d8ea9204600b4562497d93fa3f7a4a6c25d01ae253482a907120e61b6c4fd494dab36245c487893f21c643a487586d712f924fe563894d127e3afc4e791bf061a3aea563c6f10dca4592562c053057a108c17887ff0f4601b409c92491de92a760718fc69513038c7ce4a57836a09dc89b832524923d4a507ceb704ee3b2a4fed05504ee41c24fdd0551fbe41c48398eaf124e091467249cf9d8a3adc7668ec30376091462e497d81c63a7c49f8f9c929b00ac8aa913121c6184c4a5c423269124fe0dd87d90ffa185c0158ce512774d242119138921b22143b1816c9217498c70249098c6a3b421c7c6f3056a5424176838f2a0d23de2f081ea91cf11f490a489b8df2226a463c02d0c16320ca2b953890e712946e9481b882e206c4be48418daa333a058c08f016120f601984a7271202e2058c46b094e182c05848338c0e12acbc9482b8c464e0240fc4b914ad0fce2ae974087db2fb45fe843d17c50f9e1f983ed13fa0f9c4fd43f3944227fc1f98a10903b28e43c0ca0d07d228a21f6c3e907da283a34cc6992e791afe5338a0d0d7e296a3a5ca51087a291239dc5792599163e34891c70b0748fc12d4533a38e20aa282cde91c1e1444709449b9db23b4c13b8ee6888700dc77344279ea609dc13e82651dea5c04a758f16884b09d4be143df99562d821ebc30d1c890f3646387c6879740e4186911a873703e49d5438797ca10f45f74385a07639ec13490b085f701bc93f41a1a9ea0682104d25726b9075e0b0966e818f0f94063414f8e52044a09dc00903a22b12065c40516de2e945e183f32231029e48680a709360604b2781d6818f1cf4b2e40a7921a126c5c480a7019606d416c813b029e0e1c24d92d717ae040c3c085830411029e24d8b89019606d416c876302760f5c0a78569070e04dc24d80a72e8e2b2c08185cb02d20bec5da840125f64a0406780c701ba0354a3e83c1078a0bd41e6819f0a0e16fc4e742fba81a0fb45e4420987d20e6a0b3cfc905863e32065c90d0936032c0b381d78276053c2b4849b107a)) (q (ReplayFast.packedGroup 6 0x8846db462d926e2c122fcce7b1c5a0b0c71b40b9805e456c05c8e78877b40ec75482cf20610c26318860d0ca251bca89416783ee07e4009957c825b059c7c140b9894e4552017d65b095212947394001800200bc05c812d0b7a1df43af877921d20dbc1848629077a439c3748a4d267a290490a90e3094a11bc25590e51b3e038472443bd877a344a184c001017216f43be876316a50afe3af92711a2504b605c8309000200bc05c85bd0efa1d7c874836f0e0249c468990e5086a24fc45940b9817200bc874812d21ce1ba4533412d8172000435486352496566c26380b9000218d4925959b054e011436485f9005e41fc36686a91a02340c1b78675045a41543bc87290e9e1d349da90e314025fec15f84c901aa4eb406790e10aa610c4096840a888f06e47ce40b98d5200bc874800111821de448090e70e1e1e3c22389f12c8258048d180b91c9200fc87188331d6d111e000802f0d5223043c790e91202439c30387790e521c9c3698741040227cc72482a716aa18b43288b0710da484441490e30e96111a4f9c2010c0e2c7c90b907f04ba469443c886f0cae19442338631276a4154871822b08de367a3c7c90121ce1de4394959b16aa190482a94dd0f1d240631a867116aa2452419cd9f011e20ca354c02f21d2000448086a913e51bbe5db94df14391aa65068a670dd21bbc87390e50c6a1aa4262924b141527ce000802f1202566c8748a6713e6492a505c22d2ff5081e1038d9e93e718d43f1c6e921cd1f7eb2087788f1f1b4c874959b1bce40048f395770c26097487181bb0fbe1e6c42f86ab0d4612942f090e50e02439c329846f0fc502e6a8e80db20aa08546cf402f805e2b8c53380b9005e0c26280870e817300bc5718a67005e1de4000870f12021d04394878f122a0a2442384f9141a58b4a9680b92c82580401f89f105ba2b7451a8309145902e6017870f09f22b8c0008de7043602e4b5e80d7166d24565ac87788f1f0a24100836f0ef2240439380010e521d04017870f15c61c744608a0d160e13e4b16878f0d2e54b495d93b1114e2c7c48a82d913e6036c0728b3093e700bc387800112021de450684f90e3a1d043948201160e58b43c7952d047524560898a2d11222c92453cde701c208da3c7c4d515c60a9c07080d7118e1e3c494846f114e28fcb6f8a3c922358044f98a9092030a2425c48bb95c6231c3a485c0803b1df43e18b4f003a096a25cca3907b329943c38a6886df070c0e3959a805f000431a959f005e0dbc1ec84c72b362d4c5aa89110ef21c8c9388635038e1a5c45d8b5487b3080401780010c6a492cacd82a7045a12e42118a3907b210c225cc2a709721bc489b43d9968a038c5738a0886df00bc3bc80010c6a467c36684f315ce299a017c0010c6a00bc1b783d9098f18d44979731054e00445aa43d98002566c4608b5486df0a2493886350cfa4c341b789f105ba28e21b7ca0b13fe1e1c503402f8ce20a2493880010c6a00bcacd82a7038608b41b785bd25d21df45a28901169d0dbe51c8915168a2962017c67100021c0414486350ef2567c34b952b0da20f641188b1f01d631a463f809f019e131c3b181d11e2a28e4017840b06dd0f660008b070ce21c041448de716a6479c16487631f2a28e421183d9226e44c4252913296b3566c548978096ab071c34b878a96a7566c34b8a18969b18d49254b478026002c0454583814a06442c14b45963e0354473421b8436080c107903684373f7c10d906e968324545b74b3ba0da12948354b399d5e080c7544ae78de21bec8ad46a98c3e1aa2571c6f10dee458205cc1b52b362b8c573952d18fe182c4be90b901712cde12e8b319f8a3e0c8ea8e9e965f454c76291d520d52cb62719150963f0a3c8f34ae7a06609dc8aa4ae3929640da527c74923b928d673b820f1c59283e3208cac91cf239c75982ab1d5d239e1578ae68f1f355c1578d908c6718d430f867c86a3549c34b91c706a102e65078ea8800300043c790e921d61b5c533400180021e3c05c90e90e161c1c33888e721c6196c0e186331c920a9c25588b30ef21e2cb3d9731241a093c059800d23f118ce00080b90e0e19c449740b98f1e0004385870711ce438c87480b90c650f661ec8a4e817302e4383892f000102e600087070e161e3c8748673242a438c05c843101c618ce72484ab14a102e63c780010e0e19cc38590e90a02485487180b91c9212ac5278a2d07b31e1c52540b99472038c52c40b58c660f62001c0b5000602e23d8ce7b056e38b23c7c78f0e0e2c7a3c7c0012cea1e3a3d6cbef17fe2f949ca8c048f1f00045718ac7146a1eb452691a3158e27bc3c7822315e91eb614480010e1613fc90a84f9146a192457187ad0ef21ca438e878f084628ba3d6c0010c3e19f431d8a3908461eb23c7ce6307fa36dc89c91372b9e44c401380b90c221ec43cd878e964b3d4c6fb84ab1e9928d651a8673163f2b1c5334a35946a2b1c1448a66962b1f5c83982b51d9928d65718001045a48543d68423158e2c5451a47ad8f5a36da58ac4230e16197c27c88ff0002187c32481c30ef22d3c3be871d0b7e28be5168a2b145e01d448947ad9cc60ff489c95cf20c6009c20b87ad01712c4683a906b0a223c22587d21108fa4cda57acd4b0613371c2558dc0854f0a9c1844af1af5a352a20dc53b09a5) (q (ReplayFast.packedGroup 6 0x405389210ef21ca45aa878b17fe1a0c1c390e31036455a099c36f000e079c0998243158e1f8c11886630cda566c34b8ee90bfa2d52121c133016e034c06f885b1d3e0ad446d41338266145c06b890f0002029ca75815f16dd07f677485fd0f1504ce0f38007016e08ec11994eb03fa035c09941fd8002029c5f78a0b0cea0b245f284e322a20e1ca7d8bfe83cf02dc9a9413382be236a05bc001000e080436980b7054e379c58381330e8219c47db8707242a079c07280db1f3a09140fe91611d962a648aa41fd84fa2cc20f3c0a717120a3c0f380dd18fe097417987ff10de47ec3d181fd16b251d412191530c62181c3284243ae163f120fecdc51b8218c43058650826702dc6f386d30002029c0038201026608c438780e501b611fc0fe82451662029c1fe827d015a090c8b04133800e04cc11d41e7851e029c2c68b2f05e600cc3ff87fd0f461eac0f38b5908de4584b908ec883cf079c6e2458d95e209f405691611d96455415a93a8851f39dc73c8d4b170639ca099c0b71bce001c58382a70da60004053836f04024854147870109f223fc05285c10d8603742ee8605036a0bcc3ff87e50b1a04ca302c27d0c0a45941db82b7290d17763d887af0bb91b0e00380b7160e379c90a828f0e0223fc2e082a709f202943698001014e0dbc1008b1505e21ffc3f28605036a04ce36982010ef2567c0998cf51e2a4c8c5628055082e184625291648c0b1774578827d082e45922eecd4b082e39ea2e0c001014e43a472490e309562fca147cb071bce485400080a701722fca122ce771cf23794a6986072171090e3a48bf083fb43a486990e71c92293c87140b78da60004053800704022c1c0fe825d048a0a3c90a80b70e1e035c070815f1712231c12181e7a3aa355a05bc007160e07f41229215051e09743698001014e080433882310d861c040f380d51f3a0bcc3ff87fd0fca47ec43b80b71f8e015436985c1055612922e0d0a9128242aa252d52f03d502de6e38d911b8202dc3438611094a1a920f3c1fd048a0a3c00386710d861c041188b07242a09743698001014e0dbc100815f0a261de4099877d0b7e4c8c3ed85c105e61ffc3fd87e52416253402a81eb03ce17742f0833d0c0a446a3edd0e91b3e3adc83f90e521c6220c41389408d871c2c06b838f82be2d02122c0070fb607f412e8007160e1b4c00080a704020b2412280d301ae0a3417987ff23e647ec3d1835b00aa24ec4939035128240ca122c1fd000e2c1c164959b017a02ec12e86d30002029c1b782010a26091404180e101be1c2c34b885b05e61ffc8f9865f040204cc97a81132eb64f6c7b94245960e0b243698001014e08041228701051a0bcc3ff91f30f460d6c02a893b124e3aa481a9033094a0e3a1adc8df1af90a3687490011b3e4394871846d10e50916385828d048a371c3618d7c851b40041ad8d9e83fb07f4003828d0fb7229c387428dab360a3404c836f000e5f748f39473036a08043ed824515121c2a121c243118d28ee11d8006921f08cc00346c38c261b4c380890f1b92370436181ba8fb71f6c6cf49c5a46e1544686491788de5b1cb84491594ce029c6054901859a5f9a473c02b2aba249a46fc1bb1b81236e50480a716d9235636d89fc91270ad491d85e2800f245c5bf800711aa00043f186e9962e029c4808b00800f2dfc00389170dd21f8c59b46e9890e246428bcae7147643a20afc8e72ff505760728430800f245c46a86e916fe2b8c3f18b1711be236c00087790e52245438e8b130e6e042468689790226224c7848d631ea23d4c28b939302be057402a89c5004e001a571c9190fc72b8c3f190e896ff1ba446a891716fe1af400082890ef21ca438780a715fa211c27c810915ee2be4be38afa971343a46cf90e721c62e0e303846f005a20ba121d23b04851ba646a89170e0e1ba458e4b37922e246246ac917166e23545c18635122b0dbc3bc87230e4e245434b8b4516a92e0e00080a7158e2c0458b89018ef21ca438e8b13086204242ab81ab14fa056c53745178ef21ca438e85171625235648b8b3717060a2400080a711aa24025c1cb370cde192448b8001014e1c2c27c828915ee2be457d87790e521c7403a8afc966f245c5bf8919158e18d4a654ac7958e2cdc8744b7f922e2de2122cde7048a1c2a1add0e90c2643ac38580d7017e3adc12e835b2a6d2de6144862c96c74d2481a4b6181be3f1a5adcb5b20012d76691820f041a371259bc6d721d52b3606f8f82959341545648d86922f245c5668b371b0e415483182252cea41ba59bcacd15924152566c917166e0846108820d159908466cf821121a5245e48b90551fbe085c831491796b6245c8004b5b840a080c86942078902081c8004b5980aa5c9a5a2cee911c12cde01f96010ef129361089136947f04245924a3d941a029c5b74a35807e5802505cc05014e298a28bc9ef162e04242db855702ea46cc28b4a0193e2029c58249f38a223d522e1c5792f4e49f42e149a980c248f249fc61f0f211ba637491610dae458a374c6dd0dd2459249bd06d21560b0c8ae486da5325f02419c83310d922ce419915310db11c46e0483388d611b46e246a9843e404c1878ef4843f0c341928f36826749c4099421d843a40dc6be822920450876354821d043e37123c7cf9f00f20df44d446a9a26a) (ReplayFast.packedGroup 6 0x18a167c429051902566f3828d002e001c1678095022b54c42184095802e001cacd96e9051a379c16788ed0ef21c7400081c50c76467c11784310852035407181b103560f944d69649222216fc6199577000a22d404a93f9275e04540848ac2812b506404a42cf92320b3c1adc7b504390a3600b800706b62b1c3f18389045a0a321c4c00706b62b1c00b96e92b350dbe071819a86b7005c00080a7180a001c9a987790e521c745ff8109283a21543e593bf15560d6cb5382a72dd20dbc100822d0456234c4d381132dbe3c947a98f551ac637dc7a88427095211c423b436f8002005c0538c0526a61de43948bff02121c74a0e88550f960d6cb53967b23462c94619435bad4e379a19ec009007e546c0fe42b185622b6a146c4c726a507f64fd90e721a608a46cf40178512005a0f7d51d03fa03aa0e0c3df14ee340203acd9f1d6e434c87190e70e9216a200bc0170e1e001c03a84f92a5a0a9c07180d7108e566c90a8045038208ac32086d10d2617dc2f3811904021b4c0e287792b3e1df42df872f0e8204d4146932903de111c4638fc11ade16a474f428d83fe005403081991d4206742d687991f7d07060038075002e1c3c0e081fd054d070600b870f000e01d40e081fd89f254b20e0c00700ea005c38786412b36011427c86d10bce077a00bc0750da61c0400b86710ce619ac003822d2b362d4c1c58de723ce097434b822f0402190400080a7038a54b445c877903fa444430187152c5e1654388828d2a2a07fc19d95e905e603cc3ff91f3100a0d6c0e09013124e446a00bc0750e02001ca8e8017121203aa00bc0750e02001c32081c5067a54b4a8d9515002e1654888433d925e566a03ac70b09fe13e447f80070e0e18ec3248001014e07145f9877922221c742df8bfb17d201d460143359c3e4ef2031c63b2a36018c4d442cf8c76532a166c2cf171909160dc8fc683db47f43ac41ebaa360024b9840b9a65202d675881fe803b036c3874007800e080400080a7003a41c482a86f101721d0405a81eb20de08d40f68e2d04fa09120f6c7b5047507ae05a80070862007483890550de2000405381ed059a03540f542cd800e007405a81ed016f54a421840b581721d0400e907120aa1bc400080a7000e080405a8de71c5a09f405b906f048b0bcc3038244816f007405a8e2d1bce02e483890550de2000405380070ce219d405b8bee816b00745668a3b0172007483890550de200040538007016a00ec070867117de4dec59d41eb840207aa05cc01d20e241543788001014e001c10080b91bce38b413e81ed20de181c831874905e609163ff87fd10de21dc32b865108ce02dca8341eda0e24154716827d1bce1bc400080a704020bcc3fe887708fe4c2c25580b720da11f483540b983da1ed405c41ed803a02e483890550de200040538007040208cc21880d503d753ac82a905104ca3abc0af93df16a102e600e90710002029c00380b903d6379c7169353046241bc8318749160e02dc5f841eba6a602e40f580e10e1d07ae05c803b003a41c482a86f10002029c0038201046219ac3398fdf12fa184c9a48451007241aa05cc0070476007483890550de200040538007040202d46f38e2d26a609f433982f30ffa21dc23f80b78956485483540b5800e00741198a57003a41c482a86f1000e0804757922329d6414200ec1eb1bce02dc003801d046210c4072870f0fc610a404383e5035602e200ec00703d6379c00e80b7086206acae2823b016a037421485170cea0f9405cc1b10002485405c89b51856185455d40b5803a001c11d86632b8a07ac15380010402091456381ed01690916331924a83db029c19a40b5854e43a46cf8eb7016a492c87540b580aa0b3434280b4803b07ac6f380b70002029c0038201003a08c4aa580870fc610c421480e503da1c3c122833d056a3b247658ebf1d8e18c43a486071bae28c219ed21501722dda00ec007003a08ea017c5bf0efa0afc34c401d83d60a9c19e8b4d000e02dc0f58de708620cf41c480dd082e145c1538001014e0dbc10085dd0c0a0bcc3fe8877003a371c4fe9164803b06d40e8861f08fe00bc90a94e7076a19943b0801c88ff1a9c2ef86aa882f145c8748e4921ca12a461943b5a9ce1df21c4c33d03d6001c15380eb076a2b1c00381eb054e0cf407583b50002029c1008389066b177458a860505e21ffc3f2833500ae227430843899d6e0e2487543b58c6a476c27991c887130b34476433d851202da19acecb1aae235476642bf8b7e1f0a0f6c20121d2434c8738eb703da1d243038057120243aa0f6c2a7040243a486990e71d6e18c43a4860700ae194443583b703da0cec19e90c52e0e0ebc00c8300851f097419941eb816e1ed4003823b016e0e2405b8007121e10c406a861f008a145c00080a706de0804a75815f242e09740f590e921ca41fc3ed8eb70d0e10d422a833503fa43aa0f5c2f30ffe1fec3f2920b129a01540f584a50bc242bca8f8eca83fb16fc15f877c83cf0adc3d78416826704e47a940b78002001c05b81331bce4d4c0f382310fc61de40538bef0e522ffc9088109164a020c08941e7816e04cc9a982a706de001c0f38ac70fc61a5c31a866d03f9090e2d583b501461b3a0f3c0b702664d4c003823b0002029c5f78de7054e0dbc3318675242a02e457a8503096e)))) (q (q (ReplayFast.packedGroup 6 0x164450b828c857f084400086192412024a108c2b7016e024c10880010d22071c30c8703085a196c301866f0ce20afc9318b4f12aa166400086b70d22071c711880f08fa03640dc81a3075e2d1c12c42b7816e000404981c70d3e4d4c45c86b729da06d415b865f0ce6260c6a8808300fe0b3c25c8593014e067c7398e6317e60fb421e89910e8a2f9a167d35300021adc3ce42b780024d4c35b81b5016e18b42408593040f392471682031c3902de11983b5056e081c05b800101261a440e393f70836000430c8431036203744d692bb11fa001416787550a7612145098502859f000430c89ad11fa135438e81130d260b3c08489f08d272c5cb6f89788cd3186490445fd9976340413a8c728837164458b80f101d606c40d580c112f227bc537815b26ba1f3c92f93bf1ae604046938b12882f17f447843b5840e08cc50042cf9eaa1b9479242b780021adc04980010e061a449fb91e901d5084633780010e0619c40e388ef040a2be41da966115fa4f9457b40b7816e081c1199738816f0a2410382330c5902ae1678416812702dc0008093007e02ac31281c30422581435887532532191c21c94fd0231084605b96750125076e2c88a0913165484543412d86d201b2049c211047602ac0498211040204b42078001016e18940e186750cc610c40d881db04ba1ac490a8e9d000a044c15b850301ba0bae4d68b4f24c64aec3bd87550b2a106a15bc42d0b22498c93b8b1105d627f433441db842202dc0498201025a103c00081b50d260adc0ed905521d6367c72490d3004e54d402a87e70f4a01b409c962b1e491a4e04980ab016e10c40d88675000218940e180a90fb2038c0af89ad0b2228244c588fd17022dc44bb8b768cd3455c4f991688423000405b8625012604b405581c3042210c421481b103560f9430380dd0c2b057c5744607885a164447e8cee88ef1cd45a292ba825b000405b80ab2b8a04b20f6c03f03d9024e0558001016e18940e1809308ee00fc2ef87530e4650ac35886470be623c22eec03f28265cda23bc093048e08ec500424796ba091c82a438f815a1772096c6b7293d024e23b809301ba04b451e4093816e02ac049838f0c0e19d433180010d6218940e1842d0b224aec9318b4f0eaa1dec29d85950996282c60889371479181e05b96750c290e3e23b80b7036a181c1c74665a1c6129c872461584222802049c0ab000202dc36986710d6e1c0c93681b52ac2084410283b5012643922f0c0a70f1229921c7c2b7147902ae055838f26a6552c2f04417a1d61b7487342cf8dca1bdc8b1424796ba18520edc0930dca42c41318e7a81570e3c9a985e1081e1f6416782110862037420b85dd01260bcc05582eb0ffe1f940ed9073055642c2055d353081e177404982f114ce0bac3ff87fb0fca482c61981db015641cc858824700aa23da167c38f059e554230acadd1b0d0e3e144838e849737dc73985111cf9076e62c81da81270adc17887ff0fca024c131824a8423084456445df8d6e04d21c7c0b700020e3c2ef82010c22185411885f981b61c3215bc2cf0bf2098c15b46158d6e06d436984b90b26029c2eece490bba38b2308c6b70c0f01148e645df80021adc0da862524da0774316803f0b263924716820d1a95164e25c80a70b1b02b45f944178b26163205bc4170bbe02dcad3460581c21c322f0c15f2aa10ade82882b72161177ead3841708ee034c11945c197c6135c5fb45a98d6e11940da45918b22164e37186fb21d51646872858d8dca4572294c6710469131e3918528882f131cad3841715d1145e35b80008827188420944f3a06e39dc13490ac898f569c2408206894b514c4e5448181be11f6baf8f7288ef057c51e442796b6415220bc15f01aa04b21dac62d040a19bc57f8af909c62bda167d05520fe0b0c87542bf8cb65d2c9b2428da1ca19a4836421b84364154a6e90e6840f081c2409054840b029c4f84115a4c64d9204acc2d16dd018e58e8789163100be839903b040a44e200bc61f000f018cab54001800e005c04a8001158e1f8c28b822d0c3e1e44279892f26420a9a000c095051a005c0008007005e0454b7482bf040208b43a9843103620b3c3a08729000a044c0848f511ea63c946fb8f550d0a181c13e862f16420d5e9b886a2859f0254a758114857f005c0178001059e1ba208ac02f012a0a340008007054e0454100822d04561d4c21881b101aa038c4368729000a044c909810900ea3c5c7a992231d25045604a87df054d00be04a828d002e000400381c50ef218a408a96e906ae10c421488ed036206ac15f840d03e20e242df802f0efa26b45a74389800a044ca3281092e7a3d5474982bd1e490afe1468095002e0454a7584310362000415f8005242230cc0898a3e86af005c48c82cf800e02543bc833d2c01045604a80170ef218a4acf828d000e071415380452c820804116822b0862035447691450562190436686c92a762d3c24c93691e2a0ed4619800500ea24a445d8948812b005c003959b012a5ba45634095812a379cacd828d002e001cb7482cf086210a408a80d501be038c8a286750c7607143bc878b22221d3c3a6869b0b22164c267929b025e01849d742cf800e005c04a8de7051a000437482cf06ae087402d803b23fa2c9ca9f4357aad60d5c1aa83fb1956070450c85370bce) (q (ReplayFast.packedGroup 6 0x14fc1d9824d0046044c07f4033800200bc8a284370066554415886910852016412a82570026508c0ff42b9857243ac16690e085730af415c914e80b300040179145086e00ccaa8838f05621a440e28429086246fc0d583890c7619140f881f3015608f42068313010e01fc0728763076609343b784d10046127c02c850d1a5e16aa1c4c001005e451421b80332aa20ac421491bf08621ae41c78691260a07145a786031aa200141f6859101d6299c189805b03fe0fec1c443ed9aa2142c000802f228a10dcaa882b1237e1a44072823d0cee59241f68a6706261dbc2c18113021232521f6c50b005e46fc000869106261dbc2c18d350dca340a1c7cfd5056100ce000802f228a10dc01985ef0d221ac41f695a680670004209802f038a451447e8005086206ac2149305086e4aecad0941b0066569c35d91bf038a104c95d81ab02b217c431d864503e25a6c4718759081a1dbc07285370a7213440c84159a576498c23b4033a28a071420992bb11fa0014214840f086e080411680ab0ea60c043ac871d0ede07c429b8539081a0e3c91382b70b5a0ac40ac8a09006629f21c7c25d05220e3c1588a08886f07143458641221647ac3014427a6a60fb4ad3841324110fb60e289ad098e1894116822b0c0603ac34792cf09224a64ae6438f822604247aa8f171e4a54cc7494301a4c61d4a11ac03f0129077606a85a8812b1adcb02405f9f863f147da86f50e92245202ccc11183a30ac26b8c38806704240838956805f00cc017843700be0164000823b046a1d4c041808700fe1ca4b82809508ea2e340af80d914b2077204ac033005e000421b8059047608d403f970501b603940af809514b22db2017c05f00b210dc0008413005e1a2c9c883ed086208ec072809325761d642b78005046a11d403f81ab036210a41f280332e0a057c5c2898b14122a1c2d79710859f03ec180424783ba086e0538a6683bb22443d6415da4c6250a031c8f1273d017e02c8033000200bc9a9805f066e0fb202fc0330002017caa88fd502bd017e21b823500b300cc000802f0d16109c031805f066e057402c81ed0e6e1b220aec001005e00cc213806302ba017c19b862503861a2c123961323460044a7d92bb000a3434262800108ea077458b8b0d12f2519c584405f82ba018c2138741006600bc00083370436017cad38c7f2a4e097436684c52df6132423a82cf0af212ca167cb0d16262c24b30843d059d017e069800101ae035423a88dd1f8a077402f8b091b1620cc7e14243a2b2370c237915083bb1a2c2bc8c132f4e18fc21c415d805e0004500815d0c4a090c123803f03ba0a442ee4243866e00020aeca01066e086a031c001071e018ca74861480c700cc1c78a01086e018c033824302ba11d40768b17036206ac4bc89ef14de158c08191d684870e3c3da8a0080c7109c000841300660e3c5008427086e0004017868b00c6569c075953b0d9a1b24261863d08521d4c3ac87690ede14dc12143b5962e29bc586897913de16c42b185d1020629ca031c033071e000423e825d086e018c14b848101c60ed47e286f71f3912060af847515c911f6019802f1aca000223ac4750df61bd4873438f886e0e3c0004477969e1c6c8cd4475a1ca1bdc8ac443988ee1d443918b4524c510de0008337005d109e000802f29b600ccb9c838f843618941c743ed8862036411d43b59f8a3a7c7ce88931f050e3e10d8247007e077a184c2631ce90bae85682631ced00ce14480010d6e00ca167ce7320d640cc184915280670004017803318fe0bac16780d32b4d0bae01780010dfa06d40198c7f05d608eca4f42eb8dfa091c37f868b2b4e538c23482370c5a170c415883316150b9e3328e48857f22b421e88d107d900ce0008033057e0b3e01f85de857f0004019802f0dfe504c0754033800200bc37e82350065081e0959750816f097c8544093886e10e41734033805e000437e86d30d6e00cc0da821b27ee559c2fe94e1056e27c43b780a7106a2be405682068067000401786fd04361852017c001012600bc05b8fd4805f00bc11a8032856f1a444864033805e086c01780ab016e5ce40008093038e1a444708413006502de0008093016e0a44146c625243a215a108d0e304ea40ca103ce491c5a12246f240b7805e08d4144802f04361c3400086b7036a1b4c04981c70c5a23bc27c84ff27ee27c4053852b016e2be457f8af715fa2bec03380ad0abe11d205bc0a7071e2be2019c6470ea500be0498001005e5d841488fd50e0653acb0e80ea805f084405b802f0862024caa58201059e097400093f7081e53b4072859100660afa017c2cf0002024c05b8211056e4fdc103815d29da000430c809304ba4fdc2c8840f038e552c2188429057e06c40d583e5005e181a103d4ed090e1644b9c8c33040e0a34253975c859f000404982b70cd100ce0198b1505de1ffc8f987e5059e06ec7ef903b2a6e3aa2167d06b1082455a019d0010cca3adc8718031037650f4b8f402f851a5d742538033081e552c01784270fae0bbc3fe87ab2e3e2ce215fce491cf638b4103889d1bc909561fd8254856f0a24108c0b7000218640498691038e0adc10894ed057e19d43318083059e140c06d82ea859f198ca7d842d24c631d215fc0b70422000415f94ed01260a5c500975d040e0b3c072847c859f) (ReplayFast.packedGroup 6 0x557c0f686b726a50166017801100660174a8d8059002207f45004059851200cc21880d5005e00cc008805d2a3604440178033002254740fe843101ba106a008c02f00660004008805900c2552c9a9405980660164000805f00c60774ad340638d6e587202fc01126a600cc3ec801126a600cc017800100b2569c8e9805d27f24eba02cc033000201643088059005e08b4008803301ae0354218805e80b30004019801100b20a2435b81b500d2018c5a085931c6e19747244063806600bc00094d50c82004402c82890d6e06d4356822d11722d0445692cf28760b9c16c828c80b300449a98001005e00cc034822d0022080421880dd035601d421680590c4a0134a73822d00ba0714a888041242215b46a892d9092603442a38645013a1a34301405988ea01fc247847500b2554461982e703b621c43a4846f18410046000802f0066018c00880618d6e587403040ab9166090a034c2912c390046031937f0ce208f4017803300d2071400086ad0bbe004439187690ede003432081f120b20c1429b870d2b0e002c06e84f914b2561424f85ab02d2032a03fcd9f1b22372462c8d4a80d30a24031c001005e018c209822f0ea608ac1008033038a018406d80d3010e01fc06c86912c3a552c23a8a5904ba24845f292bb1f8a1d642b793b317fe03fc220843f08d62d8c8724063806602ac6d99235005e07c411e80b70002104c10081c5066e28f405c834b00c6569c6c980d701aa164421693130822269c5f288fd00d2562c0c18f7308ca04547e040638d22474c0318417121502e60008413006600bc0e280b92b4e035c06a8591085a29646028be511fa2284ac58c33070e2cb205cc6912412105c0ac40ab805e00cc02e822d016e000403a80ab01e202e40f88bb7181a33ac2e740b9845a1d4c39480b903fe48d412340f1800200bc1168753016e504c01981670c8607c43ac840b0af2033c0ca850301e1059e017822d000201d405589510e461ca4a098201006601740e281ff24c6466c91a8691259e30cc02c8c41114210f41c380a7148102de0198001085210c406a80b71b66569c1fd91d2816f10c401980dd000200bc116847508620374116886d0ea61ca490992990852065406a840f0e8208040e28075016e07c4206838b284609747ea805902ce367c87382e7122d059e17987ff0ff621bc905824d1cee42b443881be816f10b4391926323361a3c09a84cb2b09004617580110bbd0186069822b2b4d01660d190e280670004019805924da018405b93f70562059c38680e1043a2ba20b3c033005e546c00980090002016444f8060816f0184000803300b200bc32087bd03f5018602c800127ee00cc936802f228a10dc1588a3d15d255441ad863b0c32546cab5867b00c21ce42bc81c081171c147e24059832202dc000802f0066086c38684ff04220afc0da83012b4e559c0b382f9110a215c8e593c90ec6004c05180591e2a0c5410e808b2652095218ac9f1014e2be457b843d15f90c06a4f800085d71ab418042bf8a2e064210dc63b0e061f4a108c289032107ce10d8c0c832306440199353000202dc51e82b10d2226b401781c5082623f40f992bb015634343ac8579048d07ce20989ad038a18ec33d857902ba1ac43488fcb2b4d064621881b1035610a405b89ad006600bc00082110d2246fc15f80ab03e6104c0c841f3935a1a448df82bf1faa5ce41898345043a1dbc3b4954701ca54fc322864309a20d5405285830382168ca444191800226b43488429237e0afc0e292bb0ea61d6494c876f0ed214dc29c858f03224fe4268953f03e50afe0e2863b0c32491c0ac86ba842300bc00082b12b4e2ba4312833d03bd07ce0fe84d5076904460fe9738816f00cc01780010c8202dc37f87d2816f000401780758c821a2c3644059842239ca019c059006600bc03a80b7045e181205bc001006601d405b823d008a177a05bc07503e600cc289802f000208b4338867302224fdc0da802f0c760b2415f80b6859b170427184d917bd0afe01781c50002260c6a8825584aa0ae605383d882230a2401940b7a06602dc871407583e600bc03a822b010601fc00081b528661a44ab385fd04ae0adc00c85bf0ede0444446428d80021acc01781c50c060c046a882b880eb0004019805903e606d4369820101d61c0c27f823d242a0a3403a42b984aa164c739407580ea0ac417581a303b61d2421183150499095615f8be8849b182c32b865108de18bc6e441a3834639ca0f9c517006503fe739903322a603fc87141dba272398c62c909c8347455c62c90a8822b185c9a440ff8062517a02cc02f000247442e480330dfa19043458513038a1adc14489830602142c5a0805911020adca59876f1c0901660e286410a26260c6a886b7036a1a2c37e830105121bfc02c958b287624a4a09823d29c6355423480830e9226ba02cd433045603aa019c001005e451421b81c500664fdc1588a3d2aa2104c214843111fa0f940d480e30362076c0024033800200bc8a2843700660164a11842680b300040179145086e00cc51e82b105221ae412e869126a608040e288fd00b20ef407f85f10c765b4c05580872fca0ae44e740ff838a4aec9318301022a203c591822f0b32039c0d181b880b3071434886b925760a448df81590be218ec0f881f31d625b4c3ac840500fe))) (q (ReplayFast.packedGroup 6 0xa2401e819f003e069c09288690cf2022401e801f03ee021433f819f2a7e17341c482112fea24ca0fbc5cd003e00f40cf83890cf2069c092886918f605540a6867f0ae2084c72e801503ed02260448083274e08e400a93af00924e3c2f295c324310056004801505f1084600f81a72b8507f636a90fc82cb172caa789dd2c4500f600f857d024a172c933841d007a069cb9682490cf2570c0fe95d3034e0494293841d24ce5f64bb397b302ca0d0457041fd8bda39744f59274835f1cdc973419f803e069cc0a4191976e1e0c5dc418b87a205d61088bd8819f468490740658d8e1b143c5401f814e062c0fe801f07b2158c08180cf00ca01a45d288990f72497c0ba85bf2f460aea0bac5b30ac6226495e886526661ee492f811f0206029c0cf91ad15be22b438e84a716525a940ba4065831607f400f83d9019e158c2d980a705a606bc44c92bd10ca4ccc175891f185224740c88f912dba01945fa42eb8ac622643dc925f06d2033c08180a7235a1c7459482bb966a0f6c2c68174835f062c0fe801f07b2033c1698103014e24144818b9f17364e545cc96dd0e3a4e4c26c80651739033e0538ba510162f0a032c0cf08c213c4931401f83fa062c05383d90ac6007c0b492fb08024a0433c80c101ba033c06c87632f2e040c0328bfb115a3e444308865107e4af49a38531291e303a032c0a70e7222dc175811300ca2fa426e8459253e3cac7ac8861107e130441082bb16cd01965ef8bf5272a2faa00fc3d903fa062c2e680a707662f0cad8841126ce1adc26a870b1abe0ef45fd86c5115a138c5f495f9035e0194718801f2fe64d121dec4d911590ece2e681fd07b2062c39c83bd08221adc1c783b28823029c59a83e307db0f6c00043bd9a4e5a8c1de43b3814e0ecc5df819126cd0ece08180a707650ef647783bd07c50f6605381fd13550ef635b838f1a4e53ec3959294871f19bc42341fd8512062a095c4f903fa153c095847883fb033c43487f28317062c0538c0d0316029c2e69353071e158c08181fd253e4d9c4328bc3257a0b4c1de811325f64a0406e80cf0d9a51747b043bd814e22645d2438f871e062e8e7818b2f920ef45db880b17b10ef62b185b3077a226440592bd10ca4ccc2738bcc877b2e5c9b384e71755062e4e491cf2f9217344c6899b132a0f4400083e1130a062c4db43b5a0b626720c3d215030d0ece5f9939517d10e3e05389aa82b3135c0ac438996f25ce200bc22d002d0e1e1078892870708043c7424d84fa0932088c0a702210c7e1bd96ce80d35c54034421f863e087a1adc0a70f010d5601391888693089c40f433d961e485219bc57b0ff10c5613e8cdc8603166c42242fb80b23e5217cc383021d0bae9ff8b3c85cf016446542bf82521252158d6f10fed0a462868a92842b085441741578ece055a146c5cb223d0a2e2a4969e84ab0c9cbc5424da88e2852124c73714fd091e053908a848734fc6a1421d842a2d22014c2150051086ea188cfa84231e0c5ed420989ce26da0fec4e717e507b6053878914cd062e273818a834304940d0932a83bb2e840538a1a83b7277c0538aae838309745ab85810f9106fe55480a713b1068e79790f70a2244220c8cbe11851059e33f8f768117029c4b68aab01162a9425d807e82b310f42ac8459089501d62dc80ad02cd016603a82fb00b103a60ad820880eb01641e380e9014e16f4aea8bf30b720564557850109fa4c7c27b8c0d17d226ac5fd85670976300c693828b020201d4bdf41838b7a4cf20b3c6a126f905660a18058827f2fec25d8be8822b214442a883b0f9612bc2c5817c81d301642ba85bd24d6050c93f95d5267a4ae426a84f701ca28e4528896713be29145338a5b023a159c07f8379016e03a409f8a6113e21edc394828b2d0629249708a1f2d1a58d40f18731069104461bc836512b103fe0808d272cfd03c60808d27112102de2b380f080b302dc02c80ff114606dcbce80050a5604441ee83e1269e06d426a80ad0212309421e940b10a2215441d87cb235e16140b089470baa2f3a088c059186903fe02c80b70173029c6074059816e0f1c2de805907ba0f84a66806f24ba4d3c0da93570d02155426a80050a56044c98b81090e3e214441d9327017202b472d858b02c24d6425786a1178902e60028109136e2f341c081611e46203413a8e1480b316f405b80a7078e4c7c99e8059033e4d5c0d688ad0b722fa44d58aaf0aca03fa02cc5bd267a4c7c05b80a7078e22b45f489ab020a044460684bb17f6175455780b900b1044605385d7155e056cb3740ff82060e04bdf40b7816e29a2078c5b5020e10f49279740816f02dc2de94cd00de1a049ab800525d25bcc5288a4512ce299c52d967f20b502de07885bd263e02dc45689e713bd02de7d180b681e3175c05bc0b7147103462b4810307023eaa065c12906bd02e63a288ea813b056c08e809c816f1e14533409d8aba4c6c0828b4a81172a9c05389d680ff2a8405389d280eb26ac1b48ba480d35b3c4c9406382b62a5a030c5e728f1017e6878cc718ed01664d58aaf006704740ad85b7020a4a8c96d402f833e244a008c4712ab626e2000c02f0066004402c805d2a3654742fc802f002200cc00080592a96017c02e951b2a9e4d4c50080d32652569c8e980d92502022c223405f8492190c2f2805d2a36) (q (ReplayFast.packedGroup 6 0x441a0fec1fd21f50a768bb86e70de645f20c3c6e10df245ea052c0d10ae2141c09482390b7e1adc0528411053a07c40c3872905425994a0f93512d9a4d5c9a940a5847204a42b885bf0a0e029414b82d31ad20ac4b2b42d3814a1adc39e85f50be608e409485710b7e141c39482a12cca154c9a88463021657a2150c0d105a5029635b80d1047216fc15081870e521da405282d38b8e4d4a0c3c1290ae216fc28385231ad2061c158cc572cc902962b88507025229e4052873d0bea17ccb3285530b564d4423180a325ed08e609485bf021907960f284b883ab33ccab7417584722fa20b3c5cd01a205d414482b100de103415d80b519f215c40949801071257240b34175a7f203440da82b1078e01bc0ea828902ea5bac05a80050226259c08384431dce328c65c8de905063b4a0eac0d105a6581415887750ee2524c00280b5293e075490b962b259e4fe444281b500de259c08385051dae098c76c42d38d3e0a249fc82b100de0f1c0ba96eb016a00140898967020e3ebc093c1271db905d62e682bb057e00842d9810302ea225447942b18b9a000414493f901a206d42e6841d2dd602d41e78a28849309846f785111c7506be13c826d1e22144484141ab86363dc20c8c19104e60a047d341919eda09ec7bc418b84da4202086c57102190476a6b95de821b0434b3140d185120344b9d8e9d000a570c0d5818b023a271c565819107c210a41f293ba81a30f8421483e52b8606acb9d818b0322047462782bf01a20baa0c8c18b023a29920c5c1b72b85047608e80b50b9a0f84b9d81911d3a062c0004191ae76047405a85cd07c25bec21493f907ca0ac415f819102060da4124411d8b9a0f84b9d842d035e000421483e52b8606ac08e93f913be259c514810702c64acc19195d6823b5cec21681af2b8606ac52889df12ce299c50f84e7023a0da4169442d8b9a0aea215c65924be05dc2518952843f309c10f832106163bc21fbcf4b1e720c2c7a04175aaa20bac44783f702e9109e869874921cd107615d818b83160f445eb40938d6e1de438580931abe1c3c3c586710d2e2a4220dc1230331105e5a7948c882315c48d194912c0235a201ecbb5007a287a0fcceb103f11036c0889f4880b5becb75840c87f314cc12d43d98cc65b62196c07b06590ef648895b68767387c0a9439180b210c219bc6b123364aecb7642eb91e62b2a16fc17517ad06be1f08005115e141c2b785bf0e5253ec6938d510ef61de4a4596a30096466c2ce93d701ea06ba169d3e90aba219495e8ad4830f012c0c342bf894a271a15dca6914ca1e0c53342b1804223ca124c5631f5508267b7830f1ee107de13e90e483cb0594000411f8f2e33c205ac289016a001408f83dd0b9a00041ed81b50aae4fe4b9d81e5041207dc4e4420982424eec1b483f911624e0c56f84a716f507de4c68209300d07965db89951756047432684e72b55047e1ee85cd00020f6c0da802127f25cec5678abd152a25bc273811f06d24e0a0cfd7a1236e0ce205ac28901690616b3d8a35029905961ed81b482a30f440c240b5816a05d4002810900422a7c0a881b113ea570c5cb81b502420f6c0c283f916c905460108a9f000a044c4cd811d02a22e5c1b488b115be4e0c2538bcc82a300149dd83e50aae16cc21493bb07ca056c08483c707c201bc44b97bf0722049e1938ed2816b00142ab85b302c202d4093810907a2533cad794a70e3a1f046289183271a2edc67881511391049e05a8021159d02d62d985cd0f0602d409381092b5e1f0492f918310c64e349f4819109d23094ae495512bf61292093c0b50aae16cc0938109299e56bc38e87c124be33c4407918310c64e349f484e903624bac5d34127816a155c2d9810907a2533cad7871d0e421f043e2925f2306213c431938d0a3e4fa427481272f7e0274074837d005a014ca829194824f265439d89b0816b1e0c2ab80210b661734568810907a200041f0806f036a05942be89f5024e2a5438b82f7033e1c74393885306ce29c405a972e833f2c8c3a9880f273259d4bec94ab14e105962ab802112de533c40593670e3a2a5427492cd0af22ada0a8d5fb171900860b28021007a007c0538151023207920b2c021007a007c0538151014e007c01e81650562303c2b0819f18062fec98b871f2f6e2044425865901822e9441f888b27aa19245f993471042115c19b8be883cb248c472419f82ca00f42e6935282cb008401e801f014e0594124816929f6349c46b804b0216248c0cf4165803e15f40928021007a029c158815118065edc0d2881111a605945d28b6f160a04240f282bf17d207dc15d42bf81822fec25e8bf285772dbc60686cd28ba0b7c82e42b1804200f4124c0a7178507de04281f7262908e647c8bfa84232ca40da41f789fe1d6a0cfc125034a4a2a0a8c97b178500860538021007a248a010c01f007a00840cf812b2b622392095c5bf0e5253ec96484351c4500862e6803d02a2067c35b8161003e16cc053802111a20f4408481a5025622b45fd84d903422fa4a3084ff12d202a438580c1097e05f20d0d7c72b1e2baa010c03d0041067e2e6803d26a600861c58021003d05461c583e32d56000203ec1a508550086044857d034a04949cb815100fa008420281a08043008421a88d8811304940d288690b960afcad682b0807b) (ReplayFast.packedGroup 6 0x55b463842c3807a0344780417b807a03440da817b04d605ec01e80d1036a52bc09e95bf06220c3c882823f125a492404b809b0ed63c546578cc904ca32ca0bdc17b01a200f40da87730ed60bac1ba8395194603440da897f058624c21cac0d1036a0bac8f889c116560afc9c5437581a247c46588cb327150bae17589c106ea0e5414183d71c8d0e56866830d21b50dd613a8c5e85d7322ca8042c3861e24e215fccb1198e318a14ac2771c8905ee068803d02f616fc159877684df435c3df8e11084a39bc18d8e1a82f7034447d94b104a501d680c90470622409a01ec0d107ba1db43ba8771007a1a447ea829523e2160435d94892bd64604599403d81a201bc03a82bf04de1dc40da8cf127fa0f7401e87750eda01640bd920f2c525f7456b821b17ae5544194832704823bb215fc3dd01a24ff4181807500de1dc43ba876d04de05ee06881b511f601bc1b6817b125a152c975905284df0a6cbd8960482f703440da88fb06da535cb57407582f601d4161803d04de03443b883dd28460164175888f057d0bae3a984132f564b3215fc059078e0afa0bdc0d100ea527c3b883dd27fa0c0c0bd4075858600f413780d10ee21dd41ee93fd003601641e3807519ee483c18180fd111e0dd415fc2bb05d63e3c15f437582325a6c96685390d1901d601e80d1036a1dc41ee805906ea288c50382411a2a0a6c03a82ba86eb03440da826f0ee21dd4056837502f50b0e01e80d100de06d41ee93fd00b20b0c5118961302a0c0c50d82f706d2419c86142c380de605413780d1036a02b43b8877507ba4ff418182c306eb504c14d8441000a042449542c387ba03449fe83030ee205ee06881b511f64ac41b6407591ea23ea01ec11901a201bc3b883dd27fa006c0b3830300ea05ec002803d0c4a3f54a09829b293e581435d8d650016003468a908906ea016406881b50576259c3a981071f9624ac217826303523c141618f3086eb1a3c3b887750eda01640b79489072a1a342a18374872b15241bac755057500f60bd807507ba03449fe816706061dc43ba80592e8600f447d94b12e8a0aec2098b230d76150c2a4868c82f7046403787710eea1db400d817b20a65a2c1ba88a525d50dd606887750ee21db40bd905308921a4422083dd27fa059c18180d1036a0db6454808c82f7034403a83dd27fa059c181806f00b205ec3c18e9d0dde25941ba8a2682f7059c5128bb706ea258a03ac16704de03440da87710eea0f7434f83c7015a02d40108075176e139c0bd8a8d02c24d9c4b585231ad2040421d83cd0b0905ee05685b102b605ec3e3925f1076218c25885d108761554947407581a21dd43b880b5088209bc0da80ad07ba4ff40b3830300de1a7c1e3839509ce01d41cc815b02f60db43e287c707ea4af441d97ed0962266c21d8d6887331dc405a83990202040c2918d2709490e6606883dd0ee209bc9fe816706061dd405a8441072a139c01081b5015a1a7c1cc8161101616144b787c71ad220ecb2a439987ba008454f407589ce008406881b5078e0f9486b88fb05b604047178a8302c20bdc2c280750f8216241cc4395804201bc1e3844707ca23ec08083951c5e2a6a1cac02101a206d40b082f70b0a1f048c18817271a0e541208a86888f2f6401082f728522b3a220c29b2c6d09be02c826f185e059c5d5426f94a203443b883dd27fa01641e3833b060609bc6158bcb016a00844058abb088226d2137c26f05ee2f32137cbcd00b2111c06881b5110a09bc5ba44478ee20f1c05a880b00422af44db844182420fd47af852284df0b6c137421f80b24a7210dc21b287e403a00dc01b043e248a137c24120f5087e05388be838f087c35441c1838e070c25a95a4803709bc03783dd01a206d40e1801b296a0702137c28901a206d40e381c32c4e09ba0ecd49f03b20114153443f81065cfc21cc1b101a20e740418015085a4ebc0ff85e50f5110de13f8ff4802b04640098014886b0b6c120838b259e32e4b158fcb21063634acc93a3210d10b611d96d70465069e08c8779082616f42ba8636807b17340d382bb0b9a059c08c95d324ce48bc09280d1036a00f45148a67117e0bdc4fb82db0482149c83d4119885a046446080a71249046608c85bd2de510b6300842d05122492216c0a7118110862358dce883b03440da8779243609ba1f0c42100010b06840905705823ae214bc2970f390f7e5b28a9f07e22f0a0c3c18705390ebe50586a1068b2fb40538a4a85a7029c52342b186fe2bfa154c1c727c10a861ed83cf07aa288211cca6b014e2732085c29327e90296052873d025215c42df85070216493432081f10c7610441a282390eae0a82151cad9014e2782150c059071108e602c87290ee21c1cb9c410b814a15c4094873d0be208e41b0835f073e58a40a985710b7e02149a840a58e7a17c42f78239025215c428380a519f20a841b0835f05465994a0f85530a82118c08583af13d1042e2fa85f30ae216fc283943304de20ac6b485210ed2042c96842a38e7a04a4283857105420d7c1b081b52ace55ec65e83af24810a8639e924d03e20f7cac68ad2814b02942df95830472141c2b881290e7a154c23180a50bea17cc2f782a105520a8c04c80230a5a53ba150c5070ae204a4926941f0b7e253c20841fd83fa43e488086d9220507f60fe86eb0dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x19e632f963a8cd343847388263214d199e305846f0429199602c83c7068a155c55e8663301a28b2331c0a714a1047e08f922e8a0b299c0f980d107b607cc29685cd000200f40f9425d84ba1412159c25d05650ef612e8c8883b309740ec41b5877a06d209dc13b03690aa615481b48127024c0da439384ba0e4a0f2c25d03c9145e28b81b481a303440da418984ba062215bc25d056d131e12e84c68cbb0974ab9465184ba490a326c25d19f10b9e17381b4854b0a940da464784ba215a322ca910369190e12e91e4826b097409a463f84ba24b231ec25d296918de12e884c8c5f097445e43ff84ba0ffa30ac25d28450ee612e83b88c230974b57451d84ba1472303c25d2435181612e8d2c82db09740b6460384ba3f2a219c25d0865180612e97dc8bf3097465145f5aaaa06d22f9c25d1199129625281b48be3097490645ed84ba58722f2c25d2f01177e12e8d648bbb09743f741f584ba07d22e7c25d222d073e12e81ce8b8709748e545c184ba50aa17dc2fb036916ee12e962a8b6b09748bf45b184ba55822d4c25d2ae9167612e8c7e8b230974a00458d84ba527a2c5c25d2859162612e93308b0b0974958458384ba221a2c0c25d0f5115ee12e8dd88ad30974924456784ba479a2b0c25d23ed157e12e887e8ab30974913455584ba47122a0c6b1036914ce12e918a83a307440da4299853206d2149c2930369093e12781b484a7097412940bf84ba02fa12cc25d04b1095e12e825688931ae40da43e38d6a06d219bc25d07c502ee05d81b4817b02f40da404b8b7615ac02c8d270e5253ec6a88533043e1de4025876127ae0cdc2244119823206d2299c0591b061cb48bc453183e614b605a852682cb03440b24527941603440da8a6307b611f400045178d720cda289c3d52ddd14461f587d524f5141690c8305007e2cfa264c9750992098412f8cba899334041338cb0898b09ec74542bb81a206d414480b507b60aea1e9c3d31c8a098471943d384f209b483d424b849609e41308d44872b1d2458d42df9ca209b4843424b9a8e09b46c6424981a206d400082df07a60aea0d1c395034609e413d8e851d1a14446ff41af83d206bc93b824b04c63c5c28890a88347068c14293d8835f06bc12493d8882f049c8fc820884d709ac7f48ffb06223faa134c26906350e5693b824b04fa3d4c8aa851122cd0c668ad903504ee43920c8c1911f8e3dcc13b8f9c852b0c641ca82830529046608c84168553046415444c38232281219bc119066d019608c80648983046453d415d8232057225fc119116d0b9e08c82e6868704641a144bd82321e2a25dc1192e9512d608c86668967046466f44b18232388a257c11925750a2e08c828a85f3046417c44a582321aba251c1191305125608c9472891304649d6448782324d52240c1190c6d11d608c92f4887f0464b60443982324e7a21ac119182d10b608c8dba881b04645a7439d823247021c8c11925c9093608c9262836304648e1417b8232180a011c119004502d60db8390804b06c4218817b0512533405a8083073a03442168475026e06d41ee85eb081a15c42bd8005296210e40b381f10696094c01296d70f524b3c88584352c5650b4126443581a206d46258bd5086a2e1a012c23d2c2a19dc0124439887e02d2206c0b50362020cb9f88c5087105ee05a8083073a034421681b109024e642be840d08625ff475883dd0f2502d605a8475299a2c6205ac17b016a121a0bdd4cd0512121c0688cf901a206d41ed817b0001121e23a89f0890b0e841cf857e890314dc2a2815488fb0a2401e447b88f640dc4a590e688f711ec1398281220111ee824827b201111e61308d7488eb06c423a843088ef440487382851ca111d610080d115020a240bd445f88f640021bbc45f06ce0ddc1be898e88cb2a8c05389d4864b59cc55742cb97f22f8c5fb84df1809049e09382cb064a3d6a165cfbd06623dc2104c46505960822232cedb1dba0c347694127824e3baa03ccf9f00f22c0a231c46313ca0d9c508446386ee0d944f1445788ae32d46654457861a0c9c68f431b88ae39bc18d8e5688af0c3489442c5858a33a469d8c80889749445918112888f14e4461426b84d64294186909a84d70c9c18d908e84ab09ac56b877104360954194898088833fe413f8e40885f2d7c199826504e25ab2126c71f217e37446cd8c1c84830904199830f049a3c42199cc8d1c650906464826504e20c3c722403d80de05ec01e83dd01a206d465c8036807b0f740bd80d1048250b490d803d10fe03440da8cb907e90876237821c84830f7421780d102f64b3c01e8059036a0f5c3f68c890a4a059c002833317ae554415d824102123c72199c3dd01a205ec217803d07ae1fb402c806f02ce32240da8333081a35c44c48999138656644d9442f87ba034401e817b009210bc05f8d2d231606d412b8424885f52c467c936c884b10bc5af43f596be109418783f487af0f5c2209115063a4532220c3d706520c3c896442f884a0c448848e8d04c64302212d0cd1cbe098c84c43f591923c721ebcf691e760c447a2439592fe433413a8e5e8587158cbdf417b87ba0e54161817b007a0344bee920f23f21c643bb85bf125a03440da8399847e4414194813c872b0b0c0bd80d10fd617dcbee977e858705ec068932f05850dd6a2d95dc85d7) (q (ReplayFast.packedGroup 6 0x4b8c8688613042e544c3ee920100624d24053800323123ecc2548ebd01ba448a143c6f121ad09a6193830d030a046c00f92e321ae0a4c135821704d21a1c30986f10d4509a6309887510f2482c8f98b512a2e3af40698db4830b0c3419381851aba435c13b825f225a0a5c84d41dd8eee16fc31f4185861a0c9c22b811b00ee09a4141909b225a05b6348876d0eea05b20b8c171064e0c346904171999a0c4465b40778636112a031ccc11a320c346924009810200240c280772e5603441f9400981a21c9c39480772e56020438e81712cf628d40ef89c500125534201879900c6431c86a830f1e4d018e0fc806308c636e4106906480c70164143810900c616dc2ab81bf0d3207749c692552b5d018e05383c7299e018c44b4287814e2ec45df836705ee417c1068dac83f3089c1f580a715e64bc457e417181a201dcb95857d026e020400f81f908061e640658149050e118c05381710d62400cacb901482e3007c18690611b62431c890820b02e10a1e812913f1b725e94832817180aa239a065d0a102e101de04089bf0e461ca499481290e7215f403b80cb02a501de09480d100ee546c2048360819758a470f951b0195053eb3d8a3502a5047e06f94f081030a1c08f80810516053c99482a583325aa4bd4428b81a20a2a040c0d101020a2e14389bf0e520dbc20481131dc203c4117c0ff03b5020608f80810a52343439c84e08257326c653830d19490206040828702464a5c07b811f003e18a400d877327620a2c3834081850e15f4196811f003608bc11e8081025508be143857d065a006c0e8812b8046006c09594b12771053e08f8287003e03441178629029e1954152891b0a090a9600d89bf0e521dcc62a828b1a19053e0a785050e520b844488ee50dee3b62117c287045e1ca4160422f850e15f483c411f8ce21d3c143801f01a20cd408f822f1d3a0b8444885051dce1bc476c422f803e006c089936d26f247bc07c851b054a008a08fc74d0e9e106cb54811f02524f1c117851e88371d3c94b926508350cd61438335274e0a1c19a8675072e13a4a7d849c89d30cd43a6828701a226fcb6583f2893b0744b3a811701ea469a19ac675066a044c1cb94fa866b03443388675050e007c1048ce1053208b469381e1a4260b844488ee71db237a47718ed51dae1bc40f042e180b2029c07f89d90f12276a160c11304110a1e0688059037215f41438843137e04a439c811f2cd907b602c81b90252154c2e4850503da140c68586f11a790a4614882c121b643341878f2e85830b04170830f1e621b5479642e1a1b21b5486e42c1a19e1b54865429185221b6c3768f65224e0c3c8a44291a28e0a441878f630dc23d9a148d1250dc244aa143c0d100b206e409d84e9010615f400f801b137e1ca43b9876b0e4e100c3cc833507b214140ae93af03fe14442938ce104761d3433a82c1237a16ac143849d0522008a160c68301a201640dc8201003e006c2d3869d0d9a31542c381230912007c0688a3d05821bc417090b52a3e3b3a293cd370de23412288cd390de2341a274c0d100b206e44dd84e18afa006c09590590a21137e2b88d69252a4ab226ec131059d112e70c83111c4d112610b8da687d311ac305883c803f251400f43df89f22fda1b7c3df064a0fa407f8a8a85a70c941ef4227939a03fc4f242219af635841988dbe83af40a411382211ffd06ae7de81ab1f59007e648801b00b203442248771137e15049a984af24a22c8c3aa857905a601649a983c7003e1a641a2836f14662f8c5fe80f103ad0b4e02c971d05a50fce3cc840708e50b4e2258126844f089c81442cb8da6139c27082d305950fbe07f8a3287d7016453680ff15fd0b2e42c84e117d507b602c82cb01fe07b42938ab509ba2b020f6c05907d607b426f8ab287d713a42708ab085b3029c17441ed80b22afc07f8bf682c7016455c8bed01ff0b6435783ef02c60fac1c58181014e103c02c840903da0ae4bba89670ac60de407f91a887df1abc1f782d90a26029c3c385af19e21c740f683f32c8a2984522819f0cc516be0538a688a3f5b541af42d985b2029c50f43ef87de144e0538a2887df0fbc35783f3803601640f684bf05710fbe1f78181014e103c02c81b912c229740898379020e3b721f7c2d9014e287c0538a610b5e155c3c489670a0a0de497983f3020e1c743dc86590a3e029c02c82b90e961ce495242d9814e1abc16c896707de27c435a833b0afa006c0f69059137604ac288c33503fd0b661b286af0d6a0b6405389bf01fe4ad451443ef86ca0f1c16c8121014e0fbc28889bf14510fbe05382dd85ba283216cc6b9078e0d9435786a90d6a0fbc053801b0f12141425f86b7141a0b64529851314b6208c9548a512f42222452246b98d5e1ad405386bb0ac61ae43c485af07e6041cb7187b90e3a196428f85052dba1d2a35dc0a712cd1ae635787890d6e141435a86a9003612fa35bc0a714c11ad602c82b88d6332fc66096231fc11abe05386ab80b22992354c40f066d1a9e24b8fd10d3e0682151c0d105451a665e080a714451a4e0d29396822304444ad83691421055e0ab816c8d0305a43b885ad078210040cc401f803e07b451c436f814e29921a1c57d068509c649a910904e2395214ec0d706dd07f6243819a830f07f40c386ed053919ee022803f01d5) (ReplayFast.packedGroup 6 0x99c71242498492037c1cac47d08610926a0980d108fa0a241ca81670a5a02d412484130002177c9fb83ae84930a241ca80b508fa4fe41244395a7ee03441f9828908fa18dc21880e31aaa18549d781fb0b6a538c1f8821307290fce068828908fa104c2ef80b50a0a00041d7c0d10862038c23486e30df60eba1f8c4690dea538a1f5c25d04e611e46bb43bd84f2098471c4229845240ba1d7cd1704ce40321a7c34f0e7d00de01b8d7086f713cc1bd826d04ce38821d1d10b0bbd0d5e02c85bd06ad0e0e71a8e4704c2398a16fc3a3070609e413682df0e9241f21d1c4270746098ca6890ac87070e0c72382611c690e0e1c187490757098472843838e9238f21bdc4371c790dbe2be905886cf00ec021814c86cb191c005970486c31dbc15b435785661df21a9c1d92b4d0d4627a978e867f17bc19f42db8ef60b6c3bc433f8bee0b0219ac945119d0cb620f8000863f107415340158036005203ec02500f90c56107889a860f53bc1b943018dce316217cc02d0ccd0bbe0d284c2858b335c16242eb877a33820e4c1c90e2a05ea0f7c1ef2dd10b8600d82f885b71d7c25142c189460a46206877c851719e4368425d8d1235da12ccbe7014e290a129c2a70b7650ca120c5952d2907ce216843e83c7029c0f18a0c83e313d40ae41ed83a2377a0f1c40f07e2076a0f0c3510c5e3a520d4c1a921f5061e0f081e3030e35da0f1c27704f635f20f0cda91b0209cc6e341a98502401a0c3c2811b3d05b6744827b1c9d057626884cf0a764fea098c02113c901d678d82631bf5013e02786070b161dc40ae80750b860fd203ac15d0b4e166c2d0816d07ba01d439187730ee21704006800b03ea016431481c30ab25dfc0989235045a07c40bd830709320b040c3415d82da01d439187730ed61dc4027828b0b82003430381f50b1605742ac83a72efe04c439c9489045a1d620aec3f502ba0eac2d58d1d061e32620b6c77100ea013c2e0800b0c0e07d42c5855f066e0fd4180803c82bb346c1878c9680eb013c14585c10016181c02c83c70b161c743b8807507ea078c0b6815d2e1a17aa0aec2ef00d2301c1358a37155a19340ad97af180101d63b9876b0ee2170400581f500b2157c2ac83a7073e4c8c1ee8433240a522411682c126a5013e14585c1001a181c0fa80590b1618a40e1869f00ea09040d487150ab20e9cbef822d03e205ec0ae81ed0ee64c8c2838433009e07820f6c15d0c521a7c145858b0c0e01d41208715038606a40fa855903e205ec11685c1001a5f7c1a983a7007e5f8c02c877309221d6429b81e18a72522418384990e0e061e281818703e5057603a81a90c521a7c145858b0c0e09042bd85ea80eb07b42e0800b16e61a7c0fa858b060201d411685910522141203ac1e10bd607b42e0800b03ea1a7c1808075007e08ec3a782eb04a60eac28282db19a633440ae41ed8b82002cb86828b03c61a7c0b685eb05de303a0f1c5c100162dcc0f0961104ae10cca3241e18b82002cb86416d8b82002c5b981f50b1605b411682e080eb078c0d4807502db17040058b7305165c341bd836b00b20f1c1ac85eb063e05b4508864d151e2a145cf41a98d3e0a2c303858b0c5209042af8559073e48140988433264504c62c587150c521704006855f073e1564902825d03ea00fc11d86070e9a19c433a851f0a8a153c09883dd086607b40f0407583c61a7c14585c1001607d402c86290e3a2dcc03a87730352095c12985c32e1a17dc1d583dd29120d64219872f060207cc1d782db0d4236ac614878902da19920d4c5c100162dcc14581e30d3e01641e382eb035209641ee83a106b201a432682ef146e301c5d18c0104d6042419f8e2f15590bbe0538365143909ae51b8021180d06a63b985c1001601d400686070d365194326843329120eac135816f035217aa175c5c100161a7c0fa8301007a14143508b67014e280a145c6070ee217040058b5f00ea0bac18a828b05dd0c566378cfd1a550c0633885910e0d0bbe3b985c30b55057602c862903864d4c3b5877307b216ac34d815c85c3164414887070a090b0638783010e0d0a2e3b885c100160a2c1d582528517181c5af426b84d6016419b81b907565faa143c109180509ae0b4833684d3037c12a418586f60dac0b6cba1004228420abc0a706f60de44b2411b8b3a03b203cc38300f102361d58156806317b40754003823623ec0018185006225fc001811b08ae23ec0c2816d011906164e0829f295d01d61d685ce800700c408d801f203a000c03b90d7030a1bcc03a80e31edd061600180770062046c149826b21ae408400f901d0c1e007c80e818510ea482c5a88ea701aa3dba0c2c01f234a4072001c11b003e02a4a7880310236007c80e902121ae0614001901f04d2406c14382c10f36200c14542c18d0a408430788fb0d4a0c5425490170cc201d2145c2f305de080410582bd1fb65da475342878846435a134c01f203a1a14307835719b1000e01880032042406c3a3811b21ae089434b80d111f61d4c2118b03047a26fc12d808326d9000e0c2811b21ae00c400f901d01a2408402c88fb08461d14282870100ea12a423f887b10fa1e6c42e920110061e3400182f30042088c7b795631af1061608d90d70062007c378901c8063046c0c2801f25c60a1c134807702360614193830d003e))) (q (ReplayFast.packedGroup 6 0x16fc6018109078e529c07d40a580b20ae41da89ab297609aa03cc02300b203449a9821105722f0c25c88fb05ea18b406583b5135601e4052810328aa3c8c60182190a4a53b411040cb80460164068862d09724d4c10882b91786058416788fb05ea0f1c2918c030212421440a920f001a114c45680cb06fe03eeb37825881970424a218f43087a0962052c05904d60084158944280470344011861b003e1dcc45587150e5e483c07d80a500b2032c0dc82b9097226ac0818edd019f0e0460740cb80460e9c30d801f0ee622ac38a872f19ee483c07d800d00321dac2e580cb019e15b4290941f03964cec922870b069e0a32067c67d0cfe18d408f40cb803e008c3b988ab0e2a0e9c2e58cf7241e03ec00c83f929e203f438a920f01f60c0c1d382330696033c06a819c814b1dccbaa857129da054a011c61b003e034402c82b909721dcc3b588ab1786058405280230e5e300c389810d2d96032a086c059078e529c13540a580b2034425c82b90412034402c81b900f7008460440238a0e007c06888ab00365d542b880a50b964d1409280a3021a507c0a9802300f6120a052c571019604a41a380a50906054a065c799080e032a051d18d0145047e2e585ab0bde18e4949849e8147028ca7840fd8b96006407e83f929e2047c1a0417180b205c2001c40707621e641998003061a4102167c8fb059e137409483b486530494b484323837e139c23242d182ae28dc1c0895a812306e47cd8fbb1c163e2c7c0868701220b4217bc33b06d60bdc203879922190b46155950c82830f5c0d5827d065205020a5c04f16be052c19141ab85a224aa0b8c1b903560ccc7bd830d02e2000a067d2fb019d0ed602c81b9024d0ec620387990bf507b605e81ec875f1dcc046438d871a09dc13d903a871b4594139904a86670c9c18883ae86530ccc194830f21a10cce79983111e410c8e138832911923c4218ecb5f084a5ab41328ce306650b461688e61061e39ba168c329063a395a0a5c04f02960c8c464826505a23a32191c04f029624d46f782d186522d7a0a5c26304fa43041688f1d16be0c4484c80f910260124bf18f7d022e052c94742d18652428a051c0a323b10ace05383c7056600845d287991c5e076a159c0a70303016460441778a0a05462f0808b147104fe57f80a713d904862fc82b3011b0e841d2808c818f15f41ec408b811604fc06380a700422aba063c6d3014e02e406381770b6622842b7872929f616fc6938923020204844d5856302a21744273833882a3218c92f93bf078e360c24041218da602e406381771142349c08094fb087616fc394815b0302029c1688ba502420ce427383230f3205445e143238ec61dec3bb89bf048e1a7c05683cc82ef022c09fc0a71811031e04580a718120ce406380a70172139c2ab93e91356218c32c813f19e22e94c038a3c827f1c740849420818f0ce42ae810502b6031c3e787d124be196495e931b25da0c8c53a40c7820a056c2e280a7017251341f280c724be1964215931b02ee502c976875d071a0f1c056871d1786248c5f4877b0ef215e497792330a2d031e2ae85b70116029c43197711811022e2de931f0da602e406395d524fe060c27b81ad0116029c19c813f17ea268c29a8b68827f02e40c195d509ee0c6419c80a7027e0ed44d0413f8172060caea84f70672029c09f4339814e2fca18cc0a701e104662de857500b20f640d3872302310566aea80e324fd031e05c86d30036012a05cc0c7017229a4063c7410da64d4c3c280c70c96060c5f440c78da61d049a985bd267a1d04456878514721b4c9a980590b7a2fa427281590632300cb16843d018e514498f81ad09ee26ac55791750e8a57c2063c1590e821b4c9a985bd28a21e1418c8c030e822fa4456871d06721964445884b230610f4369935300b258b40ac84e5147216f498f81ad09ee26ac55785d322e61ccca26853f0cfe467c0638ba4863305643a086d326a613dc99b41598e821e145f48a39115a16e436993530b7a2fec0ac87f126ae4c7c0d689ab155e14d45b7415988b2125c2b284e5087a056436b918e83530c640d4827b04e64112133c26707610f4e20a8000877b1ce45764395874a0cda098c13115fd0e1600d84bf066d09fe04c80be838f071c61341e983d217f413c827f19610c1e1c283068117022c23243858d2e1a2c1b943838d2e1c1a18dc005177d094e4ba825318e60984635425384da098c6804249800a268c053895e83d30fc42fe4167872a059c1c28249036e03440378253000209e413681e906423c42133c4ad04c609e4854418b877a062a0f4c27904da41f20b3c39500de0eac0f4816701a210a41fd826707fd07a60688249070a0eac18d838301a207a42ac830b07a5099ec0e8266876312b41308e3a87570e540db8000874738f41d58e7684cf034418d82670bbe141401e9749070a092421483a31c920e0c1d881e9864607a21d8c3a318d627e41c1876f0b16327c34683b10abd0e8e3728e410dca098473d437b8cd20ef4725431b84920e541c2806f2b4d099e30c8625070a0e5412480d100de1acc1bd85050dba0e8c133407780ee0c6c70d4385872a06dc1c243f198d609cc6314385870a1a4420980d105125d221c2c39500de0e121d7d011196e000a1c2c2bb00010c26855830921c9099e1c2844104da) (q (ReplayFast.packedGroup 6 0x15f40a9814f2ec90546051837d0261051e1908e64802300ac00841459e5e3c941408eee818f031c1ab80c70d2249a40a287272e91051602c80c7043e1554005813507720c4a063c1592baa49a402c801b009615d405a85cd06a60a9c298808b028a1d8c10f871d028e48d41de80c70c921a2c27b8a2f05ca0f5435f90ea828f051402c82a70ec6569c09a800d043e1a0405a9269098e102c3fa414580b202d493485cd0a62022c93f814507ce052c0d68406828b0164ad38135001a49a4263920f016a1734298808b0016094c15383530b7a15d400d85c70e72069c1de80c7103a180c346814b06be065c0b7411587060a9a07bc59d0e15031e1ec824c811301642de829080fb13f4228406fa82635acb5e4009828a051c2a7853f03660694012888d00060cdc47d8523074a12e408a825507320544071958b0919000e2be806f0006031c094814f011201f4394877108fa00241d2839f14be064c1cd9558818f01f4001806f2e5606641d2800d2c021dc44df860114bd022603e800301120694152407d804a15f400d8163018e002403e843501ee4d12063c9bf000601bc2be81f50e521dcc3b880c70396075431f857e83ab006c085812104a2151428694d70722054a0e5c0c700061ca431f9570818f000c01287730e5215f400d80c720b212d40e583a104a2494c2f99285045e28e408a8150839701bc00181f50ee2297a0b1c00300de15f439c932902520d7c31d95472a361ca41d9400980060cdc004407b80f61e620a8c0a717d1045619c852b066e054405380ad09c6300c1e38109087a0454a054151814e01645548bfd02c6056c084966b048d03fe3318a2c80f70f9c053807a800701bc23e8cf10afa006c02c844716461d4c407873501fe57048c381cb137e0544282839d0b3201f400141cb8ea601bc2be8cf11646203c39a80ff2b82461c39b847d003601640a88505070a128c31f826e81ff4edc0a9967511f60c0c1d28269137d01be01280c700de145201ec03d02ed031e02c817680df15f40e5808300de1d3411e804f0d260202037c1cb0e6a1ce48c380c700361d4c33a866d08721034829806f0b3203dc3bb93ab003e0a6c348836c80df1d4c33a801b03961cd4063866d081a10e49bf850501064e640378739230e15342a4854300b2234c0ff80ff01ba140cba6869708160f143cc84a10de23cf207fc50500b2075419180ff17ba022c35541ff8eea1a320ead0c92ec61a5c0ea89bf0b0207741b641d58f32101c37884a083975e0c2be8755072e53eca5881cb11a615a404041cb81065e0c2be8755072e53ec70f81cb028a01bc0ea89bf0d2600220eac771009e0cdc52f835d275d072e70f857d26264e5c040804f275d06fe0df8dcd22d611bc8b741bf837e372c238916c837f11b4210419d84f2353a0c5c27b050a351a0c2d0e922c21b848b2417d87460bfc284417182e205f413c826d1f1105f6bf08f9c82e33834704414b8cd2062c1bd414186623c92086c04f028204340a5411b82361c220a4c05907de06fa097c04914bd04966de95191af5047e212842f16be0c74188827d04e101fe03f80ff145504361d282ea82034db432694b081fb2c1407f8a7081db016403d80590971028e4ad80211349018e30d8063002a0cdc3b887730ed6297c09e80ed231a028c07ac059057209ac1c08185102226aa076c0150ee2297c02c85390b96152c2e4957f26a601e415c86730106055445680e3059a330c12f8cec814700543b8833700b2028c29c854b01da03d403c80830ad2054a07ac015066e01641d082c72a560b145a040ed96560e940ea40a38ee2028c52f80150ed61dcc19b861b00c60232051c0150ed61dcc19b861b00c6023400a876b0ee61dc430d8059027a01e405180cb80c608fc18794af0e2a1774baa872e814715a400a407983722022031c5072bc500564df80d100b20f1c15c84b91786058400a85bf1806529c02c80438572303a00ac0d100b20ae460780d101fa00544df8023003e1ddc3af962902e2016415c804300c6300c3278d6880c7016415c8bc300f212e2021c0d101fa00544df8023003e1ddc3af962902e2016415c8bc3097205849a9801b078e010c0548e151abe300c20685712c15010e02c80d126a6007c38594f118d2549c0a480ec802b26fc011801f01a2006c02c83c70ee61dac05180a90526010ca6b82b909724d4c5e18161002a172c135918d1c2a121c6018519283e11d403187010d3a169c14e40638b96535c021801f00361c2c8de82ef2e1d00564df80d100b20ae45e184b902c24d4c01180a329ae02a43b587730f2e1c74080801f00360f1c05d9745115a16e40be87c5109e00546af870b00c6300c98b941d180d018e23a91bd08120c940314015804626fc05180bb2e8a034402c82b917864d4ca6b804305261dac3b9801f01c617d427c84ff05c203d400a862d2bca314c9304015804600544df879701a2197c11980cb2cda07fa065c53d0a921a54097832508e5028e01180cb137e1dac00f85a30b3e1dcc051974501fb034407dc059057201ec25c40cb804626fc3cb801f01a253c406585cb0a961524b3685cb2a92101c03140cb8ed61dcc30d80cb1e2a578c2d540cb937e471a03cc71f0ab6533a011c023003e034400d805926a6084415c84b91786058403c866b0cbe19cc2068777115a) (ReplayFast.packedGroup 6 0xc9fb84c88077000c2df8f1529120e4c65e4033814e2ef2011c0030321007e00180008033000c25e40098ef2000e02c803d0046059c01980030046007cbf185bb009e14940b3858d00b222b441b86b528762fa421e80090006007cbf185bb2826006403a8f288047008c068803300761c3c27c802301a21c1c35e870f09fe22b402c82b902ea060201dc003007608b40f5403b804600fc01d800300460a64068801900b20ae44df87250086080402f80fb00c658a41a389ab019e0242031c02301a226fc204835880bf034402c89bf0086080415c801b2e56017c17780d100c6016415c89bf17860bdc607406380b20ae45d2405f80060a64068801900b203b40348090808701642df84b90572000cb988b7d082200344d591f90206585c159403b8076008c01fc0d100b20ae425c8c03137e2f0c0b083c7294e303a01dc0030c3e006c2df96370eee570432f840c80470a24001804f003200ec2c0803f023e181407c83a9293a008a01fc003009e0cdc3b181dc8077000c02797e300320434292800900de110a004c0590066019a001c00301a201640048176802b075c09240098006002400a801f0032016438794f10bea038c11e8f770711002600180d10065000e02f801900b200fc00183dd0012297c56b877104361d1402140098ec600243b980630076535c308403b807e1d8c004877300c600ec00c8771027a0f7400180590196053430d80e30e1e05da01dc03b01be0474321406380121dc430083dd007e000c02c957126a6008c396806301c202140418d5f0cfa1c3a031c54b0a72000c00c805902aa314cb5e80630c590026300876307ba00fc001805900ee1dd40bb86b3001214e42a395712756137c0428fb918a60e22004c76300ee1dd401f829f00120d9caef8642801300fc001805907ba12e415c85231806042445680a9078e037c00493e306c646ec12c403f87ba006401f813d00b201e403f81131d3a03d203fc03f0032016403c813d090a08fc171803308320b4408180a280ef00640ee8398807f00fc2c287750ee200fc02c960900660ae40528c02807f006456b8a5f07ba09543b8811304363a743a28157181d008e00c93ab025e045a00cc019010201fc01f8ce1052601dc01181ef10490066040807f0032000c01f8ce1002a24cc6ce8022810300fc00c800319c20054041823c80ff00fc06880590032000c3164077807e00640018ce10029006601f80d1006603ec00c4023807e007c06880590e0e05da00cc03f00324db408989bf2e8a16fc283805901a206e46708e9d002a3ddc316823d300a03e409583f8803300fc068803300b200fc06881b9137e33840118417003200fc4df801f01a20164057817680cf12e415c828680bf11f419b403f900e0cdc01f804f00ce1dc403b805f057e0a0c13b8c6a80ef00fc3b8807723de013c0338b2b013901de01f877100fe020401f804f00ce023415f8077013b0eb41d7803e811b0a541ba4081900e0e5203fc03f009e019c03f8c6518da09dc3b88c7880ff00fc03f828304ea1dc4688407f807e013c659827d0ee2332201fc807007d019e4038067007f00fc19b4077900e0cda033c067100e00cca32810a80cf141c3b9827f28ee14e4090403f806600fc67080670a66040412b4067807e338403380590b25019e01f83a529d606aa01fc9bf074a23ec02c89c1115a12e405680768067019c02c8003006600fc0bb807f00420f1c074808111222ff404680590262000c448811316d626fc16b8f22811b008402c83c7066e2f0400f8161071e2fb4b378be2810300cc03f8021007e01640bb808d01022f8a046c05902ee000c019803f00fe00845fe8891013a4dfa03fc003007e224402c817714c228cc07f807f01030e3c3b896dc80ff4e54515403f8006044c0538a610d76041c1bc803f13e2029c16e8f22807f016400186bb06f2029c530810702ee044c9bf8771007e3b74001811326fe1dc47a2867100b25af45838df5149658bc2558f42807f4dfc38e8107272613547db403380660164033807f0006044c0dc8081137e073401f822f11223b4c8d182ad0b1a3b8c6f48ee7095603fa01fc00302260f1c01f83191db900ce033807f0006044c1e38239044e08bc01f8afd006625ca040c06700fe03f4033807f0006044c02c83c70102029c01f8319011a1a644cb8a970b660b0a046c081014e0164604800300ce044c02c807f066e020405383c7007e05dc4d585b3014e007c1e385630f9a5efc035838f154102061178a3880ff02040a48003011a48d403f822f1122244c9ca8a2c811b000c08980590372044411780f11db9020602c8003037202040bb406780063a7201fc03f00cd020600180a726fe020419b838501e21dc43b9876b02263214643808d088503a60538001134a05dc081837d06d204fc5d0937f246a2d0c5f1856f17fa02760bb80a717da1dc47db81a107bd019e053806701d206e404e81270e3a03c474e87711da63b6424d8217137e07e2074c0a702a102760dc92c480cf022c9348504807f006c01f83770e72019c2ba83bd011626f42f8850520b20b9a033c03f2346029c00082ad01e253ec0a98afd12e604c453585b701d206e404e80c100ce039a0a9c0a706fa028c0dc8ed9044a088c77296751ab500fe2be81530aa226f40ef803f029a000c0d9800082a7)))) (q (q (ReplayFast.packedGroup 6 0x82c89b402d800643a401391650dca000c0158ecb004e4594a9b83b70ff643a415e804f05e100a61129136804f000c474802720e21904014802d0c3e000c0448000805b000c014802720e243a4015801122c20164507802d01d60a9c99084f7000100b6001804300563b2c0088b1f01c642bc8ad82af0df2236a014c003004e41c41b980112dd1009e0018fc7000600a431a802b1d9643a415a8057002200b40718e79054e023c34b80270f3e1ecc06284b70d95009e0018051005200b40718de70c3e39e40728dc7004e43a4106802b1d96015c0369137027216047a94051800600b40718e7901ca371c01390e9041a00ac765808f1bce00a415a805700220144641806d08ce04dc49f81ed226e04e47a9837905d21fec0de80f3021d01463d087a50f56200416c83548073186c0e4402d800643a48ad86fb0006010c0158ecb21d20ad400888da8053000c0158ecb21d20ad48b085e30c62083c3f483b710be1fec01682a706e63f1c06f80e31b8e456c01484710df23d4c32982ed0b1601a2016c0031f8e000c8b0802d1b8e43a40158ecb0bc60edc3fd820f056a039406f915b1cf2379c18a86f9014e0bb405891550c5615840439510805b000c874802b1d96178c3f387a5041e0ad47e3802d1cf2379cb94821d08ce48548aa402d800600ac76585e30fd2217c1078631056a038c8ad80290df211c47a988190ca640e4304963322cd00ae0018039000643a4008915b0df61412008c077005a00ac008951b2a861c2201cc0dd1f8d00b60018075000600ac02e8ecb00a200e46e3805322aa00b400886d322b611b487480eb01de00042e681b7035a18dc02a8223226d015603882390f4e1e94424880109d6030c176405380aa1c3c0018a9d00a5015603b8053008e187402d4053800600e4015801100ee014c02a916080b700d422a4055aed203aa029c0030c9200ac00880531d9654743844053807203040754039800600e40728fc6807300e4015805b0022546c38440398056016c00895428057000c838802b1b8e2d8400190710056371c01c915529da4584874820f0c6200443698de70ac254240374039800641c401c800322c200ac6e3801121d2083c0298ecb01a6036406d8e79054e046c8ad83e9094e03440538af880a7000c107860b0c621b4c2f187e910be194c23580628073000c838802b1b8e1b4c01c903921d20dcc6f3820301a63b2c0c482b52a8206ea01cc00300ee41c40158dc7002243a401c8b611cf100e600185b101a2456c2538003226e082c2118af88057000c5268003002200ac01c846700a6455402a916108e2018a02fca9d1bcd015603b80352451014e001846d00c500ae001802d005645548d190388073000c02a80110da601c43d3885f0072458417c9593042a455481c8609009a58048b340398006015403887a510021e9c42480110da601dc8ad80010b9a13b401c833d0c3e45542538e790cba53ac87490af05560bb201cc0030002010c03b8035002240e489b832722ce186c02f82050c4e2bda01ac003266e0002008c003040200d481c8de700224584338866b0ce601dc9c0915b22aa185c01c80531b8e11b402c80d51d96320c3d08829088a143c02fc003226e41348a183ca80b3000c7e34053800600d402c4011800600d46f38b610006017c76580351bce0dcc04c90e91b8e00442b391650692455402380be8023000c02f8ecb00a600d481c82010022018e03a915a80bf000c01a805f1bcd00d6001803500c6458201ac00300e6371c0338035054e39e487482010ce608b490a907122aa01dc8ad80eb08da16745ac91652b461e7a03bc00300e9018e001807300ce00d415386490476018c03a80ea80c716742c181cf00c61c2494084f91a5101ce0018067006a0a9c73c90e90da6021c1158231242a41c48b0915500e6241c765859d01b61c22039c003014e3f1c06c80e51d9602c48ad4067800643a436980671b8e08ac118907122c24754037cecb01b23f1a033c00303a607b401a8e7921d20804369804f05e61ffc43787a3226e019c8b08673045a4854838800122aa2d64280846d22b5019e03380730702195a027c00300de43a201ac00321d2013c0378034809f000c02780758a020002027c04f0e1d01be211913680d318248b3404f800643a489b8423000619cc1649155226e08b483885b11b8e43a410086d303ce4594380915b0002180423680b50a5e14744ce9677026500d6001803529d642bc87482010da60bcc3ff87a3009e19cc118822d0592371c838913722aa0aac02a802d025a5a4a027c00321d21b4c10082f30ffe1e8c437803503a601148b0804f1b8e019c32b8073070244da033c00308ce11bc2289154809f000c5b04035800643a447482010da640e41b98de7013201a48b0860d00ce4d2401c802b006a45546e38f5301c2020c043849501a6037c227820723be013a033c00300d245841b98de7013243a40c480bf00ce371c0238ecb0ace45541a4916480d3000c1b98de7013240e487482010da619ac339938122aa185c01c93490ad2000c7a98043000214bc7c3889080cf000c6f3837301ae03da031c00301aa03740bc8de680bf03547e3405996c2379a027c003048a010e00183aa807f000c214403d8006162c01e95a703d2559c1b0403d8ede1da42c5803d000615a404c9624807b) (q (ReplayFast.packedGroup 6 0x354078859d2a4e05840f9402f89ea0074385402d82a20534038825f00a9007600084f5003a1bf4017815d005a065499b84092e4a25143b185bd2f1e17b429d84cb0b4e016c062402d8b7a007437e84f50ba614ec26585a70b4a14dc019802d00d900ce000801d0dfa13d42e9853b0996169429b802f02ba171c2c785d501aa005c0938944805f176c2ec853b198900762de8001003a012401784f50e1a13bc99b96610ba614dc29d803300b200b42ea84090816024417e9616812313d438693610292174c29d85d900921d942ea805b0b4e05ac266848901aa547409b81d080b313d400e84ef266e598438685d30a7625143178090809307140e1807a80671b1c3458048805f13d438686c70d16007427793372cc2046c0df802f0b7a174c29d803301860126252817b0c5e189404840338002175400b402f8b7a13d438685d90ba614ec29f802f0066520426640338a1617fc2f486c70b8e02840c6840d0b5500be00084f50ba615dc29d93610bb2142c2ff85e9003a13bc99b9661023606fc38686c70b8e078c00b802f0362034c2d3816b099a122406a8033011e0164991804905fa04ac0bf813b02cd034e9b5806d27ee03aa02dc00100b601b417e840a80f7209411b810680eb092c237813e803b007427a80750c4a18841f1870d011e027407c862f0e8624f40a44075846a4afc06c81f108c2043c047868b02f600ce285802d8b8e25142de82b6803b13d406980df0bb609042ec40198496017c02e8055060201d2006c94500121ca401681130e4e006c36980cb001a28d4118822b1f6e046400e80e5003e006408f8aee803300044488ee51d1e3b641c38ed4801b251400d8065001a19c419a811505150036000894501e2032c0b6811b003601940048729005a044c39387230e3a041c0ef800b001a013c00c86490cb60aa400f91f90166047c4488a2f07a200cc5df81a11775006608a87070426190400c404f8b7a3a54099825a805b000402781710afa251400487270e46006cbfc80cb01e259ec0ef800d0686078c82c814f05520ca4016404f800205c42be894500121c9c39197f9019603c4b3d9059029e0aa40948329009e01ec00f8a39021a05cc0a34171803625143388115096105be27f866f0af2006c16a838f0d5a1acc260845d0916124a0b6c945071d02262df87290111051600082b9097205141e88bc282cf084c08340918122123c08d41658b2a169404041498b5e0522055d3e910c620e49ca819f087a05cc38e80aa829300046074145800200fc2df81210d81050e986811a82471d8c040402b800200aa08dc11b00022fa2032c4f9128a0194385411b814e2912085c0010286175c015410780022802081c06300ba11b404140d180022dac01089fe812303bc0488471029a000a05ac15303ea042a027c12902460c12021c04f0086001a055d653001100fe0008176805b047c09c90d4804b140c06e84d2800b067c1979394800302d40028001000a53ac0b3811a800b02d401697c901a200fc081801f004a0a2415d850512ce10140898005020e059c03780cb028a159c37281488007000c0554145800605120b1c00302e10456001811482c3000c0f6415f8006094a0acc00307a5055e001817c82ab000c474415380060c1a0a8c00304b9053600183ea8297000c0f4414980060e320a0c003061104fe0018266827b000c4fc413980060cb209bc00305bd04d600181868267000c19f413180060b02097c00305b504b600181348257000c0d741278006052a092c0030351048600181e4823f000c1f0411d800611ea08dc003063d045e00181d88223000c23b410f80060702086c00307ed042e00181b48127000c049410380060fb2032c00300c90406001897081ff000c32240fd800616b207dc0031aa103e6001883481ef000c12140f58006219a059c003016503ce001831681e3000c15340ef800611a2076c0032b3d03a60018d8881b7000c0af40cf80061792065c0031bcd031600196ba8187000cb3e40b180065602057c003038d02b600195e0814b000cab340a38006360a04ec00329c1024600194e2811f000cad3408d800639da044c0030ef5021e0018e72810b000c85440838006438a040c0030ef901fe001915c80f3000c875407580063722039c003206501c60018d7c80df000c1b9406d80060f02034c00322b1019e00190e680c7000c872405f8006352a02ec0031b3d016e00183c280b3000c1dd4057800642aa02ac0031b2100060b380032b3e00b49fc8003005a1d8c06897e300020efc2ac877f0b7e0014b4e81a28003000c06883fd054e162409a80490002000c190830b016609e46f9405384f209f40034051831636a2027c003009e07dc73a404f850a05b2021d0fb04f23a22016c003000200b40b28a28805b000c00083cf01a100ae05c8504804f141401381768053000c22f883106560502013c0c70171005e1ad82d280272a5c1e889d0802302e429840078006001c1008011005a41c2008c003002600ac76590e9004e459415e80110086236a009c003000e43a401391650dce06148ad822d00bd001e001802b1d9643a40139165057a00440039161030a00a45724007800643a4027800300563b2c874802722ca0af40088d311a6618ec0fd80072a8e005c00985e71b8e40e41b9825704320a8a027d071005a) (ReplayFast.packedGroup 6 0x251435686b3002a04043dd80b10c0213049d5807f282619c41ed93f70052041c16b8090802b007c01f8009128a00141ed807f0e3a1a7c009876301120034054816f01a6298405280cc801300140098763011200fc0068001003e00241c7957700fe046c00a860707b60094530843d01990056004872301da1d8c00a80ff00da03f43388fb716860d34b5e80d7027500560aa806500121c8c393824f29d60aa425d8d5f0e0e0384a96807a8027003401f8005002a002401880bb00261b3c19a870b01c603ca009c005002a003401f80090062006c05d80bd02aa01fc38e80ed0152007c07f86711f6e5af406b81fd0026008406140318bf2181c0374015807e007c0ae8944801b00fc0028015001a002407880cb03ea04b4338800b022a095a00ac03f000a043c00086ad0d6612bc3aa803f000a043c16a800d003e1dbc03f83db006605bc48980cd24220d9408d843d027d000601f8001128a00142bc811b0afa15bc00f807f07b6051c0698913272a0332000c53f007e001400f800901da1d3c387870709f200c42cb8001002a00340658115051e0a2c067401581c6038406b80152ba25904a75823b01fa01b41a580708003001403f856f007e15f4004874f0e1e051c08980ed0a7e007c0ae800d01c6035c0cd800101423b82018c0090e4e1c8c387870702aa020409881330ec619040ae80b504760384006402187a204240b5941d2366549200dc03f000a006c16a807f003e29841e8831a800b0ae402d803f003e05140b682b9029a00c40a7802102a200dc08d803b09aa136408c84f108b60014363803502b600240b2870f00723a0407480c10fc20dc201dc01f029a05140b681490ab614ac9ce403789c602aa002c005006e046a002c01f028a05b4002814e806f00fc27f870b006b04844a240318572016400f83d10299004600880ee802b08f40838015045240a42248d7e804b02b413d80ad04e6410a00cd0f308de43e200bc5010a09001e20686428007005c0038003008e188cac5863d017e0a5c04b809b00321854206803a8033005c00380032b1600d400b80070006009441540038006007a008c16702c2136c08680a714a9000e00c80070c2a000c2e68019002e038c93f80108007000c00c80072f1e15cc2ba86768033001c00b8019008a025200cc017003e140400380c902364fdc081802d01de0064236825f00e5009627d801e8047155404040078062141401b811b0046001c00b8025009a48543798102806f008c01b404d800e018c092826529d6015a01bd33f003d00c6011870b002e00c42b3806e806300c40118017006e2c1c2b04037800650ec2d440318046001c00b811b004a011490a810304ca09fc00c8054804b046c00b8135024a009423882c90239008e03b80170062038c00385050d42008c05f936d005e02fc04c80368047005c02280228063487c00f4025826a001c07c8102803302142368056802f007c00b85010a0a031c05c4017823e046c00b8019000e024c021810308da09f404340178032032c026862b002e01f400f4017804a0064065856101e2001c075859d00f214143398016804b006490a80ca803300c40478019242a006408d8031004a055c02e815908de017a00cc0610031009600c802500c313f400f4025803200c401280dd02c5009601880190e06023c312802500c25d22012c03100321c0c0a580e7011e4b4c06d8025011e18940af813d035a5d2434680d102d2063c1ad8126804b039c00c87030062023c31285df2e921a3c06380250256023c2dd93a080bf017c13180548033019c32880310282027408f811b0206045c100801908da056604382630109045e0188117011d047e08f814b8b7a007a04ec0312fc6023a033c031011e5f8c00140318062052c0338691003e173427e811b2e923f54311809d00ba1bdc298414b80ce01dc09cc0eb0b3a1c3208fd33d003d0326986801e80cf186434885ed01d61c0cba4405d80ba0324033409380ba09f402f407f807e007c1ea814b023e056409c90d500fe006c15c800d00e2065407180928297007c01f83d505721ce408f81590272435403f894500121c9c391814b080204ac9d8836f055203fa0a5c01f0792144a03fc139023e3e6a03cc07f0de61b6403c407f80c61b6c03f40f9824a09dc2368072819311bc04140a5930e046a001c48f0006046a024c46f023500ce04780a502960ada017c95d014e03e200ec02f0d8e007427a83510a76078200ec033003a01ba019c5bd0066070c00e84f500120bec31484b2806701240648033008a02fa019c0490066007427a80178e12167407840018002005a008c0010021004e0008012804f0004013408b8002022a0b8c001145d02e600080b882db000441b416b80021a62090c0010241059e00082ca82c300041a2415d80020a820a8c00103b5053e00088ac829b000425c41478002224209dc0011d4104ae00081b8825300045f9411980022fea086c00117ed03e6000899e81b300044d540d3800228ca066c0011459030e0008a38814300042044091800227fa038c0010815016e0008c0880b300045e1404989ea00742e9853b02ca1332019c033009216942d092df0c3e13d49b081c30b8e118433e82310cf603ac32182e6809313d49af84cc80674b7c30f84f526c2070c00e802f0d8a18cc05085d9019a))) (q (ReplayFast.packedGroup 5 0x2007c01b002a004c010800e802b008400d861f0386000400b80150031003e06580e3001d004e009801c8037000400b801a803b0e2c0a94019803e1412004c0090032141200dc01d0a0900566af850480271bf4282400f8e161412003c0070001002e00080070002002c051882c8017003c00580a30026006c015400b8b7a0054051882d0026002c007856b009e0092002c00514c1009e00280c2804b5244a3b8a5e80430054282401f80060b9a00ec0150e1d006e16a804a8033000c74a401580062512009c467089900463318128801b1aec06c40098a260162003c4fd02350016000808b0a0a14bc04580a70002141400e8119014e04a40028001011614140a180a709ae140499b8795020a1a9a002c0a701b1000e0068009000a1864003810f004e1ab438180130ce6197c08d817b025e03ec38a803d2796005400180b304f2004418583211be500562d880ae802700140048007001a004c2d88032802700240138001261a00840d980051f465984381800d26c2205408d8107000e03ac009809f0aaa0312009c003027e092c0358249087a00ba008ce691cce11b46a440078012504c00480050042038c009882b0236037c003863b0c2a197c08393f701de00b407b80f508da083480240078012001401080e301aa001c3288619099e1a3cba4801d0001001e31e80130042037c0018009000a192400680070a0a04bc25180fb0e3a0f541ed8170800f002400280130042038c30c86d32e9219dc34895d5002100160048021000a038c06f80151056011c3118d8b0082151c22e863d001a001a00ac021000a037c00180e30012123c08d801504c200649fb8d9708d611c46ca401980060054130848f02364fdc85e90bb08da366200ac48f0236005400d80191b49006e23584711b4500562478015023500160048005001a00ca002c0010306046c000801f0006006c2808139242a00140ab401b803e00247ea801b02ad007e00085c70012008400680e52baa174c0a48537056e04da00dc003023648547ea8074800b0014235813e802b43e46d3846d21e9004e006801280130034009801f0196008408d92150012005400d85b1000605740068122802b11ac237804301ca0054001401f801a007c01080df000601bc022815d00de00342e097ee804700342ec800080430004974927f0055007e04c8022800b000c00f800504da365a00fc0691d0e09b485e4013a67a0002004c0090026014c041401b8222014c262808c802b01440c5819c80270024029828521ed00362de800080133934742827b010d00167418d4d1d0e123c0244001807e007c0028001001a004c3b180890012) (q (ReplayFast.packedGroup 1 0x53ec00880048027042c000400d800216f498f800c8023009c05b801080130024013400f804e0004aea814900131e140008009002e008a004c00f0012) (ReplayFast.packedGroup 0 0x7800700020034009800300120524aea800b02a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38587 : (runProg 6 (evenMask 217) (s38587,get4 s38587 0) p38587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h26 h63 h64 h72 h78 h87 h88 h90 h92 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38587 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R Z7425 u88 88),(R u1 Z3 1)⟩,⟨Z989,(R (R Z5106 u78 78) u87 87),Z989,Z989⟩,⟨Z1610,Z5776,Z1610,Z1610⟩,⟨(R u113 Z2520 113),Z6914,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z181,Z3818,(R Z7570 u88 88),Z181⟩,⟨Z1113,(R (R Z5221 u63 63) u127 127),Z1113,Z1113⟩,⟨Z1877,Z6140,Z1877,Z1877⟩,⟨Z2680,Z7014,Z2680,Z2680⟩⟩,⟨⟨Z459,(R (R (R Z4420 u63 63) u87 87) u127 127),(R Z7678 u88 88),Z459⟩,⟨(R Z1301 u90 90),Z5378,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u72 Z2095 72),(R Z6458 u88 88),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2872,Z7199,Z2872,Z2872⟩⟩,⟨⟨Z724,Z4961,Z7846,Z724⟩,⟨(R u26 Z1429 26),(R Z5573 u87 87),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2299 45),Z6789,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7310 u16 16) u92 92),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z7442,(R u65 Z32 65)⟩,⟨Z1005,(R Z5138 u78 78),Z1005,Z1005⟩,⟨(R u64 Z1640 64),Z5811,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2553 113),Z6941,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4082,(R Z7592 u92 92),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),Z5268,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1944,(R (R Z6246 u16 16) u88 88),Z1944,Z1944⟩,⟨Z2750,(R Z7065 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R u43 Z531 43),Z4576,Z7708,(R u43 Z531 43)⟩,⟨(R u26 Z1319 26),(R Z5421 u87 87),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2203,Z6528,Z2203,Z2203⟩,⟨(R u26 Z2966 26),(R Z7227 u88 88),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z775,Z5014,Z775,Z775⟩,⟨Z1494,Z5667,Z1494,Z1494⟩,⟨(R u109 Z2322 109),(R Z6821 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,(R (R Z7336 u16 16) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,Z7466,(R u65 Z65 65)⟩,⟨Z1044,(R Z5161 u78 78),Z1044,Z1044⟩,⟨Z1746,Z5853,Z1746,Z1746⟩,⟨(R u113 Z2614 113),Z6968,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,(R (R (R Z4188 u63 63) u78 78) u127 127),Z7628,Z300⟩,⟨Z1160,Z5294,Z1160,Z1160⟩,⟨Z2021,Z6320,Z2021,Z2021⟩,⟨(R Z2809 u63 63),(R Z7134 u92 92),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4690 u63 63) u127 127),(R Z7746 u92 92),(R Z590 u16 16)⟩,⟨Z1371,(R (R (R Z5487 u63 63) u102 102) u127 127),Z1371,Z1371⟩,⟨(R u107 Z2232 107),Z6716,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3052,(R Z7249 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5046 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1516,Z5712,Z1516,Z1516⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6849,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3451,(R Z7363 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7514,(R u65 Z128 65)⟩,⟨Z1097,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1097,Z1097⟩,⟨(R u107 Z1828 107),(R Z6038 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2662,Z6990,Z2662,Z2662⟩⟩,⟨⟨(R u72 Z392 72),Z4300,(R Z7652 u88 88),(R u72 Z392 72)⟩,⟨Z1210,(R Z5334 u87 87),Z1210,Z1210⟩,⟨Z2057,(R Z6410 u92 92),Z2057,Z2057⟩,⟨Z2847,(R Z7180 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u45 Z628 45),(R Z4916 u78 78),Z7787,(R u45 Z628 45)⟩,⟨(R Z1411 u92 92),(R Z5537 u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2248 43),(R Z6754 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7280,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5074 u78 78) u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u126 Z1560 126),Z5755,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u49 Z2495 49),Z6888,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3498,Z7403,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z7429 u88 88),(R u65 Z19 65)⟩,⟨Z993,(R (R Z5111 u78 78) u87 87),Z993,Z993⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5782 u63 63) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2524 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z187,Z3854,(R Z7574 u88 88),Z187⟩,⟨Z1120,(R Z5232 u87 87),Z1120,Z1120⟩,⟨Z1883,Z6173,Z1883,Z1883⟩,⟨(R u49 Z2694 49),Z7023,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u26 Z478 26),Z4494,(R Z7683 u88 88),(R u26 Z478 26)⟩,⟨Z1306,Z5386,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6470 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2889 u88 88),Z7206,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4974 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1438,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1438,Z1438⟩,⟨(R u45 Z2309 45),Z6800,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3284 64),(R (R Z7320 u16 16) u88 88),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R Z7448 u92 92),(R u1 Z37 1)⟩,⟨Z1009,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1009,Z1009⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z5827 u63 63) u102 102) u127 127),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2557 113),(R Z6947 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,(R Z4132 u78 78),Z7598,Z247⟩,⟨(R Z1147 u88 88),Z5272,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1959,(R Z6281 u16 16),Z1959,Z1959⟩,⟨(R Z2759 u62 62),Z7073,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4596,Z7725,(R u107 Z548 107)⟩,⟨(R u26 Z1323 26),(R (R (R Z5430 u63 63) u87 87) u127 127),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2212 43),(R Z6552 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2984 126),(R Z7231 u88 88),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z810,Z5018,Z810,Z810⟩,⟨Z1499,(R Z5682 u102 102),Z1499,Z1499⟩,⟨(R u109 Z2327 109),(R Z6825 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3372,(R (R Z7340 u16 16) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,Z7479,(R u65 Z69 65)⟩,⟨Z1067,(R (R Z5166 u78 78) u102 102),Z1067,Z1067⟩,⟨Z1771,(R (R Z5861 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2628,(R Z6973 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z330 72),Z4240,(R Z7637 u88 88),(R u72 Z330 72)⟩,⟨Z1164,Z5304,Z1164,Z1164⟩,⟨Z2041,Z6336,Z2041,Z2041⟩,⟨(R (R Z2835 u87 87) u127 127),Z7140,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z602,Z4700,(R Z7760 u92 92),Z602⟩,⟨Z1385,Z5499,Z1385,Z1385⟩,⟨(R u107 Z2236 107),(R Z6721 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3070 64),(R Z7255 u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5053 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1520 26),(R Z5727 u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6853,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3456,(R Z7367 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z156,Z3763,(R Z7526 u92 92),Z156⟩,⟨Z1101,(R (R (R Z5191 u63 63) u78 78) u127 127),Z1101,Z1101⟩,⟨Z1847,Z6052,Z1847,Z1847⟩,⟨Z2666,(R Z6995 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z4366 u63 63) u127 127),(R Z7656 u88 88),(R u72 Z401 72)⟩,⟨(R Z1222 u8 8),(R (R (R Z5339 u63 63) u87 87) u127 127),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2066,Z6420,Z2066,Z2066⟩,⟨(R u64 Z2851 64),(R Z7185 u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4922,Z7794,(R u109 Z660 109)⟩,⟨(R u26 Z1416 26),(R Z5545 u87 87),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2252 43),(R Z6766 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3189 126),Z7288,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z958,(R (R Z5080 u78 78) u102 102),Z958,Z958⟩,⟨Z1574,(R (R Z5760 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u113 Z2508 113),(R Z6901 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7412,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z7434 u92 92),(R u65 Z23 65)⟩,⟨Z997,(R Z5128 u78 78),Z997,Z997⟩,⟨Z1626,(R Z5789 u102 102),Z1626,Z1626⟩,⟨(R u49 Z2528 49),(R Z6928 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,Z7579,(R u1 Z200 1)⟩,⟨Z1128,Z5252,Z1128,Z1128⟩,⟨Z1887,Z6182,Z1887,Z1887⟩,⟨(R u113 Z2714 113),(R Z7043 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4512 u63 63) u127 127),(R Z7691 u92 92),(R Z507 u78 78)⟩,⟨(R u26 Z1311 26),Z5403,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2175,(R Z6480 u88 88),Z2175,Z2175⟩,⟨Z2893,(R Z7215 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z755,Z4997,Z755,Z755⟩,⟨Z1477,Z5653,Z1477,Z1477⟩,⟨(R u109 Z2313 109),Z6809,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R Z7327 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,Z7453,(R u1 Z41 1)⟩,⟨Z1031,(R Z5151 u78 78),Z1031,Z1031⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5832 u102 102),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2579 49),(R Z6959 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4152 u78 78),Z7602,(R Z269 u8 8)⟩,⟨Z1152,Z5278,Z1152,Z1152⟩,⟨Z1966,(R Z6302 u88 88),Z1966,Z1966⟩,⟨(R u126 Z2769 126),Z7091,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4620 u63 63) u127 127),(R Z7734 u92 92),(R u107 Z557 107)⟩,⟨(R u26 Z1327 26),Z5459,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2223 43),Z6586,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,(R Z7235 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z820 72),(R (R Z5028 u63 63) u127 127),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1504,(R (R Z5697 u63 63) u127 127),Z1504,Z1504⟩,⟨(R u45 Z2331 45),Z6831,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3380,(R Z7345 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z7492,Z88⟩,⟨Z1088,(R (R (R (R Z5171 u63 63) u78 78) u102 102) u127 127),Z1088,Z1088⟩,⟨(R Z1780 u102 102),(R (R Z5870 u63 63) u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2650,(R Z6977 u88 88),Z2650,Z2650⟩⟩,⟨⟨(R Z352 u87 87),Z4266,(R Z7641 u88 88),(R Z352 u87 87)⟩,⟨Z1169,(R (R Z5311 u63 63) u127 127),Z1169,Z1169⟩,⟨Z2047,(R Z6354 u88 88),Z2047,Z2047⟩,⟨(R (R Z2839 u87 87) u127 127),Z7167,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4720 u63 63) u127 127),Z7776,(R Z614 u92 92)⟩,⟨Z1400,(R (R Z5505 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u107 Z2240 107),Z6734,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3099 u128 128),Z7260,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z921,(R Z5063 u78 78),Z921,Z921⟩,⟨(R u26 Z1525 26),(R (R Z5737 u63 63) u127 127),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R Z2457 u16 16),Z6860,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3463,(R Z7388 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3799,Z7535,(R Z164 u8 8)⟩,⟨Z1105,(R (R Z5207 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1856,(R Z6064 u92 92),Z1856,Z1856⟩,⟨Z2672,Z7001,Z2672,Z2672⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R Z4380 u87 87),(R Z7665 u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R Z1226 u8 8),(R (R Z5362 u63 63) u127 127),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2081,Z6434,Z2081,Z2081⟩,⟨(R u64 Z2855 64),Z7191,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z676,Z4940,Z7813,Z676⟩,⟨Z1420,(R Z5555 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2272 107),(R Z6775 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3202 126),(R (R Z7297 u16 16) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z971,(R (R (R Z5087 u63 63) u78 78) u127 127),Z971,Z971⟩,⟨Z1580,(R Z5765 u102 102),Z1580,Z1580⟩,⟨(R u113 Z2512 113),(R Z6905 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3527,Z7416,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,Z7438,(R u65 Z28 65)⟩,⟨Z1001,(R Z5132 u78 78),Z1001,Z1001⟩,⟨(R u64 Z1632 64),(R (R Z5801 u63 63) u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2549 113),Z6935,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3888,Z7584,(R u65 Z226 65)⟩,⟨Z1138,Z5262,Z1138,Z1138⟩,⟨(R u109 Z1930 109),Z6220,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z7054 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4556,Z7697,(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1315 26),(R (R Z5411 u63 63) u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2197,Z6504,Z2197,Z2197⟩,⟨(R u113 Z2937 113),Z7219,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z767,Z5007,Z767,Z767⟩,⟨Z1489,Z5663,Z1489,Z1489⟩,⟨(R u109 Z2317 109),Z6813,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3327,(R (R Z7332 u16 16) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,Z7457,(R u1 Z45 1)⟩,⟨(R Z1039 u92 92),(R (R (R Z5156 u63 63) u78 78) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5843,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),Z6963,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4172 u78 78),Z7612,(R Z273 u8 8)⟩,⟨Z1156,(R Z5287 u102 102),Z1156,Z1156⟩,⟨Z2006,(R Z6312 u92 92),Z2006,Z2006⟩,⟨(R u126 Z2778 126),(R Z7110 u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z579,(R (R (R Z4648 u63 63) u102 102) u127 127),(R Z7738 u92 92),Z579⟩,⟨(R u26 Z1333 26),Z5477,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2227 107),Z6616,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3035 107),Z7240,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z826 u78 78),Z5037,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1510,(R (R Z5706 u63 63) u127 127),Z1510,Z1510⟩,⟨(R u45 Z2338 45),(R Z6840 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3433,(R (R Z7357 u16 16) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z7506 u88 88),(R u65 Z115 65)⟩,⟨Z1093,(R Z5175 u78 78),Z1093,Z1093⟩,⟨(R u43 Z1789 43),(R Z5992 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2654,Z6983,Z2654,Z2654⟩⟩,⟨⟨(R u72 Z384 72),Z4296,(R (R Z7647 u88 88) u92 92),(R u72 Z384 72)⟩,⟨Z1203,(R Z5330 u87 87),Z1203,Z1203⟩,⟨Z2051,(R Z6402 u88 88),Z2051,Z2051⟩,⟨Z2843,(R (R Z7176 u16 16) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z618,(R Z4909 u78 78),Z7782,Z618⟩,⟨(R Z1407 u92 92),(R Z5527 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2244 43),Z6742,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7266,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z930 u90 90),(R Z5068 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1533,(R (R Z5749 u63 63) u127 127),Z1533,Z1533⟩,⟨(R Z2485 u128 128),Z6871,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3489,(R Z7399 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3813,Z7561,(R u72 Z173 72)⟩,⟨Z1109,Z5215,Z1109,Z1109⟩,⟨Z1866,Z6088,Z1866,Z1866⟩,⟨Z2676,Z7005,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z440 65),(R Z4402 u87 87),(R Z7673 u88 88),(R u65 Z440 65)⟩,⟨Z1280,(R Z5374 u102 102),Z1280,Z1280⟩,⟨(R u72 Z2085 72),Z6444,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2859,Z7195,Z2859,Z2859⟩⟩,⟨⟨(R Z694 u16 16),Z4948,Z7834,(R Z694 u16 16)⟩,⟨(R u26 Z1425 26),(R (R Z5563 u87 87) u102 102),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2276 107),Z6782,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7303 u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5101 u63 63) u78 78) u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1589,Z5770,Z1589,Z1589⟩,⟨(R u113 Z2516 113),Z6909,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3539,Z7420,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,(R Z7426 u88 88),(R u1 Z4 1)⟩,⟨Z990,(R (R (R Z5107 u78 78) u87 87) u102 102),Z990,Z990⟩,⟨(R Z1619 u87 87),(R (R Z5778 u63 63) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2521 113),Z6915,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3823,(R Z7571 u88 88),(R u72 Z184 72)⟩,⟨Z1114,(R Z5224 u87 87),Z1114,Z1114⟩,⟨Z1879,Z6160,Z1879,Z1879⟩,⟨Z2681,Z7016,Z2681,Z2681⟩⟩,⟨⟨(R u26 Z471 26),Z4474,(R Z7679 u88 88),(R u26 Z471 26)⟩,⟨(R Z1302 u90 90),Z5379,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2096 u102 102),(R Z6460 u88 88),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2878,Z7200,Z2878,Z2878⟩⟩,⟨⟨(R Z746 u16 16),Z4963,Z7849,(R Z746 u16 16)⟩,⟨Z1430,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1430,Z1430⟩,⟨(R u45 Z2300 45),(R Z6794 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3281 64),(R Z7311 u16 16),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R Z7444 u92 92),(R u65 Z34 65)⟩,⟨Z1006,(R Z5143 u78 78),Z1006,Z1006⟩,⟨(R u64 Z1643 64),(R (R Z5813 u63 63) u127 127),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2554 113),Z6942,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4084,(R Z7593 u92 92),(R u65 Z237 65)⟩,⟨(R Z1143 u88 88),(R Z5269 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1950,(R (R Z6248 u16 16) u88 88),Z1950,Z1950⟩,⟨(R Z2756 u62 62),Z7069,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4586 u63 63) u127 127),Z7721,(R u107 Z542 107)⟩,⟨(R u26 Z1320 26),(R Z5425 u87 87),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2204,(R Z6534 u92 92),Z2204,Z2204⟩,⟨(R u126 Z2973 126),(R (R Z7228 u88 88) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z776,Z5015,Z776,Z776⟩,⟨Z1496,Z5669,Z1496,Z1496⟩,⟨(R u109 Z2324 109),(R Z6822 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3353,(R (R Z7337 u16 16) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,Z7470,(R u65 Z66 65)⟩,⟨Z1063,(R Z5162 u78 78),Z1063,Z1063⟩,⟨Z1754,Z5854,Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z6969,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z320,Z4206,(R (R Z7633 u88 88) u92 92),Z320⟩,⟨Z1161,(R (R Z5297 u63 63) u127 127),Z1161,Z1161⟩,⟨Z2025,Z6328,Z2025,Z2025⟩,⟨Z2810,Z7137,Z2810,Z2810⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4692 u63 63) u127 127),(R Z7752 u92 92),(R Z591 u16 16)⟩,⟨Z1381,(R (R Z5493 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u107 Z2233 107),Z6717,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3063 64),(R Z7250 u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5047,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1517,(R (R Z5716 u63 63) u127 127),Z1517,Z1517⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6850,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3452,(R Z7364 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7522 u92 92),(R u65 Z130 65)⟩,⟨Z1098,(R Z5183 u78 78),Z1098,Z1098⟩,⟨(R u107 Z1830 107),Z6042,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2663,(R Z6992 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u72 Z394 72),Z4302,(R Z7653 u88 88),(R u72 Z394 72)⟩,⟨Z1214,(R Z5335 u87 87),Z1214,Z1214⟩,⟨Z2060,(R Z6412 u92 92),Z2060,Z2060⟩,⟨(R u64 Z2848 64),(R Z7181 u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4917 u78 78),Z7788,(R u45 Z634 45)⟩,⟨Z1412,(R Z5539 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2249 43),Z6755,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7283,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z936,(R Z5076 u78 78),Z936,Z936⟩,⟨(R (R Z1566 u78 78) u90 90),Z5756,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u49 Z2497 49),(R Z6891 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3500,Z7405,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,(R Z7430 u88 88),(R u65 Z20 65)⟩,⟨Z994,(R (R Z5112 u78 78) u87 87),Z994,Z994⟩,⟨(R (R Z1623 u87 87) u127 127),Z5783,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2525 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z191,Z3859,(R Z7575 u88 88),Z191⟩,⟨Z1121,(R (R (R Z5234 u63 63) u87 87) u127 127),Z1121,Z1121⟩,⟨Z1884,Z6174,Z1884,Z1884⟩,⟨(R u113 Z2708 113),Z7027,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,Z4496,(R Z7688 u92 92),Z489⟩,⟨(R u26 Z1308 26),(R (R Z5389 u63 63) u127 127),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6472 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2890 u88 88) u128 128),Z7208,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z750,(R Z4975 u87 87),Z750,Z750⟩,⟨Z1466,(R Z5581 u87 87),Z1466,Z1466⟩,⟨(R u45 Z2310 45),Z6801,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R (R Z3286 u62 62) u63 63) 64),(R (R Z7322 u16 16) u92 92),(R u64 (R (R Z3286 u62 62) u63 63) 64),(R u64 (R (R Z3286 u62 62) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7449 u92 92),(R u1 Z38 1)⟩,⟨Z1018,(R Z5148 u78 78),Z1018,Z1018⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5828 u102 102),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2558 113),(R Z6949 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z256,(R (R Z4136 u78 78) u87 87),Z7599,Z256⟩,⟨Z1149,Z5273,Z1149,Z1149⟩,⟨Z1962,Z6296,Z1962,Z1962⟩,⟨(R Z2760 u62 62),(R Z7083 u88 88),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u107 Z551 107),Z4604,Z7727,(R u107 Z551 107)⟩,⟨(R u26 Z1324 26),Z5445,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2213 43),(R Z6554 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2986,(R Z7232 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z5020 u63 63) u127 127),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1500,(R (R (R Z5686 u63 63) u102 102) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R Z6826 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,(R (R Z7341 u16 16) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,Z7483,(R u65 Z70 65)⟩,⟨Z1068,(R (R Z5167 u78 78) u102 102),Z1068,Z1068⟩,⟨Z1772,Z5863,Z1772,Z1772⟩,⟨Z2645,(R Z6974 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4250 u63 63) u127 127),(R Z7638 u88 88),(R u72 Z331 72)⟩,⟨Z1166,(R (R Z5306 u63 63) u127 127),Z1166,Z1166⟩,⟨Z2043,Z6342,Z2043,Z2043⟩,⟨(R Z2836 u87 87),Z7141,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z604,(R (R Z4706 u63 63) u127 127),(R Z7763 u92 92),Z604⟩,⟨Z1397,Z5500,Z1397,Z1397⟩,⟨(R u107 Z2237 107),Z6722,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3076,Z7257,Z3076,Z3076⟩⟩,⟨⟨Z883,(R (R Z5055 u63 63) u127 127),Z883,Z883⟩,⟨Z1521,(R Z5728 u102 102),Z1521,Z1521⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6856,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3458,(R Z7368 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z161,Z3793,Z7532,Z161⟩,⟨Z1102,Z5198,Z1102,Z1102⟩,⟨Z1849,(R Z6054 u88 88),Z1849,Z1849⟩,⟨Z2667,(R Z6997 u92 92),Z2667,Z2667⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4368 u63 63) u127 127),(R Z7657 u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1223,Z5353,Z1223,Z1223⟩,⟨(R Z2074 u8 8),Z6422,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2852,(R Z7186 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z663 109),Z4925,Z7797,(R u109 Z663 109)⟩,⟨(R u26 Z1417 26),(R Z5546 u87 87),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2269 107),(R (R Z6767 u16 16) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3191 126),(R Z7294 u16 16),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z959,(R Z5082 u78 78),Z959,Z959⟩,⟨Z1575,(R Z5761 u102 102),Z1575,Z1575⟩,⟨(R u113 Z2509 113),Z6902,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3517,(R Z7413 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z7435,(R u65 Z24 65)⟩,⟨Z998,(R Z5129 u78 78),Z998,Z998⟩,⟨Z1627,(R Z5792 u102 102),Z1627,Z1627⟩,⟨(R u49 Z2529 49),(R Z6930 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,Z7580,(R u1 Z206 1)⟩,⟨Z1129,Z5253,Z1129,Z1129⟩,⟨Z1888,(R Z6188 u88 88),Z1888,Z1888⟩,⟨(R u113 Z2718 113),Z7044,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4542,(R Z7692 u92 92),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1312 26),Z5404,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2176,(R Z6484 u88 88),Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z7216,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z756,Z4999,Z756,Z756⟩,⟨Z1481,Z5658,Z1481,Z1481⟩,⟨(R u109 Z2314 109),Z6810,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,(R Z7328 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,Z7454,(R u1 Z42 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5152 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5834 u63 63) u102 102) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),Z6960,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4160 u78 78) u102 102),Z7603,(R Z270 u8 8)⟩,⟨Z1153,Z5280,Z1153,Z1153⟩,⟨Z1967,(R Z6304 u88 88),Z1967,Z1967⟩,⟨(R u126 Z2771 126),Z7098,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4624 u102 102),(R Z7735 u92 92),(R u107 Z558 107)⟩,⟨(R u26 Z1328 26),(R (R Z5463 u63 63) u127 127),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u43 Z2224 43),Z6588,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3009 43),(R Z7236 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u72 Z821 72),(R Z5031 u102 102),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1506,Z5699,Z1506,Z1506⟩,⟨(R u45 Z2333 45),Z6833,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,(R Z7351 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R (R Z7502 u88 88) u92 92),(R u1 Z89 1)⟩,⟨(R Z1089 u87 87),(R Z5172 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1781,Z5972,Z1781,Z1781⟩,⟨Z2651,(R Z6978 u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u72 Z380 72),Z4268,(R (R Z7643 u88 88) u92 92),(R u72 Z380 72)⟩,⟨Z1170,(R (R Z5326 u63 63) u127 127),Z1170,Z1170⟩,⟨Z2048,(R Z6356 u88 88),Z2048,Z2048⟩,⟨Z2840,(R Z7173 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4726 u63 63) u127 127),Z7777,(R Z615 u92 92)⟩,⟨Z1401,(R (R Z5507 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u107 Z2241 107),(R Z6736 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7261,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z922,(R Z5064 u78 78),Z922,Z922⟩,⟨Z1527,(R (R Z5742 u63 63) u127 127),Z1527,Z1527⟩,⟨(R Z2482 u128 128),Z6863,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3464,(R Z7389 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3800,Z7536,(R Z166 u8 8)⟩,⟨Z1106,Z5210,Z1106,Z1106⟩,⟨Z1858,Z6066,Z1858,Z1858⟩,⟨Z2673,Z7002,Z2673,Z2673⟩⟩,⟨⟨Z406,(R Z4386 u87 87),(R Z7667 u88 88),Z406⟩,⟨(R Z1227 u8 8),Z5363,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u72 Z2082 72),Z6436,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2856,(R Z7192 u92 92),Z2856,Z2856⟩⟩,⟨⟨Z688,Z4942,Z7818,Z688⟩,⟨Z1421,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1421,Z1421⟩,⟨(R u107 Z2273 107),Z6779,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3203 126),(R Z7298 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z972,(R Z5096 u78 78),Z972,Z972⟩,⟨Z1583,(R (R (R Z5767 u63 63) u102 102) u127 127),Z1583,Z1583⟩,⟨(R u113 Z2513 113),Z6906,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z7417,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,Z7439,(R u65 Z29 65)⟩,⟨Z1002,(R Z5133 u78 78),Z1002,Z1002⟩,⟨(R u64 Z1634 64),(R (R Z5806 u63 63) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2550 113),(R Z6936 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3890,Z7586,(R u65 Z227 65)⟩,⟨Z1139,Z5264,Z1139,Z1139⟩,⟨(R u109 Z1931 109),(R Z6236 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z7055 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,(R Z4560 u102 102),Z7701,Z512⟩,⟨(R u26 Z1316 26),Z5412,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2200,Z6518,Z2200,Z2200⟩,⟨Z2942,Z7220,Z2942,Z2942⟩⟩,⟨⟨Z772,(R (R Z5011 u63 63) u127 127),Z772,Z772⟩,⟨Z1490,(R Z5664 u102 102),Z1490,Z1490⟩,⟨(R u109 Z2319 109),Z6815,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,Z7458,(R u65 Z62 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5158 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1731,Z5844,Z1731,Z1731⟩,⟨(R u113 Z2605 113),Z6964,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4176 u78 78),Z7613,(R u72 Z276 72)⟩,⟨Z1157,(R Z5288 u102 102),Z1157,Z1157⟩,⟨Z2017,Z6314,Z2017,Z2017⟩,⟨(R Z2783 u102 102),Z7119,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4672 u63 63) u127 127),(R Z7739 u92 92),(R Z586 u16 16)⟩,⟨Z1360,Z5478,Z1360,Z1360⟩,⟨(R u107 Z2228 107),Z6620,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),Z7244,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5041 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1513,(R Z5709 u102 102),Z1513,Z1513⟩,⟨(R u109 Z2356 109),(R Z6842 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,(R (R Z7358 u16 16) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z7507 u88 88),(R u65 Z117 65)⟩,⟨(R Z1094 u87 87),(R (R (R Z5177 u63 63) u78 78) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1815 107),Z6006,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2659,Z6984,Z2659,Z2659⟩⟩,⟨⟨(R u72 Z386 72),Z4297,(R (R Z7648 u88 88) u92 92),(R u72 Z386 72)⟩,⟨Z1205,(R Z5331 u87 87),Z1205,Z1205⟩,⟨Z2052,(R Z6404 u88 88),Z2052,Z2052⟩,⟨Z2844,(R Z7177 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u45 Z622 45),(R Z4911 u78 78),Z7783,(R u45 Z622 45)⟩,⟨(R Z1408 u92 92),(R Z5529 u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2245 43),(R Z6748 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7268,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z931 u90 90),(R Z5069 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u26 Z1536 26),(R (R Z5751 u63 63) u127 127),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R Z2486 u128 128),Z6872,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3491,Z7400,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z175,Z3814,(R Z7567 u88 88),Z175⟩,⟨Z1110,Z5216,Z1110,Z1110⟩,⟨Z1873,(R Z6108 u16 16),Z1873,Z1873⟩,⟨Z2677,Z7006,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z446 65),(R Z4408 u87 87),(R Z7674 u88 88),(R u65 Z446 65)⟩,⟨Z1292,Z5375,Z1292,Z1292⟩,⟨Z2092,(R Z6452 u88 88),Z2092,Z2092⟩,⟨(R u64 Z2860 64),Z7196,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4949,Z7837,(R Z695 u16 16)⟩,⟨(R u26 Z1426 26),(R (R (R (R Z5565 u63 63) u87 87) u102 102) u127 127),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2277 107),(R Z6783 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z7305 u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z5103 u78 78) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1599,(R (R Z5773 u63 63) u127 127),Z1599,Z1599⟩,⟨(R u113 Z2517 113),Z6910,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3545,Z7421,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R Z7427 u88 88),(R u1 Z8 1)⟩,⟨Z991,(R (R Z5109 u78 78) u87 87),Z991,Z991⟩,⟨(R (R Z1620 u87 87) u127 127),Z5779,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2522,(R Z6917 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z185 72),Z3825,(R Z7572 u88 88),(R u72 Z185 72)⟩,⟨Z1115,(R Z5225 u87 87),Z1115,Z1115⟩,⟨Z1880,(R Z6170 u16 16),Z1880,Z1880⟩,⟨(R u49 Z2682 49),Z7018,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,Z4476,(R Z7680 u88 88),Z472⟩,⟨(R Z1304 u90 90),(R (R Z5381 u63 63) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6462 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2887 u128 128),(R Z7203 u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4965 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1431,(R Z5577 u87 87),Z1431,Z1431⟩,⟨(R u45 Z2301 45),(R Z6796 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3282 64),(R Z7312 u16 16),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7445 u92 92),Z35⟩,⟨Z1007,(R Z5144 u78 78),Z1007,Z1007⟩,⟨(R Z1646 u16 16),(R (R Z5815 u63 63) u127 127),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2555 113),Z6943,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4118 u63 63) u127 127),(R Z7595 u92 92),(R u65 Z239 65)⟩,⟨(R Z1144 u88 88),Z5270,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1955,(R Z6252 u16 16),Z1955,Z1955⟩,⟨Z2757,(R Z7070 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4588 u63 63) u127 127),Z7723,(R u107 Z545 107)⟩,⟨(R u26 Z1321 26),(R Z5426 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2205,(R Z6540 u92 92),Z2205,Z2205⟩,⟨(R u126 Z2978 126),(R Z7229 u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u72 Z808 72),Z5016,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1497,(R (R Z5671 u63 63) u127 127),Z1497,Z1497⟩,⟨(R u109 Z2325 109),(R Z6823 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,(R (R Z7338 u16 16) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,Z7475,(R u65 Z67 65)⟩,⟨Z1064,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1064,Z1064⟩,⟨Z1755,(R (R Z5856 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z6971 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4208,(R Z7634 u88 88),(R Z323 u8 8)⟩,⟨Z1162,Z5298,Z1162,Z1162⟩,⟨Z2032,Z6332,Z2032,Z2032⟩,⟨Z2816,Z7138,Z2816,Z2816⟩⟩,⟨⟨Z592,Z4696,(R Z7754 u92 92),Z592⟩,⟨Z1382,Z5494,Z1382,Z1382⟩,⟨(R u107 Z2234 107),Z6718,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3065 64),(R Z7253 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5048,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1518,Z5721,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6851,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3454,(R Z7365 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z139,Z3760,(R Z7523 u92 92),Z139⟩,⟨Z1099,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1099,Z1099⟩,⟨Z1833,Z6044,Z1833,Z1833⟩,⟨Z2664,(R Z6993 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u72 Z397 72),(R (R Z4310 u63 63) u127 127),(R Z7654 u88 88),(R u72 Z397 72)⟩,⟨Z1216,(R Z5336 u87 87),Z1216,Z1216⟩,⟨Z2061,Z6414,Z2061,Z2061⟩,⟨(R u64 Z2849 64),(R Z7183 u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4918 u78 78),Z7791,(R u109 Z657 109)⟩,⟨(R u26 Z1414 26),(R (R (R Z5541 u63 63) u87 87) u127 127),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2250 43),Z6758,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3150 109),Z7284,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z941,(R Z5078 u78 78),Z941,Z941⟩,⟨Z1572,Z5757,Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z6892,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,Z7406,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R Z7431 u88 88),(R u65 Z21 65)⟩,⟨Z995,(R (R (R (R Z5114 u63 63) u78 78) u87 87) u127 127),Z995,Z995⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z5785 u63 63) u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2526 49),(R Z6923 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3860,(R Z7576 u88 88),Z194⟩,⟨Z1126,Z5247,Z1126,Z1126⟩,⟨Z1885,Z6175,Z1885,Z1885⟩,⟨(R u113 Z2712 113),Z7032,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z500,Z4502,(R Z7689 u92 92),Z500⟩,⟨(R u26 Z1309 26),(R Z5393 u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6476 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2891 u88 88) u128 128),Z7211,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z752,(R (R (R Z4978 u63 63) u87 87) u127 127),Z752,Z752⟩,⟨Z1470,(R (R (R Z5583 u63 63) u87 87) u127 127),Z1470,Z1470⟩,⟨(R u45 Z2311 45),(R Z6806 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 (R Z3290 u62 62) 64),(R Z7323 u16 16),(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7450 u92 92),(R u1 Z39 1)⟩,⟨Z1019,(R (R Z5149 u78 78) u102 102),Z1019,Z1019⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z5829 u102 102),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨Z2575,Z6950,Z2575,Z2575⟩⟩,⟨⟨Z267,(R Z4142 u78 78),Z7600,Z267⟩,⟨Z1150,Z5274,Z1150,Z1150⟩,⟨Z1964,Z6298,Z1964,Z1964⟩,⟨(R u126 Z2762 126),(R Z7085 u92 92),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4608,Z7728,(R u107 Z554 107)⟩,⟨(R u26 Z1325 26),Z5449,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2214 43),(R Z6556 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2989 126),(R Z7233 u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u72 Z812 72),Z5024,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1501,(R (R Z5692 u63 63) u127 127),Z1501,Z1501⟩,⟨Z2329,(R Z6829 u92 92),Z2329,Z2329⟩,⟨Z3375,(R (R Z7343 u16 16) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7484,(R u65 Z71 65)⟩,⟨Z1076,(R (R Z5168 u78 78) u102 102),Z1076,Z1076⟩,⟨(R Z1778 u102 102),(R (R Z5865 u63 63) u127 127),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2647,(R Z6975 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4252 u63 63) u127 127),(R Z7639 u88 88),(R u72 Z333 72)⟩,⟨Z1167,Z5307,Z1167,Z1167⟩,⟨Z2044,Z6344,Z2044,Z2044⟩,⟨(R (R Z2837 u87 87) u127 127),Z7142,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4708 u63 63) u127 127),(R Z7764 u92 92),(R Z612 u92 92)⟩,⟨Z1398,(R (R Z5502 u63 63) u127 127),Z1398,Z1398⟩,⟨(R u107 Z2238 107),Z6725,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3080,Z7258,Z3080,Z3080⟩⟩,⟨⟨(R u26 Z894 26),(R Z5057 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1522,(R (R (R Z5731 u63 63) u102 102) u127 127),Z1522,Z1522⟩,⟨Z2435,Z6857,Z2435,Z2435⟩,⟨Z3460,(R Z7374 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3794,Z7533,(R Z162 u8 8)⟩,⟨Z1103,Z5203,Z1103,Z1103⟩,⟨Z1850,(R Z6056 u88 88),Z1850,Z1850⟩,⟨Z2669,(R Z6998 u92 92),Z2669,Z2669⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z4374 u87 87),(R Z7658 u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R Z1224 u8 8),Z5358,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2075 u8 8),Z6428,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2853,Z7189,Z2853,Z2853⟩⟩,⟨⟨(R u109 Z664 109),Z4927,Z7798,(R u109 Z664 109)⟩,⟨Z1418,(R Z5547 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2270 107),(R Z6768 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3193 126),(R (R Z7295 u16 16) u88 88),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z960,(R Z5083 u78 78),Z960,Z960⟩,⟨Z1577,(R Z5763 u102 102),Z1577,Z1577⟩,⟨(R u113 Z2510 113),Z6903,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3519,Z7414,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3583,Z7436,(R u65 Z25 65)⟩,⟨Z999,(R (R Z5130 u78 78) u102 102),Z999,Z999⟩,⟨(R u64 Z1629 64),(R (R (R Z5795 u63 63) u102 102) u127 127),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2530 49),Z6933,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,Z7581,(R u65 Z221 65)⟩,⟨Z1130,(R (R Z5257 u63 63) u127 127),Z1130,Z1130⟩,⟨Z1889,Z6200,Z1889,Z1889⟩,⟨(R u113 Z2719 113),Z7045,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4550 u63 63) u127 127),(R Z7693 u92 92),(R Z509 u90 90)⟩,⟨(R u26 Z1313 26),(R (R Z5407 u63 63) u127 127),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2177,(R Z6488 u88 88),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R Z7217 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z758,(R (R Z5001 u63 63) u127 127),Z758,Z758⟩,⟨Z1487,Z5660,Z1487,Z1487⟩,⟨(R u109 Z2315 109),Z6811,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3322,(R Z7329 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,Z7455,(R u1 Z43 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5153 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5836 u63 63) u102 102) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6961 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4166 u78 78),Z7608,(R Z271 u8 8)⟩,⟨Z1154,Z5281,Z1154,Z1154⟩,⟨Z1969,Z6306,Z1969,Z1969⟩,⟨Z2773,(R (R Z7108 u88 88) u92 92),Z2773,Z2773⟩⟩,⟨⟨Z559,(R Z4632 u102 102),(R Z7736 u92 92),Z559⟩,⟨(R u26 Z1330 26),(R (R Z5472 u63 63) u127 127),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2225 43),Z6592,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3028 107),(R Z7238 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z822,(R Z5032 u102 102),Z822,Z822⟩,⟨Z1507,(R (R Z5701 u63 63) u127 127),Z1507,Z1507⟩,⟨(R u45 Z2334 45),Z6837,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3388,(R (R Z7353 u16 16) u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R Z7503 u88 88),(R u1 Z91 1)⟩,⟨(R Z1090 u87 87),(R Z5173 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1782 u102 102),Z5978,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2652,(R Z6980 u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u72 Z381 72),Z4276,(R (R Z7644 u88 88) u92 92),(R u72 Z381 72)⟩,⟨Z1173,(R Z5328 u87 87),Z1173,Z1173⟩,⟨Z2049,(R Z6364 u92 92),Z2049,Z2049⟩,⟨Z2841,(R Z7174 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4728 u63 63) u127 127),Z7778,(R Z616 u92 92)⟩,⟨Z1403,(R Z5521 u87 87),Z1403,Z1403⟩,⟨Z2242,(R Z6738 u92 92),Z2242,Z2242⟩,⟨(R (R Z3101 u92 92) u128 128),Z7262,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z925,(R (R Z5065 u78 78) u102 102),Z925,Z925⟩,⟨(R u26 Z1530 26),Z5744,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2483,Z6869,Z2483,Z2483⟩,⟨Z3465,(R Z7392 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3810,Z7537,(R Z167 u8 8)⟩,⟨Z1107,Z5212,Z1107,Z1107⟩,⟨Z1859,Z6068,Z1859,Z1859⟩,⟨Z2674,Z7003,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4390 u87 87) u102 102),(R Z7668 u88 88),(R u65 Z434 65)⟩,⟨Z1254,(R (R Z5372 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨(R u64 Z2857 64),Z7193,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4944 u102 102),Z7821,(R Z692 u16 16)⟩,⟨Z1423,(R (R Z5561 u87 87) u102 102),Z1423,Z1423⟩,⟨(R u107 Z2274 107),Z6780,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3204 126),(R Z7299 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z982,(R Z5097 u78 78),Z982,Z982⟩,⟨Z1584,Z5768,Z1584,Z1584⟩,⟨(R u113 Z2514 113),(R Z6907 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3533,Z7418,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3614,Z7440,(R u65 Z30 65)⟩,⟨Z1003,(R Z5135 u78 78),Z1003,Z1003⟩,⟨Z1636,Z5807,Z1636,Z1636⟩,⟨(R u113 Z2551 113),Z6937,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4058,(R Z7588 u92 92),(R u65 Z231 65)⟩,⟨Z1140,Z5265,Z1140,Z1140⟩,⟨(R u109 Z1936 109),(R Z6242 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2731,(R (R Z7056 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z519 43),Z4566,Z7702,(R u43 Z519 43)⟩,⟨(R u26 Z1317 26),(R (R Z5414 u63 63) u127 127),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2201,Z6520,Z2201,Z2201⟩,⟨Z2946,Z7223,Z2946,Z2946⟩⟩,⟨⟨Z773,Z5012,Z773,Z773⟩,⟨Z1491,Z5665,Z1491,Z1491⟩,⟨(R u109 Z2320 109),(R (R Z6819 u88 88) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R (R Z7334 u16 16) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z7459,(R u65 Z63 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5159 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1742,(R (R Z5846 u63 63) u127 127),Z1742,Z1742⟩,⟨(R u113 Z2612 113),Z6966,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4180 u78 78),Z7618,(R u72 Z285 72)⟩,⟨Z1158,(R (R (R Z5291 u63 63) u102 102) u127 127),Z1158,Z1158⟩,⟨Z2018,Z6316,Z2018,Z2018⟩,⟨Z2787,Z7126,Z2787,Z2787⟩⟩,⟨⟨(R Z587 u16 16),Z4676,(R Z7742 u92 92),(R Z587 u16 16)⟩,⟨Z1362,(R (R Z5480 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u107 Z2229 107),Z6660,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),Z7246,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5042,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1514,Z5710,Z1514,Z1514⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6843 u92 92),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3436,(R (R Z7360 u16 16) u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R Z7509 u88 88),(R u65 Z126 65)⟩,⟨Z1095,(R Z5178 u78 78),Z1095,Z1095⟩,⟨(R u107 Z1818 107),Z6008,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2660,Z6987,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z388 72),Z4298,(R (R Z7649 u88 88) u92 92),(R u72 Z388 72)⟩,⟨Z1206,(R (R Z5332 u87 87) u102 102),Z1206,Z1206⟩,⟨Z2054,Z6406,Z2054,Z2054⟩,⟨(R u64 Z2845 64),(R (R Z7178 u16 16) u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4913 u78 78) u102 102),Z7784,(R u45 Z625 45)⟩,⟨(R Z1409 u92 92),(R (R (R Z5531 u63 63) u87 87) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2246 43),Z6749,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3105,Z7270,Z3105,Z3105⟩⟩,⟨⟨Z932,(R Z5070 u78 78),Z932,Z932⟩,⟨(R u126 Z1549 126),(R Z5753 u102 102),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u49 Z2490 49),Z6884,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3495,(R Z7401 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3816,(R (R Z7568 u88 88) u92 92),(R u72 Z178 72)⟩,⟨Z1111,Z5218,Z1111,Z1111⟩,⟨Z1875,Z6120,Z1875,Z1875⟩,⟨Z2678,Z7007,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z449 65),(R Z4410 u87 87),(R Z7675 u88 88),(R u65 Z449 65)⟩,⟨Z1293,Z5376,Z1293,Z1293⟩,⟨(R u72 Z2093 72),(R (R Z6454 u88 88) u92 92),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2867,Z7197,Z2867,Z2867⟩⟩,⟨⟨Z696,(R (R Z4951 u63 63) u127 127),Z7843,Z696⟩,⟨(R u26 Z1427 26),(R (R (R Z5571 u63 63) u87 87) u127 127),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2278 107),Z6784,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z7307 u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z986,(R (R Z5104 u78 78) u87 87),Z986,Z986⟩,⟨Z1601,Z5774,Z1601,Z1601⟩,⟨(R u113 Z2518 113),Z6911,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,(R Z7423 u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R Z7428 u88 88),(R u1 Z18 1)⟩,⟨Z992,(R (R Z5110 u78 78) u87 87),Z992,Z992⟩,⟨(R Z1621 u127 127),Z5780,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2523 49),(R Z6919 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3830,(R Z7573 u88 88),(R u72 Z186 72)⟩,⟨Z1119,(R Z5231 u87 87),Z1119,Z1119⟩,⟨Z1882,(R Z6172 u16 16),Z1882,Z1882⟩,⟨(R u49 Z2688 49),Z7022,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u26 Z475 26),Z4480,(R Z7682 u88 88),(R u26 Z475 26)⟩,⟨(R Z1305 u90 90),Z5383,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6464 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7205 u92 92),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4973 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1432,(R Z5578 u87 87),Z1432,Z1432⟩,⟨(R u45 Z2306 45),Z6797,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3283 64),(R Z7317 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7447 u92 92),(R u1 Z36 1)⟩,⟨Z1008,(R Z5145 u78 78),Z1008,Z1008⟩,⟨Z1654,(R Z5819 u102 102),Z1654,Z1654⟩,⟨(R u113 Z2556 113),Z6944,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,(R (R Z4120 u63 63) u127 127),Z7597,Z244⟩,⟨(R Z1145 u88 88),Z5271,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,(R (R Z6256 u16 16) u92 92),Z1956,Z1956⟩,⟨(R Z2758 u62 62),Z7071,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4592 u102 102),Z7724,(R u107 Z547 107)⟩,⟨(R u26 Z1322 26),(R Z5427 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2206,(R Z6548 u92 92),Z2206,Z2206⟩,⟨(R u126 Z2983 126),(R Z7230 u88 88),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z809,Z5017,Z809,Z809⟩,⟨Z1498,(R (R Z5679 u63 63) u127 127),Z1498,Z1498⟩,⟨(R u109 Z2326 109),(R Z6824 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,(R (R Z7339 u16 16) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,Z7477,(R u65 Z68 65)⟩,⟨Z1065,(R (R Z5165 u78 78) u102 102),Z1065,Z1065⟩,⟨Z1756,(R (R Z5859 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2626,(R (R Z6972 u88 88) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z328 72),Z4234,(R Z7635 u88 88),(R u72 Z328 72)⟩,⟨Z1163,(R (R Z5302 u63 63) u127 127),Z1163,Z1163⟩,⟨Z2038,Z6334,Z2038,Z2038⟩,⟨Z2819,Z7139,Z2819,Z2819⟩⟩,⟨⟨Z596,Z4698,(R Z7759 u92 92),Z596⟩,⟨Z1383,(R (R Z5498 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u107 Z2235 107),(R Z6719 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3067,(R Z7254 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5050 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1519,(R (R Z5724 u63 63) u127 127),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6852,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3455,(R Z7366 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R Z7525 u92 92),Z141⟩,⟨Z1100,(R (R (R Z5189 u63 63) u78 78) u127 127),Z1100,Z1100⟩,⟨Z1837,Z6050,Z1837,Z1837⟩,⟨Z2665,(R Z6994 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R Z4312 u63 63) u127 127),(R Z7655 u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1219,(R Z5337 u87 87),Z1219,Z1219⟩,⟨Z2063,Z6416,Z2063,Z2063⟩,⟨Z2850,(R Z7184 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4920 u63 63) u78 78) u127 127),Z7792,(R u109 Z659 109)⟩,⟨(R u26 Z1415 26),(R (R Z5543 u87 87) u102 102),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2251 43),Z6761,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3151 109),Z7287,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z957,(R Z5079 u78 78),Z957,Z957⟩,⟨Z1573,Z5758,Z1573,Z1573⟩,⟨(R u113 Z2507 113),Z6898,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,(R Z7411 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7432 u88 88),(R u65 Z22 65)⟩,⟨Z996,(R Z5127 u78 78),Z996,Z996⟩,⟨Z1625,(R (R Z5787 u63 63) u127 127),Z1625,Z1625⟩,⟨(R u49 Z2527 49),(R Z6925 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R Z7578 u92 92),(R u1 Z195 1)⟩,⟨Z1127,Z5248,Z1127,Z1127⟩,⟨Z1886,Z6176,Z1886,Z1886⟩,⟨(R u113 Z2713 113),(R Z7037 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4510 u63 63) u127 127),(R Z7690 u92 92),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1310 26),(R (R (R Z5396 u63 63) u102 102) u127 127),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2155,(R Z6478 u88 88),Z2155,Z2155⟩,⟨(R (R Z2892 u88 88) u128 128),Z7212,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z753,Z4992,Z753,Z753⟩,⟨Z1471,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1471,Z1471⟩,⟨(R u45 Z2312 45),Z6807,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,(R Z7325 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z7451 u92 92),(R u1 Z40 1)⟩,⟨Z1025,(R Z5150 u78 78),Z1025,Z1025⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z5831 u63 63) u102 102) u127 127),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2576 49),Z6956,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4144 u78 78),Z7601,(R Z268 u8 8)⟩,⟨Z1151,(R (R Z5276 u63 63) u127 127),Z1151,Z1151⟩,⟨Z1965,Z6300,Z1965,Z1965⟩,⟨Z2764,Z7086,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4618 u63 63) u127 127),(R Z7733 u92 92),(R u107 Z556 107)⟩,⟨(R u26 Z1326 26),(R (R Z5453 u63 63) u127 127),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2218 43),Z6580,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2996 u90 90),(R Z7234 u88 88),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z813,Z5026,Z813,Z813⟩,⟨Z1503,Z5693,Z1503,Z1503⟩,⟨(R u45 Z2330 45),Z6830,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3378,(R Z7344 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3710,(R Z7489 u88 88),Z87⟩,⟨Z1077,(R (R Z5169 u78 78) u102 102),Z1077,Z1077⟩,⟨(R Z1779 u102 102),(R (R Z5867 u63 63) u127 127),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2648,(R Z6976 u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u72 Z335 72),(R Z4258 u87 87),(R Z7640 u88 88),(R u72 Z335 72)⟩,⟨Z1168,(R (R Z5309 u63 63) u127 127),Z1168,Z1168⟩,⟨Z2046,Z6352,Z2046,Z2046⟩,⟨(R (R Z2838 u87 87) u127 127),Z7148,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z613,(R (R Z4718 u63 63) u127 127),Z7773,Z613⟩,⟨Z1399,Z5503,Z1399,Z1399⟩,⟨(R u107 Z2239 107),Z6727,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3092,Z7259,Z3092,Z3092⟩⟩,⟨⟨Z906,(R Z5061 u78 78),Z906,Z906⟩,⟨(R u26 Z1524 26),Z5735,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u64 Z2452 64),Z6858,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3462,(R Z7375 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3795,Z7534,(R Z163 u8 8)⟩,⟨Z1104,Z5204,Z1104,Z1104⟩,⟨Z1853,(R Z6062 u92 92),Z1853,Z1853⟩,⟨Z2671,(R Z6999 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z4378 u87 87),(R Z7663 u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R Z1225 u8 8),Z5360,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2080,Z6430,Z2080,Z2080⟩,⟨(R u64 Z2854 64),(R Z7190 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4936 u63 63) u127 127),Z7803,(R Z665 u78 78)⟩,⟨Z1419,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1419,Z1419⟩,⟨(R u107 Z2271 107),(R Z6770 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3201 126),(R Z7296 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z970,(R Z5084 u78 78),Z970,Z970⟩,⟨Z1578,(R Z5764 u102 102),Z1578,Z1578⟩,⟨(R u113 Z2511 113),Z6904,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3524,Z7415,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z7437,(R u65 Z27 65)⟩,⟨Z1000,(R Z5131 u78 78),Z1000,Z1000⟩,⟨Z1630,Z5798,Z1630,Z1630⟩,⟨(R u49 Z2532 49),(R Z6934 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,Z7583,(R u65 Z225 65)⟩,⟨Z1131,Z5258,Z1131,Z1131⟩,⟨(R u45 Z1892 45),Z6218,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),Z7050,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4552 u63 63) u127 127),(R Z7695 u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1314 26),Z5408,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2178,(R Z6496 u92 92),Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z7218,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z762,Z5002,Z762,Z762⟩,⟨Z1488,(R (R Z5662 u63 63) u127 127),Z1488,Z1488⟩,⟨(R u109 Z2316 109),Z6812,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3326,(R Z7330 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3660,Z7456,(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),(R Z5154 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5842 u63 63) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),Z6962,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z272,(R Z4168 u78 78),Z7610,Z272⟩,⟨Z1155,(R (R Z5284 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1996,Z6308,Z1996,Z1996⟩,⟨(R u126 Z2775 126),(R Z7109 u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z565,(R (R (R Z4646 u63 63) u102 102) u127 127),(R Z7737 u92 92),Z565⟩,⟨(R u26 Z1332 26),Z5476,(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u107 Z2226 107),Z6614,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3033 107),Z7239,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u72 Z823 72),(R (R (R Z5035 u63 63) u102 102) u127 127),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1509,(R (R Z5704 u63 63) u127 127),Z1509,Z1509⟩,⟨(R u45 Z2336 45),(R Z6839 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3432,(R (R Z7354 u16 16) u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R Z7504 u88 88),(R u1 Z100 1)⟩,⟨(R Z1091 u87 87),(R Z5174 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1784,(R Z5984 u88 88),Z1784,Z1784⟩,⟨Z2653,(R Z6982 u92 92),Z2653,Z2653⟩⟩,⟨⟨(R u72 Z383 72),Z4280,(R (R Z7646 u88 88) u92 92),(R u72 Z383 72)⟩,⟨Z1202,(R Z5329 u87 87),Z1202,Z1202⟩,⟨Z2050,Z6372,Z2050,Z2050⟩,⟨(R u64 Z2842 64),(R Z7175 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4907 u78 78) u87 87),Z7779,(R Z617 u92 92)⟩,⟨Z1404,(R Z5522 u87 87),Z1404,Z1404⟩,⟨(R u43 Z2243 43),Z6739,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3102 u92 92),Z7263,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z928,(R Z5067 u78 78),Z928,Z928⟩,⟨(R u26 Z1531 26),(R (R Z5746 u63 63) u127 127),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R Z2484 u128 128),Z6870,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3488,Z7398,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3811,Z7552,(R u72 Z172 72)⟩,⟨Z1108,Z5213,Z1108,Z1108⟩,⟨Z1862,Z6086,Z1862,Z1862⟩,⟨Z2675,Z7004,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z437 65),(R Z4400 u87 87),(R Z7669 u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1255 26),Z5373,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u72 Z2084 72),Z6442,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u64 Z2858 64),Z7194,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4947,Z7833,(R Z693 u16 16)⟩,⟨(R u26 Z1424 26),(R (R Z5562 u87 87) u102 102),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2275 107),(R Z6781 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7302 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R Z983 u87 87),(R Z5099 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1586,Z5769,Z1586,Z1586⟩,⟨(R u113 Z2515 113),Z6908,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,Z7419,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,Z7441,(R u65 Z31 65)⟩,⟨Z1004,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1004,Z1004⟩,⟨(R u64 Z1638 64),(R (R Z5810 u63 63) u127 127),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2552 113),Z6938,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4062,(R Z7589 u92 92),(R u65 Z232 65)⟩,⟨Z1141,(R (R Z5267 u63 63) u127 127),Z1141,Z1141⟩,⟨(R Z1939 u102 102),(R Z6244 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2734,(R Z7059 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z522 43),Z4568,Z7703,(R u43 Z522 43)⟩,⟨(R u26 Z1318 26),(R (R Z5416 u63 63) u127 127),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2202,Z6526,Z2202,Z2202⟩,⟨(R u26 Z2962 26),Z7225,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z774,(R Z5013 u102 102),Z774,Z774⟩,⟨Z1493,Z5666,Z1493,Z1493⟩,⟨(R u109 Z2321 109),(R Z6820 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,(R (R Z7335 u16 16) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,Z7464,(R u65 Z64 65)⟩,⟨Z1042,(R Z5160 u78 78),Z1042,Z1042⟩,⟨Z1745,(R (R Z5851 u63 63) u127 127),Z1745,Z1745⟩,⟨(R u113 Z2613 113),Z6967,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R Z4186 u63 63) u78 78) u127 127),Z7625,(R (R Z298 u78 78) u102 102)⟩,⟨Z1159,Z5293,Z1159,Z1159⟩,⟨Z2020,Z6318,Z2020,Z2020⟩,⟨Z2797,(R Z7128 u92 92),Z2797,Z2797⟩⟩,⟨⟨(R Z588 u16 16),Z4684,(R Z7744 u92 92),(R Z588 u16 16)⟩,⟨Z1365,(R Z5483 u102 102),Z1365,Z1365⟩,⟨(R u107 Z2230 107),Z6714,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3047 u127 127),(R Z7248 u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5044,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1515,Z5711,Z1515,Z1515⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6846 u92 92),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3439,(R Z7362 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z7512 u92 92),(R u65 Z127 65)⟩,⟨Z1096,(R Z5180 u78 78),Z1096,Z1096⟩,⟨(R u107 Z1827 107),Z6036,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2661,Z6988,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z390 72),Z4299,(R (R Z7650 u88 88) u92 92),(R u72 Z390 72)⟩,⟨Z1208,(R Z5333 u87 87),Z1208,Z1208⟩,⟨Z2055,Z6408,Z2055,Z2055⟩,⟨Z2846,(R Z7179 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u45 Z627 45),(R Z4915 u78 78),Z7785,(R u45 Z627 45)⟩,⟨(R Z1410 u92 92),(R Z5532 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2247 43),Z6750,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7272,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5072 u63 63) u78 78) u127 127),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u126 Z1554 126),Z5754,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2491 49),Z6887,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3496,Z7402,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3817,(R Z7569 u88 88),(R u72 Z179 72)⟩,⟨Z1112,Z5219,Z1112,Z1112⟩,⟨Z1876,(R Z6124 u88 88),Z1876,Z1876⟩,⟨Z2679,Z7012,Z2679,Z2679⟩⟩,⟨⟨Z455,(R (R (R Z4418 u63 63) u87 87) u127 127),(R Z7676 u88 88),Z455⟩,⟨Z1296,Z5377,Z1296,Z1296⟩,⟨(R u72 Z2094 72),(R (R Z6456 u88 88) u92 92),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2869,Z7198,Z2869,Z2869⟩⟩,⟨⟨(R Z697 u16 16),Z4960,Z7844,(R Z697 u16 16)⟩,⟨(R u26 Z1428 26),(R Z5572 u87 87),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2294,Z6788,Z2294,Z2294⟩,⟨(R u126 Z3209 126),(R (R Z7308 u16 16) u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5105 u78 78) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1604,Z5775,Z1604,Z1604⟩,⟨(R u113 Z2519 113),Z6913,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3547,(R (R Z7424 u88 88) u92 92),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38587 ok38587)
