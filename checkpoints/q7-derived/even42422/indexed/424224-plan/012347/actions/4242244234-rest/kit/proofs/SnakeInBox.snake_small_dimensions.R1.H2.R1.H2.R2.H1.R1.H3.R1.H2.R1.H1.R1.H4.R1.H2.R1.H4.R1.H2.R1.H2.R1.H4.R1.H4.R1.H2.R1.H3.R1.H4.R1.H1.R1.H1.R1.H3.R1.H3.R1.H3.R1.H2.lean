import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s32871 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203057) (lf 8389847126954032) (lf 3589)) (node (lf 8104935923207842) (lf 8947707548285968) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 33603806378) (lf 13217256472620) (lf 33603806378) (lf 33603806378)) (node (lf 32815701) (lf 11704333781004) (lf 32815701) (lf 32815701))) (node (node (lf 20573393541) (lf 211313) (lf 8389849006002238) (lf 20573393541)) (node (lf 6588487205) (lf 6766277536267288) (lf 6588487205) (lf 6588487205)) (node (lf 34544646841) (lf 7473267544726582) (lf 34544646841) (lf 34544646841)) (node (lf 62770855) (lf 32809996300) (lf 62770855) (lf 62770855))) (node (node (lf 12853775) (lf 17480959458328) (lf 12853775) (lf 12853775)) (node (lf 23533014671) (lf 20433661976) (lf 23533014671) (lf 23533014671)) (node (lf 54859) (lf 34124396664) (lf 54859) (lf 54859)) (node (lf 17486885526702) (lf 17614509198372) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 14868143221896) (lf 15418975371328) (lf 14868143221896) (lf 14868143221896)) (node (lf 21173666604052) (lf 6415398032922664) (lf 21173666604052) (lf 21173666604052)) (node (lf 29181184661) (lf 17614233421832) (lf 29181184661) (lf 29181184661)) (node (lf 34560931567) (lf 8175715893671974) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 83595) (lf 211265) (lf 8390122273298482) (lf 83595)) (node (lf 6587435529) (lf 7259819748120592) (lf 6587435529) (lf 6587435529)) (node (lf 8740691487) (lf 14591647066156) (lf 8740691487) (lf 8740691487)) (node (lf 15491736383696) (lf 16240104983564) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 44899979) (lf 211325) (lf 8390124689217604) (lf 44899979)) (node (lf 8199096845) (lf 11565305712664) (lf 8199096845) (lf 8199096845)) (node (lf 5840189336398889988) (lf 13769697693760) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16042568028328) (lf 17614234994702) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 23660403848) (lf 17476666063902) (lf 23660403848) (lf 23660403848)) (node (lf 8737021481) (lf 7048715393062942) (lf 8737021481) (lf 8737021481)) (node (lf 32132931275) (lf 34418283562) (lf 32132931275) (lf 32132931275)) (node (lf 124531) (lf 8315765919867940) (lf 124531) (lf 124531))) (node (node (lf 29846224526) (lf 17481633430600) (lf 29846224526) (lf 29846224526)) (node (lf 24878337687) (lf 6767928951204904) (lf 24878337687) (lf 24878337687)) (node (lf 111303) (lf 16791210319880) (lf 111303) (lf 111303)) (node (lf 199555) (lf 8315629286219818) (lf 199555) (lf 199555)))) (node (node (node (lf 51712645) (lf 218445) (lf 17620151607352) (lf 51712645)) (node (lf 24874667657) (lf 7471613176998928) (lf 24874667657) (lf 24874667657)) (node (lf 25954180767) (lf 7894516866514990) (lf 25954180767) (lf 25954180767)) (node (lf 124651) (lf 14317294477324) (lf 124651) (lf 124651))) (node (node (lf 4866635143709728262) (lf 11222518873104) (lf 17623922301032) (lf 4866635143709728262)) (node (lf 16241464267940) (lf 11977621527576) (lf 16241464267940) (lf 16241464267940)) (node (lf 102985) (lf 17480549988416) (lf 102985) (lf 102985)) (node (lf 121453) (lf 16798728114190) (lf 121453) (lf 121453))) (node (node (lf 28628560517) (lf 14594746656812) (lf 28628560517) (lf 28628560517)) (node (lf 25950510761) (lf 7471615056047134) (lf 25950510761) (lf 25950510761)) (node (lf 21274185) (lf 34421712492) (lf 21274185) (lf 21274185)) (node (lf 33353271) (lf 17617461999652) (lf 33353271) (lf 33353271))) (node (node (lf 22051) (lf 30107564128) (lf 22051) (lf 22051)) (node (lf 16257413687) (lf 13766475419688) (lf 16257413687) (lf 16257413687)) (node (lf 31769177) (lf 17617454659592) (lf 31769177) (lf 31769177)) (node (lf 198925) (lf 34423788586) (lf 198925) (lf 198925)))) (node (node (node (lf 52252295) (lf 217431) (lf 8388199470112828) (lf 52252295)) (node (lf 8175442375036040) (lf 8950593766330384) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 17071677) (lf 8952247060316206) (lf 17071677) (lf 17071677)) (node (lf 61196965) (lf 15968178829324) (lf 61196965) (lf 61196965))) (node (node (lf 27829018247) (lf 13421544225816) (lf 27829018247) (lf 27829018247)) (node (lf 14914706987) (lf 7261744967225368) (lf 14914706987) (lf 14914706987)) (node (lf 31327621829) (lf 8951426721556558) (lf 31327621829) (lf 31327621829)) (node (lf 33349199) (lf 17617457805332) (lf 33349199) (lf 33349199))) (node (node (lf 6414433838244998) (lf 26218131502) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 10774259140674578) (lf 13765134290974) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 30253879953) (lf 6483700898339848) (lf 30253879953) (lf 30253879953)) (node (lf 66975475) (lf 17623904475172) (lf 66975475) (lf 66975475))) (node (node (lf 15690632610948) (lf 7469551592681488) (lf 15690632610948) (lf 15690632610948)) (node (lf 25952604825) (lf 7893279647489068) (lf 25952604825) (lf 25952604825)) (node (lf 6237280849675981850) (lf 16799263414280) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 199973) (lf 17617465145392) (lf 199973) (lf 199973))))) (node (node (node (node (lf 34315) (lf 205107) (lf 16799273900080) (lf 34315)) (node (lf 86569) (lf 6766963657297936) (lf 86569) (lf 86569)) (node (lf 32801341) (lf 7472853885685804) (lf 32801341) (lf 32801341)) (node (lf 113365) (lf 12941289080844) (lf 113365) (lf 113365))) (node (node (lf 27022140041) (lf 218023) (lf 16799277570110) (lf 27022140041)) (node (lf 8199099941) (lf 7892177451498520) (lf 8199099941) (lf 8199099941)) (node (lf 17618139969720) (lf 14592988194870) (lf 17618139969720) (lf 17618139969720)) (node (lf 31773287) (lf 34421659660) (lf 31773287) (lf 31773287))) (node (node (lf 6581131785) (lf 13423693290526) (lf 6581131785) (lf 6581131785)) (node (lf 32123999887) (lf 6133646834028574) (lf 32123999887) (lf 32123999887)) (node (lf 21269005) (lf 28368203788) (lf 21269005) (lf 21269005)) (node (lf 29153841) (lf 6626366291203108) (lf 29153841) (lf 29153841))) (node (node (lf 112788) (lf 25812596800) (lf 112788) (lf 112788)) (node (lf 7664854567) (lf 7470929203451944) (lf 7664854567) (lf 7664854567)) (node (lf 8600134121530564) (lf 8174200038640648) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34560925375) (lf 17617730960422) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 6836920372497540) (lf 222127) (lf 34423792690) (lf 6836920372497540)) (node (lf 14103628297) (lf 11839109879824) (lf 14103628297) (lf 14103628297)) (node (lf 17062194735) (lf 8952246791880748) (lf 17062194735) (lf 17062194735)) (node (lf 52837) (lf 12667215434764) (lf 52837) (lf 52837))) (node (node (lf 4463115) (lf 217469) (lf 34423801924) (lf 4463115)) (node (lf 5408123594653062156) (lf 6767239608948760) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 14595424355460) (lf 14182013508672) (lf 14595424355460) (lf 14595424355460)) (node (lf 29153899) (lf 17615845613582) (lf 29153899) (lf 29153899))) (node (node (lf 27963499144) (lf 13770111881256) (lf 27963499144) (lf 27963499144)) (node (lf 12869137) (lf 11840987879454) (lf 12869137) (lf 12869137)) (node (lf 32132404879) (lf 34418287666) (lf 32132404879) (lf 32132404879)) (node (lf 64874163) (lf 7331015810904100) (lf 64874163) (lf 64874163))) (node (node (lf 25443865) (lf 27700031566) (lf 25443865) (lf 25443865)) (node (lf 33201942183) (lf 12529524829224) (lf 33201942183) (lf 33201942183)) (node (lf 126675) (lf 6627324605788168) (lf 126675) (lf 126675)) (node (lf 205711) (lf 8175441552633898) (lf 205711) (lf 205711)))) (node (node (node (lf 13491068014725) (lf 216399) (lf 8390123078604856) (lf 13491068014725)) (node (lf 31319216805) (lf 8949356815739920) (lf 31319216805) (lf 31319216805)) (node (lf 50163359) (lf 7895066622332974) (lf 50163359) (lf 50163359)) (node (lf 124579) (lf 34405900300) (lf 124579) (lf 124579))) (node (node (lf 27821153931) (lf 13216054804496) (lf 17624191786092) (lf 27821153931)) (node (lf 89647) (lf 7471614250740760) (lf 89647) (lf 89647)) (node (lf 14112033289) (lf 14183088299080) (lf 14112033289) (lf 14112033289)) (node (lf 32823853) (lf 34423774222) (lf 32823853) (lf 32823853))) (node (node (lf 8139287) (lf 26217607212) (lf 8139287) (lf 8139287)) (node (lf 23801975441) (lf 8949358694788126) (lf 23801975441) (lf 23801975441)) (node (lf 41545) (lf 9776422983688) (lf 41545) (lf 41545)) (node (lf 66973367) (lf 7331840444631076) (lf 66973367) (lf 66973367))) (node (node (lf 87715) (lf 51181688) (lf 87715) (lf 87715)) (node (lf 17068569) (lf 14591109146664) (lf 17068569) (lf 17068569)) (node (lf 31765017) (lf 8316999112361992) (lf 31765017) (lf 31765017)) (node (lf 206093) (lf 6697698719199280) (lf 206093) (lf 206093)))) (node (node (node (lf 5509489161) (lf 213345) (lf 8389848737566780) (lf 5509489161)) (node (lf 10488109895271434) (lf 7895887229528080) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 8740172337) (lf 7261199237939254) (lf 8740172337) (lf 8740172337)) (node (lf 64342725) (lf 14319173532684) (lf 64342725) (lf 64342725))) (node (node (lf 7259957204161670) (lf 13424765463576) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 14914706959) (lf 13764328984600) (lf 14914706959) (lf 14914706959)) (node (lf 31325522569) (lf 27681419342) (lf 31325522569) (lf 31325522569)) (node (lf 6597710727469374510) (lf 8390118246766612) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 14955017) (lf 13770115551286) (lf 14955017) (lf 14955017)) (node (lf 16654588003474) (lf 14177451154462) (lf 16654588003474) (lf 16654588003474)) (node (lf 15421268398224) (lf 16786646899720) (lf 15421268398224) (lf 15421268398224)) (node (lf 128747) (lf 6486041387098150) (lf 128747) (lf 128747))) (node (node (lf 7394315783) (lf 8947295231422480) (lf 7394315783) (lf 7394315783)) (node (lf 13219017609368) (lf 6767929488075820) (lf 13219017609368) (lf 13219017609368)) (node (lf 128733) (lf 11289062546444) (lf 128733) (lf 128733)) (node (lf 200999) (lf 7331842055243824) (lf 200999) (lf 200999))))) (node (node (node (node (lf 75397) (lf 213303) (lf 34423791664) (lf 75397)) (node (lf 14103629349) (lf 7892863572529168) (lf 14103629349) (lf 14103629349)) (node (lf 50690733) (lf 8950597524426796) (lf 50690733) (lf 50690733)) (node (lf 48671) (lf 15964957591564) (lf 48671) (lf 48671))) (node (node (lf 7048438653193348) (lf 213369) (lf 8177094309748804) (lf 7048438653193348)) (node (lf 14645746219) (lf 6063277284020248) (lf 14645746219) (lf 14645746219)) (node (lf 35395) (lf 15417622970422) (lf 35395) (lf 35395)) (node (lf 27562537) (lf 8313701382760462) (lf 27562537) (lf 27562537))) (node (node (lf 10884489741) (lf 13426109218846) (lf 10884489741) (lf 10884489741)) (node (lf 32128196239) (lf 7470652983365662) (lf 32128196239) (lf 32128196239)) (node (lf 11688643993831436) (lf 67223052) (lf 11688643993831436) (lf 11688643993831436)) (node (lf 28627537) (lf 17615046071332) (lf 28627537) (lf 28627537))) (node (node (lf 57768084) (lf 17480549959232) (lf 57768084) (lf 57768084)) (node (lf 5588619149531696150) (lf 8948672842192936) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 61017) (lf 7330049980126216) (lf 61017) (lf 61017)) (node (lf 8989227831901374) (lf 17623368126502) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 18092549) (lf 213321) (lf 16792833521720) (lf 18092549)) (node (lf 14107824649) (lf 7471063421180944) (lf 14107824649) (lf 14107824649)) (node (lf 11197297448213534) (lf 6767929756511278) (lf 11197297448213534) (lf 11197297448213534)) (node (lf 120549) (lf 15965762901004) (lf 120549) (lf 120549))) (node (node (lf 73231) (lf 211867) (lf 17623379136592) (lf 73231)) (node (lf 31856089771) (lf 7893139524179992) (lf 31856089771) (lf 31856089771)) (node (lf 101959) (lf 14594330372160) (lf 101959) (lf 101959)) (node (lf 65919723) (lf 17616919359502) (lf 65919723) (lf 65919723))) (node (node (lf 14455020267667) (lf 26216560680) (lf 14455020267667) (lf 14455020267667)) (node (lf 12868113) (lf 7048852832017438) (lf 12868113) (lf 12868113)) (node (lf 8389164252630158) (lf 32797408824) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64349396) (lf 16792291405860) (lf 64349396) (lf 64349396))) (node (node (lf 17052177) (lf 15421659725908) (lf 17052177) (lf 17052177)) (node (lf 8668024526163094) (lf 7472303592996904) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 126615) (lf 8175436989231112) (lf 126615) (lf 126615)) (node (lf 220075) (lf 8316453919946794) (lf 220075) (lf 220075)))) (node (node (node (lf 10231303) (lf 212309) (lf 17624178154552) (lf 10231303)) (node (lf 24876765833) (lf 7894512839983120) (lf 24876765833) (lf 24876765833)) (node (lf 66944671) (lf 7895478939196462) (lf 66944671) (lf 66944671)) (node (lf 28627557) (lf 12943973445644) (lf 28627557) (lf 28627557))) (node (node (lf 23529857679) (lf 15419373043728) (lf 23529857679) (lf 23529857679)) (node (lf 14911036971) (lf 8949357889481752) (lf 14911036971) (lf 14911036971)) (node (lf 5912387943877872648) (lf 15420037840968) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62248108) (lf 16791213465620) (lf 62248108) (lf 62248108))) (node (node (lf 41759383) (lf 17480964701228) (lf 41759383) (lf 41759383)) (node (lf 13217941772456) (lf 7894514719031326) (lf 13217941772456) (lf 13217941772456)) (node (lf 41489) (lf 12662652016648) (lf 41489) (lf 41489)) (node (lf 25854794584120) (lf 8317827504185380) (lf 25854794584120) (lf 25854794584120))) (node (node (lf 26497573) (lf 5569595485728784) (lf 26497573) (lf 26497573)) (node (lf 31748633) (lf 8952246255009832) (lf 31748633) (lf 31748633)) (node (lf 59093705) (lf 8317823746088968) (lf 59093705) (lf 59093705)) (node (lf 213273) (lf 16792294551600) (lf 213273) (lf 213273)))) (node (node (node (lf 4757210232804084740) (lf 220075) (lf 17623910766652) (lf 4757210232804084740)) (node (lf 10492233332311050) (lf 15412521648144) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 11263474171670576) (lf 13218599698486) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 29151847) (lf 16244131530764) (lf 29151847) (lf 29151847))) (node (node (lf 74257) (lf 14182424550424) (lf 74257) (lf 74257)) (node (lf 32124526251) (lf 14176645848088) (lf 32124526251) (lf 32124526251)) (node (lf 8177645701663940) (lf 15421649502292) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34288291535) (lf 6203878945082404) (lf 34288291535) (lf 34288291535))) (node (node (lf 24870465173) (lf 15419383005238) (lf 24870465173) (lf 24870465173)) (node (lf 16016933) (lf 8951420279105566) (lf 16016933) (lf 16016933)) (node (lf 109267) (lf 6203737748031496) (lf 109267) (lf 109267)) (node (lf 13378667731269692) (lf 16791218184230) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 5299825683971458054) (lf 6414432739015696) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 49637035) (lf 7893829403307052) (lf 49637035) (lf 49637035)) (node (lf 128723) (lf 14312731057164) (lf 128723) (lf 128723)) (node (lf 197931) (lf 16793905170480) (lf 197931) (lf 197931))))) (node (node (node (node (lf 75399) (lf 205117) (lf 16792831948850) (lf 75399)) (node (lf 7661178377) (lf 6133919832889360) (lf 7661178377) (lf 7661178377)) (node (lf 97855) (lf 14179330202668) (lf 97855) (lf 97855)) (node (lf 114335) (lf 12116920650764) (lf 114335) (lf 114335))) (node (node (lf 71179) (lf 219513) (lf 8319481066606660) (lf 71179)) (node (lf 14642600485) (lf 7048439709847576) (lf 14642600485) (lf 14642600485)) (node (lf 100933) (lf 7261750335934528) (lf 100933) (lf 100933)) (node (lf 31332864681) (lf 6696319766251534) (lf 31332864681) (lf 31332864681))) (node (node (lf 23794622089) (lf 15419376713758) (lf 23794622089) (lf 23794622089)) (node (lf 8386960790473870) (lf 8948396622106654) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 6020685853485732934) (lf 34415134756) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 25303559753808) (lf 8174890991509540) (lf 25303559753808) (lf 25303559753808))) (node (node (lf 16530959) (lf 15420057501768) (lf 16530959) (lf 16530959)) (node (lf 24878343831) (lf 7893279110618152) (lf 24878343831) (lf 24878343831)) (node (lf 60951) (lf 6908249828777992) (lf 60951) (lf 60951)) (node (lf 34560655552) (lf 34423786534) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 9710085) (lf 211277) (lf 8317005554812984) (lf 9710085)) (node (lf 31317118629) (lf 8948807059921936) (lf 31317118629) (lf 31317118629)) (node (lf 66945727) (lf 12530331184174) (lf 66945727) (lf 66945727)) (node (lf 120551) (lf 12668020744204) (lf 120551) (lf 120551))) (node (node (lf 10615537167) (lf 219519) (lf 17624184446032) (lf 10615537167)) (node (lf 31856089765) (lf 6767377047903256) (lf 31856089765) (lf 31856089765)) (node (lf 60661447) (lf 15418965147712) (lf 60661447) (lf 60661447)) (node (lf 62772939) (lf 17618529978382) (lf 62772939) (lf 62772939))) (node (node (lf 40184467) (lf 13426112888876) (lf 40184467) (lf 40184467)) (node (lf 5478632320136138768) (lf 11978427882526) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 25469519) (lf 32804538436) (lf 25469519) (lf 25469519)) (node (lf 126583) (lf 7331290688813092) (lf 126583) (lf 126583))) (node (node (lf 19804102078480) (lf 28505339988) (lf 19804102078480) (lf 19804102078480)) (node (lf 17068599) (lf 8950047231737896) (lf 17068599) (lf 17068599)) (node (lf 23374409) (lf 17616917786632) (lf 23374409) (lf 23374409)) (node (lf 201993) (lf 8317828309491754) (lf 201993) (lf 201993)))) (node (node (node (lf 39657095) (lf 221525) (lf 16793908316220) (lf 39657095)) (node (lf 6486041818646664) (lf 7472850127589392) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 34275679903) (lf 14591914453038) (lf 34275679903) (lf 34275679903)) (node (lf 26511909) (lf 34408001548) (lf 26511909) (lf 26511909))) (node (node (lf 27824823947) (lf 26210269200) (lf 27824823947) (lf 27824823947)) (node (lf 8468585999) (lf 7894513913724952) (lf 8468585999) (lf 8468585999)) (node (lf 27030030985) (lf 17481623728200) (lf 27030030985) (lf 27030030985)) (node (lf 29152847) (lf 8316176089247764) (lf 29152847) (lf 29152847))) (node (node (lf 48049811) (lf 13770113454126) (lf 48049811) (lf 48049811)) (node (lf 13217941246096) (lf 7261745772531742) (lf 13217941246096) (lf 13217941246096)) (node (lf 25469457) (lf 16236078438408) (lf 25469457) (lf 25469457)) (node (lf 25854790905912) (lf 8319476771639332) (lf 25854790905912) (lf 25854790905912))) (node (node (lf 30780246661) (lf 6414020422152208) (lf 30780246661) (lf 30780246661)) (node (lf 16255308313) (lf 6767379732257836) (lf 16255308313) (lf 16255308313)) (node (lf 63069) (lf 8389841758244872) (lf 63069) (lf 63069)) (node (lf 210207) (lf 7331292299425840) (lf 210207) (lf 210207)))) (node (node (node (lf 22720877191) (lf 209251) (lf 17618542561342) (lf 22720877191)) (node (lf 45962891) (lf 17474107535376) (lf 45962891) (lf 45962891)) (node (lf 25954185905) (lf 7895067696074806) (lf 25954185905) (lf 25954185905)) (node (lf 64869095) (lf 16245742149644) (lf 64869095) (lf 64869095))) (node (node (lf 10876100109) (lf 26212364312) (lf 10876100109) (lf 10876100109)) (node (lf 25682075279) (lf 8951419473799192) (lf 25682075279) (lf 25682075279)) (node (lf 8177645701663880) (lf 17483234342996) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17486886587598) (lf 6907566392101924) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 12664958429320) (lf 13769707917376) (lf 12664958429320) (lf 12664958429320)) (node (lf 16019989) (lf 21238968350) (lf 16019989) (lf 16019989)) (node (lf 109141) (lf 7329637663262728) (lf 109141) (lf 109141)) (node (lf 13449173917023294) (lf 8175441015762982) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 24606232199) (lf 7469963909544976) (lf 24606232199) (lf 24606232199)) (node (lf 65889963) (lf 7050091661656108) (lf 65889963) (lf 65889963)) (node (lf 25475669) (lf 16237689055244) (lf 25475669) (lf 25475669)) (node (lf 208171) (lf 8388197859500080) (lf 208171) (lf 208171)))))) (node (node (node (node (node (lf 5639) (lf 207153) (lf 16798737027120) (lf 5639)) (node (lf 8104385361822854) (lf 6063276210278416) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 33604330666) (lf 13217257521196) (lf 33604330666) (lf 33604330666)) (node (lf 64093) (lf 12116652214284) (lf 64093) (lf 64093))) (node (node (lf 22720877189) (lf 213361) (lf 16798740697150) (lf 22720877189)) (node (lf 8200149547) (lf 7047752515075096) (lf 8200149547) (lf 8200149547)) (node (lf 34544646833) (lf 7895480012938294) (lf 34544646833) (lf 34544646833)) (node (lf 64868007) (lf 34420609036) (lf 64868007) (lf 64868007))) (node (node (lf 21242383) (lf 11566791020574) (lf 21242383) (lf 21242383)) (node (lf 32123999911) (lf 17475181277208) (lf 32123999911) (lf 32123999911)) (node (lf 54367883) (lf 14527762571272) (lf 54367883) (lf 54367883)) (node (lf 8953285932850350) (lf 6204153822991396) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 14868143220872) (lf 15419385626688) (lf 14868143220872) (lf 14868143220872)) (node (lf 21173666596884) (lf 6767241756432424) (lf 21173666596884) (lf 21173666596884)) (node (lf 32940337813) (lf 6203875186985992) (lf 32940337813) (lf 32940337813)) (node (lf 34560931519) (lf 8316453383075878) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 99979) (lf 213313) (lf 16799274424370) (lf 99979)) (node (lf 14105727525) (lf 7470925982226448) (lf 14105727525) (lf 14105727525)) (node (lf 17062723119) (lf 8951422158153772) (lf 17062723119) (lf 17062723119)) (node (lf 17622443342040) (lf 34403273740) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 53288587) (lf 212349) (lf 16799279142980) (lf 53288587)) (node (lf 14645746213) (lf 8948395816800280) (lf 14645746213) (lf 14645746213)) (node (lf 28641168005) (lf 8950600208781376) (lf 28641168005) (lf 28641168005)) (node (lf 31333126312) (lf 16789869710350) (lf 31333126312) (lf 31333126312))) (node (node (lf 27955371144) (lf 17480961031198) (lf 27955371144) (lf 27955371144)) (node (lf 6589010449) (lf 7259821627168798) (lf 6589010449) (lf 6589010449)) (node (lf 28105873039) (lf 14524551819312) (lf 28105873039) (lf 28105873039)) (node (lf 64875251) (lf 16791486096420) (lf 64875251) (lf 64875251))) (node (node (lf 15281266961550) (lf 17481641819208) (lf 15281266961550) (lf 15281266961550)) (node (lf 33200369319) (lf 7049403930012712) (lf 33200369319) (lf 33200369319)) (node (lf 126681) (lf 6486174799520776) (lf 126681) (lf 126681)) (node (lf 199939) (lf 17615852953642) (lf 199939) (lf 199939)))) (node (node (node (lf 43330181) (lf 210255) (lf 8319479455993912) (lf 43330181)) (node (lf 31321313959) (lf 7893825645210640) (lf 31321313959) (lf 31321313959)) (node (lf 34276212399) (lf 13217524908078) (lf 34276212399) (lf 34276212399)) (node (lf 120515) (lf 16241447165964) (lf 120515) (lf 120515))) (node (node (lf 4866635143709463558) (lf 13421542128656) (lf 17624190737512) (lf 4866635143709463558)) (node (lf 16243075668650) (lf 11977622576152) (lf 16243075668650) (lf 16243075668650)) (node (lf 14112034313) (lf 7473269960645704) (lf 14112034313) (lf 14112034313)) (node (lf 64109) (lf 8390117441460238) (lf 64109) (lf 64109))) (node (node (lf 55913093) (lf 15416291016748) (lf 55913093) (lf 55913093)) (node (lf 23802499729) (lf 7893827524258846) (lf 23802499729) (lf 23802499729)) (node (lf 25469519) (lf 34421718636) (lf 25469519) (lf 25469519)) (node (lf 66973427) (lf 7331428127767588) (lf 66973427) (lf 66973427))) (node (node (lf 26147) (lf 30115952736) (lf 26147) (lf 26147)) (node (lf 16255315497) (lf 13766476468264) (lf 16255315497) (lf 16255315497)) (node (lf 25473561) (lf 7331424369671176) (lf 25473561) (lf 25473561)) (node (lf 199949) (lf 6908392636441648) (lf 199949) (lf 199949)))) (node (node (node (lf 6977933276680327) (lf 212315) (lf 16795518935100) (lf 6977933276680327)) (node (lf 8175442375035016) (lf 7473262444452880) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 8740696625) (lf 23386452014) (lf 8740696625) (lf 8740696625)) (node (lf 64346853) (lf 16243057784844) (lf 64346853) (lf 64346853))) (node (node (lf 27829026447) (lf 11841667356696) (lf 27829026447) (lf 27829026447)) (node (lf 14910510607) (lf 7472851201331224) (lf 14910510607) (lf 14910510607)) (node (lf 28104297097) (lf 15420843147342) (lf 28104297097) (lf 28104297097)) (node (lf 33349167) (lf 16795508449300) (lf 33349167) (lf 33349167))) (node (node (lf 78361) (lf 23396677678) (lf 78361) (lf 78361)) (node (lf 48064147) (lf 8950595645378590) (lf 48064147) (lf 48064147)) (node (lf 30119664840) (lf 6694807132445704) (lf 30119664840) (lf 30119664840)) (node (lf 66975467) (lf 16799539190820) (lf 66975467) (lf 66975467))) (node (node (lf 15691169481860) (lf 7891764060893200) (lf 15691169481860) (lf 15691169481860)) (node (lf 25818393768) (lf 11980305882156) (lf 25818393768) (lf 25818393768)) (node (lf 114397) (lf 17623897135112) (lf 114397) (lf 114397)) (node (lf 202021) (lf 8316592164207664) (lf 202021) (lf 202021))))) (node (node (node (node (lf 4650039322884967428) (lf 212277) (lf 17623907620912) (lf 4650039322884967428)) (node (lf 6587436581) (lf 7048438636105744) (lf 6587436581) (lf 6587436581)) (node (lf 16794286637) (lf 7895066353897516) (lf 16794286637) (lf 16794286637)) (node (lf 49759) (lf 13078728558604) (lf 49759) (lf 49759))) (node (node (lf 27022144137) (lf 219505) (lf 17623911290942) (lf 27022144137)) (node (lf 6051088909) (lf 10878109891608) (lf 6051088909) (lf 6051088909)) (node (lf 17618139969712) (lf 14592989243446) (lf 17618139969712) (lf 17618139969712)) (node (lf 31773285) (lf 32811572236) (lf 31773285) (lf 31773285))) (node (node (lf 10876099081) (lf 12528863702046) (lf 10876099081) (lf 10876099081)) (node (lf 25681546895) (lf 6415121812836382) (lf 25681546895) (lf 25681546895)) (node (lf 28615181) (lf 31730751500) (lf 28615181) (lf 28615181)) (node (lf 29151825) (lf 6696735035905060) (lf 29151825) (lf 29151825))) (node (node (lf 57768084) (lf 26222852160) (lf 57768084) (lf 57768084)) (node (lf 8470687271) (lf 7893141671663656) (lf 8470687271) (lf 8470687271)) (node (lf 7755433910044820) (lf 8314937528044552) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 9024756340350174) (lf 8317003138893862) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 68101) (lf 198981) (lf 6697974670850104) (lf 68101)) (node (lf 7663276553) (lf 8948669620967440) (lf 7663276553) (lf 7663276553)) (node (lf 17062194719) (lf 23118016556) (lf 17062194719) (lf 17062194719)) (node (lf 54887) (lf 12942094390284) (lf 54887) (lf 54887))) (node (node (lf 4463109) (lf 219517) (lf 8319482677219408) (lf 4463109)) (node (lf 5408123594653059084) (lf 7048714587756568) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 15694935983236) (lf 14182014557248) (lf 15694935983236) (lf 15694935983236)) (node (lf 28628523) (lf 16791480329230) (lf 28628523) (lf 28628523))) (node (node (lf 13380115) (lf 15419379335208) (lf 13380115) (lf 13380115)) (node (lf 8737020457) (lf 11840988928030) (lf 8737020457) (lf 8737020457)) (node (lf 8389164252632262) (lf 16246164740152) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 65922739) (lf 8175440747327524) (lf 65922739) (lf 65922739))) (node (node (lf 17055249) (lf 27700033614) (lf 17055249) (lf 17055249)) (node (lf 6697699689188502) (lf 12529525877800) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 108183) (lf 6697693350490120) (lf 108183) (lf 108183)) (node (lf 206083) (lf 8316179042037802) (lf 206083) (lf 206083)))) (node (node (node (lf 69127) (lf 218447) (lf 16799275997240) (lf 69127)) (node (lf 24874666633) (lf 7050087903559696) (lf 24874666633) (lf 24874666633)) (node (lf 66944695) (lf 13767280726062) (lf 66944695) (lf 66944695)) (node (lf 100003) (lf 16241715602444) (lf 100003) (lf 100003))) (node (node (lf 21378702983) (lf 13426105548816) (lf 34423822444) (lf 21378702983)) (node (lf 6589011495) (lf 7893826718952472) (lf 6589011495) (lf 6589011495)) (node (lf 14114132489) (lf 7895894745720904) (lf 14114132489) (lf 14114132489)) (node (lf 62248164) (lf 16789602846740) (lf 62248164) (lf 62248164))) (node (node (lf 14430743) (lf 23128242220) (lf 14430743) (lf 14430743)) (node (lf 25950509713) (lf 7050089782607902) (lf 25950509713) (lf 25950509713)) (node (lf 21271057) (lf 11288257239048) (lf 21271057) (lf 21271057)) (node (lf 64868023) (lf 8317002870458404) (lf 64868023) (lf 64868023))) (node (node (lf 91811) (lf 34142485624) (lf 91811) (lf 91811)) (node (lf 31752761) (lf 14591110195240) (lf 31752761) (lf 31752761)) (node (lf 59093717) (lf 16793894684680) (lf 59093717) (lf 59093717)) (node (lf 197903) (lf 7331017421516848) (lf 197903) (lf 197903)))) (node (node (node (lf 9804456457) (lf 215393) (lf 17623373893692) (lf 9804456457)) (node (lf 10492233332577826) (lf 14587887921168) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 17070649) (lf 7472305472045110) (lf 17070649) (lf 17070649)) (node (lf 64342693) (lf 16243326221324) (lf 64342693) (lf 64342693))) (node (node (lf 7259959083474570) (lf 13216056901656) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 23802500775) (lf 8950594840072216) (lf 23802500775) (lf 23802500775)) (node (lf 31329723081) (lf 17482429034574) (lf 31329723081) (lf 31329723081)) (node (lf 34288293583) (lf 16799266560020) (lf 34288293583) (lf 34288293583))) (node (node (lf 23343625) (lf 14182432414774) (lf 23343625) (lf 23343625)) (node (lf 16020019) (lf 7895889108576286) (lf 16020019) (lf 16020019)) (node (lf 30119661712) (lf 6202638236395528) (lf 30119661712) (lf 30119661712)) (node (lf 26130210412636) (lf 6697147621204006) (lf 26130210412636) (lf 26130210412636))) (node (node (lf 5298136284355380230) (lf 5921851526102032) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25818386584) (lf 7049404466883628) (lf 25818386584) (lf 25818386584)) (node (lf 114379) (lf 12113699413004) (lf 114379) (lf 114379)) (node (lf 202023) (lf 8176266991667248) (lf 202023) (lf 202023))))) (node (node (node (node (lf 83589) (lf 214327) (lf 8316180115779634) (lf 83589)) (node (lf 7663276583) (lf 11564230922256) (lf 7663276583) (lf 7663276583)) (node (lf 99005) (lf 7473266202549292) (lf 99005) (lf 99005)) (node (lf 115423) (lf 16239836547084) (lf 115423) (lf 115423))) (node (node (lf 7048439726935172) (lf 214393) (lf 8388200543854660) (lf 7048439726935172)) (node (lf 14641550861) (lf 6133646028722200) (lf 14641550861) (lf 14641550861)) (node (lf 101059) (lf 8952248134058038) (lf 101059) (lf 101059)) (node (lf 16267907625) (lf 16787453782030) (lf 16267907625) (lf 16267907625))) (node (node (lf 12853769) (lf 14182426123294) (lf 12853769) (lf 12853769)) (node (lf 6697148857535630) (lf 7892865451577374) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 11688645606020108) (lf 34418272276) (lf 11688645606020108) (lf 11688645606020108)) (node (lf 28627505) (lf 6626778608066596) (lf 28627505) (lf 28627505))) (node (node (lf 81439) (lf 17480969944128) (lf 81439) (lf 81439)) (node (lf 5588619561984085014) (lf 6415535471877160) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 61011) (lf 6274931126460424) (lf 61011) (lf 61011)) (node (lf 34560918209) (lf 8390120662685734) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 5511685) (lf 214345) (lf 17617467242552) (lf 5511685)) (node (lf 23800925861) (lf 7893275889392656) (lf 23800925861) (lf 23800925861)) (node (lf 50691767) (lf 7049404735319086) (lf 50691767) (lf 50691767)) (node (lf 124645) (lf 16240641856524) (lf 124645) (lf 124645))) (node (node (lf 6316368399) (lf 213375) (lf 8390126299830352) (lf 6316368399)) (node (lf 25412589221) (lf 11840182573080) (lf 25412589221) (lf 25412589221)) (node (lf 20746823) (lf 14594331420736) (lf 20746823) (lf 20746823)) (node (lf 62248651) (lf 16792822511630) (lf 62248651) (lf 62248651))) (node (node (lf 76309) (lf 13217241782307) (lf 76309) (lf 76309)) (node (lf 17064489) (lf 7471065300229150) (lf 17064489) (lf 17064489)) (node (lf 8389164117101710) (lf 16246165788732) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32946899156) (lf 17616925126692) (lf 32946899156) (lf 32946899156))) (node (node (lf 25440785) (lf 15421668114516) (lf 25440785) (lf 25440785)) (node (lf 8668436978551958) (lf 7894516061208616) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 8670640303869078) (lf 8316174478635016) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 222127) (lf 17617463572522) (lf 222127) (lf 222127)))) (node (node (node (lf 37556871) (lf 214357) (lf 34423795768) (lf 37556871)) (node (lf 31321318057) (lf 13213498376208) (lf 31321318057) (lf 31321318057)) (node (lf 25683648159) (lf 14179597589550) (lf 25683648159) (lf 25683648159)) (node (lf 27576901) (lf 15967641956364) (lf 27576901) (lf 27576901))) (node (node (lf 27824824975) (lf 21915299856) (lf 27824824975) (lf 27824824975)) (node (lf 8468586023) (lf 7050088977301528) (lf 8468586023) (lf 8468586023)) (node (lf 5912387943877871624) (lf 15420038889544) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31871060140) (lf 17615847186452) (lf 31871060140) (lf 31871060140))) (node (node (lf 40185479) (lf 12530341407790) (lf 40185479) (lf 40185479)) (node (lf 12186746441872) (lf 13215377424414) (lf 12186746441872) (lf 12186746441872)) (node (lf 25469513) (lf 13074970449928) (lf 25469513) (lf 25469513)) (node (lf 25854794575928) (lf 8388196248887332) (lf 25854794575928) (lf 25854794575928))) (node (node (lf 5263725831013024772) (lf 5921439209238544) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8739115545) (lf 22581145640) (lf 8739115545) (lf 8739115545)) (node (lf 59093657) (lf 8388192490790920) (lf 59093657) (lf 59093657)) (node (lf 217369) (lf 17616928272432) (lf 217369) (lf 217369)))) (node (node (node (lf 4758337232222555140) (lf 197987) (lf 17624179203132) (lf 4758337232222555140)) (node (lf 45963947) (lf 15412522696720) (lf 45963947) (lf 45963947)) (node (lf 25954187961) (lf 8950049110786102) (lf 25954187961) (lf 25954187961)) (node (lf 27577895) (lf 32800540684) (lf 27577895) (lf 27577895))) (node (node (lf 2285640201) (lf 14594741413912) (lf 2285640201) (lf 2285640201)) (node (lf 25682075303) (lf 7895888303269912) (lf 25682075303) (lf 25682075303)) (node (lf 7614145052117128) (lf 8952252160589908) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 34288291503) (lf 6485353923890212) (lf 34288291503) (lf 34288291503))) (node (node (lf 24870464137) (lf 26220228662) (lf 24870464137) (lf 24870464137)) (node (lf 16016917) (lf 15414400696350) (lf 16016917) (lf 16016917)) (node (lf 108227) (lf 6485212726839304) (lf 108227) (lf 108227)) (node (lf 26130206734396) (lf 8315766188303398) (lf 26130206734396) (lf 26130206734396))) (node (node (lf 5299825684776764422) (lf 6766276462525456) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 65895083) (lf 12530061700140) (lf 65895083) (lf 65895083)) (node (lf 128715) (lf 16236883745804) (lf 128715) (lf 128715)) (node (lf 199979) (lf 17618538891312) (lf 199979) (lf 199979))))) (node (node (node (node (lf 83591) (lf 197951) (lf 17617465669682) (lf 83591)) (node (lf 14107824679) (lf 6415394811697168) (lf 14107824679) (lf 14107824679)) (node (lf 8740695599) (lf 8951009841290284) (lf 8740695599) (lf 8740695599)) (node (lf 115297) (lf 12941557517324) (lf 115297) (lf 115297))) (node (node (lf 3938827) (lf 221561) (lf 8389849811308612) (lf 3938827)) (node (lf 8200149517) (lf 7470652178059288) (lf 8200149517) (lf 8200149517)) (node (lf 22319685) (lf 7472856570040384) (lf 22319685) (lf 22319685)) (node (lf 31333140680) (lf 6907426000357390) (lf 31333140680) (lf 31333140680))) (node (node (lf 28089589385) (lf 26213937182) (lf 28089589385) (lf 28089589385)) (node (lf 90673) (lf 6133921711937566) (lf 90673) (lf 90673)) (node (lf 6020121941324106766) (lf 34418280484) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 25303559741488) (lf 8315628480913444) (lf 25303559741488) (lf 25303559741488))) (node (node (lf 5155429569463331854) (lf 26894725192) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33200369331) (lf 11979769011240) (lf 33200369331) (lf 33200369331)) (node (lf 6165082517612825622) (lf 7330462296989704) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34560655552) (lf 6486041923969066) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 18106885) (lf 212301) (lf 17618540988472) (lf 18106885)) (node (lf 24876765863) (lf 6767925729979408) (lf 24876765863) (lf 24876765863)) (node (lf 25954184879) (lf 7050091930091566) (lf 25954184879) (lf 25954184879)) (node (lf 124647) (lf 12942899699724) (lf 124647) (lf 124647))) (node (node (lf 4866634042318787590) (lf 221567) (lf 34423808080) (lf 4866634042318787590)) (node (lf 31859237549) (lf 7048852026711064) (lf 31859237549) (lf 31859237549)) (node (lf 54365831) (lf 8952249476235328) (lf 54365831) (lf 54365831)) (node (lf 62772907) (lf 8177087061991438) (lf 62772907) (lf 62772907))) (node (node (lf 55913107) (lf 13767023562796) (lf 55913107) (lf 55913107)) (node (lf 23802501801) (lf 6767927609027614) (lf 23802501801) (lf 23802501801)) (node (lf 41551) (lf 34415151172) (lf 41551) (lf 41551)) (node (lf 31780467) (lf 8175715625236516) (lf 31780467) (lf 31780467))) (node (node (lf 19804110991376) (lf 17483252431956) (lf 19804110991376) (lf 19804110991376)) (node (lf 14970409) (lf 7261747114709032) (lf 14970409) (lf 14970409)) (node (lf 31765077) (lf 6909074462504968) (lf 31765077) (lf 31765077)) (node (lf 204041) (lf 17620147937322) (lf 204041) (lf 204041)))) (node (node (node (lf 43851399) (lf 210263) (lf 17618542037052) (lf 43851399)) (node (lf 8175442375036068) (lf 7895062595801104) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 8950050333482142) (lf 8951422426589230) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 62247653) (lf 13081949796364) (lf 62247653) (lf 62247653))) (node (node (lf 27829018251) (lf 17476662393872) (lf 27829018251) (lf 27829018251)) (node (lf 8468059687) (lf 13214572118040) (lf 8468059687) (lf 8468059687)) (node (lf 31327621831) (lf 17481623730248) (lf 31327621831) (lf 31327621831)) (node (lf 29152815) (lf 16792287211540) (lf 29152815) (lf 29152815))) (node (node (lf 41758343) (lf 14182430317614) (lf 41758343) (lf 41758343)) (node (lf 91699) (lf 7472852006637598) (lf 91699) (lf 91699)) (node (lf 30253883081) (lf 34395396104) (lf 30253883081) (lf 30253883081)) (node (lf 128635) (lf 17623367602212) (lf 128635) (lf 128635))) (node (node (lf 11842341913732) (lf 6765864145661968) (lf 11842341913732) (lf 11842341913732)) (node (lf 25952612009) (lf 7048854711065644) (lf 25952612009) (lf 25952612009)) (node (lf 63059) (lf 16798726541320) (lf 63059) (lf 63059)) (node (lf 217375) (lf 8175717235849264) (lf 217375) (lf 217375)))) (node (node (node (lf 22722974343) (lf 209257) (lf 8317830993846334) (lf 22722974343)) (node (lf 61693611) (lf 17474107537424) (lf 61693611) (lf 61693611)) (node (lf 34544647865) (lf 13768354467894) (lf 34544647865) (lf 34544647865)) (node (lf 61198023) (lf 32803692556) (lf 61198023) (lf 61198023))) (node (node (lf 4464137) (lf 21917399064) (lf 4464137) (lf 4464137)) (node (lf 32128197295) (lf 15413595389976) (lf 32128197295) (lf 32128197295)) (node (lf 8177645701662856) (lf 30097338464) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 17486886587566) (lf 7329778860313636) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 14863981684872) (lf 13770118172736) (lf 14863981684872) (lf 14863981684872)) (node (lf 14961173) (lf 17475986583582) (lf 14961173) (lf 14961173)) (node (lf 11969020535546948) (lf 8174062599686152) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 13449173914926142) (lf 8316178505166886) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 31052357287) (lf 7892176377756688) (lf 31052357287) (lf 31052357287)) (node (lf 25550742698) (lf 7261197895761964) (lf 25550742698) (lf 25550742698)) (node (lf 49757) (lf 32787933196) (lf 49757) (lf 49757)) (node (lf 216365) (lf 16795515789360) (lf 216365) (lf 216365)))))) (node (node (node (node (node (lf 9735) (lf 208177) (lf 17623370747952) (lf 9735)) (node (lf 8104935117636742) (lf 6133644954980368) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 96829) (lf 8950047768608812) (lf 96829) (lf 96829)) (node (lf 59095765) (lf 12254091692044) (lf 59095765) (lf 59095765))) (node (node (lf 22722978441) (lf 215409) (lf 17623374417982) (lf 22722978441)) (node (lf 6588487181) (lf 7258858749180952) (lf 6588487181) (lf 6588487181)) (node (lf 34544644785) (lf 14180672379958) (lf 34544644785) (lf 34544644785)) (node (lf 60657319) (lf 16386939738124) (lf 60657319) (lf 60657319))) (node (node (lf 10884489743) (lf 13423424854046) (lf 10884489743) (lf 10884489743)) (node (lf 25681548943) (lf 17475181279256) (lf 25681548943) (lf 25681548943)) (node (lf 16108059722890) (lf 15352396292104) (lf 16108059722890) (lf 16108059722890)) (node (lf 29153897) (lf 6274522567693348) (lf 29153897) (lf 29153897))) (node (node (lf 58030741) (lf 25812594752) (lf 58030741) (lf 58030741)) (node (lf 93751) (lf 7048716735240232) (lf 93751) (lf 93751)) (node (lf 32941386389) (lf 6485350165793800) (lf 32941386389) (lf 32941386389)) (node (lf 34560929519) (lf 17617462523942) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 83603) (lf 215361) (lf 17623908145202) (lf 83603)) (node (lf 7661177353) (lf 7893138450438160) (lf 7661177353) (lf 7661177353)) (node (lf 17062723103) (lf 15416279744556) (lf 17062723103) (lf 17062723103)) (node (lf 17622443342032) (lf 12117457523724) (lf 17622443342032) (lf 17622443342032))) (node (node (lf 53302923) (lf 213919) (lf 17623912863812) (lf 53302923)) (node (lf 14641547789) (lf 6133920906631192) (lf 14641547789) (lf 14641547789)) (node (lf 30788651653) (lf 7473268886903872) (lf 30788651653) (lf 30788651653)) (node (lf 31332602024) (lf 7330463102296078) (lf 31332602024) (lf 31332602024))) (node (node (lf 14317311564936) (lf 11842341328936) (lf 14317311564936) (lf 14317311564936)) (node (lf 12869161) (lf 7470927861274654) (lf 12869161) (lf 12869161)) (node (lf 32132931271) (lf 32804528176) (lf 32132931271) (lf 32132931271)) (node (lf 65923827) (lf 17616119817252) (lf 65923827) (lf 65923827))) (node (node (lf 8139281) (lf 14596229081166) (lf 8139281) (lf 8139281)) (node (lf 33199842983) (lf 7471616398224424) (lf 33199842983) (lf 33199842983)) (node (lf 111255) (lf 7330599735944200) (lf 111255) (lf 111255)) (node (lf 201607) (lf 8315766725174314) (lf 201607) (lf 201607)))) (node (node (node (lf 51718789) (lf 213327) (lf 16798739124280) (lf 51718789)) (node (lf 24876765861) (lf 12526303603728) (lf 24876765861) (lf 24876765861)) (node (lf 34276212383) (lf 13217525956654) (lf 34276212383) (lf 34276212383)) (node (lf 120483) (lf 16378886643724) (lf 120483) (lf 120483))) (node (node (lf 21378702987) (lf 11979104214032) (lf 34423820392) (lf 21378702987)) (node (lf 16243074880676) (lf 6767926803721240) (lf 16243074880676) (lf 16243074880676)) (node (lf 14114132549) (lf 7895482428857416) (lf 14114132549) (lf 14114132549)) (node (lf 32823853) (lf 16799264987150) (lf 32823853) (lf 32823853))) (node (node (lf 14588969297028) (lf 15419380383788) (lf 14588969297028) (lf 14588969297028)) (node (lf 25950510737) (lf 12528182651934) (lf 25950510737) (lf 25950510737)) (node (lf 21274129) (lf 67234003) (lf 21274129) (lf 21274129)) (node (lf 64874167) (lf 8316590553594916) (lf 64874167) (lf 64874167))) (node (node (lf 84643) (lf 17484854656096) (lf 84643) (lf 84643)) (node (lf 16255315481) (lf 14178792283176) (lf 16255315481) (lf 16255315481)) (node (lf 31765065) (lf 17617723096072) (lf 31765065) (lf 31765065)) (node (lf 203021) (lf 16791489242160) (lf 203021) (lf 203021)))) (node (node (node (lf 70153) (lf 207763) (lf 17620152655932) (lf 70153)) (node (lf 87595) (lf 7895474912664592) (lf 87595) (lf 87595)) (node (lf 17071673) (lf 17478134069294) (lf 17071673) (lf 17071673)) (node (lf 62245573) (lf 16380497262604) (lf 62245573) (lf 62245573))) (node (node (lf 6132957785691270) (lf 13423423281176) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8468057615) (lf 7895063669542936) (lf 8468057615) (lf 8468057615)) (node (lf 31329718981) (lf 15420844195918) (lf 31329718981) (lf 31329718981)) (node (lf 29138479) (lf 17620142170132) (lf 29138479) (lf 29138479))) (node (node (lf 6564361) (lf 26218133550) (lf 6564361) (lf 6564361)) (node (lf 63794867) (lf 7473264323501086) (lf 63794867) (lf 63794867)) (node (lf 28105609360) (lf 7328125834763272) (lf 28105609360) (lf 28105609360)) (node (lf 130811) (lf 17624172911652) (lf 130811) (lf 130811))) (node (node (lf 85543) (lf 10464719286288) (lf 85543) (lf 85543)) (node (lf 25818393752) (lf 11980306930732) (lf 25818393752) (lf 25818393752)) (node (lf 113363) (lf 17624165571592) (lf 113363) (lf 113363)) (node (lf 207141) (lf 16793099861040) (lf 207141) (lf 207141))))) (node (node (node (node (lf 69253) (lf 214325) (lf 16799542336560) (lf 69253)) (node (lf 7661178405) (lf 7259544870211600) (lf 7661178405) (lf 7661178405)) (node (lf 32799277) (lf 13767012290604) (lf 32799277) (lf 32799277)) (node (lf 48719) (lf 13491046991884) (lf 48719) (lf 48719))) (node (node (lf 5921439234722948) (lf 203659) (lf 17624179727422) (lf 5921439234722948)) (node (lf 14641550885) (lf 10878110940184) (lf 14641550885) (lf 14641550885)) (node (lf 17618139967664) (lf 8951423500331062) (lf 17618139967664) (lf 17618139967664)) (node (lf 31773257) (lf 34422184972) (lf 31773257) (lf 31773257))) (node (node (lf 12853773) (lf 13424767036446) (lf 12853773) (lf 12853773)) (node (lf 32128196263) (lf 6766965536346142) (lf 32128196263) (lf 32128196263)) (node (lf 28609037) (lf 64071180) (lf 28609037) (lf 28609037)) (node (lf 29151793) (lf 8174478674646052) (lf 29151793) (lf 29151793))) (node (node (lf 112828) (lf 17480549957667) (lf 112828) (lf 112828)) (node (lf 8470160935) (lf 11842330056744) (lf 8470160935) (lf 8470160935)) (node (lf 8600134121530516) (lf 17614501858312) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 9024756340341950) (lf 8177090283216934) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 3412485) (lf 200005) (lf 8175718309591096) (lf 3412485)) (node (lf 14107828777) (lf 6415532250651664) (lf 14107828777) (lf 14107828777)) (node (lf 17062190623) (lf 17477865631788) (lf 17062190623) (lf 17062190623)) (node (lf 6381115388755739682) (lf 13079533868044) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 11805197) (lf 221565) (lf 8389851421921360) (lf 11805197)) (node (lf 23801976485) (lf 7259820821862424) (lf 23801976485) (lf 23801976485)) (node (lf 8036632260609156) (lf 8951012525644864) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29152811) (lf 8316175283941390) (lf 29152811) (lf 29152811))) (node (node (lf 39660179) (lf 22591369256) (lf 39660179) (lf 39660179)) (node (lf 12868137) (lf 8948671500015646) (lf 12868137) (lf 12868137)) (node (lf 7825252091006094) (lf 32797402680) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32946899156) (lf 8316178236731428) (lf 32946899156) (lf 32946899156))) (node (node (lf 25443857) (lf 17482438736974) (lf 25443857) (lf 25443857)) (node (lf 8668436978558118) (lf 8949360036965416) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 114327) (lf 6908799584595976) (lf 114327) (lf 114327)) (node (lf 209815) (lf 17616926699562) (lf 209815) (lf 209815)))) (node (node (node (lf 3936775) (lf 221519) (lf 17623909718072) (lf 3936775)) (node (lf 31321313957) (lf 7261194137665552) (lf 31321313957) (lf 31321313957)) (node (lf 50159263) (lf 13767281774638) (lf 50159263) (lf 50159263)) (node (lf 8530729332999330) (lf 32795812876) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23526186631) (lf 13770105589776) (lf 34423823470) (lf 23526186631)) (node (lf 8468586027) (lf 12527377345560) (lf 8468586027) (lf 8468586027)) (node (lf 5912387943877872708) (lf 14595404113992) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31871060140) (lf 17614236567572) (lf 31871060140) (lf 31871060140))) (node (node (lf 14433815) (lf 26217609260) (lf 14433815) (lf 14433815)) (node (lf 25950507665) (lf 7261196016713758) (lf 25950507665) (lf 25950507665)) (node (lf 49745) (lf 11700575672328) (lf 49745) (lf 49745)) (node (lf 17487962426550) (lf 8387371615160356) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 84517) (lf 34134097020) (lf 84517) (lf 84517)) (node (lf 14963225) (lf 15415742873640) (lf 14963225) (lf 14963225)) (node (lf 56994505) (lf 17618528405512) (lf 56994505) (lf 56994505)) (node (lf 200975) (lf 8175442357940272) (lf 200975) (lf 200975)))) (node (node (node (lf 9808650761) (lf 217441) (lf 8390123615475772) (lf 9808650761)) (node (lf 5372023466279846922) (lf 14587888969744) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17070641) (lf 7894517940256822) (lf 17070641) (lf 17070641)) (node (lf 60132005) (lf 32798964748) (lf 60132005) (lf 60132005))) (node (node (lf 7259959083474566) (lf 13426107645976) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25682075307) (lf 7473263518194712) (lf 25682075307) (lf 25682075307)) (node (lf 29180138121) (lf 17482429036622) (lf 29180138121) (lf 29180138121)) (node (lf 34288293551) (lf 17623900280852) (lf 34288293551) (lf 34288293551))) (node (node (lf 5047131659050690568) (lf 14594749278262) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 14968357) (lf 14589766969374) (lf 14968357) (lf 14968357)) (node (lf 108115) (lf 7328538151626760) (lf 108115) (lf 108115)) (node (lf 26130210412604) (lf 7330466323521574) (lf 26130210412604) (lf 26130210412604))) (node (node (lf 5299825684777029154) (lf 6062589015505936) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 50166451) (lf 7260510700989484) (lf 50166451) (lf 50166451)) (node (lf 128735) (lf 12663457324044) (lf 128735) (lf 128735)) (node (lf 204071) (lf 8317004481071152) (lf 204071) (lf 204071))))) (node (node (node (node (lf 99973) (lf 220471) (lf 16792295075890) (lf 99973)) (node (lf 6587436553) (lf 11564231970832) (lf 6587436553) (lf 6587436553)) (node (lf 96941) (lf 7895478670761004) (lf 96941) (lf 96941)) (node (lf 114383) (lf 16377276024844) (lf 114383) (lf 114383))) (node (node (lf 7048439728771718) (lf 215971) (lf 16795521032260) (lf 7048439728771718)) (node (lf 8200149541) (lf 6415121007530008) (lf 8200149541) (lf 8200149541)) (node (lf 102083) (lf 24460193846) (lf 102083) (lf 102083)) (node (lf 6489412817325690920) (lf 5851894829828110) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 21242377) (lf 14594742986782) (lf 21242377) (lf 21242377)) (node (lf 8386960926004390) (lf 11566109970462) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 11688645606017036) (lf 15348108648484) (lf 11688645606017036) (lf 11688645606017036)) (node (lf 28615217) (lf 6908253586874404) (lf 28615217) (lf 28615217))) (node (node (lf 8140303) (lf 14183106911304) (lf 8140303) (lf 8140303)) (node (lf 25684176563) (lf 6767379195386920) (lf 25684176563) (lf 25684176563)) (node (lf 60999) (lf 6486037360566280) (lf 60999) (lf 60999)) (node (lf 67501280) (lf 16799271278630) (lf 67501280) (lf 67501280)))) (node (node (node (lf 9705989) (lf 216393) (lf 8316593237949496) (lf 9705989)) (node (lf 24874667685) (lf 11976547785744) (lf 24874667685) (lf 24874667685)) (node (lf 50691759) (lf 7471617203530798) (lf 50691759) (lf 50691759)) (node (lf 117443) (lf 34404324364) (lf 117443) (lf 117443))) (node (node (lf 10611335695) (lf 215423) (lf 16799282288720) (lf 10611335695)) (node (lf 31855040165) (lf 11840183621656) (lf 31855040165) (lf 31855040165)) (node (lf 54366919) (lf 8951424842508352) (lf 54366919) (lf 54366919)) (node (lf 62248619) (lf 17617456232462) (lf 62248619) (lf 62248619))) (node (node (lf 22293011) (lf 13217267744812) (lf 22293011) (lf 22293011)) (node (lf 12866065) (lf 7893277768440862) (lf 12866065) (lf 12866065)) (node (lf 107089) (lf 34415147068) (lf 107089) (lf 107089)) (node (lf 32946899156) (lf 6697971986495524) (lf 32946899156) (lf 32946899156))) (node (node (lf 25461273) (lf 28505337940) (lf 25461273) (lf 25461273)) (node (lf 8668436843023510) (lf 13216719601704) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111193) (lf 8386543223336968) (lf 111193) (lf 111193)) (node (lf 198921) (lf 8316591358901290) (lf 198921) (lf 198921)))) (node (node (node (lf 43848327) (lf 217429) (lf 16793103006780) (lf 43848327)) (node (lf 31319216777) (lf 13213499424784) (lf 31319216777) (lf 31319216777)) (node (lf 34275684015) (lf 14179598638126) (lf 34275684015) (lf 34275684015)) (node (lf 27576869) (lf 16242520911884) (lf 27576869) (lf 27576869))) (node (node (lf 27829019279) (lf 26210267152) (lf 27829019279) (lf 27829019279)) (node (lf 6589009423) (lf 7261195211407384) (lf 6589009423) (lf 6589009423)) (node (lf 28104298181) (lf 8952250549977160) (lf 28104298181) (lf 28104298181)) (node (lf 62245036) (lf 16791481902100) (lf 62245036) (lf 62245036))) (node (node (lf 48050839) (lf 13424771230766) (lf 48050839) (lf 48050839)) (node (lf 13217941772432) (lf 13215378472990) (lf 13217941772432) (lf 13217941772432)) (node (lf 13040390673) (lf 13487288883208) (lf 13040390673) (lf 13040390673)) (node (lf 13237654827085880) (lf 16795512643620) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 23264053893) (lf 6062176698642448) (lf 23264053893) (lf 23264053893)) (node (lf 16257413673) (lf 17477328760872) (lf 16257413673) (lf 16257413673)) (node (lf 56988313) (lf 16795505303560) (lf 56988313) (lf 56988313)) (node (lf 218393) (lf 6697973597108272) (lf 218393) (lf 218393)))) (node (node (node (lf 4758337233296296964) (lf 202083) (lf 34423797820) (lf 4758337233296296964)) (node (lf 45438603) (lf 8952243033784336) (lf 45438603) (lf 45438603)) (node (lf 25954187953) (lf 7261748993757238) (lf 25954187953) (lf 25954187953)) (node (lf 29150759) (lf 34411153420) (lf 29150759) (lf 29150759))) (node (node (lf 4464141) (lf 15419375140888) (lf 4464141) (lf 4464141)) (node (lf 23802498703) (lf 14588961663000) (lf 23802498703) (lf 23802498703)) (node (lf 8177095005538440) (lf 28486725716) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32138698415) (lf 6626091413294116) (lf 32138698415) (lf 32138698415))) (node (node (lf 29165431433) (lf 24470419510) (lf 29165431433) (lf 29165431433)) (node (lf 13388309) (lf 15414401744926) (lf 13388309) (lf 13388309)) (node (lf 124627) (lf 6625950216243208) (lf 124627) (lf 124627)) (node (lf 130687) (lf 6627328632320038) (lf 130687) (lf 130687))) (node (node (lf 24607806119) (lf 7047751441333264) (lf 24607806119) (lf 24607806119)) (node (lf 50161323) (lf 12530062748716) (lf 50161323) (lf 50161323)) (node (lf 17209723299018) (lf 32786357260) (lf 17209723299018) (lf 17209723299018)) (node (lf 203051) (lf 8177091625394224) (lf 203051) (lf 203051))))) (node (node (node (node (lf 99975) (lf 203071) (lf 16795516313650) (lf 99975)) (node (lf 14103629321) (lf 6767238535206928) (lf 14103629321) (lf 14103629321)) (node (lf 8740695583) (lf 7895890987624492) (lf 8740695583) (lf 8740695583)) (node (lf 12391577405141072) (lf 13078996995084) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 11278859) (lf 199555) (lf 16798742270020) (lf 11278859)) (node (lf 14645748269) (lf 7892864646271000) (lf 14645748269) (lf 14645748269)) (node (lf 26513989) (lf 7895069038252096) (lf 26513989) (lf 26513989)) (node (lf 31333140648) (lf 7329638468569102) (lf 31333140648) (lf 31333140648))) (node (node (lf 28097979023) (lf 21918971934) (lf 28097979023) (lf 28097979023)) (node (lf 8737021485) (lf 6415396690745374) (lf 8737021485) (lf 8737021485)) (node (lf 6020685853485732878) (lf 16246160021542) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 25303558692912) (lf 16791217659940) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 29838093454) (lf 26886338632) (lf 29838093454) (lf 29838093454)) (node (lf 25684176551) (lf 11979770059816) (lf 25684176551) (lf 25684176551)) (node (lf 111315) (lf 8174887233413128) (lf 111315) (lf 111315)) (node (lf 34560655552) (lf 6626779413372970) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 39129733) (lf 215373) (lf 8177092699136056) (lf 39129733)) (node (lf 23800925833) (lf 7049400708787216) (lf 23800925833) (lf 23800925833)) (node (lf 25954184863) (lf 7261198164197422) (lf 25954184863) (lf 25954184863)) (node (lf 118467) (lf 13080339177484) (lf 118467) (lf 118467))) (node (node (lf 4866635141830415366) (lf 11221713563664) (lf 8390129521055848) (lf 4866635141830415366)) (node (lf 31859235493) (lf 7471064494922776) (lf 31859235493) (lf 31859235493)) (node (lf 60657287) (lf 25802371136) (lf 60657287) (lf 60657287)) (node (lf 65918635) (lf 16795506876430) (lf 65918635) (lf 65918635))) (node (node (lf 40184453) (lf 14182429793324) (lf 40184453) (lf 40184453)) (node (lf 25950510765) (lf 7049402587835422) (lf 25950510765) (lf 25950510765)) (node (lf 21274129) (lf 34418303056) (lf 21274129) (lf 21274129)) (node (lf 33354359) (lf 8316453114640420) (lf 33354359) (lf 33354359))) (node (node (lf 18979) (lf 30107562080) (lf 18979) (lf 18979)) (node (lf 14970393) (lf 7472853348814888) (lf 14970393) (lf 14970393)) (node (lf 23374361) (lf 7331286930716680) (lf 23374361) (lf 23374361)) (node (lf 206089) (lf 17623906048042) (lf 206089) (lf 206089)))) (node (node (node (lf 52240007) (lf 213335) (lf 8177093236006972) (lf 52240007)) (node (lf 8174891678910600) (lf 13763254194192) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 98881) (lf 15416548180014) (lf 98881) (lf 98881)) (node (lf 64344805) (lf 13494268229644) (lf 64344805) (lf 64344805))) (node (node (lf 23529856647) (lf 17480957361168) (lf 23529856647) (lf 23529856647)) (node (lf 6319525391) (lf 13214573166616) (lf 6319525391) (lf 6319525391)) (node (lf 28104298121) (lf 14596209420366) (lf 28104298121) (lf 28104298121)) (node (lf 29150799) (lf 17616920932372) (lf 29150799) (lf 29150799))) (node (node (lf 48053911) (lf 14594747181102) (lf 48053911) (lf 48053911)) (node (lf 14444051) (lf 7895064474849310) (lf 14444051) (lf 14444051)) (node (lf 28105872017) (lf 5780013451320328) (lf 28105872017) (lf 28105872017)) (node (lf 33356411) (lf 8390120394250276) (lf 33356411) (lf 33356411))) (node (node (lf 15691170269858) (lf 7047339124469776) (lf 15691170269858) (lf 15691170269858)) (node (lf 25952611993) (lf 7259960945171500) (lf 25952611993) (lf 25952611993)) (node (lf 63051) (lf 17623360262152) (lf 63051) (lf 63051)) (node (lf 205089) (lf 8316454725253168) (lf 205089) (lf 205089)))) (node (node (node (lf 27017941639) (lf 205711) (lf 17620153180222) (lf 27017941639)) (node (lf 8245123388097674) (lf 5921852599843864) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34544647857) (lf 13768355516470) (lf 34544647857) (lf 34544647857)) (node (lf 61197991) (lf 34414305292) (lf 61197991) (lf 61197991))) (node (node (lf 6581132809) (lf 26212366360) (lf 6581132809) (lf 6581132809)) (node (lf 32124526223) (lf 15413596438552) (lf 32124526223) (lf 32124526223)) (node (lf 104011) (lf 17484844953696) (lf 104011) (lf 104011)) (node (lf 16455422287022) (lf 8174203796737060) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 14868143221908) (lf 14182435036224) (lf 14868143221908) (lf 14868143221908)) (node (lf 16009749) (lf 17475986585630) (lf 16009749) (lf 16009749)) (node (lf 6128138514200037396) (lf 8314800089090056) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 13449173378055230) (lf 16792291930150) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 31052353159) (lf 10877036149776) (lf 31052353159) (lf 31052353159)) (node (lf 33604335794) (lf 7472304129867820) (lf 33604335794) (lf 33604335794)) (node (lf 32817757) (lf 34398545932) (lf 32817757) (lf 32817757)) (node (lf 198961) (lf 17620149510192) (lf 198961) (lf 198961)))))) (node (node (node (node (node (lf 34311) (lf 202035) (lf 8390122004863024) (lf 34311)) (node (lf 8104935922943110) (lf 6415119933788176) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17070637) (lf 7261747651579948) (lf 17070637) (lf 17070637)) (node (lf 115421) (lf 12666410125324) (lf 115421) (lf 115421))) (node (node (lf 27017945737) (lf 216433) (lf 8390123883911230) (lf 27017945737)) (node (lf 14642600491) (lf 7469964983286808) (lf 14642600491) (lf 14642600491)) (node (lf 13288409755824) (lf 7895892329801782) (lf 13288409755824) (lf 13288409755824)) (node (lf 119401) (lf 32811046924) (lf 119401) (lf 119401))) (node (node (lf 4463113) (lf 11979107884062) (lf 4463113) (lf 4463113)) (node (lf 32128196267) (lf 6063278089326622) (lf 32128196267) (lf 32128196267)) (node (lf 28615237) (lf 28362950668) (lf 28615237) (lf 28615237)) (node (lf 29153873) (lf 6485628801799204) (lf 29153873) (lf 29153873))) (node (node (lf 96404) (lf 26222850112) (lf 96404) (lf 96404)) (node (lf 8470687283) (lf 7259822969346088) (lf 8470687283) (lf 8470687283)) (node (lf 32939281045) (lf 7329775102217224) (lf 32939281045) (lf 32939281045)) (node (lf 34560929471) (lf 16793097239590) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 99987) (lf 220481) (lf 17624176581682) (lf 99987)) (node (lf 14107824677) (lf 11839108831248) (lf 14107824677) (lf 14107824677)) (node (lf 8470158879) (lf 15416280793132) (lf 8470158879) (lf 8470158879)) (node (lf 17622443339984) (lf 12254897001484) (lf 17622443339984) (lf 17622443339984))) (node (node (lf 27156618379) (lf 215421) (lf 17624181300292) (lf 27156618379)) (node (lf 14645746189) (lf 6415395885439000) (lf 14645746189) (lf 14645746189)) (node (lf 15696547384002) (lf 7895481355115584) (lf 15696547384002) (lf 15696547384002)) (node (lf 120427) (lf 16791211892750) (lf 120427) (lf 120427))) (node (node (lf 27963499150) (lf 13423427475496) (lf 27963499150) (lf 27963499150)) (node (lf 17064495) (lf 7893140329486366) (lf 17064495) (lf 17064495)) (node (lf 32132931215) (lf 34415140912) (lf 32132931215) (lf 32132931215)) (node (lf 64349875) (lf 6627328363884580) (lf 64349875) (lf 64349875))) (node (node (lf 17055257) (lf 15420862808142) (lf 17055257) (lf 17055257)) (node (lf 25683644055) (lf 7893828866436136) (lf 25683644055) (lf 25683644055)) (node (lf 108231) (lf 8315762161771528) (lf 108231) (lf 108231)) (node (lf 203659) (lf 6627329169190954) (lf 203659) (lf 203659)))) (node (node (node (lf 51726981) (lf 215375) (lf 17623372845112) (lf 51726981)) (node (lf 23800924809) (lf 12526304652304) (lf 23800924809) (lf 23800924809)) (node (lf 50163375) (lf 8950048037044270) (lf 50163375) (lf 50163375)) (node (lf 124611) (lf 32795287564) (lf 124611) (lf 124611))) (node (node (lf 23526186635) (lf 13423689620496) (lf 16799558065260) (lf 23526186635)) (node (lf 16243075668644) (lf 7049401782529048) (lf 16243075668644) (lf 16243075668644)) (node (lf 10890807817) (lf 14183087250504) (lf 10890807817) (lf 10890807817)) (node (lf 55853) (lf 16799533423630) (lf 55853) (lf 55853))) (node (node (lf 77335) (lf 23128240172) (lf 77335) (lf 77335)) (node (lf 25950509737) (lf 12528183700510) (lf 25950509737) (lf 25950509737)) (node (lf 25469513) (lf 67234015) (lf 25469513) (lf 25469513)) (node (lf 66973415) (lf 17617730436132) (lf 66973415) (lf 66973415))) (node (node (lf 85667) (lf 17484863044704) (lf 85667) (lf 85667)) (node (lf 17068585) (lf 7895890450753576) (lf 17068585) (lf 17068585)) (node (lf 23368217) (lf 7331836686534664) (lf 23368217) (lf 23368217)) (node (lf 204045) (lf 6627329974497328) (lf 204045) (lf 204045)))) (node (node (node (lf 9804452357) (lf 211297) (lf 8319479992864828) (lf 9804452357)) (node (lf 14373640747) (lf 14175572106256) (lf 14373640747) (lf 14373640747)) (node (lf 17071665) (lf 7050093003833398) (lf 17071665) (lf 17071665)) (node (lf 62245541) (lf 34409052172) (lf 62245541) (lf 62245541))) (node (node (lf 7258857692533894) (lf 13423691717656) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14914706983) (lf 13764327936024) (lf 14914706983) (lf 14914706983)) (node (lf 29178038921) (lf 8952251355283534) (lf 29178038921) (lf 29178038921)) (node (lf 17074789935) (lf 17623363407892) (lf 17074789935) (lf 17074789935))) (node (node (lf 14955029) (lf 17478143769646) (lf 14955029) (lf 14955029)) (node (lf 63792787) (lf 14177450105886) (lf 63792787) (lf 63792787)) (node (lf 30119664784) (lf 8172550771186696) (lf 30119664784) (lf 30119664784)) (node (lf 128755) (lf 34423785508) (lf 128755) (lf 128755))) (node (node (lf 7394316839) (lf 10464720334864) (lf 7394316839) (lf 7394316839)) (node (lf 24878076056) (lf 8948810818018348) (lf 24878076056) (lf 24878076056)) (node (lf 113355) (lf 34423771144) (lf 113355) (lf 113355)) (node (lf 197927) (lf 17617733581872) (lf 197927) (lf 197927))))) (node (node (node (node (lf 71301) (lf 210231) (lf 17624176057392) (lf 71301)) (node (lf 5513169417) (lf 7470651104317456) (lf 5513169417) (lf 5513169417)) (node (lf 21732014455340) (lf 13767013339180) (lf 21732014455340) (lf 21732014455340)) (node (lf 65119) (lf 14315683858444) (lf 65119) (lf 65119))) (node (node (lf 7047339141565572) (lf 211321) (lf 34423798846) (lf 7047339141565572)) (node (lf 8199099917) (lf 8947708622027800) (lf 8199099917) (lf 8199099917)) (node (lf 17618139443376) (lf 15417621921846) (lf 17618139443376) (lf 17618139443376)) (node (lf 31773225) (lf 67233804) (lf 31773225) (lf 31773225))) (node (node (lf 21242381) (lf 13216058474526) (lf 21242381) (lf 21242381)) (node (lf 32123997839) (lf 7048440515153950) (lf 32123997839) (lf 32123997839)) (node (lf 11688645606020164) (lf 67216908) (lf 11688645606020164) (lf 11688645606020164)) (node (lf 29139505) (lf 8315216164049956) (lf 29139505) (lf 29139505))) (node (node (lf 57768084) (lf 17480559688768) (lf 57768084) (lf 57768084)) (node (lf 5588619561984091158) (lf 11842331105320) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 45639) (lf 6485625043702792) (lf 45639) (lf 45639)) (node (lf 9024756338244798) (lf 17620146888742) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 9703941) (lf 211273) (lf 8316455798995000) (lf 9703941)) (node (lf 14105727497) (lf 6767375974161424) (lf 14105727497) (lf 14105727497)) (node (lf 11197297584794670) (lf 17477865633836) (lf 11197297584794670) (lf 11197297584794670)) (node (lf 118501) (lf 14316489167884) (lf 118501) (lf 118501))) (node (node (lf 9432437527680004) (lf 210303) (lf 16798745415760) (lf 9432437527680004)) (node (lf 25413638827) (lf 7470927055968280) (lf 25413638827) (lf 25413638827)) (node (lf 15696546595972) (lf 7895893671979072) (lf 15696546595972) (lf 15696546595972)) (node (lf 62773995) (lf 16792285638670) (lf 62773995) (lf 62773995))) (node (node (lf 47000211) (lf 26216558632) (lf 47000211) (lf 47000211)) (node (lf 17064493) (lf 6767377853209630) (lf 17064493) (lf 17064493)) (node (lf 8389164252632206) (lf 32804532280) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 64349412) (lf 8386546981433380) (lf 64349412) (lf 64349412))) (node (node (lf 25461279) (lf 17482447125582) (lf 25461279) (lf 25461279)) (node (lf 8668436978558102) (lf 7050091124785192) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 102039) (lf 7331012052807688) (lf 102039) (lf 102039)) (node (lf 218023) (lf 7331291494119466) (lf 218023) (lf 218023)))) (node (node (node (lf 10228231) (lf 211285) (lf 16799544433720) (lf 10228231)) (node (lf 31317117577) (lf 7472300371771408) (lf 31317117577) (lf 31317117577)) (node (lf 66944687) (lf 7473266470984750) (lf 66944687) (lf 66944687)) (node (lf 117349) (lf 34406425612) (lf 117349) (lf 117349))) (node (node (lf 27821153927) (lf 14182422453264) (lf 27821153927) (lf 27821153927)) (node (lf 6589011471) (lf 12527378394136) (lf 6589011471) (lf 6589011471)) (node (lf 5911824443228325896) (lf 14595405162568) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31871060140) (lf 17615041877012) (lf 31871060140) (lf 31871060140))) (node (node (lf 40185491) (lf 17477875334188) (lf 40185491) (lf 40185491)) (node (lf 6767586187497616) (lf 7472302250819614) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 25469457) (lf 12112894105608) (lf 25469457) (lf 25469457)) (node (lf 25854794584152) (lf 8177090014781476) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 11817509) (lf 34142485628) (lf 11817509) (lf 11817509)) (node (lf 31748649) (lf 15415743922216) (lf 31748649) (lf 31748649)) (node (lf 56994457) (lf 8177086256685064) (lf 56994457) (lf 56994457)) (node (lf 206095) (lf 8316179847344176) (lf 206095) (lf 206095)))) (node (node (node (lf 9808654857) (lf 218465) (lf 16799277045820) (lf 9808654857)) (node (lf 10492233063875594) (lf 8951418400057360) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 17068593) (lf 13218598649910) (lf 17068593) (lf 17068593)) (node (lf 118375) (lf 34409577484) (lf 118375) (lf 118375))) (node (node (lf 7259959083209862) (lf 13770107686936) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 23802500751) (lf 14176644799512) (lf 23802500751) (lf 23802500751)) (node (lf 31327621769) (lf 15421648453716) (lf 31327621769) (lf 31327621769)) (node (lf 32139746991) (lf 34423777300) (lf 32139746991) (lf 32139746991))) (node (node (lf 20574972553) (lf 15417633194038) (lf 20574972553) (lf 20574972553)) (node (lf 14968341) (lf 14589768017950) (lf 14968341) (lf 14968341)) (node (lf 43603) (lf 5851894024521736) (lf 43603) (lf 43603)) (node (lf 26130210404412) (lf 8174891259944998) (lf 26130210404412) (lf 26130210404412))) (node (node (lf 5299825134215644166) (lf 6132957760207888) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 50166443) (lf 7471616935095340) (lf 50166443) (lf 50166443)) (node (lf 108235) (lf 13075775757324) (lf 108235) (lf 108235)) (node (lf 207143) (lf 8387373225773104) (lf 207143) (lf 207143))))) (node (node (node (node (lf 71303) (lf 199997) (lf 17616928796722) (lf 71303)) (node (lf 14105727527) (lf 8948394743058448) (lf 14105727527) (lf 14105727527)) (node (lf 50690733) (lf 14179329154092) (lf 50690733) (lf 50690733)) (node (lf 130783) (lf 34402748428) (lf 130783) (lf 130783))) (node (node (lf 7048439728771716) (lf 217465) (lf 17620154753092) (lf 7048439728771716)) (node (lf 6588484109) (lf 6766964731039768) (lf 6588484109) (lf 6588484109)) (node (lf 104131) (lf 17479207811126) (lf 104131) (lf 104131)) (node (lf 31333388969) (lf 6625951021549582) (lf 31333388969) (lf 31333388969))) (node (node (lf 10884489737) (lf 15415081746462) (lf 10884489737) (lf 10884489737)) (node (lf 8386960926002318) (lf 11566111019038) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 106063) (lf 16246159497252) (lf 106063) (lf 106063)) (node (lf 27566641) (lf 7330466055086116) (lf 27566641) (lf 27566641))) (node (node (lf 16530971) (lf 14595423774792) (lf 16530971) (lf 16530971)) (node (lf 24878343847) (lf 7471066642406440) (lf 24878343847) (lf 24878343847)) (node (lf 36375) (lf 6626774849970184) (lf 36375) (lf 36375)) (node (lf 67501248) (lf 17623904999462) (lf 67501248) (lf 67501248)))) (node (node (node (lf 18094597) (lf 218441) (lf 16793101958200) (lf 18094597)) (node (lf 22726658697) (lf 11976548834320) (lf 22726658697) (lf 22726658697)) (node (lf 50691743) (lf 7893829671742510) (lf 50691743) (lf 50691743)) (node (lf 117411) (lf 12255702310924) (lf 117411) (lf 117411))) (node (node (lf 10615529999) (lf 217471) (lf 17623916009552) (lf 10615529999)) (node (lf 25413638821) (lf 8948670694709272) (lf 25413638821) (lf 25413638821)) (node (lf 52792967) (lf 15418964099136) (lf 52792967) (lf 52792967)) (node (lf 65920747) (lf 8316999917668366) (lf 65920747) (lf 65920747))) (node (node (lf 22295061) (lf 13217242578988) (lf 22295061) (lf 22295061)) (node (lf 17064465) (lf 11978426833950) (lf 17064465) (lf 17064465)) (node (lf 21274185) (lf 34418292796) (lf 21274185) (lf 21274185)) (node (lf 64342228) (lf 6909078220601380) (lf 64342228) (lf 64342228))) (node (node (lf 25461265) (lf 28496951380) (lf 25461265) (lf 25461265)) (node (lf 94777) (lf 13216720650280) (lf 94777) (lf 94777)) (node (lf 25473621) (lf 16792284065800) (lf 25473621) (lf 25473621)) (node (lf 200969) (lf 17618537318442) (lf 200969) (lf 200969)))) (node (node (node (lf 52236935) (lf 218453) (lf 17617736727612) (lf 52236935)) (node (lf 31321313929) (lf 8950044010512400) (lf 31321313929) (lf 31321313929)) (node (lf 34275683999) (lf 7895891256059950) (lf 34275683999) (lf 34275683999)) (node (lf 28625445) (lf 32797388812) (lf 28625445) (lf 28625445))) (node (node (lf 23529856651) (lf 21915301904) (lf 23529856651) (lf 23529856651)) (node (lf 14911036967) (lf 7472301445513240) (lf 14911036967) (lf 14911036967)) (node (lf 31325523653) (lf 26876112968) (lf 31325523653) (lf 31325523653)) (node (lf 122479) (lf 17616115622932) (lf 122479) (lf 122479))) (node (node (lf 41758355) (lf 13426113413166) (lf 41758355) (lf 41758355)) (node (lf 13217941770384) (lf 8950045889560606) (lf 13217941770384) (lf 13217941770384)) (node (lf 21271057) (lf 14311925749768) (lf 21271057) (lf 21271057)) (node (lf 13237654827085880) (lf 17620146364452) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 30781297317) (lf 6132545443344400) (lf 30781297317) (lf 30781297317)) (node (lf 16257413657) (lf 6415536008748076) (lf 16257413657) (lf 16257413657)) (node (lf 47691) (lf 17620139024392) (lf 47691) (lf 47691)) (node (lf 220441) (lf 6909079831214128) (lf 220441) (lf 220441)))) (node (node (node (lf 20573393543) (lf 207203) (lf 7331843934292030) (lf 20573393543)) (node (lf 61692587) (lf 19359920144) (lf 61692587) (lf 61692587)) (node (lf 34544647869) (lf 7472855227863094) (lf 34544647869) (lf 34544647869)) (node (lf 62771943) (lf 15970863194124) (lf 62771943) (lf 62771943))) (node (node (lf 6581132813) (lf 21917397016) (lf 6581132813) (lf 6581132813)) (node (lf 32124526247) (lf 14588962711576) (lf 32124526247) (lf 32124526247)) (node (lf 8177644761352328) (lf 17483234340948) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 34288279215) (lf 6696460157996068) (lf 34288279215) (lf 34288279215))) (node (node (lf 29173822101) (lf 17480967322678) (lf 29173822101) (lf 29173822101)) (node (lf 16020005) (lf 8952244912832542) (lf 16020005) (lf 16020005)) (node (lf 108179) (lf 6907425195051016) (lf 108179) (lf 108179)) (node (lf 13449173917031518) (lf 6697697377021990) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 23532490375) (lf 7258857675439120) (lf 23532490375) (lf 23532490375)) (node (lf 65896107) (lf 8949360573836332) (lf 65896107) (lf 65896107)) (node (lf 113245) (lf 34396969996) (lf 113245) (lf 113245)) (node (lf 207147) (lf 8317829114798128) (lf 207147) (lf 207147))))) (node (node (node (node (lf 75403) (lf 209815) (lf 17620150034482) (lf 75403)) (node (lf 7663276581) (lf 7048713514014736) (lf 7663276581) (lf 7663276581)) (node (lf 17062723127) (lf 14591646017580) (lf 17062723127) (lf 17062723127)) (node (lf 9022690991124688) (lf 15965226028044) (lf 9022690991124688) (lf 9022690991124688))) (node (node (lf 11279883) (lf 201607) (lf 17623375990852) (lf 11279883)) (node (lf 14642600461) (lf 11565304664088) (lf 14642600461) (lf 14642600461)) (node (lf 19171845) (lf 13769696645184) (lf 19171845) (lf 19171845)) (node (lf 16042568028328) (lf 8385169639098382) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 28097979017) (lf 26213939230) (lf 28097979017) (lf 28097979017)) (node (lf 12869165) (lf 6767240414255134) (lf 12869165) (lf 12869165)) (node (lf 6020685853485730830) (lf 32804525098) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 25303290257456) (lf 17615851380772) (lf 25303290257456) (lf 25303290257456))) (node (node (lf 29846224534) (lf 26894727240) (lf 29846224534) (lf 29846224534)) (node (lf 33201943223) (lf 8948810281147432) (lf 33201943223) (lf 33201943223)) (node (lf 114393) (lf 8315624722817032) (lf 114393) (lf 114393)) (node (lf 67485888) (lf 7330466860392490) (lf 67485888) (lf 67485888)))) (node (node (node (lf 43324037) (lf 216397) (lf 8317830188539960) (lf 43324037)) (node (lf 31319216807) (lf 7260506942893072) (lf 31319216807) (lf 31319216807)) (node (lf 34276212407) (lf 7472304398303278) (lf 34276212407) (lf 34276212407)) (node (lf 118435) (lf 13492657610764) (lf 118435) (lf 118435))) (node (node (lf 4866635143709728266) (lf 13420736819216) (lf 16799288580200) (lf 4866635143709728266)) (node (lf 12942929384612) (lf 7893276963134488) (lf 12942929384612) (lf 12942929384612)) (node (lf 8106588688450694) (lf 17480549986368) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61707947) (lf 17620140597262) (lf 61707947) (lf 61707947))) (node (node (lf 55915157) (lf 14591657289772) (lf 55915157) (lf 55915157)) (node (lf 23802501777) (lf 7260508821941278) (lf 23802501777) (lf 23802501777)) (node (lf 13040393801) (lf 32811099756) (lf 13040393801) (lf 13040393801)) (node (lf 31780407) (lf 16792828278820) (lf 31780407) (lf 31780407))) (node (node (lf 20003) (lf 30115950688) (lf 20003) (lf 20003)) (node (lf 31748663) (lf 7895065817026600) (lf 31748663) (lf 31748663)) (node (lf 25473609) (lf 8175711867140104) (lf 25473609) (lf 25473609)) (node (lf 208137) (lf 17624174484522) (lf 208137) (lf 208137)))) (node (node (node (lf 43855495) (lf 214359) (lf 8317830725410876) (lf 43855495)) (node (lf 8175441434724488) (lf 13763255242768) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 8740698673) (lf 15416549228590) (lf 8740698673) (lf 8740698673)) (node (lf 61196997) (lf 14318905096204) (lf 61196997) (lf 61196997))) (node (node (lf 27824823943) (lf 11222520970264) (lf 27824823943) (lf 27824823943)) (node (lf 14910510631) (lf 8950045084254232) (lf 14910510631) (lf 14910510631)) (node (lf 29180138181) (lf 14596210468942) (lf 29180138181) (lf 29180138181)) (node (lf 29150767) (lf 16792824084500) (lf 29150767) (lf 29150767))) (node (node (lf 48049799) (lf 15419380908078) (lf 48049799) (lf 48049799)) (node (lf 30174771) (lf 13765133242398) (lf 30174771) (lf 30174771)) (node (lf 30253883025) (lf 6202225919532040) (lf 30253883025) (lf 30253883025)) (node (lf 32831091) (lf 16799270754340) (lf 32831091) (lf 32831091))) (node (node (lf 8033879178167428) (lf 7258445358575632) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 24878338713) (lf 7471067179277356) (lf 24878338713) (lf 24878338713)) (node (lf 63003) (lf 8390116636153864) (lf 63003) (lf 63003)) (node (lf 198949) (lf 8386823469955120) (lf 198949) (lf 198949)))) (node (node (node (lf 27022135943) (lf 209263) (lf 8319480261300286) (lf 27022135943)) (node (lf 88621) (lf 6062590089247768) (lf 88621) (lf 88621)) (node (lf 25953661617) (lf 8950598866604086) (lf 25953661617) (lf 25953661617)) (node (lf 62770887) (lf 16248963387404) (lf 62770887) (lf 62770887))) (node (node (lf 10876100105) (lf 17476664491032) (lf 10876100105) (lf 10876100105)) (node (lf 25681548967) (lf 8952244107526168) (lf 25681548967) (lf 25681548967)) (node (lf 40523) (lf 17484844955744) (lf 40523) (lf 40523)) (node (lf 17486886575278) (lf 8314941286140964) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 7612489329617032) (lf 14594341644352) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 21173666604068) (lf 6133923054114856) (lf 21173666604068) (lf 21173666604068)) (node (lf 11969020535546900) (lf 8385168833792008) (lf 11969020535546900) (lf 11969020535546900)) (node (lf 34560931575) (lf 17616925650982) (lf 34560931575) (lf 34560931575))) (node (node (lf 6415535501558918) (lf 10877037198352) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 33604335786) (lf 7894516598079532) (lf 33604335786) (lf 33604335786)) (node (lf 47701) (lf 11429454825484) (lf 47701) (lf 47701)) (node (lf 201009) (lf 8319478382252080) (lf 201009) (lf 201009)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xecc00a003c00e6ea42570e2808e33683c1003e25e3359ba26cd8e2686c9b9e33b8d39002e2666d283c60039b5e1b5a2f68c09b7a6ea9b220eb857a8ba9ba23f98fea3d28f4e3f4900e104a25e6cd8e266e784723979b0e39087121b0800a0f5400f8979b361269b9e0ec800e15aa259003c2561269b9e11a9b0e33983c68999b4a1049b228a3a2ea1af8fe63d28fd20f7800e3d69ba23288d553d6c46a6c3849a6e78ce610483c60ec9b228ba8fe63d28fd20f7800e3fa8f4e43aa2666d2a28e1af83aa0eb857a6de86e66b69baa3d6a2066e34f5b3298c5a3538d950ecc49a6e7846a6c38ce60f1a2666d2a25e6cda29e02383b26ab9b8e2488ca63d69b228aba27a1af8fea2868f4e6e890ea3168d4e3694f5b3d690f335a8da53d6cf5a6e34fdb3d38fd53d6dba22869aad355e2fe3558ff23d4cc5a3d690f1095e25e6cd82568b69b21095c4fe0e2a26e1269b9e11a9b0e33983c68999b4a104a25e6cd83b20219aae6b685360959b7a6ea87de6e1871a39783da3908fda3d486c18c0c38a1b7a27389c9ad90f1e2666d2a25e6cd838a8c0a22e11a84726d79b9e1b586de6de9ada6ea808633583c615ea2598c0c5928979b360e2a2f66d7846a1269b0e16b85aa6e99aca35d814213e856a6e7a25a6cd4fbb43e8fb98bdc38a1b586de6de9ada6ea85660218cd60f162678979b360e2a2666b680868bd83c63308cce8969b9d89de2766c862ff35584d58bde2666b6838a8bda2fb3a5a1a18bdc3ae1b28e5e6ea62f3365a2ef3588d662fa62eb897a2866cd62e70c28be98a3e28e6c84e973939ba925ecfce44e8ff90fec38a8689b8609780866819a0a25e83fa24b8bea2c28e690fecc9a01483fa3a562e36ab9ba2249a2893a5cc9a0148e960af876525ec38a868825e021a25e6cd9a06682846a1ed87321cd87be6c3828a1698b064ab8b66326897a01462678999b2289ae26a09987e26eaa2578958c120c762db1429aad899e2661c2a2da6eaa2df0e28cd639383c600886d1899e2668b6c3ae8b5dbaa8afce4e39762678ab9b5e1bc9b7a8999ba98abc4ca8a3c4128979b3611a849a6c3a22e6e78ce60f68fd23d28fe68a1daae89ec13a14284d1899c4128979b360e28cd639383c600a808e6ab9b8e1f6813a1429b8616684d23f98f4a3f4a2666c384726e78e268af62670f68cde33a8c9a6e98a1a3579ba1897c38a8a3a2866d7a2ae6b686de89986f289e9b4a6c89b7a6ea8412119849239383823359b0e6e783c633980221b49aae1f6870a6e190120f6a25e8b4cfd28b3d13e3f962b3119838a175a2ce0ef8c5e318a2b18b3c01a007840631c84f989ee28e89e625f04e84e23538d563669ba1404c5b68979b213d4cf52404625f16485ce172a25d8b2c38a0f162c7249808e33689558b0cf123ce495b249808e33689598afcda26e862bb0e28cc20ee62b744e8fe18acc40600b84f98abc0868a3a29f0e2a26d8a4cb4a1d9628f0e2857215b9ba26aba28e8a49b8e33683c2122a29e6b6a2a68aacb0e6ea62a7249895d8a8c03225b828a2ea89f18a7db5e1bc9b798a6d0ca3e462973048b198a4daae15c8a1a6e8628f023a28b2869b8d8a1c48a89ec38a89e43b70e283b58a0c38a0238cda0ef627f4468fc5899e2726b6a2666d7848a89ee26a0ee62771f89b79899c6f21b7a26589cc08689bc3c689accd66ea62676de87e26d262633869ba53d0cf423f884d1897daca6e9814235d84f9896ce266e84dab3028b963104da33688c6236a4fb30e080a216e83dd076d1623ec41d7075802e07662573938e65894daf26de86fa6b66243890a189893ca92346a155892c09e33983dd891d71a3489819890e196382a19988fd93e1e495cd88ec14a2fa561f0518be93d8d12644a90493d7c26e5ef4d4b352961e34796bd2cbd12e44c8f5e3d8906a3ea89a22cb82d988dd12e88cd11241a622f6c39b361659b2188acc262e88ac231062275418d1a54562230658339352cd223469629351cd4a3178d45887c42e1059af5886c28a0c461eb30aa1e9885c60688449af27289ae2d9621335d8df935ecd7a13e620f8838e2e38aa085883df9a3889f9d882c80227dced23b38c9927ac9f62d089e9881c9262c38cd22574d730e28cda0f14d6f35c8d6e2fa62032ea82fd87fcbaa0c061fb434a1f745290a187cca062994eff30b8b663bf8be987bca32425cf6242561eb25a8a61879ceca3c761e31f09629877cc2e3a48eca3c886121ff4e036c19b2a10d9b3937fce0231c8dfd0c1c4fa35e8d7e2fa42f30c18b4a0bc61db0ab8345875c61e10361d332e8d35873cb921e28ea5872ce16383a0cd871c2f60be810a1f161bf86fa1c25b9835653861c30d7836e4fe61bf5a9996e0d694a586de1b65a9996e0d495b586de1b65b9834e57d61bb86e87921de98dd86ed5b61dc959986dc36a0d7951586cdba66e88e126cd61af3228c6286ac0860f161a70e085c213561a309786d1867c37a0e95c1b706806a0179aa9706dc1a0169aed) (ReplayFast.packedGroup 6 0x89d9b864049b7a13c97b220497c913cc00a6bc807632c837a17885de6e99aca33a80a20f98fce44e8fbe0e9841209186b10fece8a6de80721cb9b0e1ca9b861b1870a00483960029af20de9ba215190363ef913a3f38fe22179aae6c883fa8a290121c28926022a2aa8b6828a13c81421ef82461a743fb0029af20e580721cc872a1b1872e6c38e8a6e890363ef913a3f39aae0de870a6de85463f89b862179b221cd9a0668284ea8ab85ca6b2895e2869b8e249808a2c083fa014495f0029af20de80721c28e8a6de854640d8fbe44e8fe21cb9b0e1ca9b863f3885e6c884ea0e586c66ab8a1a6e38926022895e254805232fa2a18abc00a6bc837a01c870a3a29b7a6e8854640d8fbe44e8fe21cb9b0e1ca9b863f3885e6c884ea0e586c66aba2e28aba28a8b6c00a6bc837a0228052025895e0f98cbe3399b9d8abdba2286a2aa6e350370029af240d8e8a6de800a6bc854632b80721b2837a6819a0a0e98e421049b9e6ea8cba26b8e673998d3a3518b0633d89e53e4cdaa3984e8b01c872e6c3872a6e180120e587e26c885b689d8f926e89aae0029af20de9b866c385b68bf8fe244e8e893e4c8fe0029af20de85766ab806a8ba84d23fb90ca3e4a2da8ab627789d9aad8c0c39639386d18bdc39639586d189dc00a6bc8516150a2758bac13204e81366c89aca1588d6a89bc5de13e407301c839689b62db078815d8b5ccb636562bf0e18fbd3a5ce966ab4e430029af232a837a39062af0029af20de86b21aa841212985926e784d232a8fea89f83a5899cbce0c64f430e58c661b44e430e9a1aa89840730029af201c8e426de87e26c885166ab4073002825e894800a6bc825e6b680721b3803200483960dea2661f887da23f9b226e18f426eaa25a6e8a2fe3fa911a3f183a610487c5898c4226c3625b3318e5d3d0c59216d9b0e11d83fd3a5c13a0574e430029af21509aad217c5b613584d231580060f9446b25b8051004db360029af200484166c384121cb83961119b9e33e840a02f80c200c9a0668286d23198e522d987ce2ea8d41004db360e5800a6bc837a217872e898859211a9b221408e968ab840a121a2666e78f42390a29e3ef913a3f890e6896801204f9ba61879ac98a7c00a6bc837a8a74f430029af214085920e5837a868a2be6b69ba601c861e0e99aca3ef813e3d062af0029af231d8d0233e9ba66e78caa8af4e973a5a2ad11adb36217a2621819ba686c8e1a6e78cb61218469898c72e0e58e968ab83fe1038486340a2626e762bf0e5800a6bc837a14085a235684d63fa911a3f183a601ca1a26b662af1cba28f0e580321b4622f04fa259004cd5a3388011869cd5a869485f6cd9b0e217a22e16987ea6e1485f6cd800a6bc837a217913a3efa28e899a29f40d83a5897c00a6bc903701a9aad217db0e6cd885e8974f4b04d81ee057485f40d8fe23f3800a6bc837a1c28f4a1ca83d63378c5633a9b8600180a26e99aca8a384da6c88d7618487e26de88be2178eea37d628f0029af289cc52e6ab625f0e5a25e89bce961b4626b3f88fce13584d231580060f7625f3f89b36097a26a0029af2897852a140a275897c00a6bc837a135a25d89ac00a6bc825e3f88fce6c39b360de8c560f78006896a25f6c887e2894625b0de85021344f4b0029af20de870a1cb9b0e10583d90f1c13a0029af20de84d28969b0e3f98f4a3f48fbe132800a6bc806a6e183c66e885821628cae867841a6d78e8b23f8e8a6ea49af32f87c61f587321cd82ee26b8b6633d8d413a2db0e0029af23ef806a32ba19e1089b9e1069b5e1048cba1f187d60aaa25e6d2876a1ba8e8a6b68a1a3998b0e6e3625f32ea2bd0f1c00a6bc837a6ea8cc6897a19e31483da1c683c5897ccc60029af26819a0a104841610684226cd9b5e6e785766dea25234e8d461b88c7631f8cf633c9b4a8688e661cc8b9a2d9625b8969b9e8979b4a89a9b8e2869ba26ea8cb68af626b6ea8cbe8af6267327a2d5897e25a6e78cfa415800a6bc86da1ba9b5e6b69baa1218cba35089828979b8e2c38e6d897c00a6bc806a2488cb22508af239b625b0e38fbe0029af201a8caa8678412111844e6cd9b5e86a85766e88e0a6e98d0217b84021cb9b4a2869b8e0029af21ba9ada6eaa207022a20586ac38e0029af26dea2521b89b4a6ea872e393a1a1004c4da0048c5943ac21a6ab4f8744f8f85403d1624474ffb3fa8fda3ec4faf3569ba53d9cc8237d4f5b07b86710eeccee0ee4f4f3f3913a3fe86713d1cf460054d570e2a1a9328cf663eb43c30e28cc20f047f333386c30e283c111accfa34e43fb02e8b650eecf1237d43b302d84050ebccd6003c38a0ee400b00380090e1d13a3f3400f8979b360df83820e19b0e6c89b4a003846a6d783b20eb85666de86f22349ada6ea8e4e13a84ee13987ea1fc83f90ecc3866d283826c8838a89aa271003c3826c8838a0038cce15a83b9002c00a0e283b233383ba0f0857a0219b7a6b686e66ea83c78af9b49)) (q (ReplayFast.packedGroup 6 0x414902940ec8121d14cdf33790a140dd0ce404d1624574ffb3078e8220f8ef13f9cc320cf87fa0ab82ba1b44fe309f83153f5cc1e3a088563bc4fcf3a0883e3424fc709e82720144faf45291453ead0a63b7912a4534f932698e974288e674529061390d12a4294dab2248d530ae833d342cc1e3ae87463bc8ce34518cdf4529165314cbbe3b7497b43790e244c490345890411d7c2aa3a4875d1d1ceba3b7471b0a8833d1c3cc2636a43a701d83a51a7cb9a3048b1515dc0e63f3913a3da44e33428d062d9448735d8df510fceca3a48f190f6c38e1f187462d98d0a1a740030029af20f69b3689c80010fdd1320e8d0e23ea400300083da43a9b35000c3da6cd843e6e188ce0f69b3610f9b8616480126d2800a6bc837a0fd9aca0009b0e18786026e99b2235684d63f9913e3ff867210484461c340031c6841619c900244683a200043f70f69b3610f9b8616480126d2800a6bc837a0fd9b0e1c68416028867225e83d50fdc4e213c9b5e0f69b360049b4a0029af20de89024468fc61ba9ada6eaa2066e38cb201d83a610484461f19b9e0fd848615d49030f69b36164800a6bc8fea400a22e19c9b221048446181870f6e7a1b233e859b32d8d3913cc0126d2800a1b69af1138c0126d2800a6bc86e21b69b7a6d789026eb43db1389ba90e8cc520de8fd60e883d9138c4e210f9b8616480126d2800a6bc837a3538c5613c9b0e1c6870e6e985e217e859a6c89aca6e880a204f8cc60f98fd244f8fe6134886313f8d991c3cd4e3568d526c89ba215886cb3318d9913cc5d617b8fae6c844e310f9b860049b4a13c8cde138871a1c39b0e6d785ee11d9ba633885766e744e333785920029af20de86ca6e985e217b85fa6c89b0e6b28ce6028813e6e784e232e8fea4468fd60f5841234e46cb3378cea3389b0e6e7847e15dccba34e44f315d9ba216684f26e9459b10f9b8616480126d2800a6bc837a17885ee17e9b226c39aca1b2871a0288fea3f683e513cc5766e8843e6e185920049b4a0029af20de84f244f8fe61b29b2217785d66b29b0e028871a0f98fd6446903a6eb80126d2843e6e185d66c3871a1779aca164800a6bc9a0a1b89b7a1668eea0cc88611b2c37a146a2fd13ccfd210f9b860029af21b29b9e32e8e426d784f243c9b0d390ccba1298d3a239cc7639746cb15d8e0a6e8459b2418f321668c663e4459b36a8e6d15dc5761669b7915dccc615d85ff366855f3208e5d10fc5920029af20de85fe104855e6c8843e14085126cd9b7a17985f217d88ea6c39aca6e9841a028813e3568cea6d784e23fa911a3f586ca0f9443f17f800a6bc837a10f911a3fa8e966cd84166c3861a185903510fc5fe10485920029af20de8fd610f85e617c85f66c39aca6e9841a0288cea6d783e623c86cb1c287c510fc5fe104800a6bc9b3610f84166d79b0e1cea1aa23987c517fc0126d2800a6bc837a1b29b0e17985fe18686166cd9b226e99aca14090323fa911a3f186ea6b69baa6aba29d000c37a3f18fd60e980020f546cb1579b22164800a6bc837a1b285026cd85f217d9aca6e9813e3568cea3fe84e11b2c55e6c885920049b4a0029af20dea26a1ba913a6b69baa3efa251166c0126d2800a1b89af1157c0126d2800a6bc86e21f79b79004c0126d7800a6bc855e1b29b2113cc71633a84f1157ce426e1855e6cd859a1579b360029af214080126d7843e0de86f66b69baa8978e660e98fbe44e8fe28a14e670029aae6bc455f0049b5e0029af215786ee3994e9717d8fae0029af20de859217c84da04f9ac9157e2760049b5e0029af215786ee2099b79157ce966e1855e0049b5e23297061e798013a5db8615780126d783960029af20de84126819b223a59b0e404a26a44e8fbe1bd9ada6eaa25389783a66abccb28819b8d3a5c4120049b5e0e5800a6bc847e3a583ea1bda2fa6b64e970029af26e78caa6819b22157837a89783a63f1911a3e286aa0788e95681c0126d7800a6bc86cb1f886c95eccc8236650fb32d90f333e847e34e50376e99aca40ccd5a171813e1364e8b17a8cfa11f83b1390ce42399c7da6de4e430049b5e00286ee6bc4b0302c8b6526bd0fa40c495f04f85ba136455f0049b5e0029af21579ba215d86c9157c00a1578d8220a8589217cc0a2c6455f0049b5e0029af215786cb1bb9b791a7c0c210144f30de841a17383d90fec28a01ccc120c6401300480722429bad0f1c14289b40733a28072002a25101cc0721cb9b0e1ca9b861c280120029af20de83fa13c84fe1589b226ab85b6217913a0f144f30fe8e8a6de800a6bc84f26e3869e6c885126829a060048e8a0fe84f26e3869e6c880721cb9b0e1ca9b861c2800a6bc837a217913a3efa25e3909b9e12989ad1a7ccca43c44f30fe8e8a6de80721cb9b0e1ca9b861b2870a0029af20de893232c807613c9b22144869e3ef913a217cfce3f8885d1a7c00a6bc837a0e98e421049b9e6ea8cb639944f30e580721cb9b0e1ca8e8a1c28012) (ReplayFast.packedGroup 6 0x1e18e7e3a963531d68edd8d3cc263cb8c458d2ce7a3ae8b76451ce9e448914a4518d863b563475c78edd3d8cf6223863432a98e39240c902238506744a90658cfc2a204382f5458ceae447915f4588c1e4578ef16e1cc3225a8aba6e1633b1e1a33739f8ead2becade2be63333098c458cbc93684f632b25989a18c9ce3e3d5d12644a9109005c0164328f5510fcc2e10f63231189b018c7ce7239f8b660aa97d18c6c2f28c5c2f60aa87c58c4cb5e0bd4fa788c8fa587be1ee44b50af43890ad8c2cc262e98c45421d16242162a3214972189ad01244061ef38e910f444910d1c6c8a230b87196abcc321c65a0730c833d380dede1188e015c8c3ce1c9571f3a9875b1d69145411cfae411571b8c38ea55c5cc320ae83455c4cc025c4475b45291211d5c7562d887595c4ceba39e8ade2dda3155c3e26a3a7570b09f82aa2e782f9583cbd21fe55232b78afd10fc89610f4d532f18d51501c10e87f4adb5c69a065838ada54883522e497165c38b965c48ade5c78c02501914a5c1d0a209b8afd501d71a681960e2b695220d497166ab834a501a22a5c2834e5c18d1a3098b9244890623a78eb22ca8e7a0b497222688f2629a8c495c3da065838ada54883525c59aae0d2940688a970a309834e5c18c223118c423c98a6a2af971e5c8970e8a889fe2598dc287b91152b6daae681960e3088ada5c682aa8c297163098ba6311a3125c187ba3c982fa5c79722099827e39e8eba5c48ade2dd8c028c5cafe42890ae45290e244891664558e9e3bb8e0a3b563138c297166ab9a06583971a0d5940688a970a2e28d1a0c4971a099827e5c487962b78bfe3ac8afe8c3e1f6448630b681960e0d797066aba25f20983196abda065838c225c68bee3038c125c597122e083522b795226ab8baa5c289362a38af687e8c396abda065838c0e5c5835e5c18ada0d495221ee82aa0d694065c68b822fb8c220be83026ab810e428970a4528a8e4348c39681cada36acc3236a570330c833a43a818a08d8fc60bd4fe339e8d092b6cada209a25e5c58c0e3099a06583971e2b6971a5c08e7e3f895222e4834a501a22a5c2a1ce4479122458914a45790a28bf97223c98c462e59712301a3072b789362bd62ff3ae8fd53f8e25e5c58ada3098c0e2e98c463c99722681960e5c0971e3ae8fd64579162427971a0c58fe209997128abcade2dd8c022bf62ab403871d407d162407625f681960e5c78bfa5c68b825c08c2239f877e3a9912644a90d62a68c39681cada30c9a065c89ba62d2a25e5c58c0e3c98c45897cada68197226e982a25488c3222283420588b620d99406069970e2098c168aa831a4588bd24218f2236b8a7227f8a39681da065c58ada88895225c78eba5c6970239fa1ce4479162457a25d888cc0e30c82a22e9833e31188ee0c65a075c78eba307971a5c08e7e68195220d994068888ef28ab915d888cc3288862ab5c6970239fa2a9681d71e2fe971a2e08eba3078c325c08e7e0a8833e20c8ef2457916242790ce4508c3a681880a3b75a0768197128becc123f85a075c78bfa6814ddb37696fd8bacea6403d00e4076297404911d42dd16242d8b355bfce863a38c99493cc2e6e9888a2d88f19414cae28a5504f414904d492c80a41ac2660c54adb5c0971a5c1878239f924a5838c220a6834e0d5835e54894065c58ba63098c0e310a22a29a8abe5c2970e2e28d1a2598eae447912e458911242d906a2cd899a2b78ada24c971209f8b15492d7025c697061e0924a5c5924e5bf94060d895228b8c2a28a78f2d8b6d16e424d11242456ff3038c325c6970239fa22a5c28b8a5bf870e31097122d28ba62b7833a54881a60a5970e30689662cd90b68abd1628aad11e87356ff5c68b8a30c8a6a2af970e3468c1a25989fe3ab911e458908628d8a320588dca37083428aa96fd493d24a5c58c0e30c97025c697061e08c463128b4a2e9833a54887d20d89406068823a5bf864e7e9524b30c97025c697061e08e7e492924e3058b820da836e54894060a890ea0ce818a069970e8ab8b9e2ea97125c28bf229f8c3a43790e244c8ea58abcfc61f182f98aac8b25c862a35c68a6a2b08abe5c2970e3618d1a3708e318a7cc32228833d8a2cb8a3468ead682cc1e2169a098a1c866209890d89dcb7e2a98c3989cccfa34f626f06b805189acb2a268625f30c8c1e3a08ef23bb88322148dc25bf970e0718341894cc3221b833d217cae2217622f08d8301888c832214834206896fd86cc71e409d12a40961ab361a1956ead14a4518ee1240c9024575ba730b888a0cf5ba33b18ec23265b8f30b8eca2288f216e1c1a62965b232588b652c6cae22c65b0f32d8d996b6cd863b94b132b88b116b2d0e2437412f25b8b6504ac12a006812d6abc26609f97122b78b6e2bf4de73768de63265a0b3718ef5681cb6e2b78afe2bd8266681487b30c887a3545a0729a8c320c58bce2a7893629c94065c2970e069896a29650eb0ada221429c18a0ce502b))) (q (q (ReplayFast.packedGroup 6 0x33c93a0338a925fc8db3303a2290acc2be0ac4d533ae8ed52bfe1fa2bd493b5ff8a9a033cd5249a8ac25fc98022af97f655481e22bf841249b92666018e761e88b8e27f8c063618d1a259926e4998eb2447912244b8b2e42190763eb910e0338a3228d8a1e2898ed638f8f4a36e8db224e8ebe3168f8139dcd863018d1a27f89662e382ce0b289a24179062419a2324219076442912e28c8a1e38f8eae3728dba36c893a39d8f5219c570724d8afa287927341f90a949ad5525ff835258fa3ca60098062e1926a49c8bfa8ef8c165fe90d63e8a3b243282765c1a3eb87397d1290cf162908be98f3e3ce2be63632ff89368d88af98f9ca3238c90974259115399c99a3998a1d8f8cc0e0c463df0ab80518f6ce7a8f5ceba3bc63d33618e355c1d0ea0ae97058f1cb4a0ce63bb4538edd39bccd22554d535548d521e89801354d552354980239b8d52554870e8ee624b8c38af539bd8061c397fa2de8c02548a1f64488c0e88aa24a5fc4e6339b8c6639863b73038c41354cafe554926a49c97fe6008d528f2a3b658f90ea8f497fa8ec8fa28f182766d78052044818a5fc824e12a8d1a81e63d32e1a3bd8f3e1f64348c158f2d552099a3b28eec26e5fe4d5355497fe2e1a3ba5fea3b658f97fe2fd90ea01c880a3e88c122b88c164348fae35463c743a828609d80521f282ba42963c332aa19d8eed7fe5548b868eea3bf2fc8c1687e95218eec2ca55463b70d495518eccc120c442630ab8261430cd021034d535ff98062fe8da2361a16e3b88d523cd401700590c18ebce923c6634732f89558a8ce0a28c627b0fa8765402e27a3a74f533d4900935cc08e35c627b2ca8999892cd1a3ac621f27f8a31877cbba3b861d70228955452cdc62148ef944fc3ea1d5513b3708a3144aceba682512701e80822c542b30ac8051446ca763618a1e28c908641c51132fea3452cbcb8e2cb43070e4830543fce828a850f7223a1dd0e9ccb20e9495f0df895d43bc42a88750e710ea249438c38289e43d70df83d530ec38e87543df0df83dd0f9c37e0f944db0e084d9134c38213444df0e084dd135c3821354943248894128dcc1a28d4af72b78af5305cc1630e4ef33078ef10cdcc220cd4ef73078ef53bbcc1e3bb4a3f3068a3d28ccc1a28c4a3b3068a3941bd0e241b4f734468f713d1d13e3d1505b44f905940bd13e40b4fc344f8fc141fd11241f4ff74448ff542fd12a42f50cb44a9125406d12a4064bc34528bc141dd14a41d5017452901540fd03e43f50c740f90f53e7d0ca3e74f7b4328f79316d13a3164f9744e8f95316d0e631650c343b8c592f0d0c62f04b374308b3542fd0be2cd50bb42e8b350f8c37e0f86277305a2753becc1e3be61cf39fa1cd8cfcbaa8cf469f2b8869d40cc38240c43c70e483c50ecc38e0ec50eb30c90e9885cd028854d7b0e48d79879cc2e87961f330aa1f1253c92625342632bb82610efc38a0ef440b0e38409103c38e1034c4b3098c49310cc263104c3f3098c3d101c38e10144030e384010ffc38e0ff4b172b88b15282c92e28249532498951255c9262554a5b30a8a59313cc26313497f24a897d13ec39213e4a5f30a8a5d295cc2a2954a6330a8a61299cc2a2994f2330b8f213c5cc2e3c54f1f30b8f1d6bcc00a6bc5b4b0049b491b4c3961b461a30e5a1a10cecc320ce4f1b30b8f198eac8925c54e8b0e38e898acc55a8ac61db30ca1d98e8c0523f1829e0bd4aff8e88afd8e9cc0e311cc262e88c458e8d8022b68d1e55487b28e8943a1ac80d219aa3a604a8d466ce63a72e48c0e3098ba23ac912644a910a3108a6a38f8d8660163a35548ada303a22a351980234787b26018da236187d6821639f20283198e6c2660c4434730c83458e5c83268163932a68d8685b638f25a8aba27c638b00c82895c1d0a601450df06890a3226834330c83412bfc7d62bf4eab8a58ea50cfcc2e0cf4aff2b6955260087b25ff8eaa8e298063cc8bfa30b8afe5fe8ae230483520d9963e50e90ea01c8fa22028d52428a345354cc2e49a92723ad8bea8a788a20ab834205180512bfcc2e2fe87b22e18c162b783520d98afe58f943a5c18c3a43790e244c8ea639f97d222b8d518e2cada60087b22e18c166018bfa347a08e8298eb232e912634e912a31c8cee4358d9a8288c3a383a0998e1ccba396a38331d8d398dfcbfa3ae8e7a8d157072f39b8629c97f52bfc35258f8bfa2e18afe602970645291223a990a339f97d20cfc2ba22b833d2bfcbfa3ae8e7a8d18ea620291220c5914a09990a22bf4eab2b6955260087b25ff97f20378eaa5fe83520d9963e50e8c3243a8fa20498f3e6dc4fa330482860c44eab5548ada5fc80de6008d261ec8b862b78bf209b8afe428914a4488fa23aa8b320b6637b30a896a2d950a730c90a58ddc9322796373455908343890818dbd0ae4554e6739990758daccc234f63670f39f098d8ce96266635f4288b324528fa20b6635b8c38ea9065c18a06580518d1cb828d16357) (ReplayFast.packedGroup 6 0x2f4831995bc52e7b3656b89f8f89959cd923b8592f39f8e7a64b655b956a56a9599f3a1509c4995ac50214b852a7156567144851671d655b9569e26701851e781655b9569c0214d9e11958c50214c852a7d8655f144851a7ee655b142850670442c309682c18e2c01a8e26557021a553335a2c9953d5fe5bb834a53a654b007803e0a2653b2e0a53940ad02a94d6547022a2a5950cefa94fd036305653b2dd8b9257965372ff952126dc9d626d8b6533cccf633c8b6594ccbf2548652f2db8b7a2dc95c994acbfe8c3e30e54865270d49565948c51214a9f45937dece937a0e9457d15e305651f34384b9946d5965a1834a521502b40a90b1945ce7a39f9491940cbf255464f7940a4f5944c25e0a26507808820276464ff2dda4272ff9551646cb762ffa4fd4fbc9362be4fd74fb87c220982661ed876e0c68bd22fb8c0e3f5960e1ffa1a20978c820a2801e646868e1a084f9646c76e1ed87c209993ee209831a2fb8c0e3f5a5162454fd720c886e3f5991a94199f657d991e67e96e62dea425941cb6e9419602581959a545a427909a2fd941cb6e0d496f65a296f23ae8e829048cde3bc591b57a99de0d496d93f5e5066468fd62e0a5113f5d5e667999e264396d63ae8fd5944e51257b83525b7651394483523aa95f1944d6e23aaceba3aa8ef1646ce7a39f9919941cb76944955239e8e7e94183525a465132dda511945c8260c68c0e4fb8f29944e4fa554650f3a9a50b25e8c15941ce7a39f95a193ece7a39f99254fbc7c220982661ed876e21c8eca92a87fe868825e3948c66320828a3c68f22007807a021890a3c9831a2fb8d9616384fa37b861209083424fba4fa940e502545835a57d65030d9834a5b964fb93e8b920d9834a5a196d693fce7e55464fb93e95fa558881a362815a73164fb2e0835a5438ab28ef53ef398a4f693e93ee2e093c293f93bd4fbcb920d493ee4fca4ff29da3bd93ecace539944a532881a29da0c593dd3ca4fe835253864f3394a1a193bce4e8684d7b1fe8d7a1fd64eb00784f9939c13e16784d1938d6020d496f1937c6e281464db13987fd935c4ee32664d32dda4cf300955190cc93690c61b33a0a1b245a62cf8b38ffd932cbd20c4494704587be0aaa1fd1a7c9460a1869d931e2b6136515f45790cd047c01e04764c32dc970592fcdc63be64bb1948dc638e64b7050805192ccd7618184f93edcfb628f64af24b8be934cce7a3a94d2f34b8d3232664ab3b287f9929c61e37e64a33ae8e7a3b58e9e3828eed927c7b23478eb113dc4f61ff649b2e997f9375cde23758c9950eccca25540cf033943a09fa499921c1b20ce58073468b8a39e8c1e27f89663708a324239092921916e2ed8eed25fc97e2d957fb303a33150ed8065fea49a0999439600d5225c18e422ee914e3b5543b2ff943a5488b76600543b3618e42453943a303a39e3b9649b8f8943949ccaf649c8a29925caf68c38e9d921d0ca41990be3ab89a20a3876e92161d307a8a35239ccba239a1d1392ce4a397543b50e80ce924c27e8ec648f1df8ea5922ceca3c864870328301920c96a295647f0aa830191ecd1e1e78eb191dcbba28964734329066402641b361a41a287646f184a21191ac10e0bc64672d18b620bd6463259a21d8cec19e01457ff2fc8b6e548a1f643481bb2a38c1506bc1ae06e805130ec0b630e57f3349a33950ed43a5fc97fe5fea45f2fc8b6e2bfca8e24d8afe305645b04282f1429c2a242990ea3f164573a0a3d5914ccda8a9644f0a88339912cbca0c564472d883018d2d092436631f24ca24950ed7fa5ffa31e50e8ab22fc8b6e6018c16434a1f63eba34a361a4433b9a43f202830d90ec2a68e8631f0338baa0438a9a8c798015c0c2a25c0631f2fc8b6e0338c168ef90d609990ca0bd82f22d58b5a2d7876e8c78ea58d2c2665485adb1e88ea5602d09245b8ef958fc07a0c44f9324d8bfe3e48af9554d71a54840cf554963e2de80cd58fd63e033c0ce5fe4e770a5877a0b640cf033943a55483665ff8c0e2e5a3326018c0636198023cb8e764488fae3b99ada202828609d83f95f4ce56868563f554980630097d25fc9802346a34a58f980990de36e3b5643387da39a2be57d355480ce50e83665ff8c0e6018ba28cc98023cb963f39d912287da41139dd552033943a0d2963e39da1ce68188ae5f463eb8fa916d8b6ca328b68eed90bc1be0ce5adb30483162029ad990acc0e0c66427459a42387d9521907ca26906cbba3b564170228311904cc0209b9521903c0a6047640b3aea3f339ea3f1901c8a2900ceca3c64a433b28a418ffcaf224d893a8524fb74248fb504bc0b204b63fb3718ef58fdceba3bb63f33708eed8fbcbba3bb63eb4248a398f2ceba8ddce7a3bb4fd73f5a29687350bb2b789f227a896224c90ba87d8af58cdc07a04757f73b28be949bc9a63a5ce962bd526b35d84f935be3762bd4a5335b8a5228252671e2a3353d4c96a2964e770aea3e936ec96628d493b0208951)) (q (ReplayFast.packedGroup 6 0x9e2919a4e4933e4dc8d1a24da1394b4c266960519b249a78a9e58d8646693364da893685151df2e88ab68ed519b31a8c7a34d8d8630189269e28c4e9e58c22865a17e8518f263468d1e9d1919a9e492523ae834a099a5863b591de99d91420aa90128bf92d1313e7963138f264d1a7a28cb8c7a3218df231a8d362498d864caa60e9e2936a4cb93764d28d1a84c678b2e58c0a2c46133370a1794cacc8e31a8af239693294d1c92e321892a31e8abe9e28a594cacd8631a8c7a34d89263218df24ca893684ca142346939637093514cad3464caa7af370a18d8cbe7a29eaa32e4dc67ab249a7a73238c6a2e58c0a9e667a3249892a31e8c6a2e88ac227889e60448d398cbd39e4e489263218c7a31a8d364cf8a9224d8d1a8488abe4d58df2370a135313c9263238c7a31aa61a3138e5a34da1aa4e493724cf8d1a8cb679f05692719e6ce5e2c4679731a8c8636567934cb93465c493359e3c1169dc615b8559fea384a1599e2c1aa37d8a559e1c6e6818678337d8a659dfc48e0ef677b9de91a20d291e99dec3520d6917d9ddce7e1df9edf2fda62543bdb067b790ee77e84426c46773249892a2ea89ed9dbe5c687f676b1a5891d9d9c39a790854698a676329c8a8e4ca663f2e7a63d9d7c92624a810e2ea89e59d6dc7272a850e7145edf6c19b3a78c841e7b767573048b159d4c35247c674f0d69195367c562367674b21a89159d1d34624d93759d0c1922818a595c1e36242790865c1673f2db8c1590dcc0290d95218f4caa28f4673b3028b153b9c89e9004edb198a7392ecceda2ec8ee59cecd8a38d63bf2e0a3bd9a3c14235da68d9cdc3520d693a99ccc3664f647232e48e7e0a592661e2911e40787219cbc35a4ed672b4b192ca326672765c96aa0d495b99c8c35254b50e70e58392200437f0df90e59c7c36a53e671b0da94fd690da421459a219c5ccfa1005a871529a859c4c0e69c3cf7a3f2670b31c8d9d2f6cbda936670721d890d9c0d69e24d96959bfc0aa10266fb0d796719bdd9720d696a962acdc262a66f33408401931cd5a16fa4c59bbc0b60ff66eb01e81219b9c0aa10166e302a83fd9b7ccfa10166db9b6963221397599b6c85a21496159b5c9822b1656b95a815d9b4e29a05766c3027a6c19b3cd0210166cb050861207766c735684d99b0ccea0f766bf33983dd9aee6b658994fa0d993d59ade6b60d4835a4e966b754e834a50862cf04f859e8b386719accd020ec66af02d81dd9aac6f21bd9e7d9a9de6282284467e866a311184526ca669f050860213e669b017a19d9a5cd6a15883c5929cd5e3408a4e929669301aa19d8b3e2ce136668f18484f99a2c13a16584d99a1c88296766833738ef599fc96629f8a3599ec3520d795ad99dcba60be66733578d9599bc2362b552732dc927199acb7e29f8c15999cbfa30566632a18dc29978eee2c88b2a305a34a28c665f45b91724249aca28c8b1e3054283370913a3a09809040cb9e04082820bd665b71d9e261529fb9274c08232f89d22555f9781f9f96389a079995cd6a333856a36766533478d1a5df664f1dd877a54f664b1e7877e1e89529991e64657d877a64766471df87a2565664317884f998fc27e2c5663b98e9e5677e84326bd663b98e841a1129b1198edb621079ef198dd10e4365c972608d356c1db06111842e1179add6c1dc9611484226c15c977259ae198cde3e1509c91891cada347a24598bc07a0495e4398b9e42715851a7045e431499e4198bdcc679e85167d8662b98a851e1509e1d98adc661449c25989cb822a6a50d988e50e48d5f4b79c9cbe14b9fb1790c54a7845e0b3f587cd778de3e70b853e7b05c9710e9de1713c48e0ed5c0b7139c0a14685167255c0b79085267025c4f7d29e0a1529c4d987ccce0034c3b3408c39986cc0a2e5a331985cbf6305661331b8c92397660f31a8c8e397660b2228195981cbf6980ca9a30541bb2fd81b997fc1be06c805197ec38e0e284b997dc0860238b1597ccc6237e65ef3048b1197aca6a09465e7304a581978c93226965df393a25989be5be8ec9a060d082860ada26d976ce5e3348b15975cbd21ff65d33ae8ea68a58eed973ca06014432330482860c85ba34328ead065e5be06557d31ff97d21fd4f1f32d84b9065c1960d04f1b063819a0144ddb6e88f1a3768f1d91dced6056a475972c82624565c72d28b5e27b62bf32aa19e8af83dd970ce7a94065bf0ab9a0596ecd9296b4fd73f5a5b7209830d96cc2ae89465af3a9875a3b965ab2938acd969d08629ca5a327f8a398f7cdc23be62a30ada3dd44eca9227f896644e57072a489fe8a89705967c1a20d0659b368a195965cabe3125ba72dd8b8a571524f3c9924d670c68e36858b76708dca62d524f493a3322d29ba5964cba22b089f1493cbd24934c4f2e88ac2313635b2dda35a548658f07183415c6d71a2bd658b2828be93edcfb60cd65873f58c0e960c8260c552732ff893649c657f546a57b0d993fd95dce7e9346573) (ReplayFast.packedGroup 6 0x29ca615a5cccce8b2696f94e9522579696ba258ea5a59c79ea58c81aa58a9598cec1928ce69630e7914e4068705a57c4ea1ff695b364881a2ec4cd733586c13aace7a3aa69573318e59a54df667d1852a788694f3048be9a52c34a53969471e8a7e1976e5da41469433498bfe24da249a4fc6fa7ab693b20b830da4dcb822fd8afd98fc82e98f693320ca3d98a4cb468a4692f21c8911354cd92354692b364a801a49c8729006923364815a289633f429a33da47c1a60ce488b222a91b0698341a45c9468c569132d1a401923ce7e2e0a48da43ccca951690ba39a4d1a41c96a9d0690339fa48da3fc0aa04868fb304a8d1a3dca5e299896a2b568f30e79e79a3bcc2e3b2a23a1ff68eb213871d91dcfae41d8c06364a475a39c2660c368e32e7a80da37c7b61a6a285a36c27ea1891260bd68d7193865e19b946ea229451a34c82a0c668cf204a8a2a32c75a3a868c757495c255d8d8605ca8bd505cd1a3479415a30c8123b7504723890462ec68bf372a8b64258e35a2ecaa2372a8b6425a3d1a2dcdca96868b3006801e07268af8c98eada2ac6661978ad9a29c2760a18051a28cd862ec689f2869fd1451ce7a3018eba451689b3a7a8971d68ed5a24d496569834a5a5688f78da55e7d0688b2278ecaa2068875aa95ba0d294a9a20c82a936687f5a7816a527687b56a834a5a6687724a8ae62d9658b00f8aee962687352a93b60e9949da1bcd8e38d686b31b8c7e34da5f9892cb7689268671668cb69c2686346e8b9e39ba80d90ecb4a90e685f6798eaa678409312689c2024685b81da09a2869cb1a15cb462d88e9287168530a980c58c5cbaa043a31691a660f34ea5c58c4d77e5e88e7a9f95fab0aaa60e0c05fa72d0a311237dfa623588de7f05fa77e988da8195f937e488d623288de7ea5f93a149f92236a055a14c8ce2309f8d9dcc96e0315d8f0439d8e9dc684f27c89e6a12ccbe8a9536309f93624d98fc53b9cf3e3b968472ea82f60be81161f168430d7836e4ff683fa0f83560db96d5a0fd3f20d794d1909cb763a954cb2ea91ba09f89c60bd4e972a88a9a29d94c9266ce962664d6f2dda4263a9826644882f687d8b5e35b4ea33a88b223ac683b2a48d1a3e4683739e8c062048d09a09cbfe2dda825a0cce7e1e09249a0bcb761998d1e87be1ee91e682b204a7d9a09cd1a24da24b8928eb1040d1baa03810239b68230aa810aa07c7be0c0627b2dda435486c8aa3a482aa1efa279485d2164868051a06d23a48f8051a05c2a603e82f5a04c27e0c467e72e28bfe9f9680f09f9051a02c89a6814afb2a48af9a01ce7a2128d09a00cc062e08c164348fae8ef82664d167ff06a8f532ae8f512becbfe24d8b928a28d1a448912e87da2322be82ca26967fb29d89fe3618d1a9f767f73a48e861b467db361a7da2ec67f33618d1a2a489fe259a3e5492cb7696b924a93467ef2e88ab631067eb301a7e724d97199f8cb9209ba4259f6cb8a2a4914e45490ca443a7d99f7cb8a301893691c907a28767db3618d1a3ac88de38f67d754683564f367d32afa7d22d08c419f4c1aa37b8a6188de73a24c8eb288d8999229c2ba2299a059f3cdc229d8e359f2d3aa0d594fd8f1cabe8f18c419f1cbfe4fb67c331f838e0e48c8a37c862954ccd1e34695319efe7be0d5835e4f167bf544836e4e8620f1a1819a03c82417e5e20e7e565d339ea5d1970cb82970649f2e4a49d294cbce2944f932dc8f918d8cb728d84d9f35a8d9d9a2c50a9a266a3113a6a1452ce8245267bb0ab8339957c50295752672e49265965cc0e965673f2fca73d9edceba3fe664333b8599904cd769905c4f01f9c4d6e9cb926e943a72dea4110dec37a0e967b33948c8231d8dfa3958f215c4cc1e5c467af0a8a2519cecb969ce66771ee82aa99d4ef339e8ef1973ca622978976973679b89d8aa6436910e38f679729f896628c67932fa8a530518a515c7ce7a5c78745446c9fe30191199dac9263238c6a304a79999fc9fe99f67471a5882e161424f09382420448ac598fc696163613384ca5863238c86013804698f868a13e88269d186d295c88019d1e132209a6a7219891198fe132209891d983cb461d8658720ba76984ce13220b869624388720c68c0e3ca613331a802a31e803a8b2a132042869a12ca286209840e21a890d84ccc6a00aa2ca3218da624991ba3238e6a763a1324a49392497839e3649ebd84ccc6a00aa2ca3218da63238e6a84c89068cba4433618d8e4a6632f8259ebe1bba0dd84ccc6a3218da684c8ada498881a3648826837613331a802a8b2879e9a95d8f31e8c6a34e4fab3ea95214d1cc06910532f209887292a532b4598fae3b551bb304a63d313cc8e31a8e5e313519b3eb8745313d32a313a7963218c7a303932e4668d863118f2637c9346467a7ae46e5347011832600e81ce7628332080a11223ea0114cbc046313832600e932a0738c8631e91b24d5834a05a91fa9268f264e78df23709d8d4cacc6a31e91de34d8926)))) (q (q (q (ReplayFast.packedGroup 6 0xa9ecdae88767e32e88c0e8d34a07202882a033aa461e88b92a9e8e7a3a9912287d8a069f86a7b6608a068dba959a9dd49ea0994956e8c9fe6e86a733e18f6da9bd0ca3ac6a6b3a488aa3c86a673468e3da98cd1aa336a5f2a8815a3638a2530fd07a453a419281cc065c7996a8c199450acce923038c268de896a2ad82b230f8a062fa8f022956893346a891a96cabe1c36a578968b12414aa530229439a93c26e3ea6a4b1409e819f8d982a918e7a9f89965a91cf2e986623b88e8305a90ce7e1e08ea5a8fcd1aa2b6a3b32d8d35a8dc84a20e9925a8cc37e0278575a8bc64e19797c1a8ac84a21098c1a7ee9fa0146a270fb84b9a85ca7688769ab3a38f21991e9aaa85959628a95b220ea6461f295fa204aa225588d921979045a88c82aa34a0623048e61a87cd9218e9045a85e9aa991834ea856a1b210883a61b6a172e48a2a636997239fa7e23a9995e4488c123eba95aa83e8d20334c531b98c51a6aca2aa6aaa0da84d04e20388e1a83d5b257e8c06204a80657faa0b3cf843da6ac34ea6a69ef3a48ee5a6aca2aa7b8b9265c8f3e3018d8610fa9aa65d6a072aea1e9a80cd1a2a48e39a7fca7605ca8b5a7ec2b20fc80f206789760315ba338ca3e64428b2a6e84f573a88f5638c651f0e6a51da7bc7961e895b1a70e0621be9e6128ae09e28a6783361a17d9b2c40e25c8d0229965e7317a9c13a6cc7a3238e9aa1d638f24b8a063f159c331e892a321892e9e044b731b8c7e0e3838a34d84b528ae38e209a5e628a8e6267099e296d8b76099a53687d912291e979e1f0a6ca24759c33988d86670a196a63a9ee1ee830e09ea1a21fca4dda7be19683a891e829a9a2a7b69f72dd9551a7bc6ee7b3638f979a38e6788b762098a2a398a5b6099a53687d912291e979e1f0a6b69b2c68e1a68da261394e6363a6530569d0d8e3c8269798a2a0c9a9ee1f087ba24288f63988f2a3618c2e3b2a4aa1ff830e09e82ee0b9a1a23198c762baa98e39486c234ea1128049bc23c89ebe85f833208984429949d8a508a38e04ba6c9a7cc2aa1d969ef209a5e63988f2a361a6b621c8eca1ffa9ea8448332762a9ea0c3a32e156a1ae0f169eb1588da1a74c0a607265e728a9a5309fa5e5689da3668986ea694683b3f5a9d128ae09e28a653b27189c2131a453023a45194ac952022830d43dc2ce0b4a83928ad0f628a95f91c8c3ce1c84a2ba5e8a2a3f5a53a43d99e25e7826e94aa479966cc6231c8d39961c0861b063872778d45756c086a5c4a2b43d95faa52a97a43d99e257e8a2a94e9d5a1a5869a368984e5e78d8e34787b2825a3868215d5b2ffa59a961992239f878a75682665544a2b20b8a2a57e8e6261387a2363a095a79c52e73169e3209a6b5756e93a368984e0c38d8e7566587247a58628a984e36387a282669df25d8b6502fc3fe10080be13863478d188e69e269db2e5885e39ba739a73c9060c369c736386620569c85841d11e4049149760e1060cc9d81a67c38a0e4857d28ac82e3684a232888bae28a5d5b23b9d59a44cf2621ca9128cc698b3c9a92d5decd1e5de66b7247890e21c8f29966c91e243887e3ca6347270a34543dd0f6827cc0e8975f2b1a0890d49acb7654850f7a5ea5b636182663019f2aa76a09ea628eb696688268658f2a24288f6844a4aa1ff83320979d8a0a2a54a78280863a490f6163926a922659b301a5b6099a97a7ca8d86a628eb6827876e368a98e20ba59a21ca88a1ffa4aa158856a35a825e365828a8e286d23178cb601e84063a490ee922978e884a8269ad977e2ae8251a62e27a3b595e65e3914e432a49d966cf2a9668832219a99293ea4d2679659b368882e245831a158a5d5827e9da7ca8d86827a99e825609fa769f2a3618c06368a59aa71887ea62a0a63c488fa8279fa2386a08a166ccb6a708599a71cc063618da2966882e2438562a5bceca1ff659b0c98f2a961a9cd7cae97a96d8d860998c063f5a9da6708f2a9668da2825a96e21c8fd68258326243a1121a686820cc9d8a3b287fe050a4120728f2202d8e927ca8716946696f2028bb245590ae1e8a96d966cf2a3f5a9c5670cfd6966891e670a195a76e97a39869cfa73a54d551d42e0d295455ddcdb22af9775291ca462fa69d7332a9d63658d622fa5d5f81b833275769d73328d6636569d31a3891da73e99220c8826244570f2e28d1a2a4970da71c82e1a3a9c5a72cd6a36569c721c890da70cc7236569bf02182899c1c67a9c169bb25b80fe27b455f318855da6dcc0ea6cc82e0c6625ba63a259a6bc0a604669ab39e8ebaa5a69933aea9918ebcf2621fa3ada69ce7e39e9759a68c572368699f1e8879e54e659b20ba599a66e98ea556997398a195a64d32a8f64b3f2cf8be9a62e98a565878654e698f3198c82365698b1e287b25d369872e2a5ada32cd1aa3264cb3a4a06b9328f21756ddb281a82ca0cc9b66756823672a9f9681f89d2284a071a60cb762e29995a5fc9fe29c8dce9978ef9a5ec82601c6977) (ReplayFast.packedGroup 6 0xf2a51d871c812a2860b330f914609f8e6209e82661e58a2a254a1c693f8e7239f8ee6a82a3de64898f220a881224da0b1871cc3e451827e1e599e2665a1c65e38d26a3361c730f914609f99e22048c06a608796871990e39f8d8696b61c767888121ef921aa88a3b9451c79630f8a2aa1591462ea810e91aa4928c5a9168718e623cf8ee68c4aa1aa8ba3ba8faa0222dd8bfe39f84a63a9a31e971514728a8c3ea158796924a9823b9a3128eea3de451a24a66998928d19815892cbfe24d8af68928e42349914e5e7a95a2b663df1e5aa1a8fa8e7e9f999a6624a3de60563eb5f8992261ba3df205aa1d8eed9e262b983a8d1c812210aa1d49aca2a65c8c0630f8d6e8d1826609f827a657926a4278e42421914ea5680cea2298828ee8baa043a27aa7f994d8eed95e398993a25489363cfa1518d1d972301a34691aa492a45876e65798da0c38b7639f8d86202a5ad8d1cc0664e8b8a924995e24d8af6390914ea5680ce8c4c82a0c3627b25a8abaa13624f223a8817dcc2aa04587be88055db20288e1451c7be9164d6f30f95da88d87967dc91462ea810e924a24e67f99e239e884a2ffa42635b911e2ae90128f799c9893c7963018812a0199e6361a8ce2dd8d1e96b97a2251a4f988dca2a3cc8c3e65c9976301a49239e8eba361995e398a19689e8da220aa0e983fcc06205a565451d4e645194e97dcd9a645199a9576ca2a3cc8c3e2e295da1e59f72a8da4fa9f9a492a175f731e58b8a26082aa7dc8e6282987be88d99e283f99e588dc9822ff89368c48d2689260ff30188125c75f733048b9ea3655db2608a2a3cc8c3e528997639ea4926578e629f98936854876e1e789525d9827a91655c327f816aa26558f2dda49530fca2a30fa64541bcfda3e24c3f0ac832641b8c3e563a7d5402caf642aa1f688c9122402558f30f82b236c95d22a48d1a2e2906e3038796a098ea257b911e2e5aa46a96870e421aa56578a9fe2599586887a23636b82868d1958e20c883a5678e92922558fa76889e55a8d8e83f557ba8588e130fd06e0d58c3d54ccd1e3a851df3b2a8ee1ff8a0b35f8a0930fcc3e36c906e0ac957a4f08b7647793be3018d8654c93d23b28a761e588122eca5ae4508b2a39f908688793b2a7f8daea9a93ad55ecc3e36c906e0ac91de4ef8c0e2b88db227f8c2636191464f48eca2fa8a7645f917a2e88c061e58812a338bb23438d1e450915645393a64219082406a9fe28793ae24c889e9cea9ba099a8a61c0814a1ad8805477d1de30fd06e0d58c3d55dce7e1e0a7e954cc84aa644c3f41b82b2361958e30f957655e95c229da9da3689556197a8c63988796804a8ce1a1953155edba63618c063468a92a76957a9fe89369f7955a91c8bba205a3b955edba63618d1a576955ea9f8816a284c3f6e98c064f093ba24d8d1a2a4a47230f5577563906e0ac8c0e9658abe3cb8c429f48b429d0957a55da9da21095562058796a87557b3038c422ce8d863018c263468a928fa957a193a9da3b28e3e2fa8da2557830644189fa7fba24e7dc907628986a214584927a863eba0988d69f6558f361906e0ac8c0ea91a3eaa96870e29aa9da3b2831a202a7da57095561e5865ea289046a31914220e8332421958e9688daea9a63eba0a93b9451c84aa0d506f41b82b256e8d8690c93b62a89146033aa8256a89fe05a93ee55ca88a56fa40a370a3e9aa0d1de41b51472a88c060aca4764418eda36b914649bea5e41f9152a56514727e89fe56a8ab6920506f0ac95ba361a4324ed8aa230195a62e28d1a41b95ae24d926e083927141bc2b256ea4324ed95a6346aa820338b8a3618aa23018c0e3098ae245195be3b2a88a2fa957227e865238f9106445910a41d906e4328a26083970daa0cd862a8866291d910638f627b2dda27a1bca969a26ca7a28d64330ac95ba3018c0e36c95a62e28d86346a89a90c95729f495aaa9fa9daa5680cda9fc96627f8a924509156454908641b910e28da32a38f8162032aa1718d824190cc2b236c95a62a48d1a56e8d862e28c06303a9da033863e38f91024419086a7f95aa2af870e90c95ada26cdb25698b8a56e95be39e8ebaa2652673469265a76cc0ea3468931cc8b656e8cd86363945166fd84266f999e3638d1a2a49ba1217cb9621768732caa21d11ac92a11a42b30d382b1907d0763eba41d41ad06a61f67e3a2280cd4fbcaa2194a8bd41acbfe41a9551281cbfe34693ee8d8a1f62ca91228a242b390a87a22818db20c9a8862e4882a0338d8e281a7e22028c06a289142455a5ae42190ae39c8b2a39f834a3b28ba236c9192465a87251d8ae21a788960ac8f225268daea8550170569d11281c7a2281882a20290160c9a8862e4a8a245390caa248eb1405cda20338d8ea9f99423468a92a098ea2659912244b8fa21c39016443a9da8d18e3e0999cfe14b8705a9fceca2e48c06a28a5ae45091564538e722ca8e7e42190ae43283a63ac8d1a64d98ce1c3889629a8abe3c89932)) (q (ReplayFast.packedGroup 6 0x2af94da505a8cd35bcc5230f83ca9268ba63038c4228a8f2e0aaa8da0cd8a6a35b4eb3346977935bce92225a9da9228daea2a8d6e3618e364418e4b3eba1c535bd99e2e299bd314c79630f83ca2e98c0e31082aa532894688a83360d5941e5368d1ea3343370cd8c3e0f2a49a28a8f2d2c7c936314471f63387865d743371c783360f28c3e2e98c0e3108a6a28a8b1e35b926a3918ac21df98cd391c77e51d4d6f1db8bfe2dd82aa3924b1f28a83ca30f871e0cd8bfe2e98c0e3108a6a2c78e462b0926a6508d6e6334e472ff94aa51d8d6f3618e7e4924b1f28a8af20f28c3e1c78e620cd8ba63038c4229a8b1e2b0a822351926a650975e347a782a768da12c7ce922bc8ba63108a6a52a8d86a9d89465048d1e3d58dae35b471f1e58af20f28c3e3988ba63038c4229a926a39183362ff871e3618eb244d8abe2dd8d862c7926a2ff8c0ea76a83236897d65d198ea197881680495761a18dca6195137a0c94793acc71e39183360f28c3e2e98c0e3108a6a88aa7ee3618bfea0c924a51f8e72204a8ce55d8dae386a48a20c90451c7cc3e0f28ba63038c4229a926a39183362ff8b761c78ac263e8e7e20ea9da3a9981e44d865ea84471f2dd948e39f883a0a695523a9911e44d901e413871e1b9a8d62384e470f28c3e0aa83362ff8b762e98c0e3918d86506876e0be82665488e424538eb1506d41a30f83ca30383363918af23988e922e98c423098eca225a48a36b97761ef9a5e9e49d5d5ddca6a3618f562dd8b1e49a8c0e50597865dd541b30f83ca2e98c0e3108a6a0cd8e4688a89469fb94192c7c6663478b1d506cd863a488969228dae3d58d1e506978720495772ff924a2ec8b2a45090868874e472bc8e622e98c4229a926a39194be2afa8226648d465e18666347a82e8018dca08e989a22a9d81391ce922e98c4229aa22a251a7ee50a94cea0b8dae372946e22aa4890cdcc3e0f28ba63038c4229a8a2a0d5833655d926a5708d86391908a1df876e633879e61d974149acbfe49a58773b28ba63108a6a9fb8116634a1fe05a89fe4fb8a3a2d8986236b970f2278f21570c77e63855770cd835655da8263618bfe30f83ca2e98c0e3108a6a28a8e46492908a2ca8e7e633a7ee57098d155dc3360d583ca30f8bfe2dd8ba63038c4229a8a2a638a82639f99423a9a7ee4479122655908641d816a27fa8b6a97a7e262243370d583ca30f8bfe2dd8ba63038a2a0aa83361db8e4b0be830209980ca54890aa87d8e4288c91224538e4a477cd863ace39e2ec4e4b1e7970e5db8946650433728a83ca30f83562e98c0e3108a6a0cda8263a48eca2258e463c891224418dae3a8a3d23b68d1e19480cea2298762519729391cb7687da47694d80ce099a0b10cdce920aa8b762e98c4229a8c26a099942251a7ee5db99560cda47a05a89fe3728dae447988aa9a90862f89b2228d43cb0f283560764c532dd8bfe2bd4b1f8c98eb11c9d1de2fa469f24d990d0cdcd1e19aa1ed076ca2a2c798da0a68e7e1c9997230193064c083ca30f877e88d869e657a42693f911e44881da4078faea5680cea229882059884e0cd8c521c7469f3b28c2e2ea8ae246e8c1209fa80e1a78cd21578e5e5bf8e4e3b9a0b2033a2ca369a23a0568d927029bf21ba9c252c7ca2aa828a2a2c7995e2dd8e621c98c3e65c8c0665d8f3239e8eba25197661e7971aa5a8a1a7474b1f28a83ca1c98c3e2ea82aa65c8ae246e827ea038cd27dc8e4a39797663938e461e7a37a653816a2c7997630b88963b9875e0f687692c7ca7a27f8c0639e8eba55d8b1e28da2da4228dce91d988289380cd55dceaa5c7883220287f91c9c3ca28a993a2a58b8a65c8c3e55d97661c998da39f877e3a9a7ea448995e91d8c1209f80ce82cc82a0c755772a58b8a1e780da349a9423ac995e44b91ba88ca5e11c9ca2a65c83ca64e8a963018c3e1c9995e49ac9363469009451ce9235bc89692247273048b9e09fa86244991450f2ca2a0f294a235b94e6301926a5348b7655d94221eaa0b25218e7e20e829a8d5911e40787260f39466a22944a205a5b982cca2aa828d6d55dc3ca539926a5348b762b78c0630f95762ea8a2a5288c2204589465218e7e1e0829a3a9971a447893242d896227b8d0ea335907332894d402cb8a40255770f294b628a94a230f94e655d94221ea8d26641a942534590752d8b8a304827e3ac91223eb831e202882a2ec8d9251255770f294e652d8b8a28a94a235b8c3e49a94d26419576521590748687be225946639888421e5a06d49ae49230f51470aa87be0bf43cb35b83ca49a470739fa5ad0f2cc3e28a8796451826609f827a82c8baa043a27a0f28b762ff952293f909e39c8b3239f81da3b9aa0a6489906a86986e2048faa05c8bbe0cd43cb30f9146099827e82c8e621e58a2a67888120f2978ea58983aa22882aa8898ae1f18842225a0a90f2c81230f810e1e589466438e7e20e829a3618bb241191424538636407901a43287261c18ea2) (ReplayFast.packedGroup 6 0xa0ccb82a6067c72dca7c5a05cbaaa05580729d9805290cc2a29063ff260a3fd940cb769404fe75638fe5629c16a05998a5a0ac7fe1d9814261968271e4877a6386823227a4899e6cd229e6680f16187f215f680714f9c11466d19a4346803013802a0a267fb097a9bd9fac7da1d95d4b139867e1615be33ae8ee13eddbe20849d493becaee2ba86d13bde93e8324bbf3bd8efa2ef8b322ca8fb59f8cb8294c67df29ca8710bfc1160bf67db1e8877e56267d32aea9050bfcbaa97182fd9e0c85a8f66743a2080cd92bcd922894ae72b9a4ad991c51e7d147ab1ea9531978cd1a38c65a37889ec21499c2d964cbfa1d165672fc8af594dc7963a9651f362866238f650f0358001942e34a99a64fb6e79e9e1079f19925c6863c6824191ecd1a9e66473349879e3ab580b370980a88764632fda97d8c3cb822fca30e28a644727fa34d90cc27e0bc64232d1a44543dc85a6204afb43d8af942fca9244e8dc227f8966423a2da2ed90bd906cdca61f63eb332a2a58f7c7a21e7952d8eec93657943f32e9a821031c3f2031634329a870d39bcd1a8d04b172c58e6e2c6516339e91618e7c0860ed637b09082522ae81dd653c67e653634f09082520588a6a28d634798d8e398cac42a9b06233347866638e558f0e583921fd50bb0218cd5308cdaea1b41db30f81da42e996688c8c3e076958e63890ba6598eb256ea32a88a8bee308632b30f81da56398e239f99725709edd563c1da30f90ba6598eb256e8bfe563a2332929941563c2aa6598b760438baa25194060bd976e1db8266347a30e3a850bb3ac8c3e076a49256e4c230438ac22dd8ade2e98c220a68e7e42ea232343958d8c7e31e28a63273a48896922876a88588058c7d1223eba8a188cc10e3a98e9e1db8d0e5018b5e964617f2598a6e26741db0769f3730d8335563d58e447893242d896227957230a6884e5c85c0b3328cc62c44fa70b68fa68ca4eb30d48335076cc3e076a3167028eb288ca4922098bfa2e08a9a30590d24358fae432a95a7cda90250182aa85f5f372e08c1643590ca1db87ba1f0912e39f8a2a5d24eb3702a2327cd8eb15dde50a5dd624739fa9097cde4923988bfa2e08afe8c79f362a68c168efa92a4358266432a93aa4097d57cde8de8a186967cd8d468918da29e0631f2fe8b822bf876e1ee8a9a8efa92a44b826639fa93a5f54eb3702a492398a2322098bfa2e0a31e3ac8a9a30590d24358fae432a95aa40a17f5f786969ad4eb3a37a2861a58d463688d863aca17d8c7cbfa2e0876e1ee87c22a68c1644b90d639f90ca63b97765d263172a68d86a00623739f9edd88cdc0a30fa232099827e09ea236893ca9a8ef62372fe8b8288d99362ea810e89e994a29c8c1643590caa4098d6251a24b28a976188dcbfa2e08a8e30590ce43490d64048fae432a902635aa0a92899695ddc79e5dd62337028c3e8c480ce9248e623cf8da287bcd8a8655f372a6a929702cc3e07683527029f362fe8b823618a9a305a80243590ca91ea90254da8de5645f37a5e9c091c0c6b61c04cdf8f68cde8ab5c0b0d48c3e70282667cd8a9a8ef95ad7cdc26647691d62fe8b823048fa209da8d2033a95a455914e6b290ca305a90229a8a8e29c958a56995aa25aa742a7ea96654b5c0b2fe8b828c480ce702a959360cd829d6852614f9f357dccc02a935d5f20c880a2435c0b4559aca9804b0302e8b01697ce7a3ae9a5d6fcc3327625b233ca8911697d71a44b8a0ea5a4a072a48a0566fcc06906599f2e2a7e95fccb8a5fc594f139857d63ec64e19b946d4d1cfae4d15877099a4d1619c0b6072578729ba4615dec66e19393ad5ddcd263a8575f3d88ea155dc10e27a541b2b0870d49bcbfa44bcb829434a1f3018ee22ee8a1d41ac83a4114c533468b8aa9b4c3f0d78c51292ca9249a43cb4228266908433730f83ca51f833528ac79e54c433728a8c520cd8c3e0f28ba63038c4239899662928ac22afa9da64d994a0338b8a3468d86a9fa959292cc5228a83366598c3e0f28ba63038c4229aa49a0c9949e29298d639f877e49b99362e28ea6448912e3eba4764438f2ea2880ce3468d86202a88a38f865241a526f52799663018c0e9fba34e6528d86a1f89fe4fb987ea22926e0334a4b314833628a996630f83ca2e98c0e310a49a30982aa50699363cb8aca3a488963468d869228a4a2938de22d99d82a8e9a7d506c2aa5278ba63038c4230989468d397621ac8e9219a8d1e69289b68014c531e583ca3038c3ea04941a314833630f83ca2e98c0e3108a6aa34975e1978d8e2039576a338d1a411883a63b55776679576645575f604aa62610557739f95532e2aa3d506cc3e0f2941a51fc27e8f8541b0cd8c520f28c0e30fa22a28aa49a3cb8d6e0d59482536883a492cd8644dc8124114d6f19b864e1979462a2294451acc6aea2286b1314c7960f28c0e30f8ba60aa8c52a3683360d58d6ea0894daa9894b135bc3560f28c0e30f8ba60aa8c52a3683363108d6e))) (q (q (ReplayFast.packedGroup 6 0x328a09e5e64283328979a2f0953e0a0976a0d3962a36c90be5e0978a0ca8a6e27f896644e978628d97aa37281625cd88b20d0432b328979a2f0953e0a0976a36c834e58a90ea303925e496831298b82660c6880a5e0908a426a1f6413a7c65e48286a298196062879220c95790a0cca25e6832a5d4828258a8b265e9428336c978242f924e9a1978a5ea973621482812c9cca25e68d860ca975236c97822a48e765e4aa5aa5f978a5ea832f21582810cacca25e68db25e08a9221e962a5e98d8639d9792a96a97e5e297aa3ae8dc244e8b26424832a0cb916e2ef4e772f0953e2e38ca25e68c0e09ba72e2eea435328cbc254f836a5da88262f0953e0da976a0d4962a21e87ce5d4a64e5e983665098b8601c9792398826e0e990b287da06232890d22068e769cf8ada0328a6a1a582512f0cbc25e6907a58aa4925e4835e5da882680bca9a4fbe73e434830e87d826694c507b2f0979a41e94260db93ed41ecbc25e6907a4fbe7ae5da507b99fa02e5e24bc35e98c0e8c28bc258a93ee50983565da8f265ea8eba92497923008ba63108a6a361a2da5e2a7ee5e089362dc907a288815a2b6882e0c3826690d507b41c907a4048e428bfa7c65d4826699d672f30092d293062db361816a27f8dc228f90724408a26086a3d14fbcc0e2e98c4229a97a688a8abe5e0978a30189fe361a4925e4a4c2099a3e12f0c2a2681a30a2f088f63cb833e1f14c1f87da8052f0c2a20ce8162681a30a2e98c425e983020be8bc202994269baa7ee5e28d864fb973622088b23cb4bc30a8830208d83392c9cdc22598c1e27f913a8b6908a2c98bc230197a599fd25e496836a54fa4920a8a33e5e4833a5e08bf2058a50b942a67d80be02e9d1942642f979a0daa72d42fcabe42f67470d8a72f913953d80bd25e49681a606f81b2509836e0d8979a54f8c0e76ecfc60c45daf9f283620d393d91bdddae1bd86ea80b5daf76e86da76b663f03383620da9449983e7be540a72e56c637b8dea60e76686e6792660f1be86e276b637b7a09dc21baa0352b0db82264a0b511ace1a389a1910a7c10e2ea8696924aa222b087c29eb88220a7891621a8242983a37a00680ba0a9846a166a3ea27b660f007a63d0a7c29e2088ac223d960ea34429f2088ac21f087ba924810e1a58baaa8fa8160bd829e1b48c6631da60e095a2a6653801e9d16a3f043a492a888ac21f09d8e1ee8baa8688c6631d8d3a95189ee25baa3d602ca76602691721aa9152b0c10e1a582522b0aa11a8fc696090a93a20b827a98fa3a1a8ec27aa4e6747043a7ae8de663f050a80d11ac10e2ea82f61a5a63e9d18272090aa160508469a8bcd8658b6a231a5838a0e4882e15f660f043a60d9c3e70e0de6a1f39f926da85c2561b08cc227b6a13208a6b5a35c0aa1035fcf1fc85860ed5b8b6e288fe82b5ed71929ed57a3cb82a355b8b7f39f1210b842a105a10a6e29e8ea7ec07e0f068078e6a7c5996c09a01681e603957cf996a8053d7d24e5f3a9fa5ef8f5e5c497c9a7ee61a3baa09e3cb602ba7e9e4680c86ee80a69fba7e9e7e1b6a061a7ec6d61b89e61a79d6920d69491a6ec3022d58b5a2fa699330c8ae5a60c27a0c34a3f421901228f697f3c9a619a5ac7ba5c267df4049086373a7de3bb696734086961a6a412a58c02e1016693111a691a50c0a216a83dda4fc79a1e79565996e93e996852aa79665ba4f9c86150a659a4fc546152853271d6807a4fa806701854e996680714ea805a4fde36709853679e497f138897da4ac8ba1e5a1b9a45c67a208890d2bacae22ba8e69a41c84692f68db22e81d98f1ce7e1e197218b8ce923c84a3f28f8a3a2caa3ed601c6c61cb80520ea84b942fc1a68f18bce2968b5e0ce4f471ee94053c5ceca3c541532488fd23f78f463de815203944d304f84d115ac56aa5c4fab02c80ba2d982ee1f24afb0d880cd0a4cc0e3ea97ce39ea22a5ed980655282925ee8abe1c38afa5ef42932e28a9239e8c1e25990be602828e0a488326819635601e22a5ed8ba66018c422af97b93ead7ca3618faa5ef870e9868a6a2b08f265ed80ce8b88b8a346954a1ebaa6e442914e38f88da2ec4fab2928db25ed4d0b3ea8b223424d7f35f84f982ae0aa0d4954982ae8da82a97ae39f88268be97bea418266a42c77e940690796da8db0d780cda31c30224380aa11e840582ac2c682a97ce39e87ba5c297be2dda87e5f08bf2a3197b6a35e27634690d64328e9da31c2aa501a8b70d69431a26c26696d60ab55287ba3a4887e3b2a3ae3c897c2a269aae58d970a39888261ffa0aa9a38332759689b202887e1ee9aae0c396365c282665efa30e0d68adaa3794318a5e2969ed62e30338c3e58d8c06361a2e25efa89a4488fae3b58eba1c697cd8b8e8b65eb8e7e033878230f96367b797c28b8a619a2dc0ce30f8daa58d689b2ddaa4229287aa5eb97b62518ad9a1fd7c630d83368889635a1cc03601081c9782de0a1f2685f29da8b594ccb6e94c65672dba565) (ReplayFast.packedGroup 6 0x53b9ba2411412f1748c2e075814600b812e25b83ee3c38f0a18a8a0a3bf414758781cd048c0ae9268f262e98c0e5ea8c2e6ab82a20ce83120cf88b23c38f060c0a8760488db22ad85d23ea8bea05181d1048c2a20cea86a5c085d22918ac902bc0ae9268f2618b8ba61f183020a8a31a09f8e6209e9c8e7e8812209587f27f88a1a80441237239b420838c362329e3a36c844a048497f07d81ea6a7462f2e9a49a3c980ae8c6827a18ba9da0ed462f2e9a49a3c980ae8c6827e398862e0cf88cb3519c8e8019e3a6d08d4a08384520a081da505462f36c8e920aa8ba69268f2602ba31a09f8e625ea8c3630b833e17489b6723a00678e9b42114820e04845d33989a4902bcc0e8e680ad0b7cd2252e41230a083364f540af51f8e62174957e53597aa926a3863c98ba630b9a4a8019da209e82de0b9833a7e88d4a0cc9fca3c38b6602b81220768abe0a0897e10d9ee1174cba65ea89c646e89ba55f94d69268f26303831239882de0b9871a30b9a4a7e88efe2d98be63c38e923c29fca18ba01a0cc88ca174965d55fd7aa9268ba630380a608d957e26e89c62ad91ba39883120b7871a07381466928efd55fc0a69ba8311537c5267814d07317a70918bcf2218b8d069bf54db6af820e6f554d7303831209f8e6275340f70b9811603d84b68e38ac9534cc3e4f64f5f1e5975d0a4d7c2534954a5f1829250c83620d280ce3d79635534d7c63038ba68cca87e0338f2e30f871a58d54b352ca1ca82e8e0a82f54b3830a0d2388a0d9527d49e958a55e7ce549f7899e7a1439e11518e36e8ab541f50798b9511e0667a0841a7c2541f5078872630541f39e941e55f8b9251888323a9911e404a3da62f541f50788ea8be8e61507c8ea23c9446507949e52c94c7a709db552cd49e511941e62e88ea23e88f21df87a29aa879e61b957e5cc89460bc989212a8d1a773549f511941e62e88f252787a21e7957e5cc848e0bc549f23c88fa829544762e88fa23c9446527957e1e8a0a5527e0a61df879e61b9732119848e7ea544723a88f280a541f511941d520c4928ae544752797c25209445527d8ba31d8c6623e88f21a3973234e8d1e1e7a08d520c81a62f544762e9446518c8661df986d511c63623e88ea20c9791507c86686853f3a5780514f0c7e688e507b1229079458c56e71343db02f87420f64eb33708a8a3aea3d24408eaf42190128878b2a3bb4d6f39e9e8d261cd6e52794d62618eae537887210f94825368e621dfa11e8298eb2782881a9eb94464fca88a21394613acd4d635b949e3ab94de261843e520877e398a0a683a8fd623f8822507a02219694453abcd6e52788260c68eae30394d13abd4d62e0898635b949e5368e6283a881a5118eae4f0a7ae4fca83a507879e3aaa0a621587ba5204eaf535898635b949e0b187a2829a032782498735b949e261a09e53449873ab89865358eb2347941d3acceae5358b823ac948239f8d6e5278fd6458911e3a9516340790124584eaf5358eb21df9481261d4d62e08d6e52789869eb93f23ac948239f8eae447912240790123eb91623f5941e8c29462536a2fe537a88a791516335b949e261a7ae4fc8eb25209162537a2fe536516335b949e2098eb252089869eb93f20a694d639f887292aa62a1ada8ea51849875358eb25208e7e4f08b921e294da2618eae45891325349aca2fea601261d4da8fe94d63ac94824f0878a0a58b9239f8d6e5278d0e7828e626b69a62696911e44c90b60e8896220982da032898652ca42a534835249b93f229a886e6818b4a27c516335b949e3c994de3ae94d63ac94821e28b9239f8eae458911e215885240493f2518a40a22094c58fec26635ba5b65274eb336a93f2535a3fa3ac93c198acd6e5278826a459446536881a398a0618fed4d635b949e1ee94da398a3fa209a58ea458682511941e206879e818658f1eea2858fed4d63988d6e527a7ae4fc82aa1ee8866209890e8fe94de3b291463a4a82a1d98d02a318baa52c8d1a760847e35163fb8fe8eea3ca63fb35b949e9eb93f27cd94d58edc86e244630b1dd97218b6c47e9b760330d4887a4fc5e7f3aea3f95e4e0667f088f282b525b37389fe997a68135bcd6e5378c46534a83e36a979135bcd6e4fc8c46534871a4965e47a569445311cc464fc8d6f30f94d5311cc4635b94b1311cc0e3098c4622e8f2e8a788a23b29e432d59dab2d883429e48f2135bd4d636a94821e08e7e8a2911e4049daa5378b8a3468a925368d8635ba8ad76ac83e91594d9030c0c210157ab2e9a3b55e4cc3653694d2520883e915916a43294d62e0aa4128fca3e433578b2249aad5e0c2ba681557b0a980fa87f525b0da93c1493d1262c5507b15b800d402d3ea4fc89364024e770b9830d1b9c6e639d907a1b89da91b9dd9679f86e6791507b76f8e771be86ea80c4ca3790a62a15385227004bc3018a70e0394bbf04f903205e8f9e3fb4b270f780061364883220a58d0a0cbc254f828250983620cad76a)) (q (ReplayFast.packedGroup 6 0x196c9b61e086591c0c2aa3a487be0c0847a1d887661f68319196ce7e93488125998d8620d9045051ce623018a6a048921a26d8d861e08e7e051826693496b6204a985051c6763688dee82584a291981467e98a662f9970d051cdee17c814518bd7aa0f28ab69268c360cd8ba6303862e06f865918bd33a292936d0f2e49a30d833604080f602b8f265ea8aca18b83ca1c2878239f8702a1188aa1c696dd22ac26693f47ab57683191c0c0f60f28e7e1e0862a5ea80ae03d810230d83360f28a6a3118c06361878218d870225b96c91c0daae20c91350f2c0ae03d810218b97aa2b28c360cd86360f28c461c087aa5a0894658888128c747ab048833a0cf986a058a8ba64047035b7833e64543cb2e9a49a3c980ae03d810218b97aa2b28c360cd8b762ff87021ea81220ce833e61c8162642a8460f2a85d1eacb7629a8c2e5a38e9225186ae58b88aaa0b87aa36b91223c8a1f62f895222d9826626e470302b80f65ea863629a870126ec9ba7e947033618796871881218a9156454904639c90ae44388328ab8e360998dae81a462f5ea8c360cd8a6a0a882aa1c0862e59f96825a389fe2dd8bfe36187968718812450915696b90864208b2a8748a251c0c7820a897aa30d833618d8a6a303870231196de5b28d86301896f27f8812160a31e411964a588883619d96651c0ce7e1e0a39a93f462b2ff8b761c0410303d80ae18d97aa29aa49a3c98ba608e823e36c8abe91381020aaa49218a81da26d878239f896d26dd68249a967925bc1da25b96de5ad8d86554496f0768b762ff926a5b08703361a4d296b826690f462b2e9a49a3c9a49230397aa29a80ae03d823e36c8abe08ea44e04082aa18a876e0bc82661dc98f6644992a361896d18ac2aa2d886360c4826618a8d861c096da66e999a644883a20488e24109086a7f978662c8daea08470325b96be63d881241a462b67499ae67a96f227f89669f1831a20289b5040c1020bd8302099862a1c099d266b99ea2598b722ff97069f147031db86363618a1e5af88122ec9046453883a3b2901a63d87028c94a1f361876e18d896e5b699ba2048a1e426908641391022388e3620e8dae4519911287e9fe5e198b236b868645187c526dd09e42c90864138a360cc88e125bcc069f1a4c23908bba45388123b8462b076862a196d6c229296dd18ac6363618e4a4418e3e38d8d1a35296b21a18dca59840f702b97aa29aa49a3c98c0e03d823a36c8abe913862a19640f703d8c3692697aa3038f2602b8ab68f8863629a826609f896e0cd89b65aa99660cf98e2570991926dc3362878d2e27f89b534bc71a5a64a1f1c693e526dcc0618d91de455914e454908242b90ca443a9228ab80ce892a3d219da41925bd4a665e995230189fe16080ce1c6a88a5a998a6a2e9885160e95a056a37292b40f72e9a49a3c997aa3038aca16081be303a49a3c997aa29a865a30d896e51f926a03d496f0cd9695196d97a64f8d8619688caa049961232cc062dc89362bd90aa390830e41f914e2028a1d196cc06099827e6588b7260045d3a3486a9063c0aa9ba40af174865a06380ae5eaa49a3c98c3626d88ca25b49b76ab82a20cf88b2a1194ca0998e4626d8d2e39f877e934987e1948985174c65a06380ae9268f2630385d1391d4a6194988534bd4aa194988926dd4761949861174c96e26daa0e18f85d2198921a51749b7a3480ce19894aa5258e46a32a95925bd4a61988652033a88a62148cb0cd93e61988652033a88a59741bf30b9aae0a8833a06c8f0e06fa87676e465b06380ae9268f262e98c0e5ea8db216088ca36c97aa2af8a6a18a997a64f99523618c0627f896692499622dc89363998e1a446462b076969a5aa969627f89663618c062928b8a346969e399893246e458300992f24c2a86229292fd063d7aa29a865a0638c6e0e283923228c92397a8e218a8db236585824a3927649a927d18ac18e02b866e19391a64628c3e0489181063c71a02b818e19b865a18a94d2513462b19b864e18aa88a30f93dd18bcc3e4f8462b193866ea229469063cc362e98c0e92680ae19697aa232896ea76862aa2a810a8838242063862e8e8496fa34864e0a448cb30b9aae5c08f062b9465b19780ad18bc27a0c4462b4a48c3e48245d31968662504412322c9aad03dc3365a740af02b81228f8947e398810a30397aa30b80f669297f5048cc0ea048c0e0488e62a349c8e368a0122869fe20dde41625443730cd93e5051e46681a412f721820e6cf412304880ae10497aa0b18c362608db22ad89460dc94d604b803a01181cd04bcc360b180ae10481222608db25ea8ab6251837253585d2303814604b4373398897e18a9c8e6d0a65a3dd8fba0dc83760cd877252241470a98c2e073814601083123b18ec20b88d2e94ea76d04bcba602b8db25ea8ab62608122104a49a30382c630d83021db862a5358eca04b462b398897e7239b4204d805a9968f6e3dd8f863ee815e0dc83760cd84fe2038332) (ReplayFast.packedGroup 6 0x20c92b64d78eaa23586094add2964be8c3e22892254a5d2964d5529b2fe8b8269752974a692964d3892646ea76a4788b4a0d4a252489529b209a8e64d4934a4a5a24e4d352974d489263238c6a303a912960935e0998e5e9e297124d2528f127a9f9499ca6a9d7a761496dc0e714851a72a51776568dca62350b715b83ad424c5ea0ec499f0b2899d41cc96624d91191b5e09a1b5a049417ca1a7334dd33568dd13ddc3662614c1b2dda9012cdcb723468e9d2b7cc1a2598ade24d90b62cd905e4248f75413cba688b97a93fec2a2a474a7f4ac8a7e4ad4d7b2db915d2edcd7a13e8c821b44a3f2a18dc228f462b18a97ea2ed8daa5954bb74138bb655a462b413956a18a96562edc3520cd985518ad072613985639f862a2e2904e55a82964a6929645d80ce0d8945242f98323068966496911e40490b62b78bb66108ffa3e8985e2288195496d04e55a9266615517741ca09e6135073413956a4a692960da8366033945241c985e9828fa2610826e57650739a197ca3a088529a197ca21b8342069a46260c504f496965645d9072514904e0db984d496d04e613928e41cd856496981e41c80ce413984ea4d9a52610525b496826641c80ce2ea810e51f97ea413984e9249842576d856535ce7ea42547f1eea47d496d07296d80cd45de7ae0335073413984e41c985e45d96560a890de5e2a91e5f297ea60c91df3a08e6545dd04e0d7984d41cd04e613871a496504f34b985630d947d395c96629b864e372aa021ead096887462b395862a30d907203395da0d580ae303a7ee19b87aa60d965a91390a20588292a2e985d1ead07203395da303a7ee1ea8daa47747ab033866e02b91de42887aa53597e91eace82033883e3038c360a4a90645d904e1dc87a9576d07203380ae3038db29fb945651094523018812570ca763618eba6f88dc23ab914141ce7ae570907236c93d941ccc0e9fb9071570cc363038db29fb90724b4c336513507330d90724b48eb2615947f888833659552d302b8c36616a2220cd96593acceba3ac507330d982e88883365914eb33018d862a889fe3708eb23ab821a41c8a25477c66e0d596563ac9645428c2a2a024e57606862a02b8c0e6088e56033981e51f98124b49711395c8ba34b862b18aa09e0338c366078d8642891de59090be6038a765708292372864e3958e364409086404a21e2caa3f60d088a260855c318a91de59090de428557f22ca59d477c62a555a09e47750a318a955682780ce0d8943d2bec1c6428462b8278afa18a47072dd8705395ca7605881a2a2f829118ad1c647280ce3038db29fb93aa556866e368956a3618eb255b9566534833e553878239f862a55787ca2049f9e4118e561aa4afb8278af9554c5fa17d83412becba23038c4229aa7ee36c80ce2be94526e8944230195525158eba3708eae44091429f388da6f855530339dae5148c066e8833e51394361eb8b9239f881296b54d75f68eb25fb54d330f94fd3dde17e0328f75532e5f6954545f5948d1a590499b2dc893629b8966266526b2a78a8e50f491b300926921dc87624653df04d89b54dbc352557533b9cda73253f52f32bc8e614a3c35a5145277094824229381dd49acb72548525b0d79655186c61a9bc521b01e8289482c2ee0b88b65477c34e03351a70d9944d462cc0e312515b29b8a72605513717ba6cd42ce422a7c50ab2e78b110f8c09e339843a0f8447f11fa271426c07e9df507f020943941acc823318e6a304a2ed402cd8a4114fe3a1889513eec5ea6194fb38cd83113b1cec69f14fab8a88b651d9c7ba3a487653ddc9669114f5f1a6810a0904f2727fa92128fca3e9cf4f0f0ce8c3200e80463a688a60744f0b99a8dce43390864048eff8fba7953b1d09e42197853b0e29e2288eca76a4e67211a461395c83289b4e47398a0a534be49a311c0ae3cb4b272fd8a724964a4790e830128de5d60c64a1f50297320d683665849aae54949bb3b288a21ff49b7083815d25bccea35685be2c9495f0e1a2b63ec8c5625748ab22a9df610ea4f922ac39a114a4f91c0c06270646b3100a6f2a6a465b8399f6616f9f0918bc8b20718f222f98a662d78345182cc023f845d33bea1a23958be90f2c1ae182a5bd051c0b618083fd040c2a690b40f71e8a9f502bc14604080f602b8c0e18b85d220486361c693fa3618c062ec9156454915a420910e413a3d236b91465a28772238883659ba88a0f2965227eaa5d174c0f618b814604080ae9268f2630386b2174889ea22921a368a4923988356513948a364883a844462f051810203d862e1c696f118bc35653b43cb30b8eca2fa889e3b28b523bea48a178880506fe1f68ab414751fa49a30d833604080f602b97aa29a8f262e98c0e0f28ab618b8c0639881461ab8d460488dee352900a06f879682282e66ed820e74041bf18d87962048f5e822883293287c5051c1461aaa0b2398863629a8c2e09987021969aae0a881be0ce8f062918c6e3228d963619a7d))))) (q (q (q (ReplayFast.packedGroup 5 0x26792210fcc3f247090621d1903a48c8a8605c8b8200a804e011803a48f8bfa30590ce404a40a491843e46a92150fcd0622498c863238c6a46e8d960fc91f3396a195418c74640e92322a18172249906246e922a3cf91dfa26a3bd418c74640e92322a1817247090623ca802a013804600e9146485923e46ace7e1e292f9418c74640e92322a1817236b923e2bf87a24be503b48fa7aa05c9062488922a3008ae63b2924639e879690991223eb9039418c1729ea8c0e48aa582a44923e09997124914eff3008c1f2048fcd2bfca722fd8b222ca8c168d2a21d267c36a47043f3361923d0cbcbf627f8eba99841df3a08dc23bf417346a899e05c81de4df90a248d832e4cd9d8e0d7930e1f0a1310cbc99e077937e2df8bf624991ba2bf9369077c17226791aa1d18c7a31aa7a2428933648d80ae4e581de4b983f2223925e35093961d18c8631e8df23708d228408c4e212930d077e7a20cb933505cc99e05c937e3098ba607792360a88daa1c68e99077cc4e34b41731d191aa26792c205c804600e8c1e48d81de24991ba4b08c8e31e8c6a00e835e4c3a1323f587ba396925e10192e60f39d45307e7ae1c6930e4e58daa47792e505cc16205ca44e48d499f1d191aa267937e47c83520da92364c3886e21e9a062d2a76a3238c6a396936a4b991f2782a80209b877a76d499f47c89fe303a9da36c93929ea92924cd8c064da8d922598a6e2e38936307a4c2418899d46ad1aa827945146ad35e47c91aa0d8930d514d35e47c91aa0d9937d4d7d1aa4d79236514835a4df545346a935e48d8356313930d4d7c04600ea44e42881d14d5daca9815353434a975494cd1a34792514d3c36648c534b4e18b264e752fb2e08bfa98852d70da836e45f4f0f3c391e94add0d23eba8c14a5dec274485167de527b0da91f9480c36a4805227068a44d478c8326ab519f4679195476e73a955a78922bc8ae5c5519f0d991d921dc68a21d4ca39d98ca1413c36e2614f0f0d891a11d1c7464d7904e3b28ae73098c0e2b947474d58f0e47892964be92264d2874645390ca46793511d1d2964be904e1d18816a7692791d1d2264d28c021d15227249a7a6413cf0e478929641392f9467c7ae39ea425413c36a4d34f0f4a592fa3c392264d481da0d5919d3c3d4524ad934e2e98c260a8a87655a92d65e0833a3c3873e413556b4ad934e3098ba60a894521c28e99514d2b602b934d4add3564d4892646e934a2db92964be8c3e4899aae) (ReplayFast.packedGroup 4 0x5c87463c292da4dc8e7e1e2917f2fe8a7244b4f0b05c88261d18d532fc8b82a39952287d935129fc3f205c87464888d5229f932639e93162fea76a2d28b9a4bd8f0aa0292ad381cdaa3a64a7f354892646e8a7e226a59e4b54a7f354a76a2e68b4a4888c1224991ba480a9923ad81722e0874639e927a2fe8e6629fa3964574d534888c361d18c863238c7a31a8d52a648f323ad91d248a8e0647ea72a2119349381cc8e31a8e5a2fe8e060db836a36a917e30792a945fc89a96790a245f522b4748c8e31a8e5a30d92223cc8e064ab889a9679aae46751d335492224c993762fc939ea648eb605c8b821d192b6a5d4d5348891d205c874639e8d524c58e6647e92c9354c74605c8b82a5d90ce4048d522d2a3968f651fb226a59e6ab92d5381c7463218c7a1648dce381a199354d22235491d34c9874605c8b82a5d90d6432aa4236a92ed354cbee2f4922205c8b821d18e7a474931629ca9763ae90ce434915e9f78fae20c92ae354a741474c17239e8bee2f48b821d191d24dc8eba29ca976399915e43492ba20c8faea20a0fe4a051d305c8daa30c8e9a0a8836a47e91d21e09299488cc3646ae29e2d88f3e901503b40e9b8d418e40640ecb628a7499f)) (q (ReplayFast.packedGroup 3 0x9ea8eca39681da073919605a8f2e7644c4f0fc8c3e05c4b6b05c83f2076835e9d34a7f31383f32da8a7e0fc817238191ea4e18f0a21ea2524b88b4a39f878a9da936661d83f23c2882621b8c8e9608bd23f94f0b3818a7e0fc938605c8b6a47a8b924c187ae3c292e239f91d24d9826e93351d34e18c12a648ecaa90a2964e34f0b36a83f1381cb6a9ea802a0138c0e8864b6b0fc8c320a88f0a2da8ba63814b6b3c283f29eb82a229f8c3205c93064e38daa6ab92e23a688321e08b6a3aa93853c2c71a0fc4a7f0fc8a7e9eba2522d2a76a05c87462098f0a35491e53c2c87a) (ReplayFast.packedGroup 2 0xa804e0fe830d05cca7e05c874669483f284c8fd67638b6a4e1936649593323018d262664b6b694817229f83f284c8fd6763a8321db926698590d643292523a843f36948a7e20983f205c87462b991a235489852b9c35a0cd416b0fc832605c8746323804631a803a2da8c4e4c18ae6))) (ReplayFast.packedGroup 1 0x99b319a3811d1c86ea46462f2119e7d0fccdee18b4173858a16e382a17105ac16a05c8826)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(2,14315832778760),(3,30646816933),(4,14317711826952),(5,276136600307031751799606276),(28,109244),(36,2152817778670259212421),(43,66962073),(47,4006810749039628455),(48,15832234676391),(49,3573301278731210887),(51,25814925356),(61,4265430291329556),(64,27824829063),(71,7047339142091398),(72,34271477401),(74,13766483845257),(75,8315624722817041),(81,12529940123279),(84,713606881093841818239634436),(90,105667),(92,9023586226511952),(99,7048441743351945),(101,6838846670840452),(107,3500961729889246852),(110,47270113353),(111,28672830777876),(117,14179607584911),(118,25807876639),(119,6893260551313199671),(147,7895479226802830),(149,51728549),(152,23932512403),(160,44101672),(164,11980299590700),(167,13838564274833),(172,7929698292350489),(176,6414433838246534),(183,7046786156089872),(188,24736245896),(191,4186426006747558548),(193,4006951485453719178),(200,55933061),(202,22580068392),(203,17078469199),(205,31768607),(206,41757838),(207,66940575),(208,49888910),(209,25543126158),(220,3464333556480770064),(221,29583577285),(222,20075359784997),(223,20217631100425),(225,199463),(232,219929),(233,45666839065),(235,32928518309),(236,15828877659791),(237,23129574020),(238,9058839049895598),(239,15691170269828),(240,31316855428),(241,16104159270543),(242,3500962348770598532),(245,10347922430381574),(246,2051487104196962504871),(247,10351220965264902),(248,20217633197577),(249,10351222040579590),(252,17556538482335),(253,193305),(254,12939701855364),(255,12530342776454),(256,15829952975015),(257,15828877659782),(258,15829951401606),(259,15829952974470),(271,67239607),(282,17624191783473),(287,16042292241063),(289,17486885510315),(301,13768637633187),(308,20484589639183),(309,20492643227691),(310,10492233332577802),(311,20492642702858),(312,8142874722520726),(316,14311925772808),(317,17211460253871),(318,16103756617354),(343,125675),(346,31854512772),(349,5316783586016496644),(352,4404379459803665),(358,62247592),(372,7826076048385685),(383,32945588396),(386,4477021452532796),(390,16449638322343),(394,45152300),(395,26267918565935),(406,4620072841106716719),(423,4042696872855636534),(428,4602480794114019495),(432,30645766788),(434,32945591468),(436,32528492178),(437,9023441794029629),(441,16792832002196),(445,17616928843813),(448,13491064803845),(449,1155105053072296013879),(451,59091664),(454,66928281),(455,1848139587001627213881),(456,2183405180639007257),(457,2356471295102466751676),(465,27833745041),(469,13081444705446),(470,195449),(471,8985096327357593),(473,4600475285037068950),(490,25372271877702),(508,31853726340),(535,32808217236),(536,31871060013),(541,9020486857875089),(542,50687647),(544,27833753247),(546,17551300312721),(553,48062111),(554,2143575159334315774473),(555,34273574542),(562,5215891521577033),(567,17617467301953),(569,64344776),(576,13480089613266992),(582,23381421625876),(590,28506688137),(592,11406619797654020),(593,27025822361),(595,30657319109),(596,28506688132),(597,30654171780),(598,28506688165),(599,13689750181400079),(603,5378642594998538279),(606,193377),(607,12112894108175),(609,28491950096),(614,63820456),(615,6874167943152158),(619,204605),(621,9432437124239876),(622,34274890911),(628,61180553),(634,15970888681608),(637,17279518606498),(641,4263367764373524),(642,27702154890),(647,4041922276596145192),(648,22829382797324),(650,98628137),(652,11759150178276422),(653,49903786),(654,11759150178276366),(655,8740414987790),(656,4620674967884374735),(657,1995749638349062213764),(658,31763017),(660,16453806429839),(661,16383207118022),(662,14321487285390),(663,16383207117966),(664,16383207115918),(665,16383071587470),(688,4618595092899598908),(694,23129511976),(695,1625929724084965118486),(697,31735313),(698,64342227),(701,23376993233476),(702,54353567),(703,16000795215),(704,8670640303840903),(708,16797136956100),(709,7755433907398788),(710,16797136956052),(711,45665790537),(713,4476812071304239),(715,3479087575113048270856),(717,25854794574409),(719,17209454077130),(748,51035559996),(749,1755833809458229486730),(751,1025201040685168336390),(752,665327331016819347974),(758,15349994053293),(773,24202299093072),(774,50497628727),(775,8744174912055),(776,25320866471981),(782,32125832847),(783,31752735),(784,30256771280),(785,34553036953),(786,34418833616),(788,56537420344),(790,7011619336587609122),(808,16243074091053),(821,32927468164),(823,4477021452532756),(824,196477),(828,8213862748890262),(833,62246572),(834,1173624347321253263380),(843,59080857),(844,25855600668728),(849,61182120),(850,13766485398046),(853,30646815381),(859,8743639365705),(860,51730597),(862,1173570163732779409470),(863,13973452838538),(864,6486041937866797),(871,31869461163),(872,121516),(874,93855),(876,59085457),(878,11757088458445326),(884,6597710726926195755),(885,4602202692574348450),(886,2365785021154449776290),(889,4602202692570930850),(895,34154060974),(896,1097289300864635915751974),(912,215893),(913,34415407160),(914,109378113),(917,8325679055407),(920,125652),(921,4476537193398831),(923,12956178774790704),(925,25281507977),(930,31319215759),(933,30118846545),(934,8952115276639382),(936,50497638456),(938,4477021453319224),(939,14539889449672783),(940,17078459921),(944,17553320682655),(945,7570571694612),(950,12956453648226833),(953,17556542947503),(955,26267917806702),(956,26267917808190),(957,9021518181867541),(958,55405747),(959,8744173077047),(963,7894720084754497),(965,34426711278),(966,3500961728144154244),(967,4277481785309874312),(968,17557085609150),(969,5985184684609133073),(976,30783661714),(977,7085346250894481),(978,9432784883685892),(979,5316502733550800912),(980,14252096430734),(981,4264882688008248),(982,2805059747909703048717),(983,13285581988494),(984,13268983380734000),(985,17487424769198),(988,203529),(989,14587881891865),(990,207625),(993,201485),(996,3665026609326088),(997,199439),(999,207631),(1000,109189),(1001,251872878025808138563233800),(1002,595841864647958121852769412),(1003,213885),(1004,7754326193803910),(1005,3753197108367465481),(1006,6239131256561290),(1008,201509),(1009,6836921314907270),(1011,4477017554974775),(1013,28504847017),(1014,203559),(1016,26895266436),(1017,17212399777951),(1021,217901),(1022,27824829073),(1026,2254091066546348077),(1027,193335),(1028,211839),(1029,17623889762833),(1030,215861),(1031,211767),(1033,215863),(1034,41764825620),(1035,201533),(1036,20493313791503),(1037,196449),(1038,66968735),(1039,208751),(1041,2255604200974086192),(1043,14587881891905),(1044,32805857940),(1046,201541),(1047,17617447586364),(1048,67239583),(1049,215881),(1050,16868143119570),(1051,151309),(1052,8604720864841),(1053,213837),(1054,15693456433829),(1055,31862131337),(1056,219981),(1057,211791),(1060,15829280312975),(1061,189263),(1062,15691842407049),(1064,45956761),(1065,6836922121267857),(1066,16797136160921),(1067,219989),(1068,6697699686036104),(1069,16861685436581),(1070,32927468181),(1071,30253334161),(1072,16448428265094),(1073,208745),(1074,215929),(1079,45956753),(1080,20484992816653),(1081,65632419),(1082,41755271),(1083,8174891275718697),(1084,31332590247),(1085,2069500231590309035551),(1086,31870771879),(1087,5588935808879710742),(1091,217969),(1092,2256100637999921208),(1094,8604719287364),(1097,15147331818117),(1098,26267918556703),(1099,4265430964281400),(1101,16447755603590),(1102,44862053961),(1103,6697699689193129),(1105,66968759),(1106,51304492591),(1110,7895066349968940),(1111,1173570163732780195902),(1112,25413634697),(1117,4582918419585228352),(1119,4406377430949432),(1122,67224272),(1126,24275053754428),(1127,6874167135748672),(1129,6061623735506969),(1130,34284339359),(1134,55937177),(1142,15490522110117),(1143,13279124826704),(1144,41759295),(1148,9023861103372396),(1154,4439367421650088597),(1157,1681505132091699915806),(1158,14588969297033),(1161,23529861777),(1170,8598675025968),(1171,7755433907398793),(1174,4257883677039548940),(1178,7048713520587308),(1179,4406377430949944),(1180,7433133003276),(1181,2207562583903878844550),(1182,13420731613761),(1187,61164169),(1189,9023439911311405),(1204,6061620500381200),(1205,13420736856641),(1212,125525),(1226,26336368842844),(1227,66945714),(1230,6062590115496492),(1233,56007653996),(1235,7894720860140049),(1236,55860047951),(1237,112509528),(1240,4040618732812812372),(1243,3825114654411085855),(1264,4006951487467509931),(1271,9432437393461764),(1275,25258404432),(1276,1182384384254850135297156),(1281,13837351070865),(1285,7048438648984080),(1286,30254928529),(1287,4042028999159365678),(1294,31862131332),(1297,4618313347086972969),(1303,7048715401713694),(1304,26198929615380),(1311,14869359047304),(1312,31319218341),(1319,4258024827678390317),(1324,8390129546786876),(1329,8597930790430776),(1330,8635318493599909),(1332,3104046136038807576),(1333,8328098115092),(1334,6202225919533582),(1335,1626381703966952278029),(1352,23376993233428),(1356,50497613865),(1361,4581578660640215071),(1364,32124526239),(1373,8177095004992145),(1374,27026076295),(1375,34271477393),(1379,49903779),(1392,8744174919228),(1411,29712021682),(1423,57741957),(1471,8989020060222626),(1474,28636704409),(1476,8744182524436),(1478,2183900309579139128),(1479,2292234984643131448),(1480,5588619149530911263),(1501,2183161437763965481),(1502,6132545448337944),(1504,49901215),(1505,44857597513),(1506,48053913),(1514,59089049),(1516,32677152940),(1523,16243075663917),(1524,13081981310101),(1532,25854782762537),(1534,67224280),(1535,13041439252),(1537,147288078162496458352154133467270),(1538,8743231982654),(1578,7259954917465646),(1581,4583130487890435668),(1598,11976548844081),(1601,31865278661),(1611,17479207285367),(1619,12942795163793),(1639,4406377427800632),(1647,26157994254404),(1648,17482581367950),(1665,49888918),(1666,26267917770271),(1673,17622163343508),(1680,17622161185317),(1684,55935641),(1697,9023446993619469),(1707,49888921),(1714,220001),(1718,25854794575897),(1724,14311925762056),(1729,6203878968185385),(1731,31871062700),(1736,8952249627277496),(1746,14311925769224),(1761,14252096437905),(1762,1210709359674134952966185),(1769,14595412521561),(1770,14680489498556476),(1784,13378805572876348),(1788,8601223673445919),(1794,16317309628629),(1811,23801711241),(1829,31333140553),(1874,16243075406481),(1878,31854774933),(1879,13287601241661),(1888,8600955246923807),(1899,6062590115480108),(1912,9023440716585508),(1922,28502748312),(1936,4602482998241738391),(1973,3428939582056190502),(1975,16271327800),(1994,6803665794981545),(1997,59044383),(2002,3753621668585568301),(2012,4406442120738841),(2020,13081981837377),(2021,8319482697179192),(2035,6626779441744516),(2058,16792833582244),(2059,49332821),(2087,115393),(2090,3140565380737030175),(2092,57760404),(2111,26130210390573),(2113,50633403951),(2134,4295746327951757392),(2151,10280714513697284),(2152,32528492181),(2153,20493318772779),(2154,34423822461),(2155,31586339477),(2156,6903987312525075478),(2157,15418974089336),(2158,13218607067193),(2159,15418974085240),(2160,10877036184129),(2161,99678785),(2163,50497613337),(2165,30654171797),(2166,25543124622),(2167,13378665848018492),(2168,3483298899410571294),(2169,34426707134),(2170,16383207117454),(2171,17624997100077),(2172,16383070510219),(2173,213845),(2174,181077),(2175,13837351070856),(2176,7084723748284552),(2177,64326293),(2178,4151347050875278498),(2180,16454879108267),(2181,32132126375),(2184,30249664153),(2185,7047752523725848),(2186,30256763537),(2188,12956178770330153),(2189,16265801783),(2191,7050088989888569),(2192,17624997681384),(2193,6623268149948471),(2195,16265816596),(2197,16866922817172),(2198,125677),(2199,112833),(2200,1921456566119264700936),(2201,104124),(2202,196465),(2203,7507628380734623),(2204,16042292236455),(2205,47270115401),(2206,3898583416878469252),(2207,203557),(2208,26486067365),(2209,25952349872),(2210,25854794568248),(2211,32528492167),(2212,14937676148390),(2214,207629),(2215,66928278),(2216,6836922120737924),(2217,30657317508),(2218,6795584262119384086),(2220,23801450149),(2221,199467),(2222,31317905573),(2223,496790094862269765913604),(2224,17693042376895),(2225,52529829),(2226,30646815364),(2227,978832084474884268047),(2228,153383),(2229,62248169),(2230,16035440316038),(2231,16860746438821),(2232,17557083487415),(2233,8811376984816277),(2234,21388028588088),(2235,16318115461330),(2236,16317175937234),(2237,33736451730),(2238,55933081),(2239,26267918560799),(2240,32931145362),(2241,23376993233481),(2243,8328098107924),(2244,88724),(2245,16808985173),(2246,7613041099483272),(2248,4617465615406617124),(2250,10351839844781577),(2251,8601229867436140),(2252,34418833624),(2254,3735817411837107844),(2255,7085412153373329),(2256,59091537),(2257,24272766541872),(2259,6023011534253102150),(2260,25924051974204),(2261,25854786694697),(2262,2183901134749724692),(2263,6147102886848636936),(2264,3665026609351700),(2265,4618312095880732201),(2266,16042560671909),(2267,195413),(2269,26267917808238),(2270,17617465723028),(2271,4477021455677496),(2274,28494080647),(2275,7297136859622022),(2276,17623916018273),(2278,112661),(2279,23129574037),(2281,67224265),(2282,48053902),(2283,17557080081079),(2284,109204),(2285,17618139443359),(2286,4042694811271334424),(2287,8328098127892),(2288,10281058111080964),(2289,10915477798539807),(2290,26267918594670),(2291,1750639676395390996),(2292,25305573515281),(2293,26267918593086),(2294,26267918594622),(2295,6766964745994297),(2296,115348),(2297,1985390905812358214),(2298,31865277060),(2300,26267917808207),(2301,26267918593134),(2303,9023435467434569),(2304,34426711230),(2305,34426711199),(2307,7047339143139972),(2308,16447756654218),(2311,14680487615307788),(2312,33200091784),(2313,25854794574392),(2314,115388),(2316,28636689032),(2317,4406444805892628),(2320,51206253),(2322,55408788),(2323,41759374),(2324,55675557),(2325,26267918564407),(2326,12667106699409),(2327,25471561),(2329,33191962760),(2330,13837351069841),(2331,16454879106703),(2332,13237654822883881),(2333,28672820009489),(2334,4264743769510448),(2335,14868151087752),(2336,16383207118025),(2337,27824827531),(2338,34290130110),(2339,50497634871),(2340,109209),(2341,1792492652200057966724),(2342,67224217),(2343,50497606169),(2344,3530186827580215441496),(2345,16455819415183),(2346,34275424434),(2348,16447085301386),(2349,3500820990655270020),(2350,12956590281874961),(2351,26267916729391),(2352,1948797853168603668),(2353,13694354521345546),(2357,4367592538999445154),(2358,17205419925165),(2359,17624984544420),(2360,10878110986337),(2361,20484992292367),(2362,16103756617349),(2363,32931145365),(2364,33199580821),(2365,15414409109624),(2366,2143575159334322085929),(2367,8330916687892),(2368,4265430962434068),(2369,17624981380113),(2370,6678158021134),(2371,3753161511693201937),(2372,14592593963652),(2373,8949356814462480),(2374,4041639699960348726),(2375,12956452842920465),(2376,9019316715674149),(2377,6062173491320863),(2378,28506688188),(2379,15420046226005),(2380,45659499028),(2381,25854794575937),(2383,26332602871888),(2384,1173497824663765557310),(2385,30657317525),(2386,28494080651),(2387,4583549398872554592),(2388,32928516740),(2389,32928516757),(2390,12942928594989),(2392,8316453904472613),(2393,45659499076),(2394,10312046829900804),(2395,9023988831640077),(2396,128700),(2397,4406372991004180),(2398,5569043063127065),(2399,5569595510407710),(2401,30645766805),(2402,8812203233877139),(2403,25952084121),(2404,26130479628860),(2405,34418826897),(2406,61723304),(2407,25547325073),(2408,9023439911279140),(2409,28395933310478),(2410,16454074572943),(2411,1155105406016475396152),(2412,50675347),(2414,1155105404916419555373),(2415,49888915),(2416,4476743353397268),(2417,15969947823752),(2418,34410429616),(2419,2198916836179791387780),(2420,4477021459099704),(2421,29712021674),(2422,16659698002580),(2423,64346803),(2424,12956178777677897),(2425,121575),(2426,23660400721),(2427,32805857988),(2428,16454885153966),(2430,15966585308808),(2431,3735817413582200452),(2433,92324440),(2435,7894514733752344),(2436,125603),(2437,47270113360),(2438,67224277),(2439,31854776485),(2441,8330919852088),(2443,7048439730082438),(2444,9019315910369325),(2445,189281),(2446,4185825808144715817),(2447,7894516610652185),(2448,32140284584),(2449,4617890158425954829),(2450,12529533252153),(2452,16799256042001),(2453,62215845),(2454,9293627406424585),(2457,24206058500176),(2459,15421266796169),(2460,62773988),(2462,7472301448931359),(2465,25949978257),(2466,10492233734966797),(2467,32123213455),(2468,5263905602373962253),(2469,31856088719),(2470,10280714513697289),(2471,16103487917711),(2472,6486037373407781),(2473,17618139443383),(2474,16792828277269),(2475,7259960295104138),(2476,16447352950415),(2477,15419116187824),(2478,7892865466310696),(2479,10351427123695110),(2480,10351839440555529),(2481,10492576929961482),(2482,3736100264967216262),(2483,16447352950406),(2484,14252696503849988),(2485,30119664713),(2486,4582072343223623208),(2488,12530342776457),(2489,15828877659785),(2491,12530342776463),(2492,16448428265639),(2493,7894514726371345),(2494,6132955089240622),(2496,3826102573792002078),(2497,6803527818895021),(2500,5280754788997532676),(2501,16036111405223),(2502,3104046132817582110),(2503,3031988538779652126),(2504,3464685946727845919),(2505,7894514733742144),(2506,4367733418490394670),(2511,47270111824),(2514,17618139439279),(2516,13420730565151),(2517,29046966420),(2518,4257884090161715724),(2519,14320680120977),(2522,56732355),(2524,7083486392946823),(2525,31769143),(2526,15419375165471),(2528,13449174320438815),(2529,8597930762069525),(2530,32808217284),(2531,15969947570841),(2534,3806590342029353),(2535,3805764097694225),(2538,59091651),(2539,50675353),(2540,8988741414250158),(2541,26267918565943),(2542,41756302),(2544,8951012270366371),(2545,45656347156),(2547,25305841442352),(2548,27835835019),(2549,5569595510391320),(2550,6767926818668601),(2552,23380887906836),(2553,8330916696632),(2554,4438204548649929878),(2555,30256766665),(2556,8606203813449),(2557,34290362002),(2558,14592597373077),(2559,14252096446097),(2560,28505354389),(2562,45956758),(2563,6626779844923524),(2566,2851421384130754590),(2567,7612422758411400),(2569,13218599694873),(2573,8744182514238),(2574,9021793737202345),(2575,7895889121159233),(2576,10877037232705),(2577,7085277397200020),(2578,31328406148),(2579,3898583485611839620),(2580,6977933679333511),(2581,8989014403393681),(2582,17623912902712),(2583,44849454606),(2584,28640883332),(2585,31870769320),(2587,25303552385069),(2588,11979107934351),(2589,16934844335766),(2590,3717732370493243409),(2592,33604329133),(2593,6766277557286976),(2594,66936493),(2595,2180108711771348426797),(2596,2272956331817464852147),(2597,25924051982428),(2599,3753903136180297741),(2600,99678780),(2601,7507624615810182),(2603,1118157522554390081584),(2604,11978433175173),(2605,3140566961284995103),(2606,4403481804546574),(2608,26130210404417),(2611,8606202233400),(2612,112813),(2613,15829952974473),(2614,19493323295),(2615,25952080529),(2616,64072345),(2617,96277),(2619,8987161403160715),(2620,4258023994695899689),(2621,8389301556027534),(2622,109229),(2623,7048441742037636),(2624,50497630263),(2627,31865277077),(2629,25952345773),(2630,27832958609),(2631,27824827537),(2633,34426711233),(2634,24467505721),(2635,17626462255288),(2636,26276509055609),(2638,50682516),(2639,11840166058025),(2640,10351221367918095),(2641,16271321625),(2642,7891211620728345),(2643,17209721464010),(2644,4618312797868022314),(2645,32946903764),(2646,99678765),(2647,17205419924107),(2648,15828877659787),(2649,4312244014325517969),(2650,28639063705),(2651,34275424426),(2652,31854774916),(2653,47270113359),(2654,109249),(2656,49361541),(2658,17553716246712),(2659,124653),(2661,34421713004),(2662,64346836),(2663,25279158947),(2664,62218917),(2665,8949360035687976),(2667,5921439236297348),(2668,57770669),(2669,59081389),(2670,4511355059797308040),(2671,14590714915474),(2673,31721544209),(2674,62245035),(2675,34544640660),(2676,6132957785691273),(2677,16316370101445),(2678,115373),(2679,4439367835583327367),(2680,30115459248),(2681,4582071654166348342),(2682,62218923),(2683,17553581764271),(2685,4265430291345428),(2689,16383071298190),(2690,34284339383),(2692,15419115135149),(2693,3898195765886259332),(2694,4041640791935057439),(2695,4406374607908919),(2697,4185544952321740935),(2698,4583550490847247903),(2699,11566107086878),(2700,969752721797568008708),(2701,4583551040603061791),(2702,25949450885),(2704,25854786699831),(2706,4618311958440204843),(2708,31862131349),(2710,30254931601),(2712,8606194106936),(2713,12956178501898800),(2716,137993),(2718,22984404278854)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32871,get4 s32871 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32871 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd8cba766583370b9e3e1429e215ccc53e691572f11ca2b95c9c07e0ed57131429bf958cc9fe4655613584853214f9a95584dafa14b9ab1551c63608b81fa3ed553718d9de214c852e7445527287890d33eccfa9b995251d9c87e1d955270aaa1fe351540b2f8a2e140dcab238f4ae758c962e5c49621287c67a1a5868e18d95265cb886621c8a1e9ae9a522b9940a503942e26194224528b6e2a690369854ae72b996120d697312b9e6ba6948ae6589961658c96222ac8b6e98590364524ae70d695465e88dc60d6914a45b910e8f4979d287d52621c88665cb88fa20c8a1e19e86961a3828298698322b996220d2a49a54d4ae70a0a9a65c98ae68f5a4be5ce4ae7986975a3988ae55c9cb7645a90caa40a49a5c95833502940e50b89868418c1960bc1b287c572f21b95253d9cc763d955275cb95262418a1e19e86961a3982e50a98329ae94226948a9a4fb898560bd82e60ca6ba69498420d68a9a4fb9621610d73e58958333018c36a6282820cd9612a8b96323ae8dc64caa37560bd62e0d6973f0cd82815cbd5262418a1e1a5868e96f9aae36a972e5cd8562156a32e0c68c0e5cf8d865e78366550573f36194295cdc7f68bd87fd5cbcdaa96fa30216dd60e0c643d716d84d28b483d5551d40e0d6974d549ca1e20b89112b9e0a61df8281287c90a287a61a2b988fe1db867a1a5868e9269e0a60b95265cb8daa551572f21697365cb8daa588572f0a08b765cb573736a962d5cbcdc6974552754997365cf973a5cb826e5c4582f95ca3ad287cae623c890a19e86961a38a1e60c876e0a087ce6ab94c6a498e72610982e4f5884e5035843589884e5d3582f0d6982d60dcab249b58331ee8daa9ae4ae71a5868e2b987ba60c887a9ae583324288f29868e62847554755196312b9c8f21a38ae66ab87cd607cdc6452a26a8f44ae71db86961a38ae658593d660094fa8788e7e607962660bcab249b962d607cae61a3980253e890a9264ae71a382822b9890a1a386961f3a49a0a0876e508a23650358030b187cd5c9d40e54a834a58554c79b694c65c94c4b3cb8c495ffcfa206557f709b94d55fbc2a20bd57eb3b288055f2d2be78d9f421459c851ebcc023ae87ae39ea35290957c31b69ecd5c5e60e5c597c20d9834a5a857c398383625c557935e497c2785852670557c3152851a71657937359e8a1459f695d7d25a149854a783571ba3b84f9190c78e19088e1217e78a875885d5c5e60e5c5836a0d393f55c5d4a20d493e55c3c8a292a570732a8452867524704e841e14592455c0cc2e30a8dfd5b2c05aa8c4d3f330849234f4dfb330849234e4df373e820e6eb4ddb05a8dfa3768df15a0c472187457b333857a355567f180824132ede661b79e492c4ccbe32e8b11595cb822db99e9587cab25234f470aa8f45576cb9e9764f1f3338f1d55ac90291554c75cf8856584536710b936541bc42e41b936552dc5aa3d34c57315a68926de29a26d5453168938f9b48fed168c5a29b145af4c385ae10a8f4d4ddc49a0f05367339a9414d7c0828fa534b26081294ccc0e64c9c006057530f16ba3294becae23989a3d4bdcd5e37e52ef2f283114b9c09a07e80e54b8cbca0c643d702885ca0f54b3f2ce8b3d3f7cfde3e781794b6c50673152cb4b292da712852271d52db15385267ce52cb7219f421479fb9360cd829d6850a7d552c33609f9d4afd2be14b853e1429e1d4afd2be709850271952bf143853270052bb2dea4352baccc62ba52b73178c6237d52b32b8a94d4abdf32862843a6f352ab00e8046072529b2dca3054a4caa22a694b5497d25e73aa12e285a149499cbde295525f497a16e2849d11497ca0e2869cf9494d4c6494a6aa76f525700c803e0725253531a6aa1bb9d9516fc98250e44d735685be13540e303a8aae038524735685be9b0a2d213647ef1fb8be91bac47a1ba523f19b864e51951cf2fe8b8294fa3c9463d18e05a92c2303a7aa9fb92ba29292b1463d2be463923e47392ad484c2665ff51cf05a836a0d791ce3fe921148fd18e4af816a48f92124918aba9d7835247352474ac923e48492be249835247391ba91792b948fd18e1d18169463d2be463923e0d9835a473a7ae484523f4af918e0db92ad2efc99225045c71718bbd48ae0aa0a4416f194816d47acc0247a4a7b3018a79488c86e97247670aa8765480c8268ed51fb1a2a9653e9c52e9a44703032870135fd9c205a4a532f78a51282c14a2824b8f0528d7d0ecc6020ec8c729a74a072e38fa512bcb76281416f05ba8b9024c4ae02451eb2dd9719479cb8a91c51d32e49ad9465cbfe9304f271e5a3dd3c2c7ba2434e03304a2a51bac0aa44d461f187a6b1116de5610e9de5115c6ea7b344271098f0a380845a1159b113c2c4266c29ed21179ef1109c4263c2842a10b9b613c2c4266ca843a7e64427109843610c9b39381cc322fa8b566814d532a68aa24f14caf0508341313dec277686ea8124b6b32ba69929eca7a3c94a7f3e58f81) (ReplayFast.packedGroup 6 0x7c28be602890e61718bce81a831607da38e6e080fa85f45cf3a185ce7f0923e52886526204fbb82b8fba495843e71690f665d5257a869e453eed66a5a89c5a20d843e5a145cf3a186ae5c5a06a7a3a2fa50797a275aa8b2495a17e25a8baa25181167bca84e5cda0ae96a84ea8398fba1739f097bcd7a275a8e861ab88b67bc97168be93f65a196a25b58aa28328ad696a81163c5a46639ca1be099877293f57a33a186ae5c597a26e2df9e4fd57a308181f65cfe0ca6e081162b5541f59a94660d598813a1de8e3a1941e7f09e7e7ce541f1a38a1e507a0ae5cf9d6aa2ca9ae6e09e7e4fd80d2544573f0cca1024fd541f21c8866507a54e9468dc60f3a0e61869f093a1de8e694a83a3a19fc27ce9f9e19a973d3a1de8e694a83a3a18a1e7e69d6a5e8a13285f57a34959a52a0e89121eea6ee5cd9f0a13a97a2a749cce6e2820e6e0613321988f29bba0667c2944610c843691485726e0a0d6277925d7e6e1327e6a17f2b599ce832613382b89120cc87ba59a968621496ed7e6c86650788f255e86a684c83fe2879f9a7c283ce5a14e87a49843e4cb8e86868830d62bc7961e39799624d89224d98ad84cd48650883fe8d9610775aa10307a9ccd82ad05e82d4a7f29d8a9266241770578a7e05d59cf2a49291630caa252854cb37fa0e66308dc653258c36738dca630606b2b38e9683260330cd95cd2a5ca96541601b8ee95c97eec33667e5fa77e9a52a82d5fab24d96657e9d9de24d99a17e7c3365385f9b0cca0ae08081665079fc17e3c33656d5f730cd93c97dad3ea34693f97d8c7ca81955830cd95817d0c5167335f3b59a86524fd5ed318d9ed17cae45282d9f0f01b8a1a514a0e17bcc33686f5ed338f8d1e2875e8f368901a8385e7f0cda4f5792cad6832505f417a0e1791c33665b5e430d3835678edd964f25e37838990682d5e1f3019be1785cd865aa545336884fe9958cce7d9a67204e94528395e13389a0d5779dde65bd57b331997b1782d97a07696a9735c1da5405ca37289e4e152a05d702dc0a73558a33ae8b79532cdc262850ab5c983b602182f1338cce291545ff72b85fe72a4b9f2e78d7253290a9781c8529154b1f8db8b1d576cd9249c4b1b2e795da2c6587b3718dc261e5dbb27d9db9409d16a40990fd6e2c696287890a52194662149b893abca763ab5de729296c5773c8f623e9f8d76fc54a8055c5ba8a9c5a5bb4d7f05a81a635f4a832a0aa653d8c7823d8aa4176ee4d61ff55c330195c176dd2da973553f22e953d2efcca62ef5dab08ea5a95c1cb763aa48073b288053e9c05e5c14bd732a8fa5294cbd6294580797e9805054c05a0545b8b1049b89160cc06160470730087054f0c82a4f042b30b182b117fccc617f48ab03288a90f2c3920f24b7b2de9f7103dc26e03d5d9730f93a1576ce4e57651db35c91d90fac3ea1a184b936ec9fe36e5d935b389665af5d8f24a892e6705d4798689856eac6920904aab2aaa50d36eca6e36e504b38ca3e64418bba6ea501b3638d8618a4dcf40690492bfcdce2bf8e65740cae2702a2f173fca5a05a5afb3619af9735e2ee3665cc71e49515723cdc23b15c6724da0b5716c8462129669715c7721e3974d4b3d2ce46380515e8d9265e883ce6305c4b211864e452877224040c32d984e20305c1b226a4d9705c09a2f049a734889a5613c96629ba361231e0ae231a0653a3e4066e88e8e88443f322c834696f816a613434722c83f20718345701d80e7f05ba3228a1e56e3e40622883472d88345201c8a22015b3f1dc9595379cdee05a8de5075cdd60755b1319b86665085afb2a68e356b6c7ca3604a3b38d910244190863eba1de28e5a632ea810e89e5a5f0f39f0d62dcd8e18a589f62d8dc2371989d696e8f62b347233478721691ce167ed5a3f60f877e5f759db1bc8d31670ca6605a599b3f59f29646c35a261591785da0ca82086ee1bc9eae42e9dc9642c8a23b28c323039e4268158cb632990a79d854e708590b151854a73058cb73f9eb2150a0cd2c4c4226c248e73028b962398b122174eaf3708eba3018d863ab91423b558ab62a99da37298c962acdc662a4a0b2828be9640cb968969c0a21758a7453a8a161fcdca9fc46e70e5838a1b958776e09e82114a0d561cdcce83885267d9586f206a8f161ac07a09158671499b655d7db6e10e9ef954fcf261e4878e54f525b5d79f564968516796585f3c9a1b95f0d7c2814585b1f0a4595f0d7c282958579bba6e2090580f6039f6614d9c69603c50a1419ccd527e952527aa4a7f0549f948850678f52db24a892e29581694a6d49e4a692da141853a78752db78d8522781529b527a562151a88d2ffcbfe4a6515b456982a2a3980d4b2d2ca98c852a14d9c2d4b2dcce7a0852e7f0450f4b2850e615850a4b658571439f6214d9c65143c53a14f850e715584f06b834132ed2be32e52c32e08c15360cd824b057cb140852e71a54df78f9f461459c9132ed7ca32e854a5374cbb701851a71246f7)) (q (ReplayFast.packedGroup 6 0xf5a0e216e89de835805630da6567d9847a01b8f4a3e0a2b693945bb7338a1283243d30f480f9138ccce15c9099136c4fe71340fb06d9cce01b81320158c367a080fa7f092ca284a0ca277a0d62f58fca8a68f4a11ece1a75aa0e608da5a903edcce04c81b60f5a0e27a080fa145a9ea7d940fb733813206d83d683880fa7a0806e0158c36284a0ca27789da835a9ea7d985ba839847a75aa1064e3903111eda6a69b80a611e841211384228199f0a42485ea0ff8742138447b3569a6a69b837a3ef83868ad896e1369f0a16485c211e90929bba0ae1d384e116eddaa1ba9d6a7c28422257859f3ef8379134ce0a83944771178f7238680e64b9a0e60279d6a9299f0906ddcce04c81b67f089826e084760849f0d11ddcce7f0821201b9e824b284420de8bc23f280069b441b706d83d3a68905d070c0860c341b76e09cce01b9e8232c8a1a8388a12832832203e81b68358fa626d8fc906dc0fa0158c3632d8d9e7d981b60578f8a89fa69a10790fa7c241b707881e62b39d6a2938e8a0f4413373381b67f08132070a0b68b1893a02089d27a092caa18a0d601a8bd63f2a29a3d2847675aa0ca08da40d11fc4fea5c430704d93660288fdd070d05e733806e04c81b67f0805630d81c211da0ca2b581e251441c3733806e7f0805630d9e824b281c23f2a29a3d29d6a11da66e83241c30de8bd610484168359f0a32da27105eccee127a36904cc17a82d85ee6e081b67f0817a82da2c67a084424b289260709cce016821269a9a6e838858e2da8fca8a68f4a0579d6a04c813a7d9830e94a83920228c1209d8f1a0c1417b73381b67f09b8211f8a1a838a0ca01682120158c362b18a2e134a6567d9980e04e815e3e0a2b63e585a28398a4e75a809a1678179134c9327339b820169fc20849e824b2844232ca19e3f2a29a3de815e001813a0399f662b08d6a8b5a0d511fc1c206da5e9070c1b60158c360709e4a7338a1282da2c66418cca4b28c12875a0b249a41c37338056134a0e106dc1b60158c360708a9a83241c308f8ad506ddb82733805630d85ce11fa0d6070a0ca2b5823a078830e75a809a06daa5282d41b7a689b822649b827a081b62f0832313f8da1070dcce1738a12070832282d40fb04e813603e9f6511fdb82016805630d8cb6367847e7d99f0a04e809e17ea0ca2b58ac608e81e228b9d6a16e817a3e68f864f784fe1458d0634f9e8117eca9a01545ef64183230c89439173dcce8388a1a82d807294a45c7388a0d5135ca1683844d330d8ad6285a0c911dca16284a0e241fa0b50f5ca16286a0ca271a0b50f4e0e64919f0906ddb827a098761078cb611f9f0905dceca1c940eb1e59cc5015e42a01540e380c9505019c75aa3040570158daa7a384fe015832603881e243a9062a3490de73394ca2f38c1228b81a66e1a52a75aa6ca82d81367c29892019806e0f48175038de8e81a80e222681c6139a1da5cd40e31349e8e13f81b6135923e7f083d60b180e281987721e5991d038c412128848a12984766e09e828359f0a027805e3e98fca3de80ea038898279243d70f59f61135c4d252898da62098c2194a0ca1359976371914a45b910e8f49971135dba296a9b8d06dc6ae06d9fc1134de8e21e9202488868e9eb87cd0f5c7926cf41fb2dc8add070ca162849e35061e39e0c340fb9a59d69019c69e63c405769b9e8e13f80fa0789cce0619fc207085921399d4a6539f66333813a4388fee8a6815e0158066016806e7709b8282da1d6a4389ce3809d01070c1867f080fa07081fa7f081c20cd83d662e43e7293a46d0f5c64e79141fb59a864e5a841c37f09e8e73381e2a4e89160c688722198c12532a83a6159f0a0709f2a8329e821638aba10599065e39c665df418703e9e8e733818608e831a8c4a0ca30481c32848a1682da90e838418703e9e8e19f86963ee8186070843e53281fa0c68bce3048f5294aa0b6806834e657893664e41fb8be831a0768bce3d49fa5070de8e19f86963ee81861a487c68199c56791418720c867e1a4869618d966a5a89626061843e5bb8dc683992b63d981c254487a62389042404862e5ba41c39248e6a83a4187589966a69a9a6e22d96860f39f0a18680be2d18f1503ede8e173a88a03e9fc2061971606d81c207ea0ae17187be2319e4507edfc206d9e8e1399f6613f81fa75a8622185a0e67c284d63fa8fda4c38e1e5cf41fb7f081b67e7820a07e973d070d3f619b96a106dc1b619b866a5d941b76c494a1061c0fa9d285cd03ede8e17384e67d9859281a8a2e13f867a5c580fa82b958e975818606d81c217e85ea8399f0a33aa1a63fc903e37483d62129e450f5d2323f1831d061de8e03ea8822f984e61fda0ae19e86767d9a88a164a06a28b84fe75aa8f604f84d217b8dea3fa8fee7c28fda3e780a206185c61c283d60f98ce68358d460aa9a6a69b896a2ea8b6634e87363309445171ea3665d885663640fb7a384e67d9a06a28b84fe17c85f61799d6a839a8f6) (ReplayFast.packedGroup 6 0x2028d3e952a38a2ec91524438d4207381ca37b8da22399091350cd4242587ca4518dae0818ed9438c34a0dc50973989ad20839be9424ce620d29e168254d3f30d8f7125fcdc234f46636289949089c22625f94d9089c226080821a6a4412f198812d3fdd87a45d4fcb05086029ab4b3f52b8b3e52a41f707d9aa607a9ac507dc20e07d9bdd3b0d8a25a74d433b08d413e9cfca08682266a84b3f3ae8b3d0dcc3725294ec308381f66f64d436a881ea6b04d3f56a994a6289955302c82a4768ae23038c26a9685824964b7b2b89c092cfc9862de93b52a5c8263cb4a833028ae230981da5068ec25a58c526294a0b9a38341239d1461f2439b0e688ba6428f2d0fadb660839ca90e6c8ba34b8a8222e839a3cb8a0a36c87aa361882a0fa85551eac0ea545a226a3343eb20a8da236c8c3680c8a920fa870e398a1690fac8ba0768c3636ca0322a4865e2af95de25983ea1eaa9290fac8ba07695de27f8c3636ca03220a8da23038c260c4826646595ea2b891da239858249687ca1f588960fa97922109581282c79236c8c0e20a8da20d38a223628a0a1c38e620dd9bc2a56a16a851915626390ae0e996b5282cdb229a8abe20a8c0e0c482662824a23594945ea334a0b1e4880a1978d8a3018a0a5af96b22e4a1c696b90464508e722ca8832421aa7a9224a0b1978d8a22eaa623099d925b389fe46596da2b891da160925a1f287ab4518dae1eaa86d160c7e6282439b2a088ba3cb8c361548d3a2a088ba3cb855220a85563b28c0e0e68c422e88b3e27e9e422a585810e6ca8222e8f2e154882a1558a6a79085822ee89fe0e69509155d4d255945531e48c36202882a3b28362154865e3628d423e9a8a24118e72455915220c8f2242b910e36b83a6a1ba34226145534b493d90e6c36276b8d8a1978c0e202a7ee83f8da25419156454815a4208ff644385561548a22947839a132899234f508f3619e1d232c2662324ff322797e92a0ca8222e8d2d2a0cc0e2a08a523fc4a834238a8235c507f363907d423ca82580507f44e90969f3505f36a87c9381cdb230d905e40f4a8322e8f2e3038a82294ceca228903a3818a520d04a831e588ba3e78db207696c229296dea968c525b4908e4428e5627f896659ca34e18d867e62d8a813a1c3623a1505f42f957e57495e2395958540fc3365464ff322e8f2d3aac8561df8ea93fac3365aa4b1f0769e0a5a5969e3ae8b1d3decd9e3de4d0b3ae8d09019ceba39e806694d4fdf27f85813f2db2a0839c713eed5d29f995ed2c7cb1e37a4fab0aaa81d3e9cc3e1e59d964f68b92301a5b93e7cf163a1422308282226a442170859bd53e6c85a3aa4d9f39e8d9e8f64f7b56f95ba18295ad3dcdf8e5404f1b3c69aa135cc34e5bc4d4335c8d413c6d8666c74f170d8a7d53a2cc0e6818b4a3104e874ff834e4f34deb3008edd374d4a65a9834a56d4d9f45a90ca4744d5b3568d730d883565454d5b4f28d430d393f91ebc34e50087ae4ff4d3f6a59ab21469a9934edf724e84d07264a12933acc022dd971d335c05e11489969c48fa517ecd6a15885d617e8d992efc0622ef4be73338d9529fca9a29f4bd701f86c12dcc50a72f492b24a892e73f411f00b811d2dac026012828917bc07a17b4adf340860612145cf1739e266cb84527ed4acb340a96292c45fb3178c6217e84052b0cb6a027a711276c9822b549b733b8a4e884496f01f8cd5039c09e03947a72e38dfe121a68e1e9400f00383b6318a4e9257ccee884495719e868206145bb323892e37985b924edf06106a05d231c98e4a448b77d3a05e1469e4d1e9ccfe29647432ab92911c9c7261d0a05a1069e751d0c7421c9479b79d9aea1189e4d1d3cf2654f879a56d474310d842279347277c09dea1139ee91a7e0be79c854a72f462330c8fa9186e2a20ce46175d9835a58645fb00b84f917be38a04640e701680e517ae2b625b453314ca0cd173c5ce6ba845e79d45cf11184426df45c72608ac9170c72e8c045bb24a99c115ac98225544d707881c9134c982350447b1529ccd05ec9de05e4477017a56a3e94133270a2c503ee636981405703ea0b604c805601c935d04cc0fa82d805611e808e1349fc215a980e733813201580fa82d847a023856a7d9813a6e084d27f08212016898217ea0ca270a0d605784763e244d303ea0b611e805615c8d7111ec0fa82d8056332a0ea881a2568de43d74f7aa724b9405703ea0b604ca0e201589c627485c683243d31238255015e0e203ea0b604c80567f083d283289c278443d31359ccd015c13203ea0b673383d201581b713f8d71015c0fa82d9cce04c83d26e0805630d83d683289c283581b603ea0b6336808e733805a04c89824f78f8a3dca65a10486c10f5ca1673343d36e0805a2609e8215283d27f082121108b6a3f2a29a3de93310f4de821529b82016805630d8a1683289c28358fa63f2a29a4f781b775a9daa13440fb04c9cce06d80fa01f83d6838847e04c81b603e83d27339fc2))) (q (q (ReplayFast.packedGroup 6 0x6749c8e66b411f20280ea04781ca53c94ee92693ca6289d45072c82603aa61a07280ea926811e30d82ae30283365008db277942af07280ea926811e30d880a0b28db22c79ba620a82ae30180650abc2ae18a42cb34e89861eb8b3d072cc0e03a97fa2d2833a072831209981a29658ba22e583762028e620b582ca66087960e842cb37fa1528669d1e6278a1a0b243a367c84ae66d42d730380ea5fe8b4a0728312099a59668188322e88b96926880a0b58f7a2a242d703a97fa2d281ca6818832a0d80ea46297fa2d2833a08e9a06926879620a8daa1f7862a3689ad9072c0ea5fe8b4a68188322e88c0e2e58376047880a2618e62854893607242af9658db230d81da3fa89fa5be411f20980ea92680ea0b5a61a047882a462a3a665e80ce29a993e364815a0e8411f03aa61a0b5882a462a3a60338a6a04795ba56b95a605695d9047c0ea303918a29a82d69868e6220a80ce8e98376078834a047815a36482ae36aa7da1f285fd047c1e265999425aa80d624d811e6e543a349c99610b5c1e203a836298682d6356960657a8daa5808efe56642d703aa61a20aa3a639882d6368a1a90b5c7965828e7a3ee41cb52f94ba18294c104be61a03ac2d604b882603a81ca3118db25698c363dc95b613c90be20c95aa25983a255f95ba61f95710e8d0be56a95be39e98090b5c1ca03a8c0e209812e30d8a9602b95ba3dc91d64ed811e9fb95aa05b957258f83f10abd3e65a5a79e5a741cb03a8c0e209812e20281ca0b58db20ab81da361993e2a483720e899610abc2d636c8c0e04b82ae0e8ea5a1c3990208f83a10abc82603a8a960b58db20b18c0e04b8c2625f84f242f833e3c187321f283120ab823212d43a303a8c0e209882a16080cd0b5c0ea2098c360b5832643842d707282c603a8c0e209812e0b593e6047a7ee5268eae64294ad0b5c1ca03a882604b80ca20285562e58a9664282d65a99e16a288b923019156453a5ae0e88c522cc96960b682661c389c69d5455707280ea209812e032855664282d65a982965a7455707282c603a8c0e209812e20285560478c4a9fb8a6a198882a03346630b186623f79959155cec25ab42972e48c0234f41cb03a8c0e209812e03281ca36c99422a482962e5aa5a449870e2c5995608d826665e9e0a34687a20ce828e281429736c99426598a4a65e41cb03a88260b18c0e04b80ca30d997a3cb8bae0cf811e6388ba21e28e7e31089c6a5199669d582660a540eb20a8c0e04b81ca36c880a03a88e62098d2e35087aaa368c3680c8d862a488ca1c3823e640aa5a1608555232c8ca57a48e720981ca03a88e634b8a79239c0ea072812e2398a962cbce065804a7b546a8da5804a23361837309b83710abc2ae0ce40eb30381ca29e812e36c870e08f8b2e640aa5a0b18d420d380ea20a85822884a7b0b18d420d380ea2098b2e3cb81ca36c812e398a3e201ea38a944828a98b825a20a8da2361a0961f284823a488961da44b743aa62e12d807a05aa54a0a2861a2bba58a08d8c6231ca2ee34d9f950a5c2962e48a792cbc34e0b181ca04b8d4203a8db230380ca5bc96c23468a4a2a496de2e5aa5a49396d20998a062cb8b328a24d43072812e13c88262288f2d29ec2da0fdc3f6a4041cb2a580ae0728a7a78e8a9602b81ca1548e8529ecc362a580ae07283623508c0e2029e421eaa8a29fb9156542908229e882a76b4d4340f9601232c8ca0dc4d3f09b83a68d780f5302d5f25b882b267b45833098ae2476858232e49fb5b096d2197907d239d7aa08da44d0abc3120ab9219047c11e00e8fb1047cfb2047801a00d80a618644f30d082363a2439b1e888e50dccc069f191963908bba4538ee104bc9fa36c882604b839a34b8f2e1cc833e0dc87a288f8a923028abe0b484f1302cd2e1cc833e36c83721e8a23e2a49e0a3018d862029952259882a45180ce3688dae5e19072446904a42199622649102476961238d4a8b66099666509c8e655497f5a596a6292969d0fac3ea4ed466325f8a8a1984baf3fa99792dee82656e4a332a095bd25fceba362897e3b6910244190864048fae3bb9be22ca8bae3008a326524a831de98e527ec39a20989fa04b8d2e1cc8daa1e88d3d27ec82604b839a5298d2e3cb873256d833e0d282d5239c77e56747339f6a1b90fac7a252942d71e896a50b2d4622ec412f04b8a962098c0e0e682ca294870e29a8db2a968ae202b8c0e309880a7828d86301990220a85822a080ce47696a66548c0a4af87ca451889636b97920cc8a390b2ca963038a522a5839a209812e3988db202b8c0e30d880a78283723618c062ec915642b882a0dd8da28519bc29c082d60b2833654899610dcdcd656d412f04b81cb6428a9504bc39a2098c360dc839a209882a0338a9602ba8863628eca3038c260728ae22e5870e2de92b229a812e0fa89fa1aa87ca2278e924518dae37b85e23b697eaa1e91021cc90862d9896228c41cb30383120e6882620a80ce2a580aea218d8a) (ReplayFast.packedGroup 6 0x374cd3231c833664741bf67f95fe64999fa6948e7e5c899e606f902135cc11e356c2c679f4d330cd98b9100c4020ff8c768a34c63a5296e92b1d6ea294c33667d4a2b23d9685047c822302811e25ec4e619e886a975a0b2a03808615f411f166811d1b1d3b24f493ae26188525c1459b21ea7ae166411f1db811e25e8b861b18ac659c96f228a96fa39ea93aa348266304a4fe5b74a2b5bc8c0a28a962d1b1c97a208811e2198ac61b18c621eea4f60d9876e5008e7a7b746c704787ba2198c0a208876e3b2932e10f9146a5786c62428dae294a6ba93d8d1e2a68d863d54ac70d4897b04787ba302876e25e958655096022b1960a39ea93aa348266304a4fe57b4ac72e08a2b4518dae1928d1e9818a9a8d1497b047897a1ee95162e08c0a53e8a2a4d5913125ec82204788661ee876e25e835a2b18c631a58f2a2454ac74f493ca31893ad25ec82204788661ee8c0a3b2932e10f9146a5786c6242897a294e93a0fe801a01e927525ecdae9ae8d520d693ca4eb8b82294a615047c11e0b1859b30287cd0fcc35295e411f0478c0a0fc975664a8bf61db8a9a25e43f3047876e1668ac6a4ea8d20998c120fc96fa5b7a5c25bc43f3a348c12a4e826630283f25e994d65e543f330287cea348c125958bee2f28bc61a58822a67a93a302876ea60829e0b882e60bba80e09482423a684ea29a8fc630580ba43390d62d9901e4328e725c883f26314ac7047859a1db8ac64ff951a5be9a523a096f25b78bf234d4ac73028d321db87ce69496562b1835a350d4ee64ba2ea8f1459b30288224cb859a1a5a93a8688c669618b9534fc35a546459b21c8eca30286b216693fe59c951a58b83ce6948d3e398890a7cc459b302859a34cc35a50a459b21c8eca1ac87ce694859a2b1c35a51b459b398884e697411f0478c0a02fc7ce287890a23c8c0a2089a52398a93a0b982ee09c9a8e0c68bca58380be1b4899a4ab411f302859a1f3a8d23048bca2f1a93a208a99e302876ea60829e0b882e60bb8272a03825209084ea29a8ac63a68fc68ce80ba2d98e72047926e644a45e63d411f047926e0a0411fa87811e34c96da91796bd34cceba2fe885631c915e2db98b1047d9b25bd99ee04799d52b1d32e9fd8ac6a1da339166c59a3ba8c0a1db87ce6948d425318d5a34c9751356e45645a90ca923962a0d69425350c76e3508d325a2835a5224d332fe8b8239e8d3244b911e404a3da2a7945a21693e1350c76e3508d7235688f739888521919fca23da02135cd46a31c93f9350ce822fe8c5234dca9e44b4c533a08bfa2618c4747a8d36283912d166cc0a1db87ce694859a2fe82822e08a9a30590d6432a902585835a503459b166a9e63098d420d696f5309d40253c9472261a3c64038c19166cbfa20888723b286b2309859a2ac897a0d6968925ecb823478c1625e8ea1166cc46398948a5168c52361859a8044c273098d4234f8d5b0d6966d350ce7e60d4d3f39883ce1919ee1309c986891946a30993f934dce7a3aea8969094cfb0a6885686ca2fd31cc29a409a2fd318cb823e64a0b5e696e66478a0a62e4c53347864a8014a0b21383ce2828c25311c64a19a9459309c84e0f39ed5302e8fa3f54bb739fa902213a2a9030c2aa30b8e9203087652ebd58e4fc4b9715f858e13b8d9516ec16a06a85b92cfc53e7ec4b3339f8b352cbc78690945bb31a85b90bfcd0e0bf48ef23ba0652c7e5a64334b17371a3f52bacf3a85c49a703689a52b2cdc695042df50582dd2a5ce0a7fc4a8b13a973529ecbb65cd4a53436864a4439af9288c8a227e4a0b2429f11281e0821c5a0f927ed03a28289b90a5c7a20a5474f0788f150c1c4121d341ef07b83051cce92a1cc4743078874126dc61226d42bf01693dd031c2be03148ef23b9dcd25fc0ea3cf49671818ac9239ccfa9c548cb2ba90691ebc43a5b241af071816a06b44f73b484f51eac65240d46630d7a71917fc36e530458354d9de276f9c91155d4de5f2983112bdc6a1529e210dcc3720da84ad0dcc37256e455306aaa0513cc35a46444b70e5839220144af0d994a90fcd73a5fc98990e8c36a54643770d895f90dcc36e4f341fb57e8362539412f65c96aa0d694a9047c29a07e40eb20980ea926880a04b83f236c918a29a84ae047996265e95b6288993d047c11e03aa49a04b83f20e884ae0dd918a29a8db220283725738d86232437304b80ea0fc83a212b811e92683764628a6a2028db20d38d865af83725b644af0e8812e0fc8db212b81da25f44af03a812e398a49a0478796829843e1f243f303aa49a0e883f237483a20fc80ea9268d590fcc3a230d83f212b833625f44af03aa49a0478f9e30f85521ea43f303aa3a50e8cc0e294811d0ddcd722cb42af72482ae80542d769d9a822869a1d0b2db9a6ad8a1a6f142af2869fe5072c4226c6411f03a880a072811e986a59636c918a29aa49a0ab960668099ee28899b10abc2ca0ab99ea57099b90b2e49a58095c257742af628826e)) (q (ReplayFast.packedGroup 6 0x1ac98123498b8a0bc80ca8f8983a2a3a61643590ca41989a22ca91e51a3d27e4a086b260490a659283362a3868d1acd57a91aa7d23f1468f4a0927e1a386972b6985a09e82728ce8f5d1a3cb7e2fd9775152c636152859919edbba1079f21191c5ee7fa9ffe383a00117bc5ee3888e1680345ef2a59fed166e15a3878e2a85e454b3868e2e859444b22aa4fa8989af110bdab670b845274144176909a35100da8668843cf7009c521139c610e6c54e80542df1499f450a6c5e21779d8d0a5dece865854a74741d77be9fa2105842a10b9e626db928e822418f4328c19004c82e00441672e1a66502fc16a2ae92d9004c0121a580bea76a6b503dcaa697840db6d186e26b940d34aa9d8d030cbf203d403fa1c92aa075401320ba42a00f80d2004887a5b993fa2aca4f621e96e620ba96a4fb96d900fc2de0d282de0a580d2004882e02f95f69c198ba059803e004882e02fa7060348e9221f87660c38f0a0a6868e3b280c206388e63c899a218780da3489acd0b7c29603494e10a5c2de0a5403f219803d0b7c352034835a20b801221f8e9202f93caa5a87663c2a7060a68e623b2868e3c880c2239861e0b79d81034c0d20a5cf2a2088011034c01221e80d21b1882e02f887e243829a1a38d1e0a58ad62a68d461e7a0790a5c82e004887e02f890e1a3887a03486c69c180c216640d3004887a20b80be0348ad60e68f2a24782961a38d1e351a1621d08a9a1d6439b0348ad6004882e02f887e243829a1a38d1e35183ce04a839a1eca07a6d880de4a443cf35180122b5aa3a3f8a96a1d98e62a3fa15e84e88c66ed40d300480d23ca8821034c01220b80be9c1887a21f890e0a6868e030839a01c83ce0d98d5a03443cf2e4a49e44c9aca98187590e6c82e004887e02f890e21e86463548b8299990da4438d867b44013a6d80110bac6523719af909bc26e4ae429f2ac8ac90a6c0be549429702f8a1e247411f7bf9b1a1129e01004c012304a9b100fc0be6c8401300f882e02f80120a5867a3ca8912480811d0a5c01220b80be3ca891d047c83204788f60a6a4f5047c11e938839a0a5835a1f3968e5fd96dd0a5c29e0d493fd047c296047401320b80bea4b897a23e868e19e803e20b830e8e283fe17ba8029528a1e02f932e3b2958ea5b86b6868825e014855a2668e529ec808a3c882ea0d0a29e293a5c60048a9a1d087210bace6293da64a5d7a0890a6c29a1b1403f20b80be00f868e9ad429b8f6916a43283365a18c1a5b542972fd835a0a58eba0a6968a5b68e822a78d790a6ceba2e08e7a2a7915d0a5d6f65a48e7e1df8d35047c9862fd8e6204793e24fe94021df8c51047cb6e0478eba27d916645ca1f63eb9aca9598ed62838c15047cb6e52494f251c829a535877e9e18bb500fc0bea45a7ae694882e25e8a1e00f8f2a244883204782ea0d682962b142eb398a0a61e787765a2411f6e2811e1ac403f28780bea45a7aea8e882e30b932e3b288720e58efa10087fea4e855a09ca1a29fd8c6631d8c8e266a48a00f8a8a55e82ea2b580122a68b660f3821e08a9aa1004c8aa00446b350a94ee53993fe523946e1e18b82350411f30189860478eba27d916645ca1f63eb9aca9598ed6283a73d0a5d8422d986b20a58d312d9c79e1dd991d27de4568f69489047c11e50b46f31bc9ddd00fc03e1b3c9f601487fa1b39db92a2c7fe1fe958e76ea2121b38bae0a9a9dd1c8c72252143cf4fd83ce5384a531069b0128adeb6823844a6ee482302f88229a94a0b89aa3f525ec0bea84472353894661c893c5030c76655e8baa9b3940a03043cf52194661e183ce2139eed245cb422d7830123ddfba5bb47cf545951e4e88e7a2a787b72fd912d1d6c3364fd46c70cd96e90fcc6c60fc8c611b1d3ce34f95f9166e57e0d683f24f344ef13b87b61f0959513bd53a1ee974d121c75a54c42ef2968a5e25c848502fe9b602f429f4f386c64f241bf5bfa40100fc03e2a2411f309949102fc59a302882225e811e302882202f8696a4ea8d206f88661ee960e975825e1cb84ee0fe984201e8086163a2d643b41bf302811e02f882206f9842a348c122fb8bca2f1a93a0998696a67876e1f3a9820a782720b882e60bba80e0908e9a13a805202e8b6639ca4f258388321ac8d320a599f667899a6349a35906fe93a2088696302932e86887ce319a9821b08b9502fc0be23c886621c811e302882206f830d1acd6e65bb96ea5c196d50a5dfba31c86b102fcc0a02f87ba9ae80be1eea9b2304811e1918d72034d6e64fd96ea5b580d20a5464757d833654440bf0478c0a6108c0a047a9b2208960e1ad864623d80be24548f7304876e24288f659a93f628a96ed23dcc1234c9fba2168a5233e86b364797066434647a6c8c122f4811e30286b21db8a0a0cd966a4fd96ea5a196d61918e7e2dd8d1e3618aa2a2b41bf610980206f951259a93f65bb968669488f506fc2661db8d3206f8d32099876e1f39a52374992267d99e20a690fe2dd9029) (ReplayFast.packedGroup 6 0x19880cd0fde97a07742f70778c120bda25e03342f7077812a062836a55b91ca47188a25ff41df062868e2db83f6033836a0d786c607794fe06288a240e834236b8162069955a2c7a975077c78618a83f6033818a1a387b20d78b6e077826609ea532698a1f64d49645077c18a0d78bfa1ec810e2ea8b6e0bd82aa1f38c1643590ca07747cf2a681891ecc18a0da835e1c686c51e1c68e06283f6033836a0d786c61e196421c695551e1c68e91781891b1c12a06292a24a7956e596a33e91798210fdc68e209a02e062432f062a48e44c9aca0cb43a72098a210a3c7a2444412b0a380ce04a86c50a3c12a1a3818a0da835e0fd828e0e943f70fd8daa53f43f704aa4921a343a7924954d0a3c18a18a8bfa307412b062812a03383f60a38daa0da83a6553428f0fd828e04a80ce9c681890fdc62a0fd828e594812a033818a182cb6e2fc8065154c60a23597050fdc62a0fd8daa04a80ce0628efe0db94350fddaae20c90a236a812a033862a3ae8efe91381a606297ae2c997d90a4c0ce062836a0db93a90a3c12a033835e06241df58e8c1a594412b0a4855204a818a077835a50f41df0a4812a077828e55541df04a82920628bf207782666168ada606879e39ea625077c29204a981a077818a8c3a8de2b6429315481de06282921ee82aa2518baa3d182fa2b682660d6944e39e879e94042930fd8e7a15481de0628bf22bc8826219862a1d1a7820a4999a2b6a93e31147473ae8b6e2fc916645aa1f63eb90ca9f899da3b7428f0a385510fdc3f6154c1de21e812a590965215493da0628746434a1f61f3818a1ee82aa2ea82fa099a7e11d1c87a4f6818a2a7a73d154c62a3ae81de21e812a5908f4653f8d8609b41df0778e820cb90ce40485521e1862a8bf9e068fd8dae1d18dc2591a6865ee47471d1aa0606a96351e1c32e433901207787861ec832e43590ca43390120778e822098af218aa456781883258d999a2b68b2e59447cf0d994fd1ecc62a9eb832e43390120778e82781a3f61ec954a2208dc255647b3077832e43590ca87391a6062455304a818a154943e0d696429eb836655545530cb90ce40481de04a855259087878bf8629154e68618a9e065ed432f0628a9a9cf41df0779436062832e553a7ae21d432f077878650d42db43590ca4348fae433901292841df077812a5f5818a2dba606433901218a818a0cba3f62c597da36b85525eb41df39e97e504ac2da1ec818a2fca276433901242189822bc8c36209862a20b87ce215999a2b6885a8bf81de208a7ae220812a2b4955a2aa9441216c18a0b687b250d885a21dc35a58e485b0628bf289d90ce40487b20b6862a1f3885620b8342220816228f97d91f3c18a45287ce50da7ae0d9954d215c18a5eb94328bf96369eb8366552482f20c886e21aa4561f397ad0b6c62a20b8866209818a2fca27621586363c282da0fd48572158ada0628bf2361a799215c82e0628bf289d87b24338af23f5a2861a0a8b6404912a18a482f0628bf289d887a1ec90da4438aa62608af24f688222b68fd68a1868258d945e92e48234f6818a2fca27643590662a98b6e24d89a51f3d12a45296391ecc62a1ec818a2fca27643390121f397e6452a2fe5f1a68659447cf0628c363ba8f2a18a87b22fca276433901221e96520fd912a1ee88765f147b30628bf289d90d64328e7a2cd42db39e90ce43490d64048fae43282da1dba4251e1c36606246b34ce81890fde52606242db3aea3da7578de90a4d22a5f1428f0d48189065c812819418b1a5984a0628336593418b1e186b255887a21f3818a03282662e4828e0ae82da0fd97e1062c7861ac95620ae97e239f818a01c87b1062c2ba5f886b255887a21f38266062868e95d8629062c80a0ae97e24a1928a0a4944a1ac95621f390ea2e48fa2a2981960628832090863623a8f6203347cf1ac95621e182ba5f8a3b239f87b3a51868d1e1c62a68188321ac9562367a29e61446b30a4944a4a1928a1aca33e913a4926058162069868e60a8dba422872387d8bfd0e9cefe18a42930e995621c882911d0c7663ca47239eb86b35938336612429303386b20e995624288292194871a6149aae20c978a5f880ce1dc862a20495690e9c1e298f88260e9985221c834a27e964d0e9c1e298f984a39e862a61291d2448a1f60e986c7a5e868d1acc356593468f1a3983a1a5cc0e03a83191a3c68e03386b21a5868f1a3964a9eb955e3dd868e592886e0d0882696c887a437818a29e46b30da955d1a5c0ce413868e592a44e058928249fa33e06998122fda50a609468f60f86961a397de68fa2351a3ce6218a86b21a38832209a96e4518da2361a68e6fc46b31a5862a1a38e6221c8d86368a1111a5c32630d80ce076a83d1a3d91a61181da1a3885621697de5ef868a963936d1a3c1da6118b821a397de3aa86291a3d8460d4955e39e8b8230d8f461a38bf645686951a3c7ba1a34697611915e3ae86291a3d83e4a0927e1a5868e49f9282)))) (q (q (q (ReplayFast.packedGroup 6 0x1429a1d12ddece1459d1d017c05e1078ac1047c11e12d843229444b76dc841e799447b11e85127d0447b7a0851e70b43f70fd9e8270b854e7b043f70fd847a83843f71518542744438f7a8854273c42f726487ad05ae09677586de81140fb8ec8e61010df5a826852672c402705a80260109309019e73e87ea531012cce2964404305a802601091d61e882f630d838a0e59312984835248784b63cc931e937880a8df404305a80260bd8c9231b80423979aae20ca8e24bf931201284b64c7404b1d1a3d9010c16a009921e0bd81da13c40372fe8b8201940270bd835e0fd80fa20483920128026010839600d838e20185865fa920e20a8832225864e03392163628772411438f0bd836e0da816a0fd80fa2048bfa30d8c8a0e4804a00980420e38c7e00d8f3637d850249091fe46d92ce9138ffa193865a058935a20a8a8637280ce3628a39140c2f60fd80fa2048bfa140850e4838daa3f392a5143c64e211890218b40fb0bd80fa16e836e46d835e437924103ec16a0bd8c3616e8f360fd835e14388122fe804a009804200d836e46080fa2238fce48540fb16e8c8a0e4838a31b83961fd882a03e80ce366868636292060e79ec1143c89a6aba59e0da850d140cc920e28c6e0e5876e1e487965f086f639a8b0e46e91ed0fdc2f605a83f614045bb0e483963fc43f730d8c9232283920e28c7e31b839620183f63cd85ba9ca8df62118dc68139eca84686e22249c4a4ba45bb2269aae96791f60d991ad162c2aa1da450f0db9179140c35e48e43f70e4839620193990bdc3920e582f614383f6140880648b450330f93790fdc2f603a80ae143816a0e28396984850280a87ca02b858a0d383f5162c0ae31b833e46f8362460941a21745873b290e5143c16a1a59301140cc9231b8e6a2da86e50fdcc3e47b42f71a5816a4c0938a140938a0fd863605a93020bd93822048eba23890424048ef24de4503212883e48b8daa4b743f7077803a05a83f60e4838a3cc8555115c45677743f703a81dd0bdc7964de41df0e4838aa67a55a03340fb0e4838e03e416b20983920e587f605a81dd0a6e55a0cb416b0a680120cb8c920e28c6e0e588fa23c816a80a881a39a9382694920247d835248e429b324838a31b839607788f280a8e6a23ea619077c0120cb8c8a0e4838a31b8d9a4a6416b004832e0e4838a0e59e8280d9f6652786da14088f223b40fb9f081aa18940d3317a5f102fe88a033404700a839292d403f987818900ec82a033402b00f803a00a892646ea7aa0118f0e4c1404700a892646e803e4b5802a24991ba00f803a467403f00e802a05a892646ea76a9ea8b4aa47858500ee97a00ac69600f802a02f931500ac03e3cf8c6a3218d960fd802a463829a00f8c6a32193723658f3e011803a249862a19f82ad011d3920bd816a24b8c9619b91b216ea7fe1a3939d00ac04600a8dae0a680d22e0864e013c0fa6be404700a8dae0a680d22e0a6062a6864e436910e88c8e3a39b9262343933e9e3927900ac29a034803e76381de00a803b0db91b100ac16a00a804e011803a06981daa0643f73238e5a86a40d3164829a00f816a2498c8631a936a4e48b6e3658f3e8e4a606361864e43390da8529012443893618b9afa4cd939636b8aba6e880d10bdcbf22fe93710a6d386077c03e02fcc8e31a8e5a3218d963cfa1a900fc16a00f80be143a6862228d7d02fc03e46880be004832e3238c6a3968c86369a65102fd3860048d8a0cb403f02f8d8600f80123218c6a366802a32580461628f2a16e84fa0a6869a24183f500fc0123218c6a36680be00f8f2a361858900fc0123218c6a36680be3238c96361858a077892a4b68de600fa68e3c4829a24189f9077c0120118c8631a8d9a323816a01381de0a684fa37b932e45186d1077cad60048c8631a8d9a00a80be361858a2498c7a23e890607783be37e909a971a78e68182f5162cc8e31a91f102fc0be4dc80120cb8f2a19885891a3cd6e4cf462b3218c6a366816a249a4428528a9a24d862a85b46633218c6a366816a249a442852815a497893646c862b2ae933d02fd3722fc9656004832e02f91b2056858902fd39232585ba463a44218fa47a9818a9a4cf90da02f910e308458b0048c8631a8d9a3238e5a9109d0d161c50e16181da26745879d492350a4c292701450f4df833648c43f70ef81dd06ecb7e06e43a721ba5d50bde77a461934e470429b004832e00a8c6a8b28cb90a4d80e9919c91077c0ce321804604a97ce0a684f9062c50e16180cd04ac58a32880cf062832e033836e07782f604a94561c682910cbc2f6077812a062832e51583669eb956d0cbc3a60bdc1de06286b20bd835e0d680ce5139a521a383f60cb94350fdc1de04a818a0bd835a515835e03388722098eca1ff86b2694868e5138766451830e2598266251926a8ef42f759482f658e8e7e1df818a07793da60d86290bdc18a07793da0db80ce59486b2a5a868e2ac91dd077c1de924818a0bd83f6) (ReplayFast.packedGroup 6 0x565959e1e4cbf2466a73d1dec77a1e4a8262a098a2635482f684973269542235518221188ccee188450f125882d0c1c30614348930fa87964f242bf3db8f860af488f10f9675049c982049422f7a689926bf420b2c18e6107fc21205741f308281f26a741e707f81e5085cfb608b8215219c8664f5488b2a38a725ac488395aa19d219c2aa504484b2a4993920ec2aa9c84457115a05106bc1ae14647db2a698c11dac0ea58982aa5d946ff03a93f60aa94a11adc5de17683411a3d5a64ee836e5724657543836a5b546437d4a0861499ca510cd48a0db991d0aac0ea0d7868e62b876a0d7868e00e843222e80ea2028c3e5e6839e19599fa225a9ee0aa98ba1ad88421908dce1bf465700e835e03a868e30f979a19599f6202884a40242ab4518e920aa97e91a3c76a10c88ba03a87bea82835e10c876a22e80ea2028f325c28e62391879667d99fa677884a1a3a11e1b787da81447639fa876110cc43203a835e30f991d1dac0ea0d7834e30f95f5191e2ee332886110cc03a0d788ba1918c3e0c980ea10c99fa3bfa1b692499dd10cc8ba1918c3e1dc883a1c2832603aa1b686f843262e863a202900910cc0269248e6203a8ee6227a85681b827209e87c60b984311d7c10a10c464703a8356539a8da67d42ab0aa875e1da87be21941e75518fb60799c81166c7fa0c4454b191854a3898599010c73201044ff0718e95033c4fe288402b00a80cd17ec5fa033487f13f90a9004c012033487713f8a791e9c4fe1e9486713f8965003c4fe003485f13f97b1216c4fe2e748576ea80cd211dc1a033482f13f972520ac4fe5cb482313f9719201c4fe6c347fb13fa39d1f3c4fe8ae47c313f94810ebc4fe0eb447b11e80cd1eec4fe2e347b313fa5511b2c4fe1b2479f82c80cd1e6e9da033478713f9d591d9cbda033474713fa4111c1c4fe9a346f713fa5551b9c4fe35543c713f83c51b3c4fe8a046c713fa2dd1acc4fe86b457315c80cd0eac3aa03346ab13fa2c915bc56e033456715980cd156c55a033456315880cd0efc4fe0ef46a313f86a11a9c4fe1a9469f13f86a919fc67e03344fb13f84f9163c58e033457f15f80cd1a4c692033467719d80cd139c4e603344eb13a80cd1a6c42e414468f300884a342462b009832d17ac38617a462335d829900ac02a1b3461b00aa5fd17ec02a2eb453300a8621146c02a18644ef00a8a4512bc02a8a843cb00a83c911ec02a601443300aa49510bc02aa2943cf00aa26d0edc02a42943b300a8dd50cbc02a3f142fb00a96fd0bbc02a882429b00a8c99014c02a014428f4a5a5a214684ad05dce7a3ae881a0a3403f00f87c205d403f0a6803e0a0429b00f82c6004832e924829a05d876e1ee974a5d58b76206a95a3008cea455914e5d69aca42b90ca02b8af63a884ee24c8d0e346a73e5d18a6a55d429b004832e0be82ee03a8ba636c97fa888a98205d8d463528da224283b60a642ef00fa4929dd80120bb832d0bee7760cd42ef5e3877e5e7881a362870505dc8266948696a788e62004869a42a8da20cb8d8e8cb403f209803e0be8176242805505dc2fa0bb882600f868a10480120cb90aa0ec81760e787990bec4320be82ee209803e004832e11e842e24288fa908839e9248a360c686963688f2a3988bd23c8a32e47e85ba15383cd11ec412061c012061442f104842e11e83f61509b02788843a17e9e0110cc82600f8412004832e520a59a05d9b0e0fd41771048d463d18db2966899a00f801252082ee209868a0cb890a23e82f2501a1a22d58b5a10c8ca20f18b8e3d4960e05d8f2910cc0126c342fb0bb882600f8412004832e14c890a42a98ca0be851e1509e1a6bd9e5617e843277e4533004832e741854e150a1829879eb50bbc82639d801236882ed0f3c4366ff42fb1049cc27089ca6144841a0f385fa70f42ef00f823e5ea80120cb882600f823e18a838e1a28ca22e3853223e8232043841229f82ee2978a5a47e8f022d08b5e1d08d460be98ca1fea4ee388a32d0e3c38e1a7462b00f85d30049c4d14cc03e20980120cb862671383f50e3c38e151854e70743b3104811e23982c328a82c211384526dc42c38c89e6500fc826104801200fa866104803e004a2ba0b0403f1048012174803d0a6c29a79d85327ed429b0a6852a1519ffd0a6deb214e9e3100fc03e18a84120048e7643b83b2090403f104801200f829918ac41200490aa18a46633c492b518ac826004832e5f386270048da1174e9820ed42c35f3832d0a9c7761e798dd06fd25280a8b5a89985d2303a02a49482a604a87ea006a1a232081be18982c218a80123cd865b1cca0a518ac12a03397ce0f18341189d25209e82a506fc02a49482a604a801e80aa1a23b38b621fa8f2218980120098c823198f3e06f4627033812a90497cd16ec5461539c0d161e0c61bb9ea90a9d25280a825e0fe925280aa1a2a63802a009925280a825e0a980528cb812a13a9019143cf2654f9769140cf365f044f34be9a4e)) (q (ReplayFast.packedGroup 6 0x98190d243582da87d90ca52b8af610f893251d8e7e873a3562cc8ea63a7818650494961db82fd162e24e52843eb3cf83ea829905e5c544f309f8e61133d5d60d396c5121daa21479b1d118e09a1539cb110dc36e0da83010f3c4521089b150e9c3560db96250a9c2a61e387961dc97510a9c2a65da877e5d0438359d835a636437f7ad9e0210e9b010c7c31e2d1a31a1f5404b01294ad0c7c7c616287d509adaae17ca44d054c4361189add005c6423638d824969f5672a8382147813a81791620a28f1a81c89920168922329a09642d86f6104846676c9ef602780163f48152416826a2ef40170278ce60e083e20df870a13386c680986ba1af80150b5c34e061c31e4ed93ce4f282d64f4818645e9e3a0cf88b24ec83ce681878239f89862d88c02a7d82668f88ee50c7c0124f3881a0b593d2061888600493ce20993ca0c78d8a1db807266693a61218bb10b5c2d64ed80124f3881a0b593b600493ce36283a64ef93ca13c81862be8d3913cc1860b593b621a93ce01285990e9c3a6450901213c459b8df876e0c744f34f38eba8fc93c90e9cbb24f342d74f38302204908e45090129ed93b236a8d39061d3ce4eb81864f483a64ed83024f18c0e5de8dc618b916e4438d860b58e350e9c3a682793c510ccd9283843a700493ce20693ca06193d24eb93ce0e991424049e069e093b221e93a10e9e5924f3418706184324ed88260e9443306193ae22893ca4f388ba20488920cf93b21f2883681580ea00e93c618e8b823d84187061801278e93b5061d3ae18f843213c93b620993ce20684f206193b513cc8ba1a744334e893ae4f38eca78e93b621c93ca10c884e4eca3ae8b893c636b8b82013443321c93ce36283227f1431f244803e24343030c080364f243030c0978a0d780364fe4303012a2fa2618c3600d8efe10c41771e09705012c8260c0804a0c793b600e94aa05d94a50c7c302012836a0c7404b20284f2012859a4ff978a0a8948ea029c4a51b459b01284f20c08036166978a4fe459b0c0880a0128bfa3f38036522404b13c88260c0880a4f994aa5e29aae51d883201244f3209830220282aa52aa5924559aca0c088260aa94aa03a94a62e087da999431f4f383024f280364ed43030c0898603a94e620994a21bf8efe36a94850c0c0ea539a4924f1882652886fe36a948620f8d9e53842d729a8c49024cb562ce831e02483022f283122b88aeea6f4093174869613c8f3e0248ae225682d513cd2ee1e185710c7d2e2122856e2f285990a2c1b615b40930248ae2914409316e809201f86821ec847e69f868a68640932ce8b4e27b8cc2279828a16e8b522d58bca0c786821aa87ce20a8092880882613c882e1d8873113cc826995897e13c468b14f9a491a0cbca1e7828b2f88bde2b88aee2d38bca2ce80860a2868227b9376a6e46832bb8ae2021828a045896e1fc9a726868a1a69f45bb2f285ba458831916ec5ba0218b4e2ce89ee124aa1516ecb4e2ce85ba27b87c215ba44916ecbca458831d13fda3268d8be9138dfb21509e2d0fce56e74741f37d78b727ec4187015803f00f88fa24289061e4403f00f81f224184e23b280121ee8c2e0c892b23638e62238403fa738186119848e23e890a00486f6021803e1d5a292097947e06da5ee0a2403f00f88fa241801221d87f500fc8fa24184fe00f83f113fe2b207c88fa242890600486a6123830e13f83f209c86e63d085b50fcc30e0fc85b513fc7568a4947e0fcc08609783f90efca6a3a5a1ea67341f30ef88fa23d81f21a284fe0d043bf07c88f629a88fa3a241f31a588f61a0868a07c8a9a2a8942107cc9020ef88f623c868a23e890a24180120fc874216e8e0e36288060e7877607c85e279745bb16e9e5a7a29dfe1c98716201d61e64845bb24e854223a85b91c9c81a79e43f30fc8d8a61b43bf0ef872623e8906004880635a891d1c9c68a23c890a241801223b872523dc62623d491f35887fd217cd6a21844e324188fa28d43bf004890a1a083be241830e09f869623c885e1d0a956868a0290efc4e20ef82f123dc8f6240c682061c90606148f71a588f624185de178868a004838e8999a5923dc90604a48f31898906175895604a43bf33380860ef48ef20683f116ec5ba72848eb709841a71048e7742a0da1509eb9238debe743854283748c76999a161509a2d1fbc7ba1fb48b735a8cce21845bb16e9caa1509e59148c52274448771b98c66868439b7f0839a724486f00487860c343a796c887a004a25e21b83a632b887522adfce15f489f29b963107bc5aa07b46230e486211b2c6ca00e457f956857d0e5c73693c429b0e58e4e0a647931a59b21163d7ce16343ab2f48801088c026913a54a14641f322d81f278385467d541f3144852279641e70298045002c1e6002822207c9abd085c3aa16341e7079821514edcf214e9c81088c2225518009157c6f603e44fb15784f91dec80a1de80ea22787722de8a3256b879256c489f03a880a56495a2) (ReplayFast.packedGroup 6 0x6dd455f00e9fad155c03a830454700ea0d114ec03a732452f00e9e8114ac03a704452700e9e6d148c03a79a412b00e81290c6c03a0c6451f00ea0b9145c03a7ed450f00ea06113fc03a72f44fb00e9e7113cc03a6de44e300e9c7512dc03a6cb44a300e9d6511fc03a74b446b00e8801118c03a6d4445b00e9ccd115c03a832443300ea0e90e6c03a004839a105c03a21b439b1af8399100c03a1008b3e72f440315385390fddfee14d9cf107fc03a07f98710fcc03a1ff43af00e857d015c03a015415b00e92c9018c06200483f215383ae865406300484121248466122862611883f21539bc6852a1827cba1961bd9dda05686de018a04a1c286c50fccd8e74443ef73a851e7db430f00e830e0c68bca48243df00e83990f1c6be3cb431f1a5831d062c03a06243bf00ea8e50eec98235142bf0afa6590e7c03a163437318383b90c7c2f200ea0e10c5c03a52c430b01ca451033c03a033417f0cc817d0b6c03a7d2803a0b6852a14d9c1d0bfc03a0fd42f31af8f3d0b8c03a23742ab00e881a10c407300e80710a5c03a23185461539a0d0a3c03a80a428b00e831507ec37207e997107fc1fe7de854e71a41c300e81c107fc51e148415300e830d03ac15298e80ea2c49ae503ac452116407f027859631583dd010c13a07f403b03a858a00e807e0a3804233182fd010c04200e858a03a807e218828d010c07e16280ea00e8042105828e0c28d62359a2ee13f92fa1459a1d010c07e010803a03a858a7679d9a1459bf901fc04200e80ea162807e7679bfa1498322776407f01f803a16286f615ea1960a2858a747407f00e831e01f857a0a5407f010803a03a858a767971276940430b88e62010832200e4043099807e00e8826162804287b82a9010c03a099807e20980ea1628daa1f280410b8cc128e6407f00e80ea162807e3988ae230491ba2168b1a68986460a3407f03a858a7e0803a01f82f20bf9d1e1428526808a19633390790a2c28a03a858a15b85262869f6d03edb8e30e9ba101fc07e0b880fa1629cb203a9c2e1b69d1e727a5de0a3803903ec2e20e7858a03e9d1d0c7c0ea162831d0e7c0ea16282e60e787d600488fe14385550e7c0ea16284a2125831f15580390b8c2e200e42ff03a858a0bf42e3162807e03a828e10584e20b885167b342e303a858a7e0407f458807e00e847e0a542df1258bd50a5c0ea16285d280582de72440eb03a8039083c136052416b11aa1868608e12802414b01a888103ac82603a8d6a1b2814903ac16a0b8820e0a5882603a86b60c784f20aa9716362868618e431f0b887e21c542e316287de0838296178a1e617788261f880ea06d90b61bd848e1a1848a44f83be8ec82f21dea8590a5c2961ec801e13e42971f987ba1628e6230492b21008725083c16a157858a1d8858105ac826052c14a15987e222d820e0b8829621f82f212381690a5c14a1f8820e1f7858a0a5a2b21d586590b8c20e052856622d82e20a5856606d87e21f7858a8ac87561cca8590b8c02605285661ac820e1f9858a0a58092458a2b20f18916a14832e6a386fd0a5c14a15988b61628295083c14a15988b6162820e1958297174a021083c14a15988b61629d1e052856614387e21f7858a16ea0228ac848a0c7414b00e858a052843e1f8845609997c236a82961ef82e69249bce7479ece083839e21982820768ae50a5c14a1f8858a1158daa0c29a8e5f080ea1f597167479ece6a2852e4f08686808414b1f787e216297c21f284566ab82e20b987c60fc803a6a29a8e1f980260c2a2e609e82724f0814a1d78052747a18a6f38296a8983ee083a69612da7727da43f3162803a1f184a60fca02111ac46a8058e0a389a01d1dadfb26919fbd003c48a0034763331885d0e6c5d20e64743181a6cd18ec58a18e9ec11c9c03a1629a3668c93c20a347171628d8e31346ff052a2e51b9e14a389a13d060c6be3cc417f05f800606046bf162862600f858e1af80121fe858a0c346bf16286be01c8fd51afc58a00f86969ad43bb35d83b91aecf1237f46ab7cf851e72042ab03aa7260aa83a30e896e90f6cbc62f283d91a9c3660db952d054e63a11381511a2c36e5ba412f782812d1a0ca9a212465712287f915dc5d659f406301889920f8c09e15d83e1190c6565a7463b0e7876a20ea71e586462f18b8e223859eb918bdea23829ea5166c8ae430458b209897d14fc39691941ff01681fd05ac16a162853e1669fa1162c58a6fd45f363e864e4b1865e1e698be17c95860c383b69be45f3193865e1e6836a62f45d354d85ba1579d1d16ec53e157a195166dda21b79f89162dc9a1b79cad138c8ca1b244b70aa80490f2c3ca9ee43eb0018bc10bfc4b67e042db1389c81012c69652982da39894a252a8b8201291ba24c8a9a98190d241d8fae66f404b3048f3e52894aa06182fe0fa947610f804a0c543eb39f878a2a6926d0bfc28609d9716418804a0fe42db0b68986a3883e90b6cf3e52894aa2fe8b821628266))) (q (q (ReplayFast.packedGroup 6 0x7ec1fa46b88e251b88de53d886222d94e62bf94ce040a44e06c832e05448e342881fb1a581f9237c862232c77613c48c725a80351ddc8c6061836a1a58c3e1dd93f5231e49222d871a398876620482f210c48bb1a5948521acba200d42d722d82d513cc69613c94e221aa1c20da871a06144f3538886a53c843653b441b81e841a7c643db6bc84f21b89b49004c0120f646a700486a5190c012190412f004812d0a9c0120a94617004861522dc01234b43830048381012c012012488f004888d0c1c0120c14503004850122bc0123fd48ab0048f71227c01278548930049879222c0123124887004a2c10acc0120ac4883004a84521fc01299e487b004976521dc0124c8487300493191a8c0121a846af00486ad1a7c0121a7486f00498e121ac01252948670049475218c01252a485f0049951216c012652484f0049959212c01256a4847004969920ec0126344837004996920bc012635482b004995d209c01265848230049971205c012659480b0049979201c012586480300497611ffc0125db47fb00497711fdc01256d47f300495b91f9c01256c47e300495891f7c01256f47d700487d51f6c01266047d3004a1b51f3c01262247cb00497291f1c01262047c300498611efc01255c47bb00498851edc0125a947b300496a11e7c0125a7479b004965d1e4c0125aa478b00496ad1e1c012540477f00487d11dcc01265f472f004996d1c7c012623468f00499751a0c012636460b00487c917fc72e9bc44cf747854e86541fb00481f9053c05213a814d043c10e00d43df2dba3cd0a4c89e3b18e0a61341db27a803505dc0123cf815b0a483de9958159045c11600d40e33a386b5033c01237f8ae9030e48200d40af0628be60eb403703080361a5879900dc69600480ce02b80362289aae1a340af033803603880c24fa950602b81d9033c03603380be05d80e203082ce598864e20d96c21dc9249033c0ce03080e25b083cb36288160c8831d033c0ce00d417703880360f2967a05d82cf55f8eca22886c6a46a7b216541770f2947a1a582cd038c0c20d7803605d80ae03083260d380e100dc71e00d80c217f80364d080c218296c605483b61e143cb36a80c20f28036133879e05d44cf00480c20f2803634b8daa13342cf0b38175154c0123cd80550f2c0c20f28c3e0cf855254186821c7c69605d455302b87890f2c3ca0cf96bd0f2c3ca02b85510f2c79203040371a580c205d80360f2455315495cd1a0c36a030460b0d780c1154c34e03042cf0db80c1076c36e05d40c3004869605d993e03096960d681da52540c300480c201c9935030c01264f82ce6518e7a1a58176182855203095a5182c0121a58681154c0121a581762fc8b8230590d65e290ca30698cd0b3c0121a581760b394960d9871a56942cf00486961a0833e004807264d993e6338e7e1a581768ef87b6099876e0b3871e91695a50f2c35e1df96bd00dc1760db803610d94bd00dc1760d7860a15492260a8a91e0f280362bf9899182c1760da8072571860a574479f0d796c51e6c36a05d47930d78175154c5525b0477f0db836a36a94ba57398f64898ffa3a0989639983c905dc01264e81761df96b905dc77605d478b004aa0905dc17636a98f105dc01266a993a20f99a666a81761e299a105dc012668993a66987925ae978a9249aae63c871a665883205d4793004993a1dfcc3e66840371a580365ae8bfa1df967a1e08e7e222912d1dfc01200d86965ae8552a8296c5154c60a5ad836a924950500dc6960f2877e154803666a878a20c883e5e098f11e2cd9e57240371df83ca1a5855200d87870da95d5154d78a6ab8832924855263c999605dc17666a45536ab8832924855239f878245f455363f855263b477f1a587751dec0123cf80551ddc01246a43cb0f2869666243cb004999264c83ca5ac998e01c8daa66198ea1e0876b0efa5750f2c0120d7993106bc3ca06b46bf1af9ecd102c72e8a384091d9e84253946f31bca0a51d8c6ca07083ad0f0c1c20f046bf1be9ddd189c012617450f00487c5100d75610086965d3440300497421f1881210082a69248e62143440300497420da95290fdc4020fd831d136cbd20c6441700497150e6c0129bd4063004a72500fe21204a40131af803e00486260bf403f0e6803e00484da01581b610580611d7c3aa0c6403b00e87691d5c03a82a45f300e85f1065c03a06541f300e81f11ccc03a239421700e82151c9c03a39d43ab00e83a916dc03a16d471700e88450e3c03a0e341bf00e81bd161c03a16141df00e81dd1bfc03a899402b00e802917ec03a17e44f700e84f5173c03a173429300e82911b7c03a64546db00e88211b2c03a22a46c700e970d1adc03a26e46b300e8ef51a1c03a563465b00e90e5195c03a7e4464700e876518ec03a5f445d300ea5d516ec03a937459700e8fe50fec03a0fe42ef00e82ed163c03a70d458b00e9de9160c03a831457f00e9cb515ec03a72e456f00ea0b5159c03a) (ReplayFast.packedGroup 6 0x783f9046c11e1a585d62a884b268182b66ab811a1a5811e0bc8df112cc4b20eb8086681825a6ab83f912cda060ad82ba0969aae0478342050804608281d20218436177801a18284b1046c07a046848e19d838f0c8838d147c03a1478e1a15540b302c84d50dac36a01446933f282251a3dbbe3889bb11a2c1862ab85da07f468733f818519fc112012467b17d8661196cc0e21a8c41190c25e0b983f9102cc66317840918acc0e0bf43132f38311189c34a15443b30ec8a55185c08214b41030408629171c8c629641e307885c5176c1e2276411b0788119175c1e22b341cf07881cd074c1e20744577078934915bc1e21ab4253078869d012c25201242470918049140c50201241130448049043c10e012456719f8049154cabe012423b08e804908dc236012423f08f8049041c10601241ab06a804910ec69201240f303c8049067c19e0124193064804908cc232012411f047804910acc0690742430908565005c01606240ef30b80ed036c0da11843ef0fb856d01fc42a01f43e310e83e1121c486070453f1b5831d142c8b64d8443717584350f7cbf20f740431428041003c00e15640fb10f80f914dc982253452f260895100dc9f200d45172788035143c9c200d45072718035140caba00d44ef2728035133c9b200d444326a8035044c11200d44272528035106c9d600d440327780350f0c9be00d43b727380350e2cb9a00d437f00984ed07fc1fe6eb41cb0df867a11481c90cecd1236f8e310bfc03688a80490b5c61a0ce410b042804900fd2f600f42cf8818289002c00a092c24a01242971cda891093c41a7a741f307c86aa14d850671741d727a803609382960759b350a5c98a2659b31093c9ea00d9fea6ce898e7f54223190887e579834e20a41ff858899284b41a78609bc6264a149024c0920a541a32ad8035053dc226f493666ff411f0b390de1a5811e0c68c1206981a23988dfe06088ae866411f0c68c120548222136865a0d088320ce82ba913a7ba1a581820688152099831a3048bee1bf90ea07882fe053842601e808a29a8226215850e0ff877e260811e20083c21ff41a30c68c121a586fe068a91e069a91a2d782ba0a88a6606081fe4ad8f6699c824e0b582fe04a86921fa8e6a1df85010b5c1a2069831a3048152088c086088424f00682260b884961c241ff1838dde55480ad068c2d696781a21a58182093867e176832207f424f1a5824e00642d70e284020948daa1a581820b582e10e2c6960548182110a9a20e2855a1bd84ce1de438b054831a304838a0eda7fa1d744431a581820bf869237f81521368daa19683b6154877e189a0a220498a9109e7ba61a814d100c31a304869605484da1bf90ea078840200d8182109823e08e833a9eea3aa913865a11082fe0538692022850f1df8036971a2da04786267589b727999c1681d42ff0c882fd110c086914814e97184921a84427054840200d801a0448426021869606082e207793760ed831a304a7fa37f875e9958169109c01a43a839e1c2a5e63c78daa10344031a5a6d50f0c03694b891a427a1f640490d2305868e91586810e6c39a0d586890e9c6be10c432b0d988490c3cbaa00d42d7143810a182402b1a180290a9ccf633b8a610a3c87e1e742436aa854e6e4420b054807a0fe41d77f489927fa41c31a58779061c9ee00d417712d82d6145401704a848a00540ef1fb86d9006c762054801a01e869607786fe0bc8176061827209f81e6398a50601280ee0534187061830601c8e45066c39e3318709061c01a02ec7261f5401b0068186089815209c827a1d8804602e831a2f1830e14f83a616d41871f58019051c186018401b1d8801a0c687ea3048e6205183c20a341470c68c1200687621fa82261a5815209981de06681c21b18896051842661084020a0835e5359621070c1820b8419b3988142099819a10980b6051832e2258306060a0a5066c8321ff887a200832a5358cde10088961fe401b006822606680b60a990b20c1419b0898762050801a07781520cb8305006c01a1958226077815201c81c2066832e05086c9070cfa6012825229a869605482660708e626db9fa2798844221e88028ef8329066c1520fe825e16d401b054801a00c83fa3e9804a089819a02d802e0068656077815213b820a7be9fa2075a06e16987c9089c24208944f314b88da78f443715d8602089c226012441733984228af43a71cf850d0e8cd861fc43031a9887a0d895390b5c99215741fb0e98615061c3a20d395fa0d783a1012c04a0b182d61a58415012c04a0b581fa13c830210d81850c0c3020d7940113cc4f21dd80491c2c39ea7283ad10dc4f20b588b61d640ff03f80350b5c2d6012436b2bb85310b5c8ca0b581fa10d836a061a49226182a21c284f21e0a51695d999e099888200d44370b581fa10d883e1c6a4920618d9e13c471b3bf898510dc69653a42d707e8daa21982d60da8436061871a52442d736a88b907ec1fa21893fe0b58765)) (q (ReplayFast.packedGroup 6 0x2ab821e15b822a0819ce27449ab26f9808203f84ce0ed8142135802e0a59a0619e80e900cc23a007855a0168e2200c9ce27a58caa02382321ba9d6e7c581361088149023ce2229a8d0e0e69b9100cc01e10e823a156805a3888032709808e6ac8cd6025809e1d09c41023c01e156823a01685e229a808208c831a1bf8c12380852e17180d100cc01e10e823a156805a1789702388831e02381360248caa11d814a348842211386e203b86ea13383b60439a3a7bd80327b940ef11383ce6d985fe6d34093054801e1568e228819ebd023c01e1568e2202382627b0408f007843a08e855a0168e220c78caa1be808e08c861e0f3814a05480068818cd66f0408f748a206762405b3858e2229aa14218b831e1be9dd2881a18d007c37e3858e220da8e22385823a0df801e01687061cc81b6850401f00787461cc808e850405b0df823a3858e2234380921cc9d868509d0a0f48cda1b38466122868e15a9f2682487ae01685ca0f8a10e1c487ea81040930df8e220c7809208e8a6a34385e235d86a21e980ee0e59ce21509e9612382420e6c99607643971a88a6a091811230486150dfc23a38b8e2229a85ee7f687060e79c86336808e1b3800a087856a044436b094821e1789d0908ec23a29a898a3888a12744865a0bc423b38b8e160c885622849c8a0c88562343893229a898a38ba5e613992f6231823a0bc8a1272443073328d95000c00215b9b350a8c8c617541030a8a486040430301e81510b6c04a04281450b5c81a0c742cf19f80190b0c29a1ec42bb067842d070c80e070429b0cd872d07cc1f20b6a6560fd42970da84d50a2c586794427f0d683661e142631a582f108ec86a14542031bc843107ec49e12a839d07ac1fa75481ea72441fb08682026fb41f733c84d1072c9926ad41bf0e688b603641b384d9fde38ba125031c9760678a5902cc02610b405f15884360be40330a58609004c696004402f12b80b1004c07200c8c660c682ba004802e0c284620e7856e109812a11085062f28bd2054805e06c85b609785fa031a1a106cc30a118812a39887ea06c405f0ae80121758c2a398805e00b850e14183c20c2814213580b62c084be0e581b30c28555021c72a868405f00485d600c82ba31b84260178b562bb82d5017c2f20ae84263348506118802e004850e11083c20c2805e0219b8e4ad40870c282ba0f08506110850e004802e11882f233484260178c6e60b8519017cc6e3198a4e18681b205a853215b805e0e9a1a216e405f02184be1d4874a01740871cd873e017c0460984033951815100bc4e60c2802e01783ae17d801206f82ba14181f500bc02e004808619d81ca00c81f9072c2ba110801202185d62998bce00b867608e81ca0b3829908ec23a18c82ba004808600b86761438cca334a24206088b207e423b0ae8086017850e179823a33282f2842a11a382a11508ec2ba110801202185d6299802e19d81ca9248301072cbce9518289021c30a0eb405f20c83f22f885d2191830aa75812900bc02e054403307185d500bc02e10482ba14385060c282f21f582c100bc27e00b84120ae850e141830a881a5460bc82c210285b900bc2ba14385060c282f207240130ae850214183c20c2811e054808a881805e004843a1a483ad004c01a159801200ba47e0c182f2829402f05483fe00b80320df83f9004c0120c6405f0ae81521438442141830a0be843a08e82f2118812a121846a0c1a09a0219e660179efd121c392a1484ea0cb446b0ae850e0c285060be843a1f54463054808a3328e020c642fb12e80190aec152022831a0adcc1214b429ba388301096c30a0e740a705080a6074403b147803a38b8e1e15141bf29385d5036c74e036413f1b4846904cc18a050800903ac2fa0f140db1fc834a1e4408702181326ca408703a80866c7846215685626d9813e3e389ae03687ea6d588c2361881d04fdaa20219b1e03a855a6b9806a1589b6605781366b08a1608e9b5d04cce123899b6a0969b6103adaa20219b1e11885421539ae69959b65021c4ca12184ca03a80860eb818a333a67103ac0ea10e84ca04a815242e9b6d03ac43a0218d5e15c9aa26b9813a01a815e3e2a27e6db8cc69909b628f080ea34081bd021db6a0219b5e04c8e0e3859b666d885720a641330219b5e6da8e1e6ca40876da80866ca84ca6a883ae04e85a23fba29a057806e6d681323869b61021db6a132823a6b080866a8813e3fba29a057806a01b9ae66d6857204c9b663829b610a6c29a1189ae614484ca0ad9aa204a813a32d815e43c8f829319b090adc4ca0eb429b6b9806a6a8425b6ca9aa20829b660e7825a38a9b5d096c1322869b59082ccb699c41bf6db829a036411b01b8f49021dac26c790326da40470d084b21a5811a68182b60ae825a6ab811e01181c613685b6082808a021859693b82f23198b5e2d2868aa63870a15b84a606f45570bc85b912cda060ae86390d1c346060411b68182b60969aae047811a0d081d2) (ReplayFast.packedGroup 6 0x1bc2e61f5406b062839e0c282ae497806a1b9a14a384a14e26d817a089406b0e7830a49782ae06281de01a9d123898e127419d1a3308cee01b9c96140406f33b8d76257860e376406b0068a1a056839e0c2925e1d582ae06280760b2806e126a09a234806901bc39e0c2925e01b807729a802e12582e101bca1a8608ca605a815a0e7841201b830a49787560ab818a0b281a6140a2167cb84c21eb8ce60f880e61db864e3db8f7e40b905a431807634a876a207407705680120b2839e0628bbe860801a01accc2126847214f9f2e16ba1968648e4e188405300b824a73e81f27fe805201a83ae0018d6a8b5a16101adbae0c2a6567dd813a0108f8a3e08fda8ad807e1689f1e85c968207f81d9014c39e00cc30a497402f00c805285b8d8e00b845610e815201e806a1569eae1b886de190a03d01ac12a42ea175014c03273e8322014856215c82327dd9eae75f813a01a815e3e0a2b640ca17685c8cc699c4053006832200c843a00b4033047823e08d801a0548412044810a04182661a5831a0ad8c1200c805201d89360a340770f78221014c0ca20a8f9224d91968ff80067f99d720fb8a028b39f6d00cc3a22278352361882100bdcfa00b839e85b830a286a12d00bda7a04782ce1bf801a136918a042810616f92b200ca12d007c162001832215881e9001c3220078006386802e32a8446014820e139808e0249cfa746801273a837a3ef8fc20e18ffe4d980767119cde8858ade3408896140a8d60724093014802e0018322995856206680960268012024409b0078322158a656001802e014819a32a84460839cf5025c32232a84460838e1a74540930c88562995819a02384e600b8caa0018446014820e35a8092739837a3ef8fc20e18ffe4d980760279c39024c322158a656066808e00b8caa0018446014820e2b78f127398caa111820e0de8fc23ff8076736408f0c8802e32a800611180520838e1a007853a13f845a004857a0de8fbe0e18f964d9858e8858ade28b8f1215f85b205f407722f85b219c40530238322158807600b801a04180f208da6560e484ea014809206684a1024c19a1be86e2749825e755408f0c8856208983221588d0e0068322995856212e843602d84c6050a5e6103873a11e85b501dcd6a343808e01d8322158a65600780920668d060f6409335a8305023c32299585620078092041808e079802e0c8a656158801e025819a16040970c8a65615886fa1b8819a80e825e771408f0669d7900bc02e0238112024c3221588019023cd6a00b83060018e1a0c8a656007808e7a99c1e7a4809677d809a0249d39026c01e995808e001802e3489eae3869ea60259df635a83067a48322707806e13e8612236809a1699e86027c66236540979958322158819a02a87421208289023c00638683229958562023819a7b1408f00b82363488d6a0c180069958322025808e1499df274d88da16a8f4e4d9408f3488096023802e08d8d1a001809e20c88ce0cc83421ed409f02380060c8a656158809e23684f2148852a162860e1ae8a2e07b409f023802e08d80060c8a656343809e6ff94b6053409f023800699583220468f8a8a68fda40193663d69e0277b859202786b9023e6560c8802e08d8006750847e6f49d2a236806e02685a60239d32027c552221409b19c90023ff8fda3e193269af409700b8322158801a03c810a08d8d1a8858ade181855216687d100bc00638683229958562343802e025801208b822692982f9025c02e9958d6a0079af226483067a4402f35a8d0e00b80770c181d900bc0060c8a6561588d0e0048502016802e8859b0601d9aba6bb9a966b7809301b906e3d24077343870201d9d426f49d2a02382f674d408f16485a61ae9d3101dd2e63da8f6e0e18f863d2814d00bce1a7a69afe74f9c2a01b845e0f540070c8a656158801e343800678b801278a802e6b889921408226016c3229958562024402f0c88562001a6560079e2e0049e2a68a802e006810a04784da1bf86964ac803324d822100bc11200640070c88006158801e720802e6a782366f5801271f8076138801a00c848270c80a210585ca71e87ea1b89c6d00cc4e21bb9c7100bc32215880060079c820049c7e26484521408bc2027809a70c808e6f540070c88d6a1588d0e00c80060c181d5001c03232aa6560c885623438012016800632a8d0e11d814a43ba6a21be86e26b59b266d0825e17040070c8856200c801204d8096001802d025e6560c8856234384121148d2243b9abe14086029bb8daa3f2400704d80063438322158a65600c8096264819a6d040970c8a65615885022f09abe024c01a12e808f0478fc9016c5ce12d817615783ea05240330c8a656158819a32a8322158803204d814a1048d22113810e1f59fa100cc01e0c88562753832215882367fd401f38b823a00783221588d6a995830678a802f15786e27f8a5de7e1401f38b823a388801e0969fd9007c01e08e8e220e4855a01685e235d8032))))) (q (q (q (ReplayFast.packedGroup 6 0x2bcb4e49940ab0d5801d010c04272040a383ba0f62869cd1027c34e007409b235801d01dc01e0db8075025c8c2007402f00b85da00940770d5836254440530db801d013c322094a9c5010e89e7fb401f013801e7cd80420078326008c0220514043007832622d8041013c09630d801e0c988b622a834a0078c360c988b622a804e18a85521c3880a014815230d801e0c988b622a8a9236182664658bba09b401f1a580221e4802200782f241887d9013c696013811e010404f00888222a880222fd8076013836602687f2202a44e04892c205887ce4339086a17409b008801e1f6404f2fd8aa2013827e0e0835a1ed92c292490d6063879d01dcaa22fd885e4b090d6432804e20e832a9248c1a216404f013801e01d884e0cf884501dc02229d8792047833e22985d622b80cd018c3be0a4404f0c9804100bc5da0a840270c3811600b401f00788b60118026428812d007c01e1fc80471a58021009c026047869601040270098a92007804622d87f21ef83a23ae8dc61948e3602691023a090121f89a0a36a8785009c0760188026011c04e01180225e2812d01dc11e18a8041018c01e01888b61fc87be05b8849018ceea0608061011c04e011807620840472fd80461f3886e3a088520a7a4922db8815011cbf63618eba01187c24ca8e828bfa3d64788799026ca0a8f4404f00787f21ef87e6011cdc619482ea01391022c890128fd40032a8841219a8576000402f00d8012061401f1a5801e36a801e011802e007811e0d980771a087c6194981d018caa23ba85d62248dfe85c40472268046054402f007811e0d98821007ceea00783c600b8043008812d00bcc0e0aca61a8cc879e2928869007c0760078096303862a00b80620108845018ceb218a402f0b180d9007c0760b18eea2a4802e02681829b580626eb82d2007a081026c0763ba8a9220283c62178d86054a61a27f8266465882500bca9201d8eea0f1809646281e200b407701d87b5025c02220240770b187d23ba8c0e1898889014c8260ac879d009c1a21964023008801e0bc8d8601482c21cb811e2a880268268076a6540270b0811e1cb82f20098076a66a17617587a208081021f9407792487a21f940270c882c20478c320bca0820048096304807600940970bca99a829405300780520bc879606540530bc801e0b8802201496e6047836257d826a62e816e67180670408151014c2f20a683ca0d582e230f843a0a0878e06540233018a9a02592c243590ca2e0805200882f20d480668c5a9021f8a49220b406710f8c062a692c243590ca4348fae43390122e08066928883692487dd025c0520088a9a0bc835a00b80220c9801e1f4a4320198825014c35e008c01e0bc805200880960478c062a692c24348fae3618ed63ad90ce4048b8243590ca928a4761c5a1c61c79ba20389b8e03e843e22886b637883e67c78a061f040973018a9a00892c243590ca4348fae43390122e08052025a4760db8c061e680be9288789025cc062a680224b090ce40480520bc80961e6809a0c882a9026c4e602f856602b878aa4c84f5025cc062a68096008c09a01480a20db8a9a3018d861ee802202e90d23eb87163ad8ed5014ca9a0bc805202780a20db80aa02ec1669cf87f6924882502ac36e1948a9a36190da4438e360ba8dae6e88771028c36e1ed409f014809b04787d2047a49201996d9014cd862a68c064b090da44380a20ce90d20bc805204786528f487aa0baa47a36b8db63459ba20db8fae41d8c06361887621c809a10a99be3b581563af8c5a41592f2250409b21c88763eb90763018d8691d99be3b5a0228658ebe15c8c5a1679ecd014ca9a30192c2436910e43582f201482ea0db878a4328b8202740530268a9a30192c243590ca2e082f20148dae473878a027e90222340530bc8a9a3618c064b090da44380a20278051028c64a3478e3d027c32218fa16e864a47a372850221140532018a9a00b8c064b090da4438d8610e805201a809e29280f69b5879e3718c2a2b88c12740878a2d18a41027d0d241d90ce421850221189fe372a85e28982be6f2409b3018a9a025d2c239290d1017c39e01783ad007c26200740673618a9a9cf806643482664d1408b022852d010c34a0bf401f361801e008c3220b5401f361807e007a196a63856205480860c6401f361807e8658042008807e0eb801e001a189007c07e008a022007809638ba175025dd06087a161007c07e008a022007821a741401f01083ae01fa0229798e1a0259d1a00783e66fb409701f821a8084043008807e862807e36180960268cce9958be699c82de353a0223869d1a7df9bca04e80423e0a2b6137409b7478096808809e1258099027dd1e80880ba026dbce0848069025c572865402797ba78a1768389008cd8601fa19610ca5e6a63a2d632d8d6a35880260bb83f21caa1a21b486be008849a1b0409306c8e1a848408717480860ea408f14080c101fc1523988b0a0c64077331a99a2b8a2f1) (ReplayFast.packedGroup 5 0x58b88861258655001c00a00d811e003801600a807214d806e00e819a001403b0308a9207ca65600e9ff27209fd27cf893e24d813a588815e11b8f8217a9ed900ec01e236803901bc01e2a4803609281d606a864e7ea809100ac00e005a671001c00a2a4800e0eb8006857401733380c9002c00e005806e99c8a9200381f201b8cee0ee8016062839e07e806a08583720028132067802901bc00e01b8073077a3b209d828676d81920ae406f007806e193800e1a58016047803672580ce25c81aa295966a59992120c4406f00386962a480160779ffa0609c9631d89721bf83b1005ccb6330839d003ca92005801e00381c210e400f011800e04780361bf80c644d806e0c8857258b8a92348844a09387260c0812501bc00e1bf80c644d8a9201b8d228559cee286a1220c2844a09380821c9812501bc046047803658b400f00386fe297400f02b8a9200d8c2a08c81aa064819e1bf8a5625c806e00380170ee843a124838d003c01e2a482320c588d601c843a0058d8e0e3800e81f40730118152047923a58b832e037951901bc0462a4811e0c8857210e840601b844a58b406f2d78b4232d81f500dc0aa02e803601b832210ea64201c406f011803634380ba18d80aa0c9808a2a4807236b8e3a4459aca06e8336023938201b80a3064819e054832e051408f011801e22d80d901bc04600780aa02e803601b80720228d0e18d8a9236b8e3a4459aca06e81822218dee62f884283d8d8e10e80a232f80bd01cc08a0078a920d3835e00d8d0e02a832605486fe09980c62958a5e2d08962064a362142804601c8c0e57e40733108072088408b02a862a0bc806f02a806e2a4803602286fe082808d022c01e07080aa01b8a9203a803602e843a09181524978256064819e32f84ee881a54604a83921a6406f00d80ba02a9cfa022a12e497832215c856232d843a7ab9f7643c8cb204e9f1e052841e1ac86de0f6806e772408b00d8cbe27480aa0918152064819e02ca54500dc01e022803503bc0462b1403701180aa0c9862a23180ea00d830e05140eb02e80aa08c80e71bf85c5022c0460228c3622d8336036408b00780ba02a835e0d380462a495fa92499e224d80e210e81525e7808a348a121038c1c200740df2a48d220379b9d036c34e58040cf0a99c95032c0460078a920e783ae35a80060c8870a8b58c9e0309e9e7fa9cee08385f206a9d75030c01e2a486663489fe902fc2a613440bb01180aa0c9801a1a582d9)) (q (ReplayFast.packedGroup 4 0x16c12a0218c66961404ba638562a55808682940430478021006c016016811e008804a0108016016818a006a98e0b3823613681520c38faa09c813d016c026016404b0068226044811600340430058026012a6560c280420bc8069010c0b21758041012c04a0e7405b02c85d6013c2f27fe404b05081de038801635aa2d6054801a012811203f80a601e81ae073404b05082fa017805a02d81d1009ca9a29d8045002c11e2a8832202b8d8e1759fee0128009005c006140801606880260138346019401f395801d02cc66e00740af197801d011c04667240ab01199e1028c0465e740930119601023c04657e408b0d7801d020c04662f407301196dd00ec0465ba403701196f100bc0465b440270058026071a44e00e4027001803614081a2009800e00b8019009c00600d850206888c615b8026003406f8459cde286a0f1019c3223639015012c26a003403b00181a2003850100dc00614081a2100841a005800e04097ed005c04600181be14040070018016019802b01181bd005c0061a5800f00780460db8375002c01e2a8866e0c88d8e0949fed001c046001862a047803648e80a20398007003804a00380360478696001806a0e7800a15280c20078046) (ReplayFast.packedGroup 3 0x22d85da0018052011806202a401700580ee0228016006c03a2fd801289d90d2008a4921c88071005c02a006801600b855200140170068016004401b22d8c360cd809e02440170078035004c6960bc801600485d6006802600c803e1aca1768819dc900fc01600485d6009803e896a17500fc01600485d64974033a688031004c0e2006843a1598152010830e043a49209e803e0bc801100fc016034a54699c86c204a803e2578685004c0e2054804209ea4920058026012a3eaa12801205c404b0108056038a492054801a10e8096026831a012806ea16807e016855a1fa85b9))) (q (ReplayFast.packedGroup 1 0xb1807600280d600080b20038a9202080a219d804d005c016023801e03b4017014811e0228019003c0161a5801e003811d007c11e004a492) (ReplayFast.packedGroup 0 0x1a580160b18042005836600485da0018016))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z583:=zu 11 0 [15,3,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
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
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1898:=zu 36 0 [37,44,52] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2331:=zu 45 0 [44,47,37] (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2337:=zu 45 0 [44,37,61] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  intro h16 h26 h38 h56 h58 h64 h70 h78 h90 h93 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u102 := (R u38 (m.sepC 37 (by decide)) 38)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32871 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 23 2 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z984,(zp true [7,14,62] [] 0 0 (by decide)),Z984,Z984⟩,⟨(R u93 (R Z1517 u77 77) 93),(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z178,(zb 55 0 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),Z178⟩,⟨Z1096,(zp true [11,14,31] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1664,(zp true [26,38,41] [] 0 0 (by decide)),Z1664,Z1664⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [5,51,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u16 Z361 16),(zp true [11,62] [32] 0 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1186,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1186,Z1186⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R Z2838 u120 120),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z616 u80 80),(zp true [31,47] [16] 1 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u26 Z1330 26) u58 58),(zp true [19,21,26] [] 0 0 (by decide)),(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2196,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2196,Z2196⟩,⟨Z3239,(zp false [18,29,51] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 0 (by decide)),(zp false [24,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1001,(zp true [7,21,38] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1580,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1580,Z1580⟩,⟨(R Z2483 u80 80),(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 61 0 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1112,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1112,Z1112⟩,⟨Z1755,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨(R Z2678 u124 124),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zp true [14,62] [16] 1 0 (by decide)),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1206,(zp true [14,21,35] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2025,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2025,Z2025⟩,⟨Z2893,(zp false [17,24,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(zp true [35,62] [16] 1 0 (by decide)),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1394,(zp true [19,26,31] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,23,57] [] 0 0 (by decide)) u58 58),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3318,(zp false [20,23,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 37 4 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.1.1⟩,⟨Z1023,(zp true [7,26,41] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1606,(zp true [22,31,47] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z325,(zp true [7,14] [16] 1 0 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z325⟩,⟨(R Z1144 u70 70),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1837,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z1837,Z1837⟩,⟨Z2734,(R (zp false [6,51,57] [] 0 0 (by decide)) u58 58),Z2734,Z2734⟩⟩,⟨⟨Z500,(zp true [21,41] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1232,(zp true [14,26,41] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R u56 Z2055 56),(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1420,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1420,Z1420⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3372,(R (R (zp false [20,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 42 3 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1040,(zp true [7,35,62] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨(R u16 Z1628 16),(zp true [22,47,62] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z345,(zp true [11,14] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1163,(zp true [11,35,38] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1875,(zp true [38,41,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2795 56),(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z559,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),Z559,Z559⟩,⟨(R Z1280 u29 29),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2093,(zp false [3,6,27] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z933 u90 90),(zp true [7,11,41] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1456,(zp true [21,22,47] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨(R u45 Z2312 45),(R (zp false [3,53,57] [] 0 0 (by decide)) u58 58),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3489,(R (zp false [23,29,63] [] 0 0 (by decide)) u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 24 3 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u58 58),bk1.1.1.2.2.1.2⟩,⟨Z989,(zp true [7,19,31] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u26 Z1532 26),(zp true [21,35,41] [] 0 0 (by decide)),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z186,(m.conC 9 (by decide)),(R (zp false [30,53,57] [] 0 0 (by decide)) u58 58),Z186⟩,⟨Z1100,(zp true [11,14,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R Z1674 u80 80),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u56 Z2633 56),(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z365,(zp true [14,22] [32] 0 1 (by decide)),Z365,Z365⟩,⟨Z1190,(zp true [14,19,22] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R u38 Z1956 38),(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u56 Z2844 56),(zp false [17,20,29] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨Z1362,(zp true [19,21,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2202,(zp false [3,18,51] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z3246,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 11 (by decide)),(R (R (zp false [24,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u65 Z34 65)⟩,⟨Z1005,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),Z1005,Z1005⟩,⟨Z1590,(zp true [21,47,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R u38 Z251 38),(zb 61 3 (by decide)),(R (R (zp false [33,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u38 Z251 38)⟩,⟨Z1119,(zp true [11,21,31] [] 0 0 (by decide)),Z1119,Z1119⟩,⟨(R Z1779 u102 102),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(zp true [19,35] [32] 0 1 (by decide)),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u56 Z1211 56),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2038,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z2038,Z2038⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,27,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1404,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1404,Z1404⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,27,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3324,(zp false [20,27,51] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 38 3 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨Z1028,(zp true [7,26,62] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R u93 Z1610 93),(zp true [22,35,47] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z330,(zp true [7,31] [16] 1 0 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z330⟩,⟨Z1148,(zp true [11,26,41] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1853,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z1853,Z1853⟩,⟨(R u38 Z2754 38),(R (R (zp false [6,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1239,(zp true [14,26,62] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨(R u56 (R u38 Z2061 38) 56),(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u26 Z1425 26),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk43.2.2.1.1.1,(zp false [3,33,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3378,(zp false [23,27,30] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z158,(zb 47 1 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z158⟩,⟨(R Z1063 u29 29),(zp true [7,41,47] [] 0 0 (by decide)),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1636,(zp true [26,31,38] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z349,(zp true [11,26] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1168,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1168,Z1168⟩,⟨Z1879,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1879,Z1879⟩,⟨Z2813,(zp false [9,53,54] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨(R u16 Z582 16),(zp true [26,35] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1304 u90 90),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2100 u120 120),(R (zp false [3,6,57] [] 0 0 (by decide)) u58 58),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [18,23,27] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z953,(zp true [7,11,62] [] 0 0 (by decide)),Z953,Z953⟩,⟨(R Z1464 u124 124),(zp true [21,26,31] [] 0 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3500,(zp false [23,33,39] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 26 1 (by decide)),(R (R (zp false [23,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk65.1.1.1.2.2.1⟩,⟨Z993,(zp true [7,19,47] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R u93 Z1547 93),(zp true [21,35,62] [] 0 0 (by decide)),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z190,(zb 59 1 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),Z190⟩,⟨Z1104,(zp true [11,19,21] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u56 Z2647 56),(zp false [6,9,53] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z369,(zp true [14,31] [32] 0 1 (by decide)),Z369,Z369⟩,⟨Z1194,(zp true [14,19,41] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨(R u38 Z1966 38),(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u56 Z2852 56),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [31,62] [32] 0 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1384,(zp true [19,21,62] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk43.2.1.1.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3263,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 35 1 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u58 58),bk1.1.2.1.2.1.1⟩,⟨Z1009,(zp true [7,22,41] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R Z1598 u29 29),(zp true [22,26,31] [] 0 0 (by decide)),(R Z1598 u29 29),(R Z1598 u29 29)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z300,(m.conC 6 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z300⟩,⟨Z1125,(zp true [11,21,47] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1784,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1784,Z1784⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z455 u77 77),(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u56 Z1217 56),(zp true [14,22,35] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2047,(R (zp false [27,57] [46] 0 0 (by decide)) u58 58),Z2047,Z2047⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (zp false [17,27,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z794 16),(zp true [41,47] [16] 1 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1410,(zp true [19,31,41] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,27,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3337,(zp false [20,29,53] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 1 (by decide)),(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),bk1.2.1.1.2.1.2⟩,⟨Z1032,(zp true [7,31,47] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨(R u93 Z1614 93),(zp true [22,38,47] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z334,(zp true [7,47] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1152,(zp true [11,26,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1862,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1862,Z1862⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (zp false [9,23,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [21,62] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1249 u120 120),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 (R u38 Z2065 38) 56),(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨(R (R Z3074 u58 58) u64 64),(zp false [17,39,53] [] 0 0 (by decide)),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z898 26),(zp true [7,11,14] [] 0 0 (by decide)),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨(R u26 Z1429 26),(zp true [19,47,62] [] 0 0 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3433,(R (zp false [23,27,57] [] 0 0 (by decide)) u58 58),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z162,(m.conC 10 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z162⟩,⟨(R Z1068 u29 29),(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R Z1647 u64 64),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z353,(zp true [11,38] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1178,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1178,Z1178⟩,⟨Z1884,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z1884,Z1884⟩,⟨Z2830,(zp false [17,18,23] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z594,(zp true [26,47] [32] 0 1 (by decide)),Z594,Z594⟩,⟨(R u26 Z1312 26),(zp true [14,41,62] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z3182 u64 64),(R (zp false [18,23,57] [] 0 0 (by decide)) u58 58),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z960,(zp true [7,14,26] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u93 Z1497 93),(zp true [21,26,47] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3517,(R (zp false [23,33,57] [] 0 0 (by decide)) u58 58),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 29 3 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u58 58),bk65.1.1.2.1.2.2⟩,⟨Z997,(zp true [7,21,22] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1572,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z194,(zb 59 4 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),Z194⟩,⟨Z1108,(zp true [11,19,35] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1731,(zp true [31,35,38] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2670,(zp false [6,17,30] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z385,(zp true [14,47] [32] 0 1 (by decide)),Z385,Z385⟩,⟨Z1200,(zp true [14,19,62] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z2017,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z2017,Z2017⟩,⟨(R (R u56 Z2861 56) u64 64),(zp false [17,23,51] [] 0 0 (by decide)),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [35,47] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1389,(zp true [19,22,47] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,23,33] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R (zp false [18,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 37 0 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1019,(zp true [7,22,62] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R u93 Z1602 93),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z320,(zb 62 4 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z320⟩,⟨Z1134,(zp true [11,22,31] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z486 78),(zp true [21,31] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1222,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1222,Z1222⟩,⟨(R u38 Z2051 38),(R (zp false [33,57] [40] 1 0 (by decide)) u58 58),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2999,(zp false [17,29,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u26 Z1414 26),(zp true [19,31,62] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3353,(zp false [20,39,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 41 5 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u58 58),bk65.2.1.1.2.1.1⟩,⟨Z1036,(zp true [7,35,41] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1618,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1618,Z1618⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z341,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),Z341,Z341⟩,⟨Z1156,(zp true [11,31,47] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1867,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1867,Z1867⟩,⟨(R u56 Z2790 56),(zp false [9,27,53] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [22,35] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1253 u120 120),(zp true [14,35,38] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2069 56),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R Z3078 u58 58) u64 64),(zp false [17,51,53] [] 0 0 (by decide)),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z925,(zp true [7,11,26] [] 0 0 (by decide)),Z925,Z925⟩,⟨Z1433,(zp true [21,22,31] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.2.1.1.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3460,(zp false [23,29,39] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z173,(zb 48 5 (by decide)),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),Z173⟩,⟨(R u93 Z1082 93),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1656,(zp true [26,35,47] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z357,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z357,Z357⟩,⟨Z1182,(zp true [11,41,62] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1888,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1888,Z1888⟩,⟨(R Z2834 u120 120),(zp false [17,18,33] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [31,35] [16] 1 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1319 26),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2155,(zp false [3,17,39] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R Z3234 u64 64),(zp false [18,27,51] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,(zp true [7,14,41] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R u93 Z1510 93),(zp true [21,31,35] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3525,(zp false [23,39,54] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 23 4 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u58 58),bk1.1.1.2.1.2.1⟩,⟨Z985,(zp true [7,19,21] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u93 (R Z1518 u77 77) 93),(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩⟩,⟨⟨Z179,(zb 55 1 (by decide)),(R (zp false [30,51,57] [] 0 0 (by decide)) u58 58),Z179⟩,⟨Z1097,(zp true [11,14,35] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1666,(zp true [26,38,47] [] 0 0 (by decide)),Z1666,Z1666⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 Z362 16),(zp true [14,19] [16] 1 0 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1187,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1187,Z1187⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2839,(zp false [17,20,23] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R Z617 u80 80),(zp true [31,47] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u26 Z1333 26) u58 58),(zp true [19,21,31] [] 0 0 (by decide)),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨Z2197,(zp false [3,18,23] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3241,(zp false [18,29,53] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 1 (by decide)),(R (zp false [24,53,57] [] 0 0 (by decide)) u58 58),bk65.1.1.2.2.1.2⟩,⟨Z1002,(zp true [7,21,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1581,(zp true [21,41,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R Z2484 u80 80),(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 61 1 (by decide)),(R (zp false [33,53,57] [] 0 0 (by decide)) u58 58),bk65.2.2.2.1.1⟩,⟨Z1113,(zp true [11,19,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1772,(zp true [31,35,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R (R Z2679 u120 120) u124 124),(R (zp false [6,18,57] [] 0 0 (by decide)) u58 58),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [14,62] [32] 0 1 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1207,(zp true [14,21,38] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2026,(zp false [23,27] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,24,57] [] 0 0 (by decide)) u58 58),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z776 u77 77),(zp true [35,62] [32] 0 1 (by decide)),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1395,(zp true [19,26,35] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.2.1.1.1.1,(zp false [3,24,27] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3319,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 0 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1024,(zp true [7,26,47] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1607,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1607,Z1607⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z326,(zp true [7,14] [32] 0 1 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z326⟩,⟨(R Z1145 u70 70),(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1847,(zp true [35,38,41] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R u56 (R u38 Z2748 38) 56),(zp false [6,53,54] [] 0 0 (by decide)),(R u56 (R u38 Z2748 38) 56),(R u56 (R u38 Z2748 38) 56)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [21,47] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1233,(zp true [14,26,47] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨(R u56 Z2057 56),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk107.2.2.2.1.1,(zp false [17,30,39] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1422,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1422,Z1422⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,30,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3373,(zp false [23,24,33] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,(zb 44 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u58 58),Z139⟩,⟨Z1041,(zp true [7,38,41] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1630,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1630,Z1630⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z346,(zp true [11,21] [16] 1 0 (by decide)),Z346,Z346⟩,⟨Z1164,(zp true [11,35,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1876,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1876,Z1876⟩,⟨(R u56 Z2796 56),(R (zp false [9,39,57] [] 0 0 (by decide)) u58 58),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z565,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z565,Z565⟩,⟨(R u93 Z1292 93),(zp true [14,35,62] [] 0 0 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2096 u102 102) u120 120),(zp false [3,6,30] [] 0 0 (by decide)),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,54,57] [] 0 0 (by decide)) u58 58),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z934 u90 90),(zp true [7,11,47] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3491,(zp false [23,30,53] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 25 1 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),(R u1 Z18 1)⟩,⟨Z990,(zp true [7,19,35] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1534,(zp true [21,35,47] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z187,(zb 55 4 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z187⟩,⟨Z1101,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1101,Z1101⟩,⟨(R Z1675 u80 80),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u56 Z2639 56),(R (R (zp false [5,54,57] [] 0 0 (by decide)) u58 58) u70 70),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z366,(zp true [14,26] [16] 1 0 (by decide)),Z366,Z366⟩,⟨Z1191,(zp true [14,19,26] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨(R u38 Z1959 38),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u56 Z2846 56),(zp false [17,20,30] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1365,(zp true [19,21,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2203,(zp false [3,18,53] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3258,(zp false [18,33,53] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,(zb 33 0 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),Z35⟩,⟨Z1006,(zp true [7,21,62] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1591,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1591,Z1591⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u38 Z260 38),(zb 61 4 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R u38 Z260 38)⟩,⟨Z1121,(zp true [11,21,35] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨(R Z1780 u102 102),(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [6,24,57] [] 0 0 (by decide)) u58 58),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [19,47] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1212,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1212,Z1212⟩,⟨Z2043,(zp false [27,53] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,27,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1407,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1407,Z1407⟩,⟨bk107.1.2.2.1.1,(zp false [3,27,30] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3325,(zp false [20,27,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,(zb 38 4 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u58 58),Z88⟩,⟨Z1029,(zp true [7,31,35] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨(R u93 Z1611 93),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z331,(zp true [7,31] [32] 0 1 (by decide)),(R (R (zp false [53,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z331⟩,⟨Z1149,(zp true [11,26,47] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1856,(zp true [35,41,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (zp false [9,17,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1241,(zp true [14,31,35] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u38 Z2062 38),(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,33,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u26 Z1426 26),(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,33,57] [] 0 0 (by decide)) u58 58),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3382,(zp false [23,27,39] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z159,(zb 47 2 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z159⟩,⟨(R Z1064 u29 29),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u16 Z1637 16),(zp true [26,31,41] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z350,(zp true [11,31] [16] 1 0 (by decide)),Z350,Z350⟩,⟨Z1175,(zp true [11,35,62] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1880,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z1880,Z1880⟩,⟨Z2827,(R (zp false [9,53,57] [] 0 0 (by decide)) u58 58),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z583 16),(zp true [26,38] [32] 0 1 (by decide)),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u26 Z1308 26),(zp true [14,41,47] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2101 u102 102) u120 120),(zp false [3,9,23] [] 0 0 (by decide)),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R (R Z3179 u58 58) u64 64),(zp false [18,23,30] [] 0 0 (by decide)),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z957,(zp true [7,14,19] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R (R Z1465 u90 90) u124 124),(zp true [21,26,35] [] 0 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3501,(zp false [23,33,51] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 26 2 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z994,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z994,Z994⟩,⟨(R u93 (R u78 Z1548 78) 93),(zp true [21,38,41] [] 0 0 (by decide)),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z191,(zb 59 2 (by decide)),(zp false [33,39,54] [] 0 0 (by decide)),Z191⟩,⟨Z1105,(zp true [11,19,22] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2648,(R (zp false [6,9,57] [] 0 0 (by decide)) u58 58),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z370 16),(zp true [14,38] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1195,(zp true [14,19,47] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R u38 Z1967 38),(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u56 Z2853 56),(zp false [17,23,29] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z724,(zp true [31,62] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1385,(zp true [19,22,26] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.1.2.2.1.2.2,(zp false [3,23,24] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3300,(zp false [18,53,54] [] 0 0 (by decide)),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 35 2 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.2.1⟩,⟨Z1016,(zp true [7,22,47] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨(R u93 Z1599 93),(zp true [22,26,35] [] 0 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z308,(zb 62 1 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z308⟩,⟨Z1126,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1126,Z1126⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u58 58),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z459,(zp true [21,31] [16] 0 0 (by decide)),Z459,Z459⟩,⟨(R u56 Z1219 56),(zp true [14,22,41] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2048,(zp false [29,53] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z795 16),(zp true [41,47] [32] 0 1 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1411,(zp true [19,31,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u107 Z2241 107),(zp false [3,27,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3339,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 2 (by decide)),(R (R (zp false [27,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk65.2.1.2.1.2.2⟩,⟨Z1033,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z1033,Z1033⟩,⟨Z1615,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1615,Z1615⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z335,(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),Z335,Z335⟩,⟨Z1153,(zp true [11,31,35] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1863,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z1863,Z1863⟩,⟨(R (R Z2785 u102 102) u126 126),(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [22,26] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1250 u120 120),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u56 Z2066 56),(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z3075 u58 58) u64 64),(zp false [17,39,54] [] 0 0 (by decide)),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z906,(zp true [7,11,19] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1430,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1430,Z1430⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3436,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z164,(zb 48 0 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),Z164⟩,⟨(R u93 Z1070 93),(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1652,(zp true [26,31,62] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [5,33,57] [] 0 0 (by decide)) u58 58) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z354,(zp true [11,41] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1179,(zp true [11,41,47] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1885,(zp true [41,47,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2831,(zp false [17,18,27] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z605,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z605,Z605⟩,⟨(R u26 Z1313 26),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,17,27] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R (R Z3184 u58 58) u64 64),(zp false [18,24,53] [] 0 0 (by decide)),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨Z962,(zp true [7,14,31] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u93 Z1501 93),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3519,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 30 0 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.2.2⟩,⟨Z998,(zp true [7,21,26] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1577,(zp true [21,38,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨Z2435,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z2435,Z2435⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 59 5 (by decide)),(zp false [33,51,54] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1109,(zp true [11,19,41] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨(R u38 Z1742 38),(zp true [31,35,41] [] 0 0 (by decide)),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [6,17,33] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z386,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z386,Z386⟩,⟨Z1201,(zp true [14,21,22] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2018,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z2018,Z2018⟩,⟨(R (R u56 Z2864 56) u64 64),(zp false [17,23,53] [] 0 0 (by decide)),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z750,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z750,Z750⟩,⟨Z1390,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1390,Z1390⟩,⟨(R u43 Z2225 43),(zp false [3,23,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3314 u120 120) u126 126),(zp false [20,23,27] [] 0 0 (by decide)),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 1 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.1⟩,⟨Z1020,(zp true [7,26,31] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1603,(zp true [22,31,35] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z322,(zb 62 5 (by decide)),(R (R (zp false [39,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z322⟩,⟨Z1136,(zp true [11,22,35] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,47,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z492 78),(zp true [21,35] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1228,(zp true [14,26,31] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R u56 (R u38 Z2052 38) 56),(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨bk43.2.2.2.2.1.1,(zp false [17,29,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(zp true [41,62] [32] 0 1 (by decide)),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u26 Z1415 26),(zp true [19,35,38] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3355,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 0 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.1.2⟩,⟨Z1037,(zp true [7,35,47] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1623,(zp true [22,41,62] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z342,(zp true [7,62] [16] 1 0 (by decide)),Z342,Z342⟩,⟨Z1159,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1159,Z1159⟩,⟨Z1869,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1869,Z1869⟩,⟨(R u56 Z2791 56),(R (zp false [9,27,57] [] 0 0 (by decide)) u58 58),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [22,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1254,(zp true [14,35,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2080,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),Z2080,Z2080⟩,⟨Z3105,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z930 u90 90),(zp true [7,11,31] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1444,(zp true [21,22,35] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,51,57] [] 0 0 (by decide)) u58 58),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3464,(zp false [23,29,51] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z175,(zb 51 5 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),Z175⟩,⟨(R u93 Z1083 93),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1658,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1658,Z1658⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [5,39,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1183,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1183,Z1183⟩,⟨Z1889,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1889,Z1889⟩,⟨(R Z2835 u120 120),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [31,35] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1321 26),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2176 u58 58),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R Z3235 u64 64),(zp false [18,27,53] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z980,(zp true [7,14,47] [] 0 0 (by decide)),Z980,Z980⟩,⟨(R u93 (R Z1513 u77 77) 93),(zp true [21,31,38] [] 0 0 (by decide)),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R (zp false [5,9,57] [] 0 0 (by decide)) u58 58) u70 70),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3531,(R (zp false [23,39,57] [] 0 0 (by decide)) u58 58),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 23 5 (by decide)),(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),bk1.1.1.2.1.2.2⟩,⟨Z986,(zp true [7,19,22] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1519,(zp true [21,31,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z184,(zb 55 2 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z184⟩,⟨Z1098,(zp true [11,14,38] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1669,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1669,Z1669⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z363,(zp true [14,21] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1188,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1188,Z1188⟩,⟨(R Z1939 u102 102),(zp false [3,39] [46] 0 1 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2841 56),(zp false [17,20,24] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1360,(zp true [19,21,35] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2200,(zp false [3,18,27] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z3242,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 31 2 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.2⟩,⟨Z1003,(zp true [7,21,47] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1582,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1582,Z1582⟩,⟨(R Z2485 u80 80),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 7 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.1.1⟩,⟨Z1114,(zp true [11,21,22] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1773,(zp true [31,38,41] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [6,23,39] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z402 u70 70),(zp true [19,21] [16] 1 0 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u56 Z1208 56),(zp true [14,21,41] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2028,(R (zp false [23,57] [40] 1 0 (by decide)) u58 58),Z2028,Z2028⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z782 16),(zp true [38,41] [32] 0 1 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1401,(zp true [19,26,41] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3320,(zp false [20,24,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 1 (by decide)),(R (zp false [27,51,57] [] 0 0 (by decide)) u58 58),bk65.1.2.2.2.1.1⟩,⟨Z1026,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z1026,Z1026⟩,⟨Z1608,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1608,Z1608⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z328,(zp true [7,22] [16] 1 0 (by decide)),(R (R (zp false [51,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z328⟩,⟨(R Z1146 u70 70),(zp true [11,26,31] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1849,(zp true [35,38,47] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 Z2749 56),(R (zp false [6,53,57] [] 0 0 (by decide)) u58 58),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [21,47] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1235,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1235,Z1235⟩,⟨(R u56 Z2059 56),(R (R (zp false [57,63] [40] 1 0 (by decide)) u58 58) u64 64),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [47,62] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1423,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1423,Z1423⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3375,(R (zp false [23,24,57] [] 0 0 (by decide)) u58 58),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,(m.conC 4 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z141⟩,⟨Z1042,(zp true [7,38,47] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R u16 Z1631 16),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z347,(zp true [11,21] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1165,(zp true [11,35,47] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1877,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),Z1877,Z1877⟩,⟨(R u56 Z2797 56),(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1293 93),(zp true [14,38,41] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [3,6,39] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z936,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z936,Z936⟩,⟨(R (R Z1462 u90 90) u124 124),(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3495,(R (zp false [23,30,57] [] 0 0 (by decide)) u58 58),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 25 2 (by decide)),(R (zp false [23,54,57] [] 0 0 (by decide)) u58 58),bk65.1.1.1.1.2.1⟩,⟨Z991,(zp true [7,19,38] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u26 Z1537 26),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z188,(m.conC 2 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z188⟩,⟨Z1102,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1102,Z1102⟩,⟨(R Z1676 u80 80),(zp true [26,41,62] [] 0 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u56 Z2645 56),(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u16 Z367 16),(zp true [14,26] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1192,(zp true [14,19,31] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R u38 Z1962 38),(R (R (zp false [5,57] [40] 1 0 (by decide)) u58 58) u70 70),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u56 Z2847 56),(zp false [17,20,51] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(zp true [31,62] [16] 0 0 (by decide)),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨Z1371,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨Z2204,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z2204,Z2204⟩,⟨Z3260,(zp false [18,39,51] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 1 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1007,(zp true [7,22,26] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1592,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1592,Z1592⟩,⟨(R u49 Z2505 49),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u38 Z263 38),(zb 61 5 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),(R u38 Z263 38)⟩,⟨Z1122,(zp true [11,21,38] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1781,(zp true [31,38,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.2.1.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u56 Z1214 56),(zp true [14,21,62] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2044,(R (zp false [27,57] [40] 0 0 (by decide)) u58 58),Z2044,Z2044⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [17,27,53] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z786 16),(zp true [38,62] [16] 1 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1408,(zp true [19,26,62] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,27,33] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3328,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 5 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.2.2⟩,⟨Z1030,(zp true [7,31,38] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨(R u93 Z1612 93),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2521 113),(R (R (zp false [5,24,57] [] 0 0 (by decide)) u58 58) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,(zp true [7,35] [32] 0 1 (by decide)),(R (R (zp false [54,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z332⟩,⟨Z1150,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1150,Z1150⟩,⟨Z1858,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z1858,Z1858⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1244,(zp true [14,31,38] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨(R u56 (R u38 Z2063 38) 56),(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),(R u56 (R u38 Z2063 38) 56),(R u56 (R u38 Z2063 38) 56)⟩,⟨(R Z3047 u124 124),(zp false [17,33,54] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z883,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z883,Z883⟩,⟨(R u26 Z1427 26),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3384,(zp false [23,27,51] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z160,(zb 47 3 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z160⟩,⟨Z1065,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z1065,Z1065⟩,⟨(R u16 Z1639 16),(zp true [26,31,47] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [5,30,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z351,(zp true [11,31] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1176,(zp true [11,38,41] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1881,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z1881,Z1881⟩,⟨Z2828,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),Z2828,Z2828⟩⟩,⟨⟨Z589,(zp true [26,41] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R u26 Z1309 26),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2102,(zp false [3,9,39] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨(R (R Z3180 u58 58) u64 64),(zp false [18,23,39] [] 0 0 (by decide)),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z958,(zp true [7,14,21] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u93 Z1493 93),(zp true [21,26,38] [] 0 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3503,(zp false [23,33,53] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 26 5 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u58 58),bk65.1.1.1.1.2.2⟩,⟨Z995,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z995,Z995⟩,⟨(R u93 (R u78 Z1553 78) 93),(zp true [21,38,47] [] 0 0 (by decide)),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z192,(m.conC 8 (by decide)),(R (zp false [33,39,57] [] 0 0 (by decide)) u58 58),Z192⟩,⟨Z1106,(zp true [11,19,26] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2652,(zp false [6,17,18] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u16 Z371 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1196,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1196,Z1196⟩,⟨(R u38 Z1969 38),(zp false [17,23] [46] 0 1 (by decide)),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u56 Z2856 56),(zp false [17,23,33] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z726 16),(zp true [35,38] [32] 0 1 (by decide)),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1387,(zp true [19,22,31] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,23,27] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (zp false [18,53,57] [] 0 0 (by decide)) u58 58),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 35 3 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1017,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z1017,Z1017⟩,⟨(R u93 Z1600 93),(zp true [22,26,41] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z309,(zb 62 2 (by decide)),(R (zp false [39,53,57] [] 0 0 (by decide)) u58 58),Z309⟩,⟨Z1128,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1128,Z1128⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,41,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u26 Z469 26),(zp true [21,31] [16] 1 0 (by decide)),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u56 Z1220 56),(zp true [14,22,47] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2049,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),Z2049,Z2049⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [17,29,30] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1412,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨Z2242,(zp false [3,27,54] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3351,(zp false [20,30,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 3 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u58 58),bk65.2.1.2.1.1⟩,⟨Z1034,(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),Z1034,Z1034⟩,⟨Z1616,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1616,Z1616⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z336,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),Z336,Z336⟩,⟨Z1154,(zp true [11,31,38] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1864,(zp true [35,47,62] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (zp false [9,24,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [22,26] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1251 u120 120),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2067,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z2067,Z2067⟩,⟨(R Z3076 u58 58),(R (zp false [17,39,57] [] 0 0 (by decide)) u58 58),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z921,(zp true [7,11,21] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1431,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1431,Z1431⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,39,57] [] 0 0 (by decide)) u58 58),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3437,(zp false [23,29,30] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z165,(zb 48 2 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z165⟩,⟨(R u93 Z1076 93),(zp true [7,47,62] [] 0 0 (by decide)),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1653,(zp true [26,35,38] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z355 16),(zp true [11,47] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1180,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1180,Z1180⟩,⟨Z1886,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1886,Z1886⟩,⟨Z2832,(zp false [17,18,29] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z606,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z606,Z606⟩,⟨(R u26 Z1315 26),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,17,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3211,(zp false [18,27,29] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z967,(zp true [7,14,35] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R u93 Z1503 93),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R (zp false [5,6,57] [] 0 0 (by decide)) u58 58) u70 70),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3521,(zp false [23,39,51] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 30 2 (by decide)),(R (zp false [24,39,57] [] 0 0 (by decide)) u58 58),bk65.1.1.2.1.1⟩,⟨Z999,(zp true [7,21,31] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1578,(zp true [21,41,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R Z2456 u64 64),(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 0 (by decide)),(R (zp false [33,51,57] [] 0 0 (by decide)) u58 58),bk1.2.2.1.1.2.2⟩,⟨Z1110,(zp true [11,19,47] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u38 Z1743 38),(zp true [31,35,47] [] 0 0 (by decide)),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [6,17,39] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z389,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z389,Z389⟩,⟨Z1203,(zp true [14,21,26] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z2020,(zp false [18,53] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R (R u56 Z2865 56) u64 64),(R (zp false [17,23,57] [] 0 0 (by decide)) u58 58),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1391,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1391,Z1391⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R (R Z3315 u120 120) u124 124),(zp false [20,23,29] [] 0 0 (by decide)),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 2 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1021,(zp true [7,26,35] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1604,(zp true [22,31,38] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z323,(zp true [7,11] [16] 1 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z323⟩,⟨Z1139,(zp true [11,22,41] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [6,39,57] [] 0 0 (by decide)) u58 58),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z496 78),(zp true [21,38] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1229,(zp true [14,26,35] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨(R u38 Z2053 38),(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,29,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u26 Z1416 26),(zp true [19,35,41] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3357,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1038,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z1038,Z1038⟩,⟨Z1625,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1625,Z1625⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z343,(zp true [7,62] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1160,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1160,Z1160⟩,⟨Z1870,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1870,Z1870⟩,⟨(R u56 Z2793 56),(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [22,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1257 26),(zp true [14,35,47] [] 0 0 (by decide)),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2082,(zp false [3,6,17] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,53,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z931 u90 90),(zp true [7,11,35] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1445,(zp true [21,22,38] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3472,(zp false [23,29,53] [] 0 0 (by decide)),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z176,(m.conC 3 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z176⟩,⟨Z1091,(zp true [11,14,19] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1660,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1660,Z1660⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z359,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z359,Z359⟩,⟨Z1184,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1184,Z1184⟩,⟨Z1890,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1890,Z1890⟩,⟨(R Z2836 u120 120),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z614 u80 80),(zp true [31,38] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u26 Z1324 26),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2177,(zp false [3,17,53] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R Z3236 u64 64),(R (zp false [18,27,57] [] 0 0 (by decide)) u58 58),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z982,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z982,Z982⟩,⟨(R u93 (R Z1515 u77 77) 93),(zp true [21,31,41] [] 0 0 (by decide)),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3545,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 24 2 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨Z988,(zp true [7,19,26] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u26 Z1530 26),(zp true [21,35,38] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z185,(zb 55 3 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z185⟩,⟨Z1099,(zp true [11,14,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R Z1672 u80 80),(zp true [26,41,47] [] 0 0 (by decide)),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2628,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u58 58) u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z364 16),(zp true [14,22] [16] 1 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1189,(zp true [14,19,21] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R u38 Z1955 38),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u56 Z2843 56),(zp false [17,20,27] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨Z1361,(zp true [19,21,38] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2201,(zp false [3,18,39] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3244,(R (zp false [18,30,57] [] 0 0 (by decide)) u58 58),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 31 5 (by decide)),(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.1⟩,⟨Z1004,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z1004,Z1004⟩,⟨Z1589,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z1589,Z1589⟩,⟨(R Z2486 u80 80),(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(zb 61 2 (by decide)),(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),(R (R Z244 u70 70) u77 77)⟩,⟨Z1115,(zp true [11,21,26] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R Z1778 u102 102),(zp true [31,38,47] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2681,(R (zp false [6,23,57] [] 0 0 (by decide)) u58 58),Z2681,Z2681⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zp true [19,21] [32] 0 1 (by decide)),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u56 Z1210 56),(zp true [14,21,47] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2032,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z2032,Z2032⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,27,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z783 16),(zp true [38,47] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1403,(zp true [19,26,47] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,24,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3322,(zp false [20,27,29] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 2 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.2.1⟩,⟨Z1027,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z1027,Z1027⟩,⟨(R u93 Z1609 93),(zp true [22,31,62] [] 0 0 (by decide)),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z329,(zp true [7,22] [32] 0 1 (by decide)),(R (zp false [53,54,57] [] 0 0 (by decide)) u58 58),Z329⟩,⟨(R Z1147 u70 70),(zp true [11,26,35] [] 0 0 (by decide)),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1850,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z1850,Z1850⟩,⟨(R u56 (R u38 Z2750 38) 56),(R (zp false [6,54,57] [] 0 0 (by decide)) u58 58),(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z512,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),Z512,Z512⟩,⟨Z1238,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1238,Z1238⟩,⟨(R u38 Z2060 38),(R (R (zp false [57,63] [46] 0 1 (by decide)) u58 58) u64 64),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [47,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u26 Z1424 26),(zp true [19,41,47] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3376,(zp false [23,27,29] [] 0 0 (by decide)),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z156,(zb 47 0 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z156⟩,⟨Z1046,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z1046,Z1046⟩,⟨(R u16 Z1633 16),(zp true [26,31,35] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z348,(zp true [11,22] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1166,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1166,Z1166⟩,⟨Z1878,(zp true [38,47,62] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2807,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z577 16),(zp true [22,62] [16] 1 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1299 93),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2099 u102 102) u120 120),(zp false [3,6,51] [] 0 0 (by decide)),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (zp false [17,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z941,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z941,Z941⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [21,22,62] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [3,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3498,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 26 0 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.1⟩,⟨Z992,(zp true [7,19,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R (R Z1543 u14 14) u29 29),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z189,(zb 59 0 (by decide)),(R (R (zp false [30,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z189⟩,⟨Z1103,(zp true [11,14,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R Z1677 u80 80),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u56 Z2646 56),(R (R (R (zp false [5,57,63] [] 0 0 (by decide)) u58 58) u64 64) u70 70),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u16 Z368 16),(zp true [14,31] [16] 1 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1193,(zp true [14,19,35] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u38 Z1964 38),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u56 Z2850 56),(zp false [17,20,53] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(zp true [31,62] [16] 1 0 (by decide)),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1383,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1383,Z1383⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,20,27] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3261,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 35 0 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1008,(zp true [7,22,31] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1594 u29 29),(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 62 0 (by decide)),(R (zp false [39,51,57] [] 0 0 (by decide)) u58 58),(R Z268 u14 14)⟩,⟨Z1123,(zp true [11,21,41] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨(R Z1782 u102 102),(zp true [31,41,47] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.2.1.2.1,(R (zp false [6,27,57] [] 0 0 (by decide)) u58 58),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u56 Z1216 56),(zp true [14,22,31] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2046,(R (zp false [27,57] [40] 1 0 (by decide)) u58 58),Z2046,Z2046⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [17,27,54] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z787 16),(zp true [38,62] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1409,(zp true [19,31,35] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3335,(zp false [20,29,39] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 0 (by decide)),(R (zp false [27,54,57] [] 0 0 (by decide)) u58 58),bk1.2.1.2.1.1⟩,⟨Z1031,(zp true [7,31,41] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u93 Z1613 93),(zp true [22,38,41] [] 0 0 (by decide)),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨Z2522,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),Z2522,Z2522⟩⟩,⟨⟨Z333,(zp true [7,38] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1151,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1151,Z1151⟩,⟨Z1859,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1859,Z1859⟩,⟨(R (R Z2783 u102 102) u120 120),(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [21,62] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1248,(zp true [14,31,41] [] 0 0 (by decide)),Z1248,Z1248⟩,⟨(R u38 Z2064 38),(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨(R (R Z3073 u58 58) u64 64),(zp false [17,39,51] [] 0 0 (by decide)),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u26 Z1428 26),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.2.1.2.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3388,(zp false [23,27,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z161,(zb 47 4 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u58 58),Z161⟩,⟨(R Z1067 u29 29),(zp true [7,41,62] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u16 Z1642 16),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2575,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),Z2575,Z2575⟩⟩,⟨⟨Z352,(zp true [11,35] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1177,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1177,Z1177⟩,⟨Z1882,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨Z2829,(R (R (zp false [9,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z2829,Z2829⟩⟩,⟨⟨Z593,(zp true [26,47] [16] 1 0 (by decide)),Z593,Z593⟩,⟨(R u26 Z1310 26),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,17,18] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R (R Z3181 u58 58) u64 64),(zp false [18,23,51] [] 0 0 (by decide)),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨Z959,(zp true [7,14,22] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u93 Z1494 93),(zp true [21,26,41] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3505,(zp false [23,33,54] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 29 1 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.1⟩,⟨Z996,(zp true [7,19,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u78 Z1559 78),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z193,(zb 59 3 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z193⟩,⟨Z1107,(zp true [11,19,31] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2664,(zp false [6,17,29] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z372,(zp true [14,47] [16] 1 0 (by decide)),Z372,Z372⟩,⟨Z1199,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1199,Z1199⟩,⟨Z1996,(zp false [17,53] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2859 56),(zp false [17,23,39] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z727 16),(zp true [35,41] [32] 0 1 (by decide)),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1388,(zp true [19,22,41] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 35 4 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u58 58),bk1.1.2.2.1.1⟩,⟨Z1018,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z1018,Z1018⟩,⟨(R u93 Z1601 93),(zp true [22,26,47] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z310,(zb 62 3 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z310⟩,⟨Z1132,(zp true [11,21,62] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.2.1.1,(zp false [6,33,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u26 Z475 26),(zp true [21,31] [32] 0 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u56 Z1221 56),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u38 Z2050 38),(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [17,29,33] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z797 16),(R (zp true [41,61] [16] 1 0 (by decide)) u126 126),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1413,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1413,Z1413⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,27,57] [] 0 0 (by decide)) u58 58),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3352,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 4 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.2.1⟩,⟨Z1035,(zp true [7,31,62] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1617,(zp true [22,41,47] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u58 58) u70 70),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z340,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),Z340,Z340⟩,⟨Z1155,(zp true [11,31,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1866,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1866,Z1866⟩,⟨Z2787,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [22,31] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1252 u120 120),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u56 Z2068 56),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3077 u64 64),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z922,(zp true [7,11,22] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1432,(zp true [21,22,26] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3439,(zp false [23,29,33] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z172,(zb 48 4 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z172⟩,⟨(R u93 Z1077 93),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1655,(zp true [26,35,41] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z356,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z356,Z356⟩,⟨Z1181,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1181,Z1181⟩,⟨Z1887,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1887,Z1887⟩,⟨Z2833,(zp false [17,18,30] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z607,(zp true [26,62] [32] 0 1 (by decide)),Z607,Z607⟩,⟨(R u26 Z1318 26),(zp true [14,47,62] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,17,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3232 u64 64),(zp false [18,27,30] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z968,(zp true [7,14,38] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R u93 Z1507 93),(zp true [21,26,62] [] 0 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2329,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),Z2329,Z2329⟩,⟨Z3524,(zp false [23,39,53] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 5 (by decide)),(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.1⟩,⟨Z1000,(zp true [7,21,35] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1579,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1579,Z1579⟩,⟨Z2482,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z2482,Z2482⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 1 (by decide)),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk1.2.2.1.2.2.2⟩,⟨Z1111,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1111,Z1111⟩,⟨(R u38 Z1744 38),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R Z2677 u120 120),(zp false [6,17,54] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z398,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z398,Z398⟩,⟨(R u56 Z1205 56),(zp true [14,21,31] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2021,(R (zp false [20,57] [40] 1 0 (by decide)) u58 58),Z2021,Z2021⟩,⟨(R (R u56 Z2866 56) u64 64),(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1393,(zp true [19,22,62] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(zp false [20,23,39] [] 0 0 (by decide)),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 37 3 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1022,(zp true [7,26,38] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1605,(zp true [22,31,41] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z324,(zp true [7,11] [32] 0 1 (by decide)),(R (zp false [51,53,57] [] 0 0 (by decide)) u58 58),Z324⟩,⟨(R Z1142 u70 70),(zp true [11,22,47] [] 0 0 (by decide)),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1833,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1833,Z1833⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z498 78),(zp true [21,41] [16] 1 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1230,(zp true [14,26,38] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z2054,(R (zp false [53,57] [40] 1 0 (by decide)) u58 58),Z2054,Z2054⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u58 58),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u26 Z1417 26),(zp true [19,35,47] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3359,(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 2 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1039,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),Z1039,Z1039⟩,⟨Z1627,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1627,Z1627⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z344,(zp true [11,14] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1161,(zp true [11,31,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1874,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z1874,Z1874⟩,⟨(R u56 Z2794 56),(R (zp false [9,29,57] [] 0 0 (by decide)) u58 58),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [22,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u26 Z1258 26),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2084,(zp false [3,6,23] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨bk45.2.2.2.1.2.2,(R (zp false [17,53,57] [] 0 0 (by decide)) u58 58),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z932,(zp true [7,11,38] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1447,(zp true [21,22,41] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,53,54] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3488,(zp false [23,29,54] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z177,(zb 54 5 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),Z177⟩,⟨Z1095,(zp true [11,14,21] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1662,(zp true [26,35,62] [] 0 0 (by decide)),Z1662,Z1662⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z360,(zp true [11,62] [16] 1 0 (by decide)),Z360,Z360⟩,⟨Z1185,(zp true [11,47,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R Z2837 u120 120),(zp false [17,18,53] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z615,(zp true [31,41] [16] 1 0 (by decide)),Z615,Z615⟩,⟨(R (R u26 Z1329 26) u58 58),(zp true [19,21,22] [] 0 0 (by decide)),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R Z2178 u58 58),(zp false [3,17,54] [] 0 0 (by decide)),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3238,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),Z3238,Z3238⟩⟩,⟨⟨Z983,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z983,Z983⟩,⟨(R u93 (R Z1516 u77 77) 93),(zp true [21,31,47] [] 0 0 (by decide)),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3546,(zp false [23,51,53] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
