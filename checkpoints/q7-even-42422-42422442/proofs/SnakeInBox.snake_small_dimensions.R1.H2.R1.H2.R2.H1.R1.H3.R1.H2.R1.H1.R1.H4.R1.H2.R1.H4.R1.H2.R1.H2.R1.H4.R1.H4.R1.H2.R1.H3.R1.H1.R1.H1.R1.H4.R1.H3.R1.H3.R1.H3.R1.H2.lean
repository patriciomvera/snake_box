import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s41354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 8781451909986754379812) (lf 57349)) (node (lf 10671579283) (lf 711647914283483152) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559963) (lf 6862999535715749363752) (lf 105016045559963) (lf 105016045559963)) (node (lf 1925283) (lf 792723703766220812) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869319544422404) (lf 878301992559493136) (lf 9002812842170206535722) (lf 79791760605869319544422404)) (node (lf 100616656707719) (lf 756688308603781144) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 918833288352202804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693645) (lf 6567779558648170446862) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 878304192522305566) (lf 9003083062545895768114) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 954855485616750620) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 109959485063240) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056435) (lf 846774596413046804) (lf 2056435) (lf 2056435))) (node (node (lf 10403094675) (lf 109964249595968) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412517) (lf 7822176178857304195102) (lf 64324987412517) (lf 64324987412517)) (node (lf 120960574849172) (lf 846767998537875464) (lf 120960574849172) (lf 120960574849172)) (node (lf 3408159) (lf 936846589766008882) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3490139) (lf 8560145024297365651492) (lf 1597579)) (node (lf 10551960982613777399822) (lf 819734305340571664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 103916399665325) (lf 954855485616947240) (lf 103916399665325) (lf 103916399665325)) (node (lf 15638241477) (lf 792727002301153292) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261177481) (lf 83567380529176) (lf 8707908131370195288106) (lf 110512261177481)) (node (lf 57728185999397) (lf 7527091320773662916632) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527523827993837576) (lf 7527172402059630149686) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927759) (lf 1071953477867782158) (lf 7449927759) (lf 7449927759))) (node (node (lf 87420906365063) (lf 89620801880094) (lf 882809993186279486) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 918833285130780700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967695) (lf 1062963868517163088) (lf 131405666967695) (lf 131405666967695)) (node (lf 3187075) (lf 747687708834709540) (lf 3187075) (lf 3187075))) (node (node (lf 46731190509573) (lf 109957605818403) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702859460757) (lf 810734800788160542) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007709) (lf 1071953477465128968) (lf 1007709) (lf 1007709)) (node (lf 3457321) (lf 129754989854828) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 1062946280223637542) (lf 10000343173)) (node (lf 319523) (lf 79173159485456) (lf 319523) (lf 319523)) (node (lf 12819325111) (lf 900814488306450476) (lf 12819325111) (lf 12819325111)) (node (lf 1908841) (lf 103363488710668) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 107213926793244) (lf 104466222547006) (lf 13624254603)) (node (lf 1044931881915957412) (lf 7527172385566955733016) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99740291179273090748661770) (lf 954865381221597242) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679219) (lf 738678309751390228) (lf 7852679219) (lf 7852679219))) (node (node (lf 1225023080250851340) (lf 98966985769012) (lf 1099005865044639848) (lf 1225023080250851340)) (node (lf 97318390276241) (lf 927843783054671900) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436465169) (lf 7674485120582419595272) (lf 5436465169) (lf 5436465169)) (node (lf 3326217) (lf 91270202982438) (lf 3326217) (lf 3326217))) (node (node (lf 1253523) (lf 5829855753602429288464) (lf 1253523) (lf 1253523)) (node (lf 11437512784544570728498) (lf 900806791725056030) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 6510321741) (lf 7674701293364533772296) (lf 6510321741) (lf 6510321741)) (node (lf 3359031) (lf 1099008062188847212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 1062952877293404198) (lf 11208302727)) (node (lf 99517145063557) (lf 6641539518842936737816) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734143692805) (lf 7600878312461798129716) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449960523) (lf 8707908114877520871436) (lf 7449960523) (lf 7449960523))) (node (node (lf 42334217805837) (lf 116553869975580) (lf 1062977067220303976) (lf 42334217805837)) (node (lf 1053944578930204834) (lf 819741997224149020) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114947084) (lf 927853678659469376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662549) (lf 846766899831537684) (lf 16443662549) (lf 16443662549))) (node (node (lf 97317584773261) (lf 954863187500105782) (lf 97317584773261) (lf 97317584773261)) (node (lf 102816485367955) (lf 954875276826345500) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912791167120) (lf 1044923083607834632) (lf 114912791167120) (lf 114912791167120)) (node (lf 3277077) (lf 1062942981286101034) (lf 3277077) (lf 3277077))) (node (node (lf 10330573028832560971784) (lf 918813493921284112) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339638497305) (lf 927828391100006430) (lf 31339638497305) (lf 31339638497305)) (node (lf 1585320401457348696) (lf 720657313635139596) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506497) (lf 801737501701455908) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 936838887815708708) (lf 77978150488493595035746308)) (node (lf 12550627467) (lf 774698305040252944) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 819747495453573160) (lf 105015911276715) (lf 105015911276715)) (node (lf 7315726437) (lf 7010501415318493364236) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454791) (lf 918841536031588368) (lf 1044928579018096682) (lf 92918464454791)) (node (lf 1035927981128999074) (lf 774702707113295896) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6912860231) (lf 7379535399074901999670) (lf 6912860231) (lf 6912860231)) (node (lf 68726792233005) (lf 846767998940528654) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 107212987432990) (lf 129754989428792) (lf 1171471)) (node (lf 103915728511141) (lf 837764092583575580) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 112158508318796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846250171) (lf 855765297222058004) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 113262784528448) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 6862963501421172195358) (lf 64325255864341) (lf 64325255864341)) (node (lf 729159) (lf 8781397851398063046664) (lf 729159) (lf 729159)) (node (lf 3522847) (lf 12617777208) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3440993) (lf 9002947946860493013028) (lf 1089541)) (node (lf 10805829775) (lf 918813493921579024) (lf 10805829775) (lf 10805829775)) (node (lf 12685050028) (lf 954855486422417448) (lf 12685050028) (lf 12685050028)) (node (lf 15906676901) (lf 7674611223571009454092) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454313395251101828) (lf 927848735823216664) (lf 103366039830578) (lf 7379454313395251101828)) (node (lf 10920940896786378440712) (lf 819738703387082776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912455598217) (lf 7822338321638029361206) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911055) (lf 936826793187803150) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124955783) (lf 878304193193394216) (lf 1071961177536184382) (lf 113810124955783)) (node (lf 4228210727) (lf 98964368424988) (lf 4228210727) (lf 4228210727)) (node (lf 1071971074416656526) (lf 792710509358055432) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 3252619) (lf 90170691354660) (lf 3252619) (lf 3252619))) (node (node (lf 99516071190675) (lf 112163273277516) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319574676) (lf 7379517371482252951582) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 614427) (lf 855758700152291336) (lf 614427) (lf 614427)) (node (lf 3244331) (lf 936853186835775550) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 9002812839971183280166) (lf 11074117765)) (node (lf 1368227) (lf 810731499300290584) (lf 1368227) (lf 1368227)) (node (lf 175926223028280) (lf 94564442964012) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047028777) (lf 1062926485121597452) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476885643) (lf 107214597963804) (lf 129754989985900) (lf 11476885643)) (node (lf 1044931881915941000) (lf 7600977376260437671960) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15772278987) (lf 900822186498523194) (lf 15772278987) (lf 15772278987)) (node (lf 137455330025650) (lf 801728704534691860) (lf 137455330025650) (lf 137455330025650))) (node (node (lf 88520417992845) (lf 98962489376803) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879645328) (lf 109955995140124) (lf 11879645328) (lf 11879645328)) (node (lf 53331750395921) (lf 720657313366704136) (lf 53331750395921) (lf 53331750395921)) (node (lf 3293453) (lf 1044926383753330726) (lf 3293453) (lf 3293453))) (node (node (lf 1302675) (lf 684626312492679184) (lf 1302675) (lf 1302675)) (node (lf 12819292339) (lf 86867861569566) (lf 12819292339) (lf 12819292339)) (node (lf 8389369941) (lf 8707800026287440527368) (lf 8389369941) (lf 8389369941)) (node (lf 3227961) (lf 846768000416923684) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1122313) (lf 3416479) (lf 8781587019075087368230) (lf 1122313)) (node (lf 125906229436549) (lf 7379409281792660979736) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747322053) (lf 837768491032854580) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726091) (lf 738678309348737038) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017453136398098442) (lf 6442737692) (lf 855781789896474674) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 918821190502694940) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 954876376337989696) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547829) (lf 846767999343181844) (lf 16443547829) (lf 16443547829))) (node (node (lf 114909770817673) (lf 107214598307894) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213631667) (lf 113256140750876) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 792723703497785352) (lf 1744981) (lf 1744981)) (node (lf 3408153) (lf 11812470840) (lf 3408153) (lf 3408153))) (node (node (lf 10805780617) (lf 79173158928400) (lf 10805780617) (lf 10805780617)) (node (lf 11511025036863824265240) (lf 86869740879902) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 106994141370981130044981282) (lf 747685508469276684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 936845490522816548) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1098968476816965668) (lf 1335429)) (node (lf 1279072873654468628) (lf 810727102059282448) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 102816351084699) (lf 819747499480105000) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 8781388846397831544844) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261111943) (lf 107212048400400) (lf 882808892466692138) (lf 110512261111943)) (node (lf 1384489) (lf 7379508360984463310872) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 837769592691966006) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307833233612) (lf 7674611224670521081870) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 43432789811215) (lf 918841536971112478) (lf 1062953972912341048) (lf 43432789811215)) (node (lf 130304812916909) (lf 927836086473162780) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 116556554829908) (lf 1695823) (lf 1695823)) (node (lf 1711436586065690716) (lf 855787293226024980) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 46731190509587) (lf 116561319460928) (lf 46731190509587) (lf 46731190509587)) (node (lf 103915996995749) (lf 774706005648179230) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104422856315781190) (lf 7674611221371986198536) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3260709) (lf 127554087092280) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 765703199876530214) (lf 4630585349)) (node (lf 12819095695) (lf 79173159223312) (lf 12819095695) (lf 12819095695)) (node (lf 35738356244511) (lf 7527082324569524437036) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892455) (lf 103365905317900) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 83569326710808) (lf 1098976177425383474) (lf 1138699)) (node (lf 97318121824393) (lf 7822257240352062128152) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362699776136) (lf 927841585239539766) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449944145) (lf 1044938477173276686) (lf 7449944145) (lf 7449944145))) (node (node (lf 927828394321764490) (lf 107213658521640) (lf 1062957276816310340) (lf 927828394321764490)) (node (lf 7449436175) (lf 918834384642424860) (lf 7449436175) (lf 7449436175)) (node (lf 44535523156041) (lf 7674476113383164837896) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326211) (lf 936838893184614436) (lf 3326211) (lf 3326211))) (node (node (lf 117108257235077) (lf 116554675683363) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 819742000042917918) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 1071931485487300616) (lf 2056413) (lf 2056413)) (node (lf 3457327) (lf 1062957274937262148) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3506545) (lf 1044926379994841126) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 900803493189877784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028280) (lf 918828890305691692) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241481) (lf 936852085981970444) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559947) (lf 10939269148) (lf 936853187909517374) (lf 15944059559947)) (node (lf 7181017131) (lf 7822347312344609701912) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 954865382027067450) (lf 1679437) (lf 1679437)) (node (lf 68727329300565) (lf 882793497827508244) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 97316511015049) (lf 837769590141796387) (lf 97316511015049) (lf 97316511015049)) (node (lf 30240126951443) (lf 6442975260) (lf 30240126951443) (lf 30240126951443)) (node (lf 5436416017) (lf 747685508200841224) (lf 5436416017) (lf 5436416017)) (node (lf 3440913) (lf 96768433061930) (lf 3440913) (lf 3440913))) (node (node (lf 1499271) (lf 711647907975233552) (lf 1499271) (lf 1499271)) (node (lf 35737953558581) (lf 7822320294045380313118) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 8781713103371979554824) (lf 8389369885) (lf 8389369885)) (node (lf 3473723) (lf 8781397866791225835556) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133852209157) (lf 3539325) (lf 96768432209962) (lf 40133852209157)) (node (lf 8412526037914533249156) (lf 711652310450946072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111478853765) (lf 837768495059386420) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943787) (lf 87970460139534) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 10939760668) (lf 936852088532107314) (lf 112709673787531)) (node (lf 59926403915789) (lf 86869740339228) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 116556554731584) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007273) (lf 801737500627714068) (lf 2007273) (lf 2007273))) (node (node (lf 7674566190327676371080) (lf 107214866481210) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8929043885775664726162) (lf 8322285596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 7010501413119470108680) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3522841) (lf 114361021759568) (lf 3522841) (lf 3522841))) (node (node (lf 2080612379) (lf 6715326490739862650896) (lf 2080612379) (lf 2080612379)) (node (lf 11584834533905444192282) (lf 774711499179786280) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876163) (lf 87970325921804) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 1098975077108449316) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1044938478649671716) (lf 1335431)) (node (lf 1288081172555055118) (lf 819734301314039824) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 9224227824150620029082) (lf 837761896110571560) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 846767998806310924) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325701) (lf 878301993096364056) (lf 1071960076816597034) (lf 92919001325701)) (node (lf 31338833174537) (lf 810731504132325400) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 927841584031465526) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307430383788) (lf 882802293517877262) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5301854223) (lf 86867861331998) (lf 1062963868517138488) (lf 5301854223)) (node (lf 130303739076749) (lf 819754091852234780) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 114359947386960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958079) (lf 1098981673104474132) (lf 1958079) (lf 1958079))) (node (node (lf 46731190542357) (lf 10939760704) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 7379508364282998194206) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 855780695350951944) (lf 6510288969) (lf 6510288969)) (node (lf 3211559) (lf 104466222415934) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 103365905530918) (lf 2483200005)) (node (lf 10805821592) (lf 918813495263854608) (lf 10805821592) (lf 10805821592)) (node (lf 4228341815) (lf 7822239236948668891180) (lf 4228341815) (lf 4228341815)) (node (lf 16040927463) (lf 1062946278478807052) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 107212987154460) (lf 127555160834104) (lf 2885804043)) (node (lf 128104984289445) (lf 927825091357048856) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 100063880413238) (lf 1663051) (lf 1663051)) (node (lf 202317522370640) (lf 8781587005880947834894) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 9346855575561) (lf 918841537910636588) (lf 1071971073140834384) (lf 9346855575561)) (node (lf 7449600015) (lf 100063880069148) (lf 7449600015) (lf 7449600015)) (node (lf 5436465225) (lf 720654014831771656) (lf 5436465225) (lf 5436465225)) (node (lf 3178761) (lf 1098968479770247204) (lf 3178761) (lf 3178761))) (node (node (lf 954846693886673028) (lf 8322285603) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930791) (lf 7527109338470707314718) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056347) (lf 936852085713534984) (lf 2056347) (lf 2056347)) (node (lf 3309875) (lf 1071971071261786192) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3309941) (lf 855787294433984550) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 83569326391320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 6863008549512073887796) (lf 1614019) (lf 1614019)) (node (lf 1049465172316979368) (lf 7674701295563557027852) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 24740957921293) (lf 112161125400604) (lf 1071964475265761348) (lf 24740957921293)) (node (lf 102815948431499) (lf 83571205996568) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928820162573) (lf 927851479636181056) (lf 59928820162573) (lf 59928820162573)) (node (lf 13724936101522781667380) (lf 1098966279941685268) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 114910844559503) (lf 100066497396790) (lf 114910844559503) (lf 114910844559503)) (node (lf 92487031319406406334308386) (lf 954873077803057180) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858284177) (lf 87970057486344) (lf 114912858284177) (lf 114912858284177)) (node (lf 3391763) (lf 855777398426681386) (lf 3391763) (lf 3391763))) (node (node (lf 48929945329673) (lf 819734300642738192) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 7822338308443889827870) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 846754804666581004) (lf 778319) (lf 778319)) (node (lf 3375425) (lf 765702100364902436) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926082057) (lf 89619861569552) (lf 1062946280492073002) (lf 40134926082057)) (node (lf 6912548903) (lf 756688304577249304) (lf 6912548903) (lf 6912548903)) (node (lf 125908377182341) (lf 954862082686713908) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941613) (lf 936836692953399310) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 878300893987373086) (lf 1098981675117740082) (lf 112711552868493)) (node (lf 103915728511147) (lf 92363272028188) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301325) (lf 7822347338732888768584) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389615723) (lf 1062946279015677972) (lf 8389615723) (lf 8389615723))) (node (node (lf 1204243) (lf 954870335869190202) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 6862945487022662680606) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 8781388844198808289288) (lf 121510330671253) (lf 121510330671253)) (node (lf 3473693) (lf 134152231059572) (lf 3473693) (lf 3473693))) (node (node (lf 2080595987) (lf 7526983229984559317008) (lf 2080595987) (lf 2080595987)) (node (lf 11585104749883086422042) (lf 7822194198753371848744) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892547) (lf 936836692819181580) (lf 1892547) (lf 1892547)) (node (lf 3539273) (lf 7231925407792333471780) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 9002812838871671652388) (lf 90117)) (node (lf 10671579275) (lf 6346436645261274316816) (lf 10671579275) (lf 10671579275)) (node (lf 138001528627387) (lf 810740296198815784) (lf 138001528627387) (lf 138001528627387)) (node (lf 1990851) (lf 6567779557548658819084) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869320014209030) (lf 878304191582781456) (lf 103365501976618) (lf 79791760605869320014209030)) (node (lf 127005875314855) (lf 6715389545532692463640) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 954862083492184116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389501005) (lf 846766899428884494) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891648401546) (lf 86865713848350) (lf 104466221613112) (lf 918828891648401546)) (node (lf 130303739125925) (lf 92365419511836) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 927853679867445324) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056427) (lf 8707664924895688933396) (lf 2056427) (lf 2056427))) (node (node (lf 12013707411) (lf 112161125400640) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 756691605259616286) (lf 64324987412501) (lf 64324987412501)) (node (lf 134155184283796) (lf 7010510420318724866056) (lf 134155184283796) (lf 134155184283796)) (node (lf 3440927) (lf 1044932980823097394) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3318163) (lf 8707718976887310499876) (lf 1335443)) (node (lf 10805829787) (lf 837748699823554576) (lf 10805829787) (lf 10805829787)) (node (lf 12685099188) (lf 92365419708456) (lf 12685099188) (lf 12685099188)) (node (lf 15638241445) (lf 765688906225369100) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261243017) (lf 107212584779800) (lf 8781695107665167712298) (lf 110512261243017)) (node (lf 57727112224777) (lf 7600878297068635340824) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 7822320307239519846454) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 909415) (lf 846774596010393614) (lf 909415) (lf 909415))) (node (node (lf 113809185431687) (lf 107212987924510) (lf 936853188714823742) (lf 113809185431687)) (node (lf 8707709976289488486540) (lf 927840484519739420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532717199) (lf 720652915320127496) (lf 131405532717199) (lf 131405532717199)) (node (lf 3195139) (lf 765702107344224292) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 109957605818435) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 810734802667208734) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 7674647250169005228040) (lf 761883) (lf 761883)) (node (lf 3506473) (lf 130854501482606) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11074084997) (lf 3342701) (lf 1071953479478394918) (lf 11074084997)) (node (lf 352291) (lf 711652306021744664) (lf 352291) (lf 352291)) (node (lf 12819325087) (lf 918828887084367916) (lf 12819325087) (lf 12819325087)) (node (lf 7047274569) (lf 855760899175546892) (lf 7047274569) (lf 7047274569))) (node (node (lf 10403045515) (lf 98966985670684) (lf 107764757430340) (lf 10403045515)) (node (lf 8560081976655523119240) (lf 7600959361861928157208) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893214411) (lf 102261024358458) (lf 13893214411) (lf 13893214411)) (node (lf 16846332147) (lf 747685509006147604) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225023080250851336) (lf 98960543318068) (lf 1071986466303623276) (lf 1225023080250851336)) (node (lf 97318323159184) (lf 954865381221548060) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750395977) (lf 8559928836122088685576) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178765) (lf 103365234393126) (lf 3178765) (lf 3178765))) (node (node (lf 1302681) (lf 6641512492847125954576) (lf 1302681) (lf 1302681)) (node (lf 11437512781245968695334) (lf 918821190502973470) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8389402717) (lf 8560145008904202862600) (lf 8389402717) (lf 8389402717)) (node (lf 3424567) (lf 792724804888477732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1171591) (lf 3219847) (lf 8560145025396877279270) (lf 1171591)) (node (lf 125906229469349) (lf 6715326495137909162008) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 7822239241346715402292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 8781695091172493295628) (lf 7449960491) (lf 7449960491))) (node (node (lf 80999653353768227677749252) (lf 116559171977244) (lf 1071984266475061352) (lf 80999653353768227677749252)) (node (lf 1053936882281627786) (lf 837756396002066460) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114897932) (lf 954875276826345536) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662517) (lf 7674584206371291693076) (lf 16443662517) (lf 16443662517))) (node (node (lf 114909770817677) (lf 954870335600754742) (lf 114909770817677) (lf 114909770817677)) (node (lf 133603213615283) (lf 112156629106716) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912656949392) (lf 1062937482117349384) (lf 114912656949392) (lf 114912656949392)) (node (lf 3293461) (lf 1071950180540858410) (lf 3293461) (lf 3293461))) (node (node (lf 1261056277933662216) (lf 927820693310242832) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 35737953443865) (lf 927828392979054622) (lf 35737953443865) (lf 35737953443865)) (node (lf 1585320401457348688) (lf 792714907673067532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522881) (lf 96768029556772) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1044925280483213348) (lf 1106053)) (node (lf 837756402512576650) (lf 774698307187736592) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 7527091329569755938856) (lf 105015911276699) (lf 105015911276699)) (node (lf 7852597349) (lf 7231862344203410636812) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499207) (lf 79171279937552) (lf 1062942977796014122) (lf 110510650499207)) (node (lf 1035920284480454790) (lf 6715425574329711493144) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302181895) (lf 7527109351664846848054) (lf 5302181895) (lf 5302181895)) (node (lf 110016824868412175078228012) (lf 8560036925811680657422) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1140973579) (lf 900809546275553310) (lf 130854501072952) (lf 1140973579)) (node (lf 97318390243469) (lf 94562295316508) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 954876377143345230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 14020088513050675347548) (lf 936830091722686484) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944596496403) (lf 116553870213155) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987297813) (lf 774706001621647390) (lf 64324987297813) (lf 64324987297813)) (node (lf 974937) (lf 792727002032717832) (lf 974937) (lf 974937)) (node (lf 3178789) (lf 104464342564920) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3473761) (lf 9003074047650059616292) (lf 872488965)) (node (lf 12819112095) (lf 927820693310537744) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 954855488301465640) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 8560054939110678544396) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793297612932) (lf 954870333587488792) (lf 1044932981896839218) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 837753097870065688) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 918834385984782390) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344877774) (lf 855787292823371790) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 711647915559436422) (lf 92363272028195) (lf 1098982775300456510) (lf 711647915559436422)) (node (lf 2886000655) (lf 837769590141796380) (lf 2886000655) (lf 2886000655)) (node (lf 130855844044942) (lf 630578718380752904) (lf 130855844044942) (lf 130855844044942)) (node (lf 3285391) (lf 103365100175396) (lf 3285391) (lf 3285391))) (node (node (lf 117108257235091) (lf 954876383787122766) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 7527091324072197799966) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007643) (lf 936823494652919816) (lf 1007643) (lf 1007643)) (node (lf 3391789) (lf 1062953976402378814) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 103365233541158) (lf 13221601413)) (node (lf 1400995) (lf 819738698689249304) (lf 1400995) (lf 1400995)) (node (lf 175926223028280) (lf 94566322012204) (lf 175926223028280) (lf 175926223028280)) (node (lf 13282128667113555558440) (lf 1098955282677432332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624500363) (lf 102265520603164) (lf 130854501613678) (lf 13624500363)) (node (lf 1400875) (lf 7822338305145354944536) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 918836585008037946) (lf 13893197963) (lf 13893197963)) (node (lf 2007157) (lf 87970862792724) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015053) (lf 98962489499700) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318323159184) (lf 112155286831132) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436448785) (lf 666607515399782408) (lf 5436448785) (lf 5436448785)) (node (lf 3326221) (lf 1062940782262845478) (lf 3326221) (lf 3326221))) (node (node (lf 1499283) (lf 7526956208386795044880) (lf 1499283) (lf 1499283)) (node (lf 12282388647) (lf 86869740617758) (lf 12282388647) (lf 12282388647)) (node (lf 6241820701) (lf 8781587002582412951560) (lf 6241820701) (lf 6241820701)) (node (lf 3277113) (lf 7010510435711887654948) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40133315338247) (lf 3441021) (lf 8707908129171172032550) (lf 40133315338247)) (node (lf 6641602578041397330052) (lf 7526983234382605828120) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 7527109350565335220276) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726059) (lf 747685508603494414) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017453136196747268) (lf 10939531292) (lf 1062947375842525234) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 927828389891653660) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 113256140750912) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443416757) (lf 8707610881700160389140) (lf 16443416757) (lf 16443416757))) (node (node (lf 114910844559497) (lf 102258876825635) (lf 114910844559497) (lf 114910844559497)) (node (lf 133603213598867) (lf 113258019799068) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327403610133) (lf 6567779555349635563528) (lf 64327403610133) (lf 64327403610133)) (node (lf 3424537) (lf 12617908384) (lf 3424537) (lf 3424537))) (node (node (lf 88520954912905) (lf 6198817656675055681552) (lf 88520954912905) (lf 88520954912905)) (node (lf 11511056563710483300376) (lf 6641602578033813061672) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1892581) (lf 765699906978791436) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 1044931881579905060) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 855787294299766820) (lf 1597573)) (node (lf 1279072873654468620) (lf 810727104206766096) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 138001260109995) (lf 837761893963087912) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 9002749775282748817420) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 107212584484888) (lf 936852087995236394) (lf 84122371432581)) (node (lf 31338833174565) (lf 7527082313574408159256) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 837769594571014198) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307833233580) (lf 8560054940210190172174) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5301739535) (lf 927848736225869854) (lf 1098982770468175928) (lf 5301739535)) (node (lf 130304007577741) (lf 954857684640038940) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028331806735) (lf 91270203203622) (lf 61028331806735) (lf 61028331806735)) (node (lf 1711436585663037532) (lf 936852086518841364) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 46732801122323) (lf 10939531328) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996995733) (lf 6715425577628246376478) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288981) (lf 8781415865796572561416) (lf 6510288981) (lf 6510288981)) (node (lf 3309861) (lf 129753110380600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 846770199574429734) (lf 1409392645)) (node (lf 855771900802187406) (lf 7527172381168909221904) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4362592311) (lf 6863008545114027376684) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 882802293383659532) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 107212585041944) (lf 12617908280) (lf 1006739467)) (node (lf 128104984289447) (lf 837753100017549336) (lf 128104984289447) (lf 128104984289447)) (node (lf 127556839309448) (lf 927841587118587958) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315726417) (lf 1062952875682791438) (lf 7315726417) (lf 7315726417))) (node (node (lf 927828394321764486) (lf 954870334661230632) (lf 1071964476071067716) (lf 927828394321764486)) (node (lf 4228177935) (lf 927841584031383580) (lf 4228177935) (lf 4228177935)) (node (lf 53331750412365) (lf 8559919828922833928200) (lf 53331750412365) (lf 53331750412365)) (node (lf 3350935) (lf 1044925284241702948) (lf 3350935) (lf 3350935))) (node (node (lf 117110136316053) (lf 116554675683395) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930803) (lf 819742001921966110) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810587) (lf 1098953083654176776) (lf 1810587) (lf 1810587)) (node (lf 3162419) (lf 1098986071956291652) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7231862348606289805445) (lf 3178869) (lf 1062940778772758566) (lf 7231862348606289805445)) (node (lf 88255274414894044227608610) (lf 918817891967795224) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 21475369016) (lf 954857685445673004) (lf 21475369016) (lf 21475369016)) (node (lf 15638241449) (lf 1044938477039058956) (lf 15638241449) (lf 15638241449))) (node (node (lf 42332338626571) (lf 4496818204) (lf 1044939578966605886) (lf 42332338626571)) (node (lf 3959775243) (lf 927825092565123096) (lf 3959775243) (lf 3959775243)) (node (lf 59928551710733) (lf 954865383906115642) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329300533) (lf 936836693356052500) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 114908697059465) (lf 837769597188259894) (lf 114908697059465) (lf 114908697059465)) (node (lf 63225610018867) (lf 8322023452) (lf 63225610018867) (lf 63225610018867)) (node (lf 6510223377) (lf 765699906710355976) (lf 6510223377) (lf 6510223377)) (node (lf 3457297) (lf 801734202898137130) (lf 3457297) (lf 3457297))) (node (node (lf 819742003801768070) (lf 756683904920027152) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 31339772813353) (lf 900806793335734302) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804045) (lf 6124958620587021942796) (lf 14832804045) (lf 14832804045)) (node (lf 3506491) (lf 9002758795676143108132) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 103365905563690) (lf 22541666230281)) (node (lf 8412526040113556504708) (lf 711652312329994264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 900818886352961588) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846250155) (lf 103364831592462) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552835723) (lf 13087244316) (lf 1044938479589195826) (lf 112711552835723)) (node (lf 1351139264859291660) (lf 774711497837576220) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 130306155323589) (lf 8322285632) (lf 130306155323589) (lf 130306155323589)) (node (lf 1999080) (lf 96766955814932) (lf 1999080) (lf 1999080))) (node (node (lf 7674638247921714299016) (lf 900827140340645946) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929061900174174208146) (lf 6346436652957855711262) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632852) (lf 7231862342004387381256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3375389) (lf 127555161292904) (lf 3375389) (lf 3375389))) (node (node (lf 1946378259) (lf 6862900443329807499280) (lf 1946378259) (lf 1946378259)) (node (lf 11585104751532957909034) (lf 7379472340983537303592) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876131) (lf 103364831576076) (lf 1876131) (lf 1876131)) (node (lf 3424585) (lf 801730897383931940) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1062952877159186468) (lf 1597575)) (node (lf 1288081174635470874) (lf 7527091316375616405520) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 9224227824150619963546) (lf 900812289283194920) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 7674593209172499939340) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111941) (lf 878304192119652376) (lf 1098981674580869162) (lf 110512261111941)) (node (lf 57728185999399) (lf 6863008534118911098904) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 954863182198341686) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 936845489046421518) (lf 1957999) (lf 1957999))) (node (node (lf 81605370651179753903570950) (lf 89620801650718) (lf 1098992666072973368) (lf 81605370651179753903570950)) (node (lf 130304812884109) (lf 837768490630152220) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929432590) (lf 855775195041349670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282943) (lf 7674701299961603538964) (lf 16846282943) (lf 16846282943))) (node (node (lf 46730922074117) (lf 8322048064) (lf 46730922074117) (lf 46730922074117)) (node (lf 134702322573461) (lf 7527082316872943042590) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288921) (lf 936845488643768328) (lf 6510288921) (lf 6510288921)) (node (lf 3309863) (lf 107764757299268) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3539303) (lf 855780697364217894) (lf 4630683653)) (node (lf 10805821584) (lf 927820694518611984) (lf 10805821584) (lf 10805821584)) (node (lf 34638576148511) (lf 819749696624312364) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638257831) (lf 1071953477733564428) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 92369915805724) (lf 129754184122424) (lf 9597722763)) (node (lf 128104447385737) (lf 954846689523925016) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 900822184887844922) (lf 5302231115) (lf 5302231115)) (node (lf 202317522337872) (lf 8707908115977032499214) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 44531361898509) (lf 107213927448620) (lf 1098992670905106512) (lf 44531361898509)) (node (lf 1360147563424301070) (lf 102258876825628) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 44535523123217) (lf 6124958618387998687240) (lf 44535523123217) (lf 44535523123217)) (node (lf 3211529) (lf 765703206855852070) (lf 3211529) (lf 3211529))) (node (node (lf 954862087250813074) (lf 8322285635) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65425170178103) (lf 7822257243650597011486) (lf 65425170178103) (lf 65425170178103)) (node (lf 137453719077018) (lf 1044938476770623496) (lf 137453719077018) (lf 137453719077018)) (node (lf 3375413) (lf 1098992669026058320) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3342709) (lf 882808892198256678) (lf 2617368583)) (node (lf 99517413531813) (lf 83571205439512) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 819754092523339828) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 8560145011103226118156) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 112163272884252) (lf 1044949474571255888) (lf 42333143965709)) (node (lf 129205167038635) (lf 756691601501437980) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551661581) (lf 954873077803057216) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724904574675183108148) (lf 792723704303091732) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88520417976457) (lf 107214598045750) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031301390908245950482) (lf 109957605818396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724066449) (lf 103364831543304) (lf 114912724066449) (lf 114912724066449)) (node (lf 3522835) (lf 882798996190953514) (lf 3522835) (lf 3522835))) (node (node (lf 1261038683667202056) (lf 837748699420655632) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 31339772715033) (lf 918821191845249054) (lf 31339772715033) (lf 31339772715033)) (node (lf 778271) (lf 8559928838321111941132) (lf 778271) (lf 778271)) (node (lf 3408193) (lf 846770199440212004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79790579942186610048679940) (lf 107212047613968) (lf 1071953479746830378) (lf 79790579942186610048679940)) (node (lf 3691307015) (lf 7379454317788934766616) (lf 3691307015) (lf 3691307015)) (node (lf 8412670172896167502018) (lf 98962489475124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389501035) (lf 1071944681774759950) (lf 8389501035) (lf 8389501035))) (node (node (lf 112711552835717) (lf 819744752982736926) (lf 9002866889763781591090) (lf 112711552835717)) (node (lf 97318390292621) (lf 900812289282998300) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 927851480844189768) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389615675) (lf 1071953478270435348) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 107214866743354) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 756691603112132638) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206549) (lf 6272640657369000624136) (lf 134705007206549) (lf 134705007206549)) (node (lf 3490077) (lf 97867272749106) (lf 3490077) (lf 3490077))) (node (node (lf 2080595979) (lf 7600770206279531741200) (lf 2080595979) (lf 2080595979)) (node (lf 94905178124557991190806554) (lf 774711501327269928) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892515) (lf 1044923083876270092) (lf 1892515) (lf 1892515)) (node (lf 3244363) (lf 7674647265562168016932) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 103365099323428) (lf 155653)) (node (lf 12550660251) (lf 756683906530738192) (lf 12550660251) (lf 12550660251)) (node (lf 103916399648939) (lf 810740298346299432) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 738667308461096972) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869320014209028) (lf 89619861864464) (lf 882798990016839722) (lf 79791760605869320014209028)) (node (lf 127004935774343) (lf 774702703086764056) (lf 127004935774343) (lf 127004935774343)) (node (lf 5302198343) (lf 98964368785460) (lf 5302198343) (lf 5302198343)) (node (lf 8389500973) (lf 8781388847497343172622) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828891447050372) (lf 89620801388574) (lf 114361826410552) (lf 918828891447050372)) (node (lf 130304812884139) (lf 92367298560028) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854109071898132676) (lf 954875277631717452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056379) (lf 9002812830075578630164) (lf 2056379) (lf 2056379))) (node (node (lf 1466515) (lf 112163272884288) (lf 1466515) (lf 1466515)) (node (lf 31339638464533) (lf 756691607138664478) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154714382484) (lf 7674593206973476683784) (lf 134154714382484) (lf 134154714382484)) (node (lf 3473695) (lf 1062947379332612146) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3375457) (lf 8560226089090658467876) (lf 1597587)) (node (lf 88521357615247) (lf 837748701971038224) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685099180) (lf 92367298756648) (lf 12685099180) (lf 12685099180)) (node (lf 16443613413) (lf 846770197829599244) (lf 16443613413) (lf 16443613413))) (node (node (lf 6198790635083801870468) (lf 900827138058944536) (lf 8781713122063677227050) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 7822239225953552613400) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 900819987475267638) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 909391) (lf 9002812826777043746830) (lf 909391) (lf 909391))) (node (node (lf 113810124972175) (lf 774711505823563816) (lf 1044939579771912254) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 954862082686615580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855844045002) (lf 6124949611188743929864) (lf 130855844045002) (lf 130855844045002)) (node (lf 3219847) (lf 96768030408740) (lf 3219847) (lf 3219847))) (node (node (lf 83418980840614172431630340) (lf 112156629106723) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 846776247694688404) (lf 6863008537417445982238) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007699) (lf 9002812823478508863496) (lf 1007699) (lf 1007699)) (node (lf 3522857) (lf 134153036365940) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 801731996895559718) (lf 13221568645)) (node (lf 417827) (lf 756688302966538264) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 927836086473326636) (lf 12819292319) (lf 12819292319)) (node (lf 7047274537) (lf 882782497342423052) (lf 7047274537) (lf 7047274537))) (node (node (lf 11476787339) (lf 107214463729692) (lf 114361827197008) (lf 11476787339)) (node (lf 1044928033423917192) (lf 7822320290746845429784) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 102262903406650) (lf 15772262603) (lf 15772262603)) (node (lf 16443662515) (lf 765699907515662356) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023080250834952) (lf 107214463828020) (lf 1099008064067895404) (lf 1225023080250834952)) (node (lf 11879678120) (lf 102261024309276) (lf 11879678120) (lf 11879678120)) (node (lf 5436448841) (lf 8707502788712033533960) (lf 5436448841) (lf 5436448841)) (node (lf 3195149) (lf 882796797167697958) (lf 3195149) (lf 3195149))) (node (node (lf 1253511) (lf 6715299469142098378768) (lf 1253511) (lf 1253511)) (node (lf 11437512784544570728486) (lf 927828389891932190) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 6510321693) (lf 7674728314962298044424) (lf 6510321693) (lf 6510321693)) (node (lf 3178809) (lf 6567788577942053109796) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 8560226090190170095654) (lf 11208351879)) (node (lf 99517413499013) (lf 6862900447727854010392) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 819754094670823476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 8781713105571002810380) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000833945388945089052676) (lf 116553870237724) (lf 1071986465498316908) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 86865713807388) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 112156629106752) (lf 114912724082885) (lf 114912724082885)) (node (lf 134706483601589) (lf 9002749779680795328532) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114910844559501) (lf 100062001020963) (lf 114910844559501) (lf 114910844559501)) (node (lf 133602810945683) (lf 112158508154908) (lf 133602810945683) (lf 133602810945683)) (node (lf 696403) (lf 1098966279136378888) (lf 696403) (lf 696403)) (node (lf 3326229) (lf 1098971778305130538) (lf 3326229) (lf 3326229))) (node (node (lf 10805780629) (lf 954842291477118992) (lf 10805780629) (lf 10805780629)) (node (lf 94298575369917379513745432) (lf 954849988864278558) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1585320401457315920) (lf 846758103201513484) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 103365905514532) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 1062939679261130788) (lf 1138821)) (node (lf 1279038238836817932) (lf 774698309066784784) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 7822239234749645635624) (lf 105015911211163) (lf 105015911211163)) (node (lf 7047258181) (lf 7674584201973245181964) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325703) (lf 79171280199696) (lf 1098971775351849002) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 6862999526919656341528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912794631) (lf 7600896327959819272246) (lf 6912794631) (lf 6912794631)) (node (lf 130307900154029) (lf 765690005736996878) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973575) (lf 900827138461597726) (lf 134153036005432) (lf 1140973575)) (node (lf 130304007577765) (lf 900814488306286620) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 954876379022393422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1711436586065756268) (lf 1062930883168108564) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 46730922074131) (lf 116559171977280) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363716797751741530132) (lf 7822194193255813709854) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 680007) (lf 765686707202113544) (lf 680007) (lf 680007)) (node (lf 3195173) (lf 107762877497400) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 9003083054849314373668) (lf 1409359877)) (node (lf 105014166282383) (lf 954842291477413904) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244535) (lf 92367299018792) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443547813) (lf 8781415867995595816972) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399558) (lf 83569326448664) (lf 1062947380406353970) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 7379535382582227583000) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 918834387863830582) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976937) (lf 882808890587643918) (lf 7449976937) (lf 7449976937))) (node (node (lf 7600770206283894702214) (lf 92369916002344) (lf 936856487249707076) (lf 7600770206283894702214)) (node (lf 7449436199) (lf 100059853537308) (lf 7449436199) (lf 7449436199)) (node (lf 130855776895118) (lf 846753704886501384) (lf 130855776895118) (lf 130855776895118)) (node (lf 3293443) (lf 855774099891798052) (lf 3293443) (lf 3293443))) (node (node (lf 117110136283283) (lf 113262784675918) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 7600878300367170224158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608356753915930) (lf 1044909887320424456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3457325) (lf 936856485370658884) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 855775192826708006) (lf 11074183301)) (node (lf 1466531) (lf 837753097467166744) (lf 1466531) (lf 1466531)) (node (lf 175926223028280) (lf 900814491796176940) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257865) (lf 855787292689154060) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 107214866432028) (lf 134153036497012) (lf 7453250302387237781643)) (node (lf 3959791659) (lf 918817893310365720) (lf 3959791659) (lf 3959791659)) (node (lf 15772246155) (lf 918836586887086138) (lf 15772246155) (lf 15772246155)) (node (lf 68727329415253) (lf 103364831641620) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114908697059469) (lf 107214464090164) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 113254932676636) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 7674512142180183867400) (lf 6510223433) (lf 6510223433)) (node (lf 3162383) (lf 1071947981517602854) (lf 3162383) (lf 3162383))) (node (node (lf 1302663) (lf 7822104113566684741648) (lf 1302663) (lf 1302663)) (node (lf 12819292327) (lf 7527172388865490616350) (lf 12819292327) (lf 12819292327)) (node (lf 8389369933) (lf 9002947931467330224136) (lf 8389369933) (lf 8389369933)) (node (lf 3359035) (lf 7674593222366639472676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666164743) (lf 3473789) (lf 8781695105466144456742) (lf 22541666164743)) (node (lf 8412526040113757855906) (lf 7600770210677578252312) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 112713432342661) (lf 7600896326860307644468) (lf 112713432342661) (lf 112713432342661)) (node (lf 16846282987) (lf 765699907113009166) (lf 16846282987) (lf 16846282987))) (node (node (lf 81000834017453136398098436) (lf 6442999836) (lf 1098976173398360114) (lf 81000834017453136398098436)) (node (lf 59926403964965) (lf 954849988058529820) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 113258019799104) (lf 112713566560397) (lf 112713566560397)) (node (lf 1103514964915290292) (lf 765693304271880212) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114910844690577) (lf 102265520652346) (lf 114910844690577) (lf 114910844690577)) (node (lf 6863008549520194945170) (lf 116554675683356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327135043605) (lf 738665109437841416) (lf 64327135043605) (lf 64327135043605)) (node (lf 3473689) (lf 104465417109566) (lf 3473689) (lf 3473689))) (node (node (lf 87971199090824) (lf 6346391609265000529936) (lf 87971199090824) (lf 87971199090824)) (node (lf 1531963) (lf 6715389554328785485864) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 96767761809420) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 1062946280089419812) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 882808892064038948) (lf 1138823)) (node (lf 1279072873654419468) (lf 810727106085814288) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7010609527555859234970) (lf 7527109343968265453608) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 792724803277864972) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454789) (lf 734173610880778264) (lf 1044938479052324906) (lf 92918464454789)) (node (lf 22542605918217) (lf 7822230218754297856024) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 900819985864589366) (lf 57729796874309) (lf 57729796874309)) (node (lf 1067481769849749676) (lf 8781415869095107444750) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43432789794823) (lf 954852741804097566) (lf 1062957271447273528) (lf 43432789794823)) (node (lf 103915460010125) (lf 94564442800156) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 11812470879) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056431) (lf 1044938477575929876) (lf 2056431) (lf 2056431))) (node (node (lf 15944596496389) (lf 13087014976) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702859460787) (lf 6862999530218191224862) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973385289) (lf 96766150508552) (lf 5973385289) (lf 5973385289)) (node (lf 3326245) (lf 130852622024760) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3228003) (lf 801737501835673638) (lf 2483134469)) (node (lf 88521357598865) (lf 900799096754339856) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356211743) (lf 819749694476828716) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047274535) (lf 936845488912203788) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 107212585271320) (lf 104465416306744) (lf 2885787659)) (node (lf 128104447402121) (lf 900803493190172696) (lf 128104447402121) (lf 128104447402121)) (node (lf 127557309112456) (lf 954863183003811894) (lf 127557309112456) (lf 127557309112456)) (node (lf 1657385143260479568) (lf 1071960074937548814) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 927828394254614662) (lf 94568939257900) (lf 1044949475376562256) (lf 927828394254614662)) (node (lf 7449600039) (lf 954863182198259740) (lf 7449600039) (lf 7449600039)) (node (lf 5436465229) (lf 8707493781512778776584) (lf 5436465229) (lf 5436465229)) (node (lf 3514795) (lf 1062939682751217700) (lf 3514795) (lf 3514795))) (node (node (lf 117110136283269) (lf 116561319559252) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796967) (lf 837756396404949022) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056395) (lf 855787292420718600) (lf 2056395) (lf 2056395)) (node (lf 3195187) (lf 1044949473497514064) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3195253) (lf 1071947978161717286) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 927825091356753944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 954857687324721196) (lf 565315) (lf 565315)) (node (lf 128108474212521) (lf 1062952875548573708) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42333143932939) (lf 13086752796) (lf 1062953977476120638) (lf 42333143932939)) (node (lf 7181131819) (lf 954846690329395224) (lf 7181131819) (lf 7181131819)) (node (lf 59928820162629) (lf 102262903668794) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727329169461) (lf 1044923084413141012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 97317584773263) (lf 837769590745808950) (lf 97317584773263) (lf 97317584773263)) (node (lf 63225878470707) (lf 918844280247222300) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858317001) (lf 96767761776648) (lf 114912858317001) (lf 114912858317001)) (node (lf 3490065) (lf 93469226237994) (lf 3490065) (lf 3490065))) (node (node (lf 1253401) (lf 774698303697944592) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 900806795214782494) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832795852) (lf 6272532573176966791180) (lf 14832795852) (lf 14832795852)) (node (lf 3522875) (lf 792727003911766052) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852274697) (lf 107214866432035) (lf 855780697632653354) (lf 40133852274697)) (node (lf 1368103) (lf 6346436649659320827928) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 918833285130879028) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772246187) (lf 855771899660582926) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 756694358199435294) (lf 1062952878098710578) (lf 95117487743109)) (node (lf 1351139264859242508) (lf 819747494782369820) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 114912724033677) (lf 7600977402648716738632) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056315) (lf 103365905383444) (lf 2056315) (lf 2056315))) (node (node (lf 7674638256168252850316) (lf 918841538850160698) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8929061901273685835922) (lf 6641584558137745408030) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726246480931749908) (lf 7674584199774221926408) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3391773) (lf 129754184548460) (lf 3391773) (lf 3391773))) (node (node (lf 1946378251) (lf 711647910256951312) (lf 1946378251) (lf 1946378251)) (node (lf 11585104751532957909018) (lf 7527046293573482151976) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925351) (lf 855771899526365196) (lf 1925351) (lf 1925351)) (node (lf 3457353) (lf 846774597486788644) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1071960076413943844) (lf 1204363)) (node (lf 10551960982613777399822) (lf 7822239221555506102288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224218816401005428890) (lf 918826688061112360) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15906709733) (lf 8560036924712169029644) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001391241) (lf 83567178965016) (lf 8707718980185845383210) (lf 92919001391241)) (node (lf 57727112241161) (lf 819738699360550936) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 100062001102902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960527) (lf 1044931880103510030) (lf 7449960527) (lf 7449960527))) (node (node (lf 87420906365067) (lf 86867861594142) (lf 1062977062656868408) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 98960341893148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967755) (lf 1071947978162036774) (lf 131405666967755) (lf 131405666967755)) (node (lf 16779165886) (lf 9002947938064399990804) (lf 16779165886) (lf 16779165886))) (node (node (lf 46732801155093) (lf 13087244352) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 7600869293167915466782) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973286937) (lf 1044931879700856840) (lf 5973286937) (lf 5973286937)) (node (lf 3375401) (lf 114361827065936) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 936845490657034278) (lf 4630814725)) (node (lf 10805772432) (lf 954842292282884112) (lf 10805772432) (lf 10805772432)) (node (lf 4228341791) (lf 819749698503360556) (lf 4228341791) (lf 4228341791)) (node (lf 16040911015) (lf 801717703244398604) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 107213658325020) (lf 130853695766584) (lf 10403029131)) (node (lf 128104984289417) (lf 83569326686232) (lf 128104984289417) (lf 128104984289417)) (node (lf 7181295691) (lf 918836583665762362) (lf 7181295691) (lf 7181295691)) (node (lf 202317388120144) (lf 8781695092272004923406) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 44531361898505) (lf 878301994975412276) (lf 1062977068025610344) (lf 44531361898505)) (node (lf 1360147564766511118) (lf 900822184887795740) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 6510223439) (lf 6272532570977943535624) (lf 6510223439) (lf 6510223439)) (node (lf 3260681) (lf 96768164626470) (lf 3260681) (lf 3260681))) (node (node (lf 954862087049461892) (lf 13087244384) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307680295) (lf 837756398552432670) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810525) (lf 1062952875280138248) (lf 1810525) (lf 1810525)) (node (lf 3391797) (lf 1062977066146562152) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 936852087726800934) (lf 9597689991)) (node (lf 95119098552453) (lf 6198817661073102192664) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 7379517383576880857140) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 8707718963693170966540) (lf 7315742795) (lf 7315742795))) (node (node (lf 42334217707533) (lf 113260637044764) (lf 1062963873080770640) (lf 42334217707533)) (node (lf 129204227498123) (lf 774706000279355420) (lf 129204227498123) (lf 129204227498123)) (node (lf 100344827939109294114947140) (lf 109957605818432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 112434676543674628493180980) (lf 6567779561946705330196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 97316510998665) (lf 900827140072210486) (lf 97316510998665) (lf 97316510998665)) (node (lf 102816619602099) (lf 109959484866588) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912791199944) (lf 882793497022201864) (lf 114912791199944) (lf 114912791199944)) (node (lf 3178773) (lf 936842191719497770) (lf 3178773) (lf 3178773))) (node (node (lf 1261056275853246472) (lf 79169132396560) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 35737953542185) (lf 918821193724297246) (lf 35737953542185) (lf 35737953542185)) (node (lf 12986944728738600517712) (lf 8707502790911056789516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440961) (lf 7010528450110397169700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760533807327459983364) (lf 734173610343907344) (lf 801734195918815274) (lf 79791760533807327459983364)) (node (lf 6912663591) (lf 7600815246673852039192) (lf 6912663591) (lf 6912663591)) (node (lf 7822338331541218279556) (lf 98964368523316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742797) (lf 1098966279539032078) (lf 7315742797) (lf 7315742797))) (node (node (lf 774698310208405636) (lf 878301993499017246) (lf 9002947954557074407474) (lf 774698310208405636)) (node (lf 130304007577771) (lf 918826688060915740) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629957) (lf 954873078608461896) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255332411) (lf 1098975076034707476) (lf 8255332411) (lf 8255332411))) (node (node (lf 10109185075051814354963) (lf 107214866972730) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 64325255864371) (lf 7379454321087469649950) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 792724803009429512) (lf 134704470204565) (lf 134704470204565)) (node (lf 3522845) (lf 103366039699506) (lf 3522845) (lf 3522845))) (node (node (lf 3959676955) (lf 7822131135164449013776) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559987) (lf 774711503206318120) (lf 105016045559987) (lf 105016045559987)) (node (lf 1990891) (lf 1062937482385784844) (lf 1990891) (lf 1990891)) (node (lf 3293515) (lf 8560090981101837107236) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 855774093315080228) (lf 155659)) (node (lf 12550627475) (lf 6715389541134645952528) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 6863008542915004121128) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 846766899294666764) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 107212047908880) (lf 936842186350592042) (lf 84122371432583)) (node (lf 819747502366670982) (lf 774702705234247704) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6912811079) (lf 837769590544482358) (lf 6912811079) (lf 6912811079)) (node (lf 7315497005) (lf 792724803412082702) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401540) (lf 86865915412510) (lf 127555966140472) (lf 918828891648401540)) (node (lf 130303739125901) (lf 819749693805658140) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 954875279510765644) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846315707) (lf 103364025581588) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 113260637044800) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864357) (lf 6715389548831227346974) (lf 64325255864357) (lf 64325255864357)) (node (lf 729171) (lf 8560036922513145774088) (lf 729171) (lf 729171)) (node (lf 3490079) (lf 1098976176351641650) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 8707800041680603316260) (lf 7158066364012550996100)) (node (lf 105014166282395) (lf 900799095143661584) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916332548268) (lf 927833888658145320) (lf 103916332548268) (lf 103916332548268)) (node (lf 15906676933) (lf 7010528436916257636364) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379382255801213173892) (lf 918841536568459288) (lf 97868346490930) (lf 7379382255801213173892)) (node (lf 10920940896786378440740) (lf 819738701508034584) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107132035269) (lf 900819989354315830) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943823) (lf 103363622928398) (lf 16040943823) (lf 16040943823))) (node (node (lf 113810124955787) (lf 878296496611885096) (lf 1062953978281427006) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 98962489376796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114363102478478) (lf 6272523563778688778248) (lf 114363102478478) (lf 114363102478478)) (node (lf 3227907) (lf 801730904363253796) (lf 3227907) (lf 3227907))) (node (node (lf 83418980840616371454885892) (lf 112156629106755) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098981675319574692) (lf 819741997895434270) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1007691) (lf 103363220275208) (lf 1007691) (lf 1007691)) (node (lf 3162411) (lf 882809991307231294) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 846774597621006374) (lf 10000375941)) (node (lf 1351843) (lf 774702701744455704) (lf 1351843) (lf 1351843)) (node (lf 105015844192414) (lf 954857684640202796) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047258185) (lf 1044912086343680012) (lf 7047258185) (lf 7047258185))) (node (node (lf 13624270987) (lf 100066497314844) (lf 127555966730344) (lf 13624270987)) (node (lf 1044931881915957384) (lf 900803494800850968) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13758980235) (lf 7600959380553625829434) (lf 13758980235) (lf 13758980235)) (node (lf 16846315699) (lf 96767761874964) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 927848737702264884) (lf 8707908152260916215888) (lf 79724190736521)) (node (lf 11879678096) (lf 102262903357468) (lf 11879678096) (lf 11879678096)) (node (lf 6510223437) (lf 8781289765007005958152) (lf 6510223437) (lf 6510223437)) (node (lf 3244301) (lf 936839992696242214) (lf 3244301) (lf 3244301))) (node (node (lf 1499289) (lf 6862873421732043227152) (lf 1499289) (lf 1499289)) (node (lf 105015642841255) (lf 954849988058808350) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820749) (lf 8560226073697495678984) (lf 6241820749) (lf 6241820749)) (node (lf 3211577) (lf 747687701855387684) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1368199) (lf 3391869) (lf 8707800042780114944038) (lf 1368199)) (node (lf 125906229502117) (lf 711652308303462424) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 819754096549871668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846266603) (lf 720657313769357326) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017446539126980612) (lf 116561319460892) (lf 103366038847538) (lf 81000834017446539126980612)) (node (lf 1053944578863022218) (lf 900806791724777500) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323595) (lf 112158508154944) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443547861) (lf 747678905762365460) (lf 16443547861) (lf 16443547861))) (node (node (lf 97317584773257) (lf 100062001127478) (lf 97317584773257) (lf 97317584773257)) (node (lf 102816619585683) (lf 954876376337989660) (lf 102816619585683) (lf 102816619585683)) (node (lf 679955) (lf 6125057697579801018376) (lf 679955) (lf 679955)) (node (lf 3375385) (lf 97868347342898) (lf 3375385) (lf 3375385))) (node (node (lf 10268876937) (lf 79171279880208) (lf 10268876937) (lf 10268876937)) (node (lf 11511056563710617616424) (lf 954849990743326750) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 942183) (lf 738678309214519308) (lf 942183) (lf 942183)) (node (lf 3178821) (lf 855780697230000164) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1071946878650089508) (lf 1204357)) (node (lf 10478164980977407000588) (lf 6715425569931664982032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001528610987) (lf 819747497601056808) (lf 138001528610987) (lf 138001528610987)) (node (lf 7047258149) (lf 8560027917512914272268) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370119) (lf 107212048171024) (lf 855787294702420010) (lf 110511187370119)) (node (lf 1035927981061849222) (lf 810731500105793560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 7822257256844736544822) (lf 1646665) (lf 1646665)) (node (lf 130307497500845) (lf 846770197963816974) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080514063) (lf 918823944785068062) (lf 936853181466918968) (lf 2080514063)) (node (lf 103915728511117) (lf 918828887084204060) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 113258019946574) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1711436586065756252) (lf 1098959680723943444) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 29139004465171) (lf 116553870237760) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363716797751741415444) (lf 774706003769131038) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 974919) (lf 846770197561163784) (lf 974919) (lf 974919)) (node (lf 3227941) (lf 114359947362360) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 792727004045983782) (lf 2483101701)) (node (lf 10671579279) (lf 79171280175120) (lf 10671579279) (lf 10671579279)) (node (lf 4362592315) (lf 810742495222071340) (lf 4362592315) (lf 4362592315)) (node (lf 15369543845) (lf 96766418944012) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399556) (lf 89620398997528) (lf 1071954579661111346) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 7527109335172172431384) (lf 128104447402149) (lf 128104447402149)) (node (lf 127557309112516) (lf 7822347328837284118582) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449976913) (lf 936852086116188174) (lf 7449976913) (lf 7449976913))) (node (node (lf 927820697673220230) (lf 92363473551400) (lf 1044942878306795588) (lf 927820697673220230)) (node (lf 4228210703) (lf 900819985864507420) (lf 4228210703) (lf 4228210703)) (node (lf 1712209) (lf 7231754255613330292744) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 882795697656070180) (lf 3318163) (lf 3318163))) (node (node (lf 99516071190661) (lf 113262784905294) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319459988) (lf 7822239229252087496734) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810635) (lf 1062924286098341896) (lf 1810635) (lf 1810635)) (node (lf 3359023) (lf 1044942876427747396) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 936839987327336486) (lf 13221666949)) (node (lf 1351717) (lf 83567178907672) (lf 1351717) (lf 1351717)) (node (lf 21475369022) (lf 918828888426643500) (lf 21475369022) (lf 21475369022)) (node (lf 15638257833) (lf 882808890453426188) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 4295254044) (lf 882809992380973118) (lf 1155085)) (node (lf 3020251147) (lf 918817895189413912) (lf 3020251147) (lf 3020251147)) (node (lf 8634004080183119200394) (lf 927843784262795322) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727329415221) (lf 855771900063236116) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88520417992841) (lf 107214464319540) (lf 88520417992841) (lf 88520417992841)) (node (lf 32439284441139) (lf 116553870213148) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750363153) (lf 738678308946083848) (lf 53331750363153) (lf 53331750363153)) (node (lf 3375377) (lf 1098969579281874982) (lf 3375377) (lf 3375377))) (node (node (lf 1499295) (lf 684626314640162832) (lf 1499295) (lf 1499295)) (node (lf 104465887019174) (lf 7600959365160463040542) (lf 104465887019174) (lf 104465887019174)) (node (lf 6241755165) (lf 8781695088973470040072) (lf 6241755165) (lf 6241755165)) (node (lf 3391803) (lf 8560036937906308562980) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852209159) (lf 3506557) (lf 8781713119864653971494) (lf 40133852209159)) (node (lf 8412490009117514285188) (lf 7822131139562495524888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 837768493180338228) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943819) (lf 96767761825806) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 13087014940) (lf 855787295239290930) (lf 95117487743115)) (node (lf 59926403964941) (lf 86867861291036) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 116554675683392) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798647) (lf 846770198366470164) (lf 7986798647) (lf 7986798647))) (node (node (lf 6493974569610265067656) (lf 102259078201402) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8929061901273753084066) (lf 116556554731548) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102762974726248130400632900) (lf 846766899026231304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3490073) (lf 107763951992900) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 6641539514444890226704) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 6862963506918730334248) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990885) (lf 801728703997820940) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 1071953479344177188) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 936852087592583204) (lf 1204359)) (node (lf 1302559) (lf 6863008529720864587792) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029098) (lf 7822257249148155150376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 747674507715854348) (lf 7852564549) (lf 7852564549))) (node (node (lf 110510650499205) (lf 878288798956634136) (lf 1062952877561839658) (lf 110510650499205)) (node (lf 57727112241189) (lf 810731502253277208) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 918834384642506806) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833036972) (lf 103365905334286) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 5301723143) (lf 954870333990141982) (lf 1044949469739221048) (lf 5301723143)) (node (lf 130304812884133) (lf 94566321848348) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 12617777235) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056383) (lf 1062952876085444628) (lf 2056383) (lf 2056383))) (node (node (lf 29139004497941) (lf 8322023459) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 810734798640676894) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385241) (lf 103365905285128) (lf 5973385241) (lf 5973385241)) (node (lf 3162407) (lf 134151156957240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 96768163774502) (lf 4630618117)) (node (lf 88521290481808) (lf 7600977371862391160848) (lf 88521290481808) (lf 88521290481808)) (node (lf 4362592287) (lf 7527091331768779194412) (lf 4362592287) (lf 4362592287)) (node (lf 108203214782563847118569510) (lf 1044931879969292300) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5033271307) (lf 89620801110044) (lf 114361021104184) (lf 5033271307)) (node (lf 97318121808009) (lf 918817891968090136) (lf 97318121808009) (lf 97318121808009)) (node (lf 1044949476249731208) (lf 954863184882860086) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 202317522370664) (lf 8707800029585975410702) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1187857) (lf 107213926957100) (lf 1062963873886077008) (lf 1187857)) (node (lf 7449403407) (lf 100062001020956) (lf 7449403407) (lf 7449403407)) (node (lf 53331750412361) (lf 8781280757807751200776) (lf 53331750412361) (lf 53331750412361)) (node (lf 3547567) (lf 1071946882005975076) (lf 3547567) (lf 3547567))) (node (node (lf 810731505810817156) (lf 116561319788628) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508531) (lf 7379535385880762466334) (lf 65424767508531) (lf 65424767508531)) (node (lf 1663131) (lf 882808890184990728) (lf 1663131) (lf 1663131)) (node (lf 3227955) (lf 1062963872007028816) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1098969576328593446) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 954846689523630104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 94566322274348) (lf 614467) (lf 614467)) (node (lf 15638012073) (lf 1071960074803331084) (lf 15638012073) (lf 15638012073))) (node (node (lf 15944059559941) (lf 109964249595932) (lf 1062957276011003972) (lf 15944059559941)) (node (lf 90068884532266470469812234) (lf 954846692208443416) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388872717) (lf 918844280247222336) (lf 44535388872717) (lf 44535388872717)) (node (lf 13724936101522781798452) (lf 1062937482922655764) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 114909770817679) (lf 878304194132918326) (lf 114909770817679) (lf 114909770817679)) (node (lf 92484965266054652776169490) (lf 927851479636181020) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858316945) (lf 801728703729385480) (lf 114912858316945) (lf 114912858316945)) (node (lf 3522833) (lf 103365502828586) (lf 3522833) (lf 3522833))) (node (node (lf 31337759285257) (lf 810727101253779472) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 7600977379558972555294) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 792711609138135052) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 6567806592340562624548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 878285499884830736) (lf 1044931881982558250) (lf 40134926016521)) (node (lf 3691323431) (lf 6715371531134182948888) (lf 3691323431) (lf 3691323431)) (node (lf 125907840311429) (lf 927840484519837748) (lf 125907840311429) (lf 125907840311429)) (node (lf 9224444023324234301610) (lf 882793497424855054) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 878294296917508126) (lf 1071960077353467954) (lf 112709673787525)) (node (lf 97318390292645) (lf 837761893560287260) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960662733) (lf 918844281589432392) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389615731) (lf 1044931880506163220) (lf 8389615731) (lf 8389615731))) (node (node (lf 7674638256168252833928) (lf 927848738104918074) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482805) (lf 6715371534432717832222) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 8560027915313891016712) (lf 134705007206597) (lf 134705007206597)) (node (lf 3440925) (lf 130853696176238) (lf 3440925) (lf 3440925))) (node (node (lf 3959660571) (lf 7379409277394614468624) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957843482) (lf 7600833269868454576168) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 882793497290637324) (lf 1990887) (lf 1990887)) (node (lf 3490121) (lf 7010564478907416199204) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1098981674178215972) (lf 1335435)) (node (lf 1288081174635470862) (lf 819734303461523472) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 9224227823600260169882) (lf 927833887450071080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 8781397853597086302220) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187435657) (lf 89620398735384) (lf 8781587021274110623786) (lf 110511187435657)) (node (lf 31338833158153) (lf 7379517368183718068248) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135164195684672269221896) (lf 100063880151094) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 909419) (lf 1062946278613024782) (lf 909419) (lf 909419))) (node (node (lf 113809185431691) (lf 107212987695134) (lf 1099008059235991608) (lf 113809185431691)) (node (lf 8707709976289488486564) (lf 900818886352863260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 114354779979832) (lf 114912858300559) (lf 114912858300559)) (node (lf 3162371) (lf 9003074038853966594068) (lf 3162371) (lf 3162371))) (node (node (lf 29139004465157) (lf 954873085252239432) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859460773) (lf 7822230222052832739358) (lf 134702859460773) (lf 134702859460773)) (node (lf 761931) (lf 1062946278210371592) (lf 761931) (lf 761931)) (node (lf 3424553) (lf 127555966599272) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 1044931881714122790) (lf 9463472261)) (node (lf 303139) (lf 954842294161932304) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 837764092986343468) (lf 4228309023) (lf 4228309023)) (node (lf 130857454854310) (lf 9002812825677532119052) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 11476770955) (lf 94568939094044) (lf 134152230699064) (lf 11476770955)) (node (lf 792726454291169416) (lf 83571205734424) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302214667) (lf 927843783054721082) (lf 5302214667) (lf 5302214667)) (node (lf 8255348851) (lf 8781713106670514438158) (lf 8255348851) (lf 8255348851))) (node (node (lf 44531361882121) (lf 98960341893155) (lf 1071984267280367720) (lf 44531361882121)) (node (lf 1360147564766478350) (lf 918836583665713180) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 53331750412305) (lf 792711608869699592) (lf 53331750412305) (lf 53331750412305)) (node (lf 3293449) (lf 801732003874881574) (lf 3293449) (lf 3293449))) (node (node (lf 954862087250813060) (lf 684626310076760080) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437260579666835947558) (lf 837756400431480862) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 6510321749) (lf 1071960074534895624) (lf 6510321749) (lf 6510321749)) (node (lf 3424565) (lf 1099005863165591656) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122439) (lf 3449251) (lf 1044938478783889446) (lf 1122439)) (node (lf 125905692598437) (lf 6346391613663047041048) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 7527091336166825705524) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742763) (lf 8781587004781436207116) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143932933) (lf 113262784528412) (lf 1071971072335528016) (lf 42333143932933)) (node (lf 837764100167843978) (lf 810734797835190300) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827885064449117683724) (lf 109959484866624) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13724936101521842143284) (lf 738671706507608084) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 114908697043081) (lf 927848737836482614) (lf 114908697043081) (lf 114908697043081)) (node (lf 133602945179827) (lf 927853678659469340) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912791199888) (lf 936836692550746120) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227925) (lf 1044928582776586282) (lf 3227925) (lf 3227925))) (node (node (lf 1261056277933662228) (lf 900799095143366672) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 35737953542169) (lf 7822347315643144585246) (lf 35737953542169) (lf 35737953542169)) (node (lf 12986944728738600517712) (lf 8781289767206029213708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473729) (lf 9002776810074652622884) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605864921497911300) (lf 878288798419763216) (lf 846774597889441834) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 756688306724732952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 918833286473154612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389501029) (lf 792723703900438542) (lf 8389501029) (lf 8389501029))) (node (node (lf 918813498284261508) (lf 837759151492251678) (lf 9003074055346641010738) (lf 918813498284261508)) (node (lf 103915460059301) (lf 927833887449874460) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 954873080487510088) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255266875) (lf 801722101290909716) (lf 8255266875) (lf 8255266875))) (node (node (lf 1220755) (lf 109962102112320) (lf 1220755) (lf 1220755)) (node (lf 29140480991253) (lf 7527028273677414498334) (lf 29140480991253) (lf 29140480991253)) (node (lf 134155184283844) (lf 747672308692598792) (lf 134155184283844) (lf 134155184283844)) (node (lf 3359007) (lf 882803394237464626) (lf 3359007) (lf 3359007))) (node (node (lf 3959644171) (lf 711647912404434960) (lf 3959644171) (lf 3959644171)) (node (lf 105016045559979) (lf 6715425583125804515368) (lf 105016045559979) (lf 105016045559979)) (node (lf 1925315) (lf 1098966279404814348) (lf 1925315) (lf 1925315)) (node (lf 3375437) (lf 8707664933691781955620) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p41354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9e8ef8d91061e34c405a82691aea00d41888dc90cbe18541748dab049a08fc12a878b0f1a218443187a70f8e0b5c1f691e71b8210e421791e923d6109c6e6838707cd47ae6d5837707cd47a66d582691aea060c6a6838507cd479e1888dc9046e361441a8065049a0f1c143828f056618f46e386ad1b9520d68ef8d911a820cbc19891c31b8108de8ef8d9123b620d411b8d5ea3cb018c09551e383060e6c213423782aa08da8f0c6570de5477e17c8db8a3bb031417151db865237028ecc45509b6119a8dcd1b902551fbe41187ee986309a46ba82eb1861475e08284ef89de140c2dd51d5852e36128e9c18323a3011c0db51cf817e0b7a345c65f0d15473605a80eaa39711542b68464a39309342fa85fd051e005c1ba51c7849a005400e828f0bee0dd28bcc04f0afa06f242dc04f22f11cce399885aa38b199434951c38e32372a8e0c209040e009a8dfc065051d1d1643187448e3f1c7c004426984d2366a8dec20708311c8e3918008a37718a434951b9845a357a241c4590a02120a8dbc4550c2e15b423351b5848e01341ce82728ebf1d7c42e87468f6713f427585ba8ee321843d9473783c61cdc3b851b38b6a142a397c72f10b146c622c8482a35f18e432c51ad8fda215e42288568e571b043f6872b10ae1b6a8d4c24700920c5413551a580ca0a2a8d0c287051200542fa82e6a33b18ec6e348438e66210a8cdc8610f2d464612380510c5e09c26e2c61108aa00dc26d84670daa1a2a41cc5e90e6620e2618d1931b211c9634887218cce19a42dd4335848e18b43628273001e0dc2134c247233636ac8ce8d4d0e420ddc1bd838904d2368c6dc8dcd055618b46c28273001e109c1fe83348e4346746a6919b048e1c9415591951b8a09a48d891911b8230c4137800b05160a1c31d83b1078e371c6d1860d02f636e41cf8dcd0ada1b04390835aa3231c948d882ab04d246b48c84c31a33a35343168dcd23361c9415591950c4612dc8d486070bd6467c6c891b104d2371401d8455048e0a24145805500ca350405c8c31234237041e38da302f61b0400486db234a1c7a618c3b1233a35343168dcd23361c9415591950c4612dc8d48607236209a48c88dc1078e30c28cfc2ab048e46bc13785eb0bda467a8d8c2ab04d2466c1238243048a36446d191af04de17ac2f6828906ba0b828d7c00b001a0a2c2fa82e2a35b0aac134919b048e0fb48d08d9105c20b7c2f6800d04dd46861f791a084d3466c8ca8dc5048e09b4134826aa34b218442951919b5646441d991a1a34a368a8c8d19d23361c9415591951b8a46448d28d4d1b9a15b430b8c319b461b0461887218f661c8442986daa3231c94155919b048e18b4136839f1b7145ee33582e2866b0cd46e04c3182f60d5a19ac329066a3642392d19b1b0a1c946188d91048e370419ac33506664642618c7251b820ca46c247258e4a37348bd8db91b9218b48cd8247073e09cc006804900a234c46e2850909b630c41778d9107fe0b7a3e2c7b310c21f128bdcd850e4a3734316919b23411c966c2919b1b561c946d1917b07620ee46e08db90d33091c1c88698a3571164028862f08fd46a62b4856d1b8a469e22c80510c5e12028bdcd850e4a368c8ce8d4d2336091c8bd856d234d45ee6c2919b0e4a368c123917b234f3714028862f234a09ca8bdd19d1a9a00ec8d482b91b8e466c1488241234e1c843cb917aa34f115430587e710a6119c8d386dea353466c1a251a789a21a0c34b8dc88ec70694397c72f0ec546961c88db88f6b21843d34725848246746a6919b1b5605ec36083b506b61ecc39088530e4a46546e286170ada1b6a392d19b1b560ed412086c1233a35340bd835b0f6a1c943cc82910572371c8bdd17b00b6357c8d1cd4102aa0d1a8d0c6930cca19ac6e5832d1b21467e145801505c546768ce839d1b714676026919b048e09cc287c6230c5a1bca284c50f0b5e14228cdc3091b714666263850a846f08b411b474990461d228cbc7470fd721743f544278d8a0dca134c04d1a9a01246988029001a115412385ed0c0e18a431682691b92373426d856d08ce1f9c39087a705c63644121865f016a0bbc16b83ed084e36e28cac24700a218bc137484190821e3e42e878e8073185401c8258a32710146dc483586563502394c729106a17a28c8cd411b9603148c7c67105c51a661fe836d06de003c2f782728d2f1a5c2f68698a31b1d3c099c8730efd04c6098801502653c5680c838b1e29462e6c58d7d065236628c4c0cb0b75461e06385baa30b031433582e68feb213c3fa51838ce21aaa8c0d0b90d6642ea8bfc7090e0e18128bec203004d45ee31a827ea2f311642be862b090519b6337866d0b7545de413917590d220428b9c203019945c62e2820f0bbe45be3ba916d90d2209a8b5c683197145a6265852c901b091c12482c48e6b1cd440651678986155429351658e0a1b1c1b951639afa365414d8d9ca2c319c4173515f8efe21cc3b3441783ee0fd220ac4170b7210528aec54b01b605028adc5db03e2454a8acc3d1085a0d3c1e05157869e0e328aac4550a9a151c2315153886a086a8a8c6b10d5e44f28a7c5d70b2616fc2f0514d8bae154c2cd85e4a297166c2ee40c1817a03042dd4e0b83060dc26b9c23f04a934be6b98035005e34ba6b9ce0b005635ca8a4c04701fd) (q (ReplayFast.packedGroup 6 0x486292ed20b1062086c3c4c7e50f11496e7c48fa5070e3caa92cc85f0f8549162e2859b2416486e0ef8bfd90522fee42f876a97f321a4433871097eb1f643f08873105e1dfc416821b0b4617825f8c8730f820f025f6d1930435087610e8bf097d7175c0fe85df104a21cc21e921896e7486c3bf4af38a421aaa53ac7030e021812501c047036e007408249258e021b2210ecbeb17fa2fec2eb85c315e608745fa86830a8e178c41388690eea200443387110e2616ac2d3821109ba062422e856d0b0a2fe210ecbfd15e649145fd85c314062fac4928a7516e60874382871d085611045f69211a2b61e1e3c38befa422113a10ecaf317d6280c5fd8bfd0b8649144928a7516e607c42eb8bef084a1bec218924f10e61dfc3e6821d07ee0d148f3c331219529d62eb823514ea482c41388690eea495c5f781f723ce084292bc70508861c7292ac557248f130c5f9c1250a4d24965fd92450bae2ff42e189250bc620a442f876b15e6280c5f58bf316e608d453a859b039e2fb41ec81df23cf06240cc8bf917ef174c2c14bf397f649142eb8bfd0b86178c41288730efe2bcc10b915b23ce08e2493d105070a405a492c7190e2a49145fd8a0317d62494493852f0a9a14f45f98bf722ce1aa4353814f02aa0494091811f096a12c45b984370ca211b48608605004e10941b586c8a48b2ff45fd85c30bae2fac9239245229e178c5fc85470a9a2fd45f992538ba611a42bf5245905a20bc3f0924517de1c14057871ca48b20b441787e1089e10c42169244a4a33ddc7a8832d1e79493e3ec844ea49b1f848e1821ca4971874349524989721432923c719068a3db421b8433248b2dcc0e78beca4871a0c3895241905e20b2331c6650cc548fe0c1836ca47b07dc108523b842248e68dc8768a45307c46d5821aa2bf457c0ef4a0394062fac5fe8bfb0b86175c2a985e3105a20bc3f08851015e48a438e92358d3648ce35d922f8c821bca914cbfd14062fec2a985d70b86178c416882f0fc21c145f791cf885e113a057c42b089d02b6056800b015d454e31c861d0cb1372e2ed810f043d2fae57991cf17d6372c9178a7503ca48a26e5c3451de92fae6e58bf90dd62494373826d17d62fec5fe922f14ea2fc491491cf246608d48a98b72a4670d2c7f283852165372e5fe8bfb0b8648bc53a8bf10d9615948a78593104e21a440885730346372c5f5522f97f648bc2e18bfca45f166c2eb85e1104e20b4434882f10ce1f845fe8bf10d9648bc9138bef24661c743658bf1245e489c5f79233239e48d422952378dc61ba43025235924a0f641ef8bed17d60d7420c84150412463a919c42b08822fb4918c3d908a148be37a870ea45b06648f7c56523dd48ae1ae8414a453473c1a28f6aa44f1bec3875225869e43ba911c70f2443219c434921f8fb6113a90ec3d50781486e4398824a4331dfc10d51f38b2e15948f95217a29e48562269213905a484641787e0a41f16fc0ce91f6a41b081420c81c9039e0dc28f4c5a30e1d473e8f491cea417166c2f0520983fa1bec2ed834f08760fd43e788690f02086a903c86910cd48162ed843103fa086a901c86b102615ca900c827229d47fe40a882f10de1c3a8fec69701b61a0c6fe51fb8e1e47e68b6914e9027217c40951f78aca164c2b991f5a2ee453a8f9c57303be47c640888690ed147a65fd8af30b26172c2b286cb229e2ff44138869102215cc0cc8a75038647a28f7c57323db204c42f8777042147ae38785e122db45b443351e996e62fc48a9d15323cf071c5f651db8dce19b430251cf97f21bac21451538b86176c3658435239e11341e88beb0dd62fe48a7882522a6209a8e7c5db0fb21f6c8a9c87310d21dfc43391530b561c3a8e1c82f0f0d46fe8b78210a37321a43ba4dcb838e2fb46e5882510e61dfc8ad81c316e5468e21a915b232711346e6c77f10e61f626e5c6eb17f2453c5fd4dc183e2456c6d5c2111b231dfc43987729b0b082426685ba84ab00f412a4d418ba611a42c04d31817e463a3cbc07f0f2e218439c4c318bfa18040c38372906b011c082476f905e1dba3d3c7710f15198e30e8694800b08fc1ab800504b10f960a580fc846f18ec8df41079b3637040838dab07c9041e1348d75046e34c401a81071b8208fc41a83ed081230c46c88251016a1e2c43087a705ae198c8e143e7819216ea11bc24d046e37046e691cf1b22464c6e583e7017635041958d85078e471a8cec14b068d464e38c8dc087cf093411b8dcd239e36441f382370296464c00580fca32737040a591b89b9b37046d5c3fd1b71041e6e08dab04d235d414982a11b0a476c6e34103820600340834dc19b9a36446e082371abe0cbc8d14dcda32620d26e4c66b05c120d66dc823708490f966d582691b9a35d211bcdab04d235d411f82e9046e07546dc82f906220c3c6c88dc91a62185432f8035016a20d46e382a104aa1e2c3c6886110c61e9c3e382d707da479c6e08439085e0f946e6c385070e35348ce8dcca3cf36e41888dc9106a371c35691c2906b36e411b883523c70ff48f151db849a0f1c31d82b3051120d66dc82f91b2209346e091db1b0a0cbc41a51e383860f24223519d849a478a41ad1df1a810f9e1988d40846f08dc6c2883500ca46741f38db8a3bf18ec15991a4a33b36ac12682691aea0a44150919d0515) (ReplayFast.packedGroup 6 0x96228bc5d90a2d15ce2b285728adf15942b745758aca15d22f1c5d70bc508862ed82208433176c10c421f8bb6087a28dc5d90a3514562ec85148a33176428c4257847e095a128c23f04a105f63f2817c8fab1f943ea47a58fca1e922d6c82f0b591d6e417875a8eab20bc3aa477b905e1dea3fbc82f0fed1c9e42e87268f9321743e4472390c61c8a401c86310a91fa643187e88f1b218c3c64801909e200a3d6c84f0f591d4e42787528f43213c3d0459190be16423cfc85f0f3d1efe42f87be8ff721a43fd473190d21cc23fec86910011ef643487bc8f5721a43d547f190e61ff23e6c8730f991ebe43987ae8faf1f5c3f844c19046130239fc8230e7d1f2e42287ca8ec321143b045e990c217a238fc8610e3d1d36430874c8c6f20ec31b45e9906617a240cc8370bd116b641085ac8ffb20742d647fb903e16b22c8c8190b211d6e40d859089831ff426047598ff613020bec75b02f91cc63ac817c80131cc400447278e4e0022995c63504ff090413f45dd8bae1772994c59b0bbf175c2ef523f849a48fa8dbc03b236d08de1248236a3bb092c8ee51a584924692698c24b1a6146161259184884f0934213433587320cd2993c63d230545961269164a2c3092c8b04273848e09ca138c24704e111ee22c847a89031164240426d848e09b2137c24704dd09ae123826a851b0924146428f84920a3a16fc24b05bd0a2e124828a85130924144428784920a1a267c45b099d11f622c847c88ff116423f42e784960b9a170c24b05c10b9612582e485c7092c1714d7584d235d26d1c1071b450dce126837286eb09341ba4371849a0dc21b6c24d06d90dbe126836e9c17093470551df8492477a8cfc2f7233d4c9632082a3096e465479853238d2e1a0c7c95321843216a428b531f8ab212d296dc53d25b64b0a98ecc43188a1a0c98dc4bb09b9452e2cd85d703c62ff48a553198986142a98ac73710614bee01f80a4a04f156c25845e18436087462485e125f630bc37581b31a8216148ca83ab0de6310c62584a709561a5c2a38683020e446414f9026a5f7087410d85e106ee10a462581c7186a0f4c7c481e51a82310c34b868322111dfe32084a48bc331240e38c41189630d42cc85d10bae178441288730efe4bea945c38907164012905c7cf0f01480e25c80cf0a1547be067845d102319e428447758daa480a10dd1ef188e159462585d1126a087462485d70b26086c5428199262a1934905882710d21dd440893090ae630fc36a8c2f262e30d41ae844125160f3a98bc5d707b6491298ac1990b26175c2b285d12416209c43488110ae64c4e36586f2843731242eb8c4b188e164c2e885e1104a21cc3bf81c3171607c40e3821b087e30d2988c1c317154c3e0f88210a613174491e51efa612311a425c6d523dd1fce35d884b0fe52016437882f1009480e2b285d124054c3640a886ea61331042ca8c4b0ba208746249309033201e4985d2dd25f94c266258c4118922a142e8859525fa4c1e41288730efe071c61a92fb83864bea8f5c5d723d5219e43488670e1d480e38781a32405497e2eb925ea6070d2c9815305823a048401353039412312c621869702061a0c06d8e38a6031a0c7ba52ff90e61dfc93a51ef8ba247ba97ec5d70bc14bee5c592f983e249d297bd23b03b54bd62ed821aa5e7172c0cc923ca5e31a6c2a686baa4c7091c93152ef8312160a976c5570a094bae13b9036a5d3217c3f952e788924aa40f152e58b3a078a3b5c76b10be1f7422652e383120eaa3bec7e50ef94b861eb92788f6f21743db52df87c230ba96ec82910be1dac0ee52498d6a145433c924897e715645f952db824a311296cc2771e794b5e07b80268ae315942b852d581b6084a969c19725574aac22952d18b9606648f952cfa3721f6a966c8470d751f0e3c1885f0f864a7a251c48509454b2e403874ea527173c949484b90be212a964c3d708a14b1e12383a6a3df068c8f752c583460842961c5470a9a14f46218c4122ce311295ac3a7256a0ea2960c38304211cb600488230e594afe2e281f124bb176c92e518f8496463a95ec209098e16ea503ca0701b630da95dc18904214ae693a8c34a56f15940c48572a56b013413752758bb649d23fac7f50ed9205641788148eaf1f943ab52b397f61d42403c873100d4ac601f80fca2f7092c8bd52af8f821f62956c5ab0b420842955c1df25532fec3ee52a78b160f12952c8310fc6114a817c6bb109b213c4264e87a05e3a1c1989042a54706240f78210a54309dc81d52778b2e49da8b1d03f054a458a94fc27707891ec642787b0a53b06641084bed8bb62fb2926c5db021e4934227529ba40e1f6a94cc5d1032e499c91c81dea52f06d40d68026a52b07dc933529381b6083a948c4c30b754a3e217882c97df16dc286482d97de20b2946c77b105e21ba945c1d105154a262d885b308314a1e2618562a50b14840985283885e1132940c093010e009a3e7c8690f9d49fe2b2845f0add1f0643987c0a4fb121440bc873102e16423f1c7e50fc5202e427880aa4f701d40f152798866113293bc19903bd49d621f821aa4e710b42265271869e105a937c1b30b0517762cc854d0bb949b60929166a4d718ec32c52698182009a933c1970421499603a81dca4c7188c13652618b32153c2ef525f8b8a482a90cc7d910e6))) (q (ReplayFast.packedGroup 6 0x11749168c410922205c585935917164d6e6259309187e073c2218c3507763ea29acc1f110660864067810902e14d5e2618524a6ab2a140cc8b0aa6a712ec28b53518bbe4d3e8bb8572a69b11cc7c7534b8c7a0a3a9a4c72d10314d1e0838269074d4d16310847ea6871744913534187da109299fc6830d694cf638f875ca67301443178272a48b12ec28a447388e6312224fd1b9104111ce24f816d02d211cc9228b0b150a166c99a882925d22fec0ee8beb150a06240cb9147185e174c375858508ba478462091ab094a190416453358b8a4ca224fc49f18914cbe1ae83ce893f2c2c9978473150a166c994882917f607745428b0b248a4cbc994882925d2166c2398beb0312065c8a38c2f0b5e174c375858508ba478462091ab093e0eac2428107188a053c293447388e63122998c8070a2911ce5859245266a08e42398a850b8a4ca44138c43240e486437986410b8a4ca44138c43105621348dc9330a48715fc2c181b508fd48662e286cb2486312a239cb0b248a11cc99a8a850b361714994882917f64ba411c85d30ab6155c6208c45090a077c90c9338a67748bc24e5339985e1bac99bc57f0de61174320849ca66b2a140c48197228e30bc2de85d30dd631242c2932908ba209c3fe92071886312c341933389ba169c3884473950a31242cd8472a60715fc027847e88e72c2c2398a85265e4ca4981882917f6077c2399303248a2c2c9978a852652209c415884d237208e46219219185e1bac37986412663312c9848683187e1ad434d9256a6072a140eb8c4b18861a5c341911888e72c2c922932f00d22fac542930318821674239532f8ba2312a239cc4900d211ca996cd9b01cd11ce5f59245161608e45429329105621344148bfb25d220942e9914703be486461786eb0afe1174239521987aa073c61a4473a6063104923849d0c82201c2e98473243215fc07b81610dd61b9c13982c8a48f12149238c44a64b130c293447388e611d4403930318821274320921902c20b2413992678dd61bca90cd21924ce05ca90cc5d32432311435285150d7212e433c850aa60711a491651478312065c8a38582a48b31249228b0b150a311c0cc85cb0b2e4b7696e9328a48b2c2c5428c470b96165c981924518862a1462381990b96165c5f5882722ea15c42b9845f0d964784620530396162a1462393030ab6155c62482391882311424281990b964ca441391b9104a201c98e8c4aa643139c2dd531da61230fc92b869b0a2a16a41085303989201a45858a85188e06642e585970aca2fac2eb932904722094413882922ea2fec2b8845d245a31042489303019e03dc41981f7187e073c61a9277102e0eec22181c903723c6a981cb0b150a06642cb85cb2652209c8ba857117d601a422e922d18821264284867916162a142e5932925bf20ac96dc84d0d79499e0848125188a4986352851aa45b195c25b51a1898e009a6cdc7270e8d218e08c886297d72fac5048d9b0aa631226cdcd9b043a2a145f58a0900e62c2c62585d104360d2c9818d55015a499c8d04dc98de212ba6cdc23d17d73124585922d150a087410d8c4b0ba22fac62080791b361674324926108ba372434b8c430d063ef46b1852f229630d40e886f1015601042c252d380ba149a961c18917ed452e1ed914aa45b366c5f5922d1881372629785d31b92499e6248bfb10524ca2930c52f094a4ba441492458bbe3122916c21d0a5e2a1403c8b0b189617446248239039e452c1ed8c349b9315fc6e48580a28f1bac6174d9b97d631049168b0b17d608745428c4100f2366c10d91470de2017c0558041008a16128a3c21d17d631043248b0b1896086c92285d318861a5c3419146a48b08745f58c410c9249146245249808201142c05245950a167410e80791616312c2e8821b265220a49749135094a10a422e86eb0afd366e6208d9b245b1534624522988e615fa90cc5d3098605840aa850b0a0e14a423991c497d72c2c62585d1150a2fac29785590ab631146218c490d064ca4415884d22e31a9435c4beba2e22c2c5f58a84a34335049298dc983121bac96f81da97d7086c6248c4b0ba2497c413882b0ffa21345f58dc90a8e4b0c6218147234137266258dc918861a5c8fdc6831f6d37268d0815d1ee12fae6248beb0a8e310c23484b097d708746af8beb264a37228b8cb0b1896174410d8a8522e214bc2ac855b188a310c62484bb0d064ca441391b90ffa481c26e845d0e221c4c95691f78d9647660c48584a2e32c2c10d8c4b22e2056c0b391a118861a5c34191d8a3b7072c01351d9989208e496d90dca343174c23492530a12141c31284c50d25366e1a28d9a8fff137428a88070ffd45c65858c4b0ba2086c5428c4904724b6c92f882710561ff44268beb0c823726378925318862fd634186bc97d712dc98f845d08d24c72439c5d9249121a637091da90c71764990486187be4b4a42fc6650d2921762e191fa90ab175c922484f8bae2fd2422c5db245120ee2e5922c906f175c90c472b86fa1caa419c5d722e120be2cd8bea904716fc8fb48218ba2499a40fc5d724c1095630d8254903b092c8d0481b849637223f2c61323b100e611f80388bcb175c2f2435b848a0d6a1acc24506b10d5e122835685af090c16b446388aa118a232c45508c9119e22a846684a708fc1294259847e) (q (ReplayFast.packedGroup 6 0xfc07f54218a66507e25d8518a3e706748f9541d821e0502a0dc20706e15066363837089270734249515f8332165c0f8915ea4fb176493e54178d061c42a0ac6830df61c429e7c19d279d4f4608c93d1044116b62d6886ea3e717248f9515fa2be4bd28ffd1ff0ae5504e381871ca8230b7ca05540f8f1e1d1aa06c6890e21461618e9185064d502e7f2907305d638c2a04c2ed2191501e0bf81d2a80b0134a01c62d04e5500602791b0a7ff1ff427053c7a78e07829fec45f0ae14fee00682e2a79f17249e74307860e45ea9fcc2db0c094fde0fb85d104254fd62a985e2a7e710d49f8c84f08994fbe1ea9298a7db065c42a53eb832e4f32900cb73278106fe8dc9200837706fc00781baa7d3066442a53cf8daa4f3a9f3c63b051d4f969a193e3a40e1e02004c7d700114f8602480fca7bf031401347598e521d629eec67b2691198633086a310314f6e2f487e6a7b34bfc41251bb8cd646ea9ebc1990b9607c48dfd1bf24bd4f5698493d3a2de497a9e8d3670a354f3e1ea91f2a79b0f540ef53cb817e0b8a97dc06125f54f2622d85baa78f01a425b53c5823208629e1c8310eae050a9e0c5bf0bbd4efe5b9914ea77b043c0a153bb8c821aea6e5c43f1b954ee633a80cb05c54ede0fe93b5887a088219dc2cb0d360cea9d9c04904e54ec640c87ef08c54ebe1ae93ad8e0a10625f5c11117d614629d5c11104314ea60fe843d25e94e9e039914aa74b1f5c3ca53a38d521a9c30253a18c4e11fa9cfc1f125e94e767668f2b070a3e229cdc6fb0fe14c460878220a60f405c89d838722091f561fa87d510e147ee987916f25f9312e92092fc989307140544c43817603f2620c7050e392c2e41385e1a372481c8fd44738b4e138210dcc491896170c239821b1886062458585e1260e31042ee882723724c3c98853078cae028c8f0857d0965310e6248c4b0b8611cc5858c4318824c1c2ee5219838608ea621c4730bc2312462585c3043635048f08c430a8e48649ccc86f272f49042f1539589761fc29c9c5b70a154e463158480a71f1214922538d8b7e164c2a1845f12694e2e091802697172e2c2b9538980ca0a3a32ec65d0fe14ae65b985de988f02740f6421b88e64c44624821b1882311c2df85dd104a04cc58581f1257211ca9c3c3690d914e160e19383826e08ea9c0c6530c0949862429260a69b18bc8d85335901620aa98ec533248947f6320931e843731246238b0b23fa086a95cc1c7257147f623980a30b7e164c32b92fd104e45d498e4c3f887607f497a4beb8b520862542c6bb0856282634d871c8eff46e41074473950a11cc5048c490aa6312c8fe934d188201d45f58c470ba62c2c99a88270b8a166c61f877f08ba15fa9a6ca851616312499a882717d6311c9298c3f8d96481c8dc8b0b189217145428c3f23f547f6625847314122c2c9a68c43020647f25f5ca851892166c58581990b8a11cc5048553266a209c8ba85730d9620a45fd8beb24ca31025f5d1e117d54dfe31c86aaa6fb012c23f530da61a1c2a9bdd24905911dfe62485df10521bcc974877ea6f312942b681dca63b12cc98e86f2a6ef16d42865375850618fa237c6e708de15fa9b9c0cf0a194dc6222871ca6df13849b6c8010ef14dae32b865308fd4da600b81b6a6cf202c3c252b78d964ada9b2c045007e14229b1c04701f94d86262860486bf0d7c364535f81364d7623884b08827104c2dd535b8082029a9acc01d036d4d56062918ea34346842dd534d88e608f2977c6cb25dd4cee3368523099d4cde35281131d714c76365931ca6471894349531d88ba15ba923c4c50b75476e0e891daa48707c410c5177a2ee15ba8a3c5c525fa07c4622c82502660862239cc4908e62fac2a6853d1882311468cc0a10cae4c7a61fc199188e174c8a34c2f8ae22e2e8ba882725f924d62b89175104e177a431c5150d6a1cd639a8850892707240134473989224d44318c4716162a142cd8493126e20a49748827240e46e42398beb185e2e2c68c8c432486312c9848c3f040a157409284430465490e624921923c134662e28d190d96312c8fdd2ad0e1d34662ad8c410aae31142428c358ba64cda617cb0b150a124c49b882b109a209409981f125ea086419c8119188a155c6258c430d061ae2431cbeb150a166c2498937104e45d458585c50ae61b2c2b891e11882117c6218557188a12148dc8825100e04cc4318b8b188a121462585c5263924de2cd85e4926b124c5f58a85126a24dc0c48b0b0332065c6238c2f228e1bac2d785b30ba6161461a8089012a02840a9815f23560ebc1d58425080a0d840668026986b2a140cc8c47228e174c61a81d708e6310c62586970d06358a61aca8508e62c2c0cc8c47228e174c62193231895124e8fd8a851892166c585933510522fec0ee847318922a142cd91fb269a4d546238ed316164cd4412813300d24d645c5882925d2209c8dc8d190bae2fac0e78c3507aa30bc37591e11882124c2bc8fad09224d6c40b44938dd64784620857f08ba4cec62086eb0926491c7da8653248547ee5f58473150a4d340eb81891abe028404a9355188e312c5859147032e174c6178c430dd6161423f862723f54d56624935d26aa16fc54292dd8b364b729aed355189216fc2b28a850b36175c9a6847317d601a42ef8825104e04cc8dc91750ae2) (ReplayFast.packedGroup 6 0x55d63129573a95a504c34855718e0a462420d556f80c20a3aab6c247074955ae16683f6aad31704a1e556797fa50f2ab2c42f0d4a112c35d9563909a1f7aab0c1fd2499557e225929b0e195576352941f0e6a1ae2a0fc6a5283d556e005800d0255464e08784372326087a2d0c71108e7168423955598d061c32aabc6870d7128ee07780f5004d239e86190cd0ada3bd2464c54b0a8e14d451d48c78f9e0fd2042c8e311ce009a041c8c9118e009a000c083000202129cdc1fd273555561d783a50d8a0dd2aa9c8fb11fa009aaa8c0a303d9553e2ac8526a99b12ec242886294131bd450453fd8b8e4ff2a64d181216d47ce36a91f2a82b1734a0a52d58b9e4b52063c5af018d217636a885ca49b10dc92646958cd61a52a57c53d295d52160209484a6a316fc9a8549d871253329d7c44129394c3e22093ae8acf1714987417d8ace05f2398c5670e61130622b84c087e718ac1f952fb85624beaa55c05f2991132e26594aaa5ff010c97f4255818a0b7a11fc23f04a91f9601b87e48d8f17f42fb86ab0d8e1c7249ac5930b7e24d2a02c3a3280955361b18924aa970d341fc82cb06460e44190553f834654faaa4c7870441551e2ee854d25bd0a061ae826304c20a02aa2c537090a145299dc5bb018f031c99d47ff89761ffaaa1c84b0b561dd2aa0c075028554fe2df859323f526a62cd8597136924ee8849145070e406a49cc93912761a1c4d4553d813a19628ffc6d523fd24e6341868512713c3e2ad95369dcb3b7478783791dc954ee15b826eaa731164259548fa91e424a206c40d0b7554de22c809f096135a66b48d9d1fd60a5481f54798b7e51e49e0553585725462a99c19d032e239a900d20125e91a5617e8694aa63068c2e58dc085030f3c1408283238245fc20c552f8842096c1d35381823e132c293530d8b924c342b943f38afa12021f8c3f30b560fc241dc64f27011c4e2cb883a8e1b1c342d08712aa5b1a1435c552b814654a632b82c8aa4f178c5b98220aa4b16842d5925c8907012c3138482aa4713cc8d55521872e1062a8fc28f05895476126824b08390c1e05f8306a5f7057497d551b80c20292a41c049290554663119517809209baa8ac15b0475544e952914eaa2318ec144550f8c460aeca86c04304dd1e9e15a87a6aa171e4c39f807aaa1301fca77c73f0f250a3631e828c84b353bc12c47a78c760184146435786ae1e9c12c55078c7a0a22a82c065050d540e030828aaa03018414354ff80c253f631d828aa9f7015c03f54f98f1e5342a7bc48f0ab953d699382c2a9e7166466d54f18c321b0436b54efa81e038aa76c01b0c0953ae412813302320882a74c48f08fe539e2f682e6a9cb0ac403094e38c7a0a2a1acc3ef07660d62a70c05904fd537e09b8130a9bb017409a54db826e03faa6cc68d0c09535e0629160a9ab154c2f253c18b264f02a69c63d2349534601a8250a99f019409a54cd870a407aa65d4cb05420a7c6e154cba0420a946b854c983ce501aa63c3a70afa0e92072c03708c6465c07254c5805e35caa61c0650a4d530633582fd23b92bce332863d15e552fe01a8d72a97b12a48d554bb80fe52e63eb8740a96f065c1f08854a96b1a9429e8518a9671b141b8545f807e051ca2f54b1870a0dec7f04cf58a8e33d2a57c5350a7233da67ac53d0a9a33d2a56c6650d21524602f81e7292152ae0939172a95312ac31080450901529e2cc85370bbd52960c080c3004d528e2cc9450a94316642f2549f956a494c55b549d88424ebaa4dc5890bbe2dcc97a54998b8a485497e54979c623f9417890c8a92b0b8417380bf064d414632986f29f9f011431084ab08fd36b60cc93169b0f0b9c18e4d779b0e402c7e782991aed361e6d68293053e361a6d6cdad052a4142a39c84d1055514ea29882a9ad335a415182971af935a6a398d68a92735847a482951e65524602080aaa91f405c1758e50a91b0ebca3dc18306e9381ea46947b1c4a0bb4703547b85de51eaa46ce5520360bac84b548b829605942935489801a00740dc54878016005c0dc548583d60292a41c62904dd4d462c99350940f281c58354818eae20c2900c593240151fe06d8144a8fb18b4136547b85e23f6aa3cd16f042551de33882e0a8eb0bb476b5473853a3f0aa38d3d3252951be1e9938984ee3d0297fc2b704d543b62e2900383e24c3c97f87729e0b00740de4eff8182510c07e4edd9dfe3c1480183891db93c161c383851e093bfe8768eff07163fca10ac63d2711083610685a3042951b60278026a8d714642cf85dea8c707240e694630a4d51a62e085dea8cf17042a385dea8cb04a4a31c127004d5186025945f817603faa2ec6cb24a5516e02680510b0151662fc85ff0d55515e2f686aaa8ab0a3c31e871ca8a7213435c53ffa7fe209aa28c5c30bbd1dfe3bf8780a89715fca258582a89f48e4984544d8b0615fc0c1944b809e06daa24c5210969511e2b08d410abd51160e481cd0a4e132c0135443808e012c2c0530583924c148bec1c9046607348be5441812a0224013543f817604ba9edd3db08c950f62cd92fca87717bc1b7543983e250de9ec914ea86b0814119543382664be2a18c55b096d4efe9df92f4a85f048c293542da4160fd2a15c6d510452e2e2df8b8aa8534e94231483381c220caa13c82724bd5096290855ea847)))) (q (q (ReplayFast.packedGroup 6 0xa02330c4570cc14836b20920c90d321a4929481f8b86207ab7ec4c50ced55e62e195792bbd5bee32b84b2adf30e64b79c6c50dd94d9e2e196a48a2f044429f96f30bca168c2cf858904424d9c28b55f7818a57dab7bc5a30bc5203e088880f0a315a4e29f96f30bc610ac412871d0266201c34d9692adeb52a402284810c561bcaa50c54f29415bce29f85e32d8a2092b78c84f089d5bbe32684aeaddb0f7c1ea8c9eadd70f449f956e98a7a178ab73c6cb245d5b965f6844d10cf16ac43387daadc718b437656e18c92551a8ffc5c30b2647fab6fcdcb2dbb2dcc2f156db90760b22b6cc6250dd95b5e38387092dab20ec37946438c864d22396c5932da11a7622a84612a8a1cb4350869d10315b4e31182af24d55b2e2cd83d927e51d9e3b38bfb026620a4b6556d18a7a0464352946b043d5b3e08c8c1ead0f1534b4356cd90760d0416456b58d0a5ad2b63c0732d8d4e9e2a993a6ad9750f42d192f4ad9301e48a5407180e2066c0ee4a3fabbe28fab63c3db03c5206636686d110315b160998111043d5b0e2cd95dead83028c25956bfa4261792b5ec6fd26915aee2ac9380ad7305b428456b7898e0332b5ac53d0d715ace2e18710947f453c2f28553147d5ac62a68553144d5abe286850909861582ab6c24d2ad95ab62ab96ab898614a2b54c6fb2d4f170caef96a5a2da1c423b0c7610fd95a8e2df856ead43130c296569f8df65a763428710ac031a14b00569b82225a6609985ab04315a5e23a8580ad2b1fa441e56938a7e2faab48c25d064d5a3e0879540ad1b10f492e53b583fa4ed2b45c4c30aaa1492b44c4c30d5245fc2dd532984322fac2d18807104a4ca2a35c7850266202c412946aa76b043c9da53d98b4e55128fdc5c523f540969ec85de9b8f371c812829520c95a1e29e8cd8a4d307149345685809e12c2b41d16f0acd56e6adc8824ad0306642b9567f887a321ab3ec52f26ad59ee22c857eacf310f495f5677998210ec64d56758022008c0db5673a7461572b38c54d105d59be05083412bc959b6261942eacd715342a38cd6acd3189c8d8566785da3d5ab32c02f0c2a095ab31c61504a5598626187190a51597e51d816e87e7013c1f9565d85e23dd2b2dc7e124825282b2ac1330a9a5952b2cc54d0bc9595e3178480acab2094a505653890a52844129651900e4c72625cc4b0fc1593e14a9006ac9b10d410f564b836257d2b24d2bb0b05591e3ed91b925595916a3986baac871c647d45641849a092c20a55e58ab65792b1fc069031207b2b1ed42f238158ee21f929eac73189c312857e8f8710fc3e19274ac6f14e4b1ac48502321cd23fac1e10fea128a407c80f0f120862af7c4412bdd56e640395b8a6db096c1a0832688e758d4b06936d08e558d62e886892c1a58ce9468710ac63155c992562f868210a2b16d275192d58ae21d925cac534f4c9fb562794ea16eab12c5f50d25331e2a6853d198d33e62a6853d19f1588e3008692a0e346442864e2f9c5e0bbc83856218d4a0cf2ae1c5c92b85587e2ad84690a0d49762e1925ca417482c1fb561d8ab612d2b0dc25b2c330d0415f5617889e58569678212ac270274b08c3412c1f0b2415f81c527cd026604c81af03d958362e780e10425582e084821eac1346340a155c5ab8a08823afc75f01cd1d8e0bd8762ac0f12e4aa25605869a0eaab01c4c30aae142ab00d5c9104d1ee63f1844e8ec71d8c3dc4811819e204239ac6a50e6957fe1a38e6eabfb036410955fb8b4e1c3aafcc6850e1957de032812aabeb11c4924944328b6014aaf9c4370efb1e1c97a45a18d06174406d854b04261de43be880110e216829c7d3af05c6107a298c531271d57c621b81192a9157be1ae930f082a092c8e0543188d2027ca1855ed8a721aeaaf5c469011612c2af4c4e50b75579e2e49226abcb03e40bb55e3906e113a911c6fb2445578690995df8b864bf239ac6bb0e6a146aaeec437089d4cce2e69332abb72134436524d83e24932aecc43708a1575e0f8843725e94dbe06d936f25a94d4e2999352aba357442dd55d588823102a06c5cd2819574e94d844caba31c14ab8841b099f19d426755cf86ba54baae6c69b1881572e3ee8452ab93481c38655c78c820b12ae2d18d0281570e0ce91feab831b2c1d455bf889a2fb4adec7db0b562fe2addc5590a5556e629a8119283d56de29a811904424d9ca0f458d8976201c3f8858d248956d603c81e2ab674014873837f1e0d1f563ea9226ab630a3c31e852cab2b17acaca4237857e08dc16455af8176017409555ad80e63552ad5c05126990fee0268270848b090c12283faab53096c1d7548da91a0e9aad3c0bb02550dce0c18372ab4b019c14355a381960b9a271c24704960c7226fc4df0b3e138a96dd2db10d95686ace86270b761c243485345894e4d12acfc1830831567631386690d21566e3148270ab33151466455978cd61a42acac5f50d21564e33582e68a2f044428b559180ba0292ac6d58d1f25563e316830b2a2d563676b81d71ac5562e160956f059156261898696a73717bc2fe86908bb7176c9cd55878d964d42ac2c53328d1560e3148272ab0302fc080538b823e4e2aabfc2d9083555f63168270aaf709dc53f53c788ba15b49e34ca7994e01d45105579a2da489aabbc1090a5950063139400a2ef150c22f91770bbd) (q (ReplayFast.packedGroup 6 0xac026826b05220aacc0682ef1f7a3ec4c058f4b0c6a0164325883d107e1fa439f846301ba01fac06cf611ebe3d6c79d971b093218d4003580b9f7a12647d858099f420bbc7ab5807affe60161748696b0070ba40815801891e029abffc2e92ff6040c6f657fd873e500abfdcf7505de3d42bfcd2cf239d5fde3ee8bfb24f54c460f89310afeb0f7c9f657f383e2578abf8d1950b094e969d2823eafdf3cf479282951aa95fb6032812ea433486411e515f886a0f648af57eb8b9606642188844afd3121429d851aacb7596c22855e1abc2113abe8c5c501b25f42bf3c1990ae14f4e9e9923cafcb1564258579188861c14bc88232900b2014388540dac1a16aca0644138822104ab40c5cb2d015f860cb83df2fc208348dc97e38fb6114abf0c13f2553114c95481daafbf0624beec6eb17ed03fe01f80a7002a03fabecc1892fb1083e2e58199041d5f6e32b84b4afb31b2c5fb51efa3de1c42bebd2970b054a1e943852cafab1bac93757d3a9661bcabe8d4810bc54c4621b9310af9f1b2c38657cd83fa4972af5d7cb0b6e16cc2ad8d412c3e5d74b7b80f12bd64a5abe5c5b70b66156c23680f70a0d518627a9460874718b41d157c9849a09241e757198c1a5c62be3c2050e0a110c20d509fa12a417c1958eb0a0d3427c1959068af8b5f147e6829d1b8d5f1612782a31b8d34be0188d2eaf87541c38e57c18c3a1a42bdfc5d308d214121abc37d06ad5ef6352833eaf77485492f57b982720772bdbc55f24a61582bdac37921fd5ece263812eaf63515416257af849a092c20f473582261cd2bd6cded02723552bd5c437086610bc5d257a98fae1d0403e5197a32e03aa072c49901c95e9ebd38f2484b30bc430a82589fab0bbc7ea56258bd65892bd3cf5105d637b2bd2c1c70386111a934c1c124d14546bd29151226a1ab489b57a5a27244fc3599142a8133f94a049072af470a7c14c8fc8a21b4434783528ba5160df41c38ff4a51740141c090e6a21b4a2c88652638572498aabfc027238255fab4ac3d123454b162e592c497d715045f547c58c0a45fc37187a986c61b221abc3e90f8a0d6a16bc02d0c1612642b68465000f5a543254005800a1ea416b8003000e0d5a002c78f0f6e0012bd0c30925fd5e7e30a82f1297d5a762e8969caf3b151c2f157958bd618ec37686f2ad1b0f4cb1d4a2d856653f24e6c9cd145955ae24293d0a8d31f344fe53d5a2da51a2625c1fd2d1928fe0cb93d4947b065c8df49fd8df655aa20bc6fb082d2796625844e939b28f44f28a1d086628fc4e681c32f2a27f251fc59b07b25e2451f49e5839e27944fe979b886e5c42bccd34303120d3436583aaaf2f096c41d82c0af2b5c444f25793a48e1812bc8d33b0e395e3e191839d06415e363f191ce9b9b10cc2248dcd2ebd5e2e1658320aec7170c2cd8c4b2ec55e2641887e324f15e1e1ee84528fab1bec1a787d4ad7f0f7c2cd96bf08995e161e88becaf0707c4af8578181e603ec013577f8a6651a49ca8824a76311549d8577d9d9a3e941c48f88a35b185c8d656ffadfe1c72bbdc62109015de626a849708c55dde253847aa35b15b48e591ad0dbd5dd67348f2d065e3c8abb9c16502050fbe7cc83ef1ead5dc632f82d68e671ccc36d4039871600e2bb7cde10dba37babb6c015001a02a2bb5c015001a0292bb4c17b03490d6e360835aaecf0ed4ba357658526095aa2fd46128be12c2bb1c3d924e55d861ec81deaebf046410f527b8b3a49ea9d5c1f127555d7604f8469204d312662481ec8e5f168c433468b85da1a2a36ec17b0ada1b040d2872f0db91d860d2876108cd5d6e259856287370e6c7055759899214b2babc017003a04babaac18104155d4e2df85c10b8a2d82622c1f1188a178aba8c1f1277d5d3e1238249057d5d362e785d11a115d2e8dc88270bc54ffe2e693feaa4f07c4a9353ff897614cc34193ff0bc55d26b8f9481a9020502b93d7271e495d1e8cd877129c2179c1ad54b9a972118aacdd59b064609aaba2d16f26115d0e7c58f5507de3deaba0c0432e7f188c138573d8d8a0dba1fdc7191eed0e8e1d183faae77015c015813900fd5ce606282e6ae6f14fcb625735801a04baae8c443040a1c14ae85733840a1c1492b9355083554861ce9520a1f30734a2a42e58ce60b9280fd0f9203e0de488657318b925c1a8f9c3df23e55cbe8a7916d26855cb613b833eae57160437657299dbe0e0c80857279ee60a847b457258ce60b82b91c19710895c862aa84aeae3f17042a485e2ae3b211c42888072482178c2f2859f0b1214529cac5d90b824e52b7bc181036d55062a89540901f153caa0479b8a7e2fac41296f7101d034e22a87990f361fa4391873f08c6034c03f571b8056182426d97198932118ab8bc3032b055c561b6836f002e17dc1475713826e5ac42a88cdca42310d4908571183e21df2b87d2a527e95c3633591dc80c30184158828aae17171497e5709a3824a42b83c19910895c1630e86f2ae07071c4ac570187a21122b7fc6510c9a29d25f5c80702662faaa35c78528d6202c2c4851a901f178c2cf880ead8b170c2f14517ad8a209428b56a3904e481cad1c5c32d3d48a63739228a83f14d4a0f40c78b6e031aacec5932d454ff6275959ca38f16549fe46758cea568a1e3c3c70812471c8e482e6a6f316749bc4281848e) (ReplayFast.packedGroup 6 0x20d614888349aa3354c6a882ab1a9d354e15882b71e411f961748f251bda39bc02187e487f70a4430382ef00b60ba4195832d0652354c69c83fb056e379c0ae834687f70fec7b64d3985d2353c6aa8d231a723cee02483e49aa720d441e87e90d0e5c6241ac6130c95001e309860700b619e41748f2b30123dac024883505220adc15c82ab1ab63e7c7a18031093218d41958e730176052c08084d1000e5c6241ac67900b63cacc0480491ed60ba413595192b1e3e7c41a8ecd1f4a0ddc1748d531bd700ec34291ac906b3dacac78fa505d20124a8c8f9f04d60ddc1cb8f7d106a354e247849903ce356a41ac6c11ed60ba436b8d5b0f4f05741a546d78c2600c4c1087ed10ae1a1436b46078f4e3d6c3098607091e016c79182e91aa63d5c41a826b04da010c31184b29aa73d5c14887a71eb6184c303848f00b63c8c33c82e9106a3d447c292632f420aac7b28f5f1aa63cec31a980d0c960b5c6f5883d1d8a01243b24c498076472a41ac835073a00ec76247a780b63c8c174862f0f4e354ca9d8f508f4f3d5402d8f2305d246543d38f3b05563d423d3c05b1e460144174862f04e60ddc8ca82910c0e123c02c87a71d8a00b40eb80810e722a447a983911ead2a460bd97668f4f016c79182e90c5e3ef2303c05b1e460ba43d38d531ea2312414882ab1e763d543038f5b0c5e2a447ded1b51ead2a4602882e90c5e09cc548848117ee46aa548c37700a218bc240856907e60e647628f53005a075c0bd97692ece1d72303cf5100b63c8c62482b91ebe0aac79d86350f4e182414886791eae354c24c803108ba0ba441a8f851eca2a4402686070c9637ac41e87658fd21d9241ac39d073e3b147b28835239531267a8805b1e4619e417491951eb6184c6248f5f0c46498ca8c826f301237ac026839f09b63b147b28835236d312602d8f2305d23124026826b073a3d5a624c7a71aa6016c79182e9232a3d6c24c80310c263d4433c8ec5189260246f5971b106a51f45488f649ebb016431a829d04fd2a467628d531eaa07b40eb8389152120d61cf8f650ada20d2624d1951eb6184c024958f04d63d942b691cb1eae20d61c88f530e563d523b2c03109321194b8c856909a206f400e88348e671ccc3b247a78f4e3d423f2c14718851e9e02d8f2305d2543c7af8609008619e497f953b056e18b43178f651eb6079cc048deb07220e743f241e782ba3ef202dc2ed1ea20bc46f594751aa6057401f867905d2016c01e981d020603f427a8f5d03ce1accc0d4791876a0d5a0f3c2bd09565db202dc2ed1ea20bc46f594751aa6057401f82e900b63b1407e87911ebe0af40f3976a8f2319e4b3394bb05da016c76283a1303e0e4c7a98377049e3ec430a82a104ae1e4442b868529e1016ea5d8377049e3ec417694751aa60bc46f58f510c2a19e4b3382e903121e9c3c5879323361fbc624981b0542016c24782ed28ea354c30a86790d0e1acc2318f5d0952607202dc15d007e563402d80a723c7005407e405b85623cec0ae803f01fa02ec736805b26560ed41dc8f5323c63d62ac6c15d007e3ef6bb680fc989318541768f5105e237aca3a8d53049e3ec4a5d83770f4e1e4c3f7815d007e19e415e958d18920bb4a3a8d530c2a093c33c848f095612b47de8f5d09aa118aac6c03f05d202b4bb5848f095604047de92fb89a2118a3d3c2572eca0a8479d8f5f0f4e071c97d54bb8cf2599c1748428a8eb0bb41788deb1ea2185433c824f05d200bca3a8fbd1f620a7cc05958d1d8a011cc0b8f5d2ef2125c3f794bb0f26040c07e8257003a131c1c381bd0a0a15ec7b25817808e059408180fd09a213e400e81bd036e15a4233857f0fde071c3c994b304ae0de47a9580b849e3ec414f867928ea3ef401782ed05e237ac7a8861505d20ddcb3287930fde5de4c0b8f5ca4d70acc93557fb89a2040aa5dc137029605947368f5d00ae52ecbbc54758cf20bb4c1197fb301651d40eb8f54b02f05941a3580b8cf2599c17682f11bd6608cbfd804b005e1854c1482570f22215cc058f650742609ac05c1d5302e0e4c7a9980b0ad260ae0bf81b8b02f07540dd81b70ad2060c7a9980b8d821b6abfdc2ed05e237ac025802f1ea2185433c82e9302e3b14c05982904ae1e4c39f97fb00f560a61bb9827303e0e1c7aa5827809615f40de81c10375605e17682f11bd63d4430a981706ee5632c0bc04b005e0ba4c0b8256b0470a7c7aa58178f261cfcbfd807b301704dc0258103188613d4736813d1eb95fee02b8e6d07cb02ec1f2558d849e3ec40eb8385031201a40f694e18d0a2a627ded81d1e5d3ec679482ed1ea93e16174947d280a18b4a0193b3052200a4028804330465fecc0b92630556609c7b08ed71f62602c7de958d1e96090c05a84550c6a0164040873923361c7ca70817b07620cd47c2582785de3b147ad8f5f1eaa3cec24c971b03ae0164c12c7d70e820202c11c29105d237846f68dfd1bee348c93182ab0c2637ec6f48df1093201640eb80810e761fa4c10c68708c56026c048df2b03f3d941768fc0b03b3ec41768f5aa8eb51d4762581b9ebe0bb47de5667acce3e82c0cc5690db51f967628f531eaa15b439587e4b02f358c1778d52aa77010ca9d58158056135cb8c5813880e30c2c08cf5705d63caac07c5fd0dd9181e17491b5073a181c31482e924c6))) (q (ReplayFast.packedGroup 6 0x2b40a581e71cd10d0e310937c83cf0cac79081e70d663cca0f3c2b30689069639c807a815b016c30382ef0002379c0038f2f00963c9479582e907ca040c07e84ff0182109420197748003001c30382ef05d2079c0008f6f1bee3e3402497fd1f6606947d68165015a3b441fd83911efe05ec1a1834b05220adc1ab81d71ab90d0e1da8f4505560d0a1fdcf8d05d20124bfe8fb302ca02b476883892f4235740f681d729c102b602497fd073a02b20d2c2e91ede0bbc6fb95350d663eba000c1e70c0e0bbc02d82e90c5e01448ca91b504e65ff4148837707220fec6f68f691ef23b1c7b386110d8205ec0008f710d663dcc15d82af1aaa3cf40eb802d1522016439c875d0102069424785692cad000602882e90c5e09cc1bb9195052213d48d5934d297a601c24785691aaa04dc36d81d700021cfc42c43fb80a20ba431782730722465414897fd236a0bbca9d82ab0bce18cc01d8d231be237fc6f08def07f637a2319cf8f1f023eec6ba8ed307f63d1a2f3c2e9232a0aac15c862f2a760144139839105225ff48da86b31daa3efc7c18d611f223d241fdc1d702f61e420f3c0070cf20ba4c048f9b1ed6465415c8f9f00761acc7ce403b82ca13d4081400783ce00ec30382ef00b60ba41fd8f251bce3ec479980071d82075c2f38f210566477c73486331e6205941a5463380ae00c430984972ef204f4bd445e79d82075c1778de71e4a00c43098059053205e47988497304a5de20bcc16501730ba41a340078076016c1fd8f330c0e079c00382e908520e4c1d08f3906ee0ba479282ef1bce011c1f28e6900ae02e479386c102f20d2c159832b1e4105e602380310c2604dc0b28f31092e5de43f687d710ae1d0403e81d5303206e205cc0310c261154121801d02f203f40a581651cd23cc405c805700125de21fdc1e7006200ec00386130c0e0bbc17485e71ee637ec7c880492ffa3efc31991b5073a17bc8d4829105563d241fd8f8306fa0ed434481bb140606dc2b484d102f2119cba387e68d133d247c88f83076a3efc1be806908ba12cc0e38c5d092e3ed40b280ac8c670ba402497fd1f7e3e440188ed503ae0e243198f83072210a2319c56d0c2618ca2f3c1e70062001c309860705de0ba431191b50d1237b46f88de124c6075c1bb839f072237fc6f7856d2ede05ec2f3468985d2188c8da80310c260124a8c93b32ffa0ae41bb83911ed23b1c7bc8f6703ae15b4319c17b0dba179e344876083cf00ec003860705de0ba40f385e71aaa348ca9a8d608bcf0ba4a8780431ee637ec7c897fd2f4205747df839d07223b5436b8f8283cf016c6a7805b00763ccc17486071e4a0bbc6f382bd0f4d04061f683748077001c22e860705de016c1748101091e126424a803b03ce3c946f38d4f0c66011c07e8c432eda39a41958d5083cf0134a02839d03ce37b46aa8f7102be02b20f3c39d280a0134bd08d231abe18cc056c10301fa13e400e857f037900ee0808499091e181c177805b00763b046a48de11d8e0adc021815d0ec900ee02d86070076040424a849905de379c1748f250c660d1a01dc101092a126400386130c0e0bbc33c82e900763e14056856d03ce37b46aa8f711ed2057c1c497ff09a246dc3f688570d0a1b7a0f3d7a11a4646a482893b2815b3de4bd08d648077040424c848f000e181c17782e9073e00ec7bc8d65015a37fa01dc1010932123c30382ef05d200ec6ac8f691be202b615b804303cd00ee2b6800707220ddc01d8101092a126424786130c0e0bbc2f387e51a4637e46f782b702d61cac056846703aa1a24bb747e5809218cc36b8d57056e1d9605481c501591b5e2b6803b0c260ba439597fb08cd18ce0ae81651abd179e2b6803b0202125424c86130c0e0bbc33c8ded1aaa3dc47b3815f0e565ffc26884668203001c30382ef00b60ba408085e71e4a37b402491a92ffa0ddc1ce8f791bd63b1a2f3c10105af0ba41a241018c0e0bbc02d82e9020200a401882d71aa2179c6f38d4f02ba310c1958e688bcf0b5c6a882ef056e0cac69c42d785de3c946aa82ad0fca0cac79e4101800e181c177805b05d204042f3863505ae3c946f68f3d00920ab4bfe8f691aaa3de436b837707120df49d98ec71ece17bc1e58e0a85af040431a85e7000e181c177805b05d2354416b82ab1e8237a402497fd1e9e1b5c1bb838906fa4ecc7618f3f0bde0fee0c18e0b038e06da16bc05b0c0e0bbc003810105ae18d46a880570172179c148861304860ba46f38fb107f6118cbbc84d12ee63cc21fdc4550fce1f5c38f874102f202040ea81d71d82011c0db837707421b5c79c42d78c6618d416b83fb1bce39a47908f3702960194a1f85210d663cc21fdc63505d20aac6f48f3b1cd50b5e31a85e705d23c946f68e6f0fca3cf412380490176019469c97fd1ed23de436b837707120df49d98ec71ece17c40c1802682030a4400386130c0e0bbc02d82e9106a04047928ded0fca012469c97fd1ef20b5c3258ec7107a0e743b24101906a0fec14886130c0e0bbc1748d53055637a4735864b009202ec0a5883d02021fa497d4d5380b620d430382ef05d2379c8ce8e68906b0a44309860705de016c174832b106a20f441f87e90e7e118c2688d531aa2015c03f81371ea60aac0818de69ea7040c6f44d538522016c7928f3d300e0ab409b94fb1aa9) (q (ReplayFast.packedGroup 6 0x123c2b087bb110622a4010801b025e516499b469da3d21eec787889b0b3621d44548971119a253c46f897903324bf49f48b8b104a209c41483e30d96201c8dc8bfb125207748f0897300de25f40cc853d126a45dc2d481f303ea1a72787d1e90f7622a478789730b3214dc466894f12e2177c4128133038e255c8ad921b83862402251c649094547a64c488a90bb21164009845b004a008400d8705129e47a445c89090a7a178c4128827106246e43f190112aa6486c787890d090a166490e89170ba647c495185baa43b159440b92790776113a90dc8b9112e237c1ec93e9122d237e22c8013004a174c2bf88df23e3174c2c051e9929e22a4a2c8c412baa10ac08c853d00260094010801b2a4e178c46a8083104a04ccb26449f893e209a8e5c1f12789470e088853f28d64ca28dad4150b5a21bc2c3924128cd45de2e2929c9e8b174422c845b2372481c1098f450e2139b67358e6d065a39ea8abc42d2c2d407ea3393350a613b961a084248b5b1bec2ec84bb0b593b7608c93b69bf71a94ab549b788b201a403a96fb130126d60898142935f164c8bb49778dd6494a452cee51dba0df41c097288f7722943dd88a3132a235492f88272372481c4ce845926124d0c0c481990d9616144c848b5a516407a452c7bb1152229445a888712ee265421d8516914b1eec45249ad8146195ca9c49aba5724e7a4d4c3851ef5253e4a788ef0ba226f24a7c5c3129d22d645487bb116925360fe81f7117122d64ce8995129a261478789810b3214dc0e189090b864ae445a494d932a23540fb894d0df626542c393951bf525364a68977838624224a6d585104a04cc45acc3f114b071c4ad47bb8f7622d445481fd2be11eee45287bb038622ca45ac91f114b22a445288b512ee248c45488a5116a25dc9028133104a25324bbc1c700260094010801b12be554c216882d0b86529c2f19737121a14bca9b887e92bf10c43c39204916b22943dd88a9112e22d42e196e903fa10c4a7548b58f7622d2452c7bb1152070c45a81c3114a073c44c48a5838610b4af088930b2622ac2cc88a50b0e1bec009802503ee257c4538d4111be494a4afc533272a2094b62494d929a253e2e288f2929b5ba44544947aa6e235a3ddc7bb128e22e4491894d104e497c48f494d88b246e490392f326124d0c8fb8916928f10c44a388f3257e26f24a3c1fd086249749028781240e46e422c88ef25e64c249a191f7136924f636585848f771eec49e87e1239d24f6920877b25e6453c47747bb8f7626dc4da89a912274a3caef47bf87c6114a3ddc459039e1efc2c08585122616f436586eb127a1bec91387bb10de065c920925f129924f64a796ed27da26f23dfc1cf031211640ea8013004a06dc375857f0b7a24f41ec87bf137a2154479493d80260094010801b12d24f4c04147bfaec60f64477923d259e49ca3ddc7bb12d224f42cd83df2436577a3ddd76307b210b44a69157069e1eec3df87cd10d647a41fa491380260094010801b11e623bcbb1808291bf1bac0db48a9935a257c4d7891311be46d4454859b2bbe209c8dc845903e2159c41081890332251c7af89aa92bf26b44af89771313516492b495fa36a22a44c491c3122626bcbb181cf12bd470e8da88a9131210c495f88dea36b26b48da81c3122546d60e3895f1312237c22c81f12d2a10d44a393bf135631563758c54a35b08149e45011a8b25752772cedd1dca0dec1bf9010a3530aecba0519dacce3caa8b7c595109538167028e2305da39228acc3091aa14526390924aa08b01341ce826aa04b182c24c8c489617497c0cb8b0a9f7f18b4b7c475985ee54ea243c485090e1d627dec1bd00165cd27dad2412d893ec696392b49f5f50ec1384f858d8e0dc27b3c2bf27ce0b2262bc3d924f11f962a587e4987b01d42ce83d925cd2e460cb92a8962f0a4c85c4a89833237ba3dccc57162e1ee45448c3d17224afc21b821a987b3d9c0e78c3c9f07497c7bfc3d92f113d9e62b87b91512086c1ec8b172f12497a7afc6eb0b093d4e1a7921c9e8b19e49b94d5f9abe5c7a506c5c527e91ee610d87b9141931560d985848f73086c3dc8b1698a3013c9a24c4d821e451a3dcc1c31722315c2e28c4d106210dc3dc4c4d98ae453c97e85e318aa1664626975d0a8e3142506cb17141a070c9268b909e770f44b874f3783665f726ffc1fd0862578a2d6c5ad282937ee43294149bef0f7c0ce81de9bdf16749324deb886e5cc26f4d45b2805379e2e5929c9b9b0f446e647e583e2043c3f2471383e21c4a6b0c1f10ace364497a4d5fa2de4b526aed0571f8e0e0482247618b921d821cdc6c50735355e2d886769aa73d241508f209aa30e7ca3e4d49899255da69cd23903b9348e3e0915898bb02ec8a44a03813e07140f681c128d9215e2e281f1204920d6979923924ed1fb601897188fcb036cae247a7803600940e9451b80ea1214089853b02864b2c28d4791801a05dc0b7852102691d862ca85728ebb5e8c6c0472b887e5d7a36fc55b0a151b7603c92e48daf10fc2f34689a0723a5c19590728c67166c9f546078b365b1a2f3c5d12e45100e9c5852a87f7470c61f43e5a3e207821abc5cb2e0d079e2169224815b07c494c405b8802100c277403b8cca4c8a003c4f52689000602d860705de00046f380071e5e3c94174803b1e62) (ReplayFast.packedGroup 6 0x51860e3836ea7cf5164382842327cd5166382842328b25184a3681cf086e10bc53283df1f1151d60e78238a8db51b4a308238a8db073ca2c546b885e2992a30c1c728b310bc2198705086e2e943828b2b03862a6c1ef8c91254a497a977c5d10dea16c48dc920704224bbc387543ba32218b4b955429809a5cfa9f3c7171f314f9621b842f177d4f4e38b9102a0ff40e419b90ca9ea74fac2c58f529d470cdc1968ea32e7241fa9e4c3f1278f1f343ec43fb87f61f4a9e2c68325b650529dec22d02ae08ea9d9c6212eed4eb68288604a757108410d5395845a08e29c7c13706914e1e2478658a6e70ae4379536faa1e1bca9a6c16b02be0c8299bc6650d554cb61878346a6570a54017838503ae542cbb25329a19238c417790729c5f38bc85d52ff870e5ed297dc155045a08ea8c6d18d277949fe00d80210255443678c83fd114916562ca927e99ef33dc2a58547146933de519855319ed3c66886949d1dc20e1c78c52e599be117c6784081805e0944a778080881b103c20652cb830606e27b7cf711ede3dcc7928ded09ae125470a52c7a6ce179295cc311068d4ad610293aca55304b422c86572e41119624c8464a54702ec0a685212fd9096601a8258a53b110cb994c458b8a311270ac03d1c2922062c98880a533165cbf352658c265de2345c6150d1526be2e089ae88cf186c23351bb860646ea931c665249534be0348d2ea4730534a305229828e56ba912c5972d01312630b8c48a43b1714ba6521b861654d2267c3192905032e06584cea433174c91452138b2e4f1a8f4c1c72c251fd62ce87f48b1b17642c651c38a6a5572038c59700e1458e1049570a03f1664b2c50118b36077a805c5d32c3d3fae1ce804d036d119e01e84669fd31aeca3993c09f874f9461f4fad80ce0a3a4d5c5c513553d162a497489003173c40085a90b4e58cc96a48018b9e036c270936f100216ac43687108e9f1d3c787c133043d3ade0f895fc9cd700fc6214e678e0e4e1a6a8cd512fe1385630d9429047d368e6d1940f2f3d368e01a84d90276039a6ced8130cd9366e805829d1f8d3656238846d0ba935362e99696971740f47f4829721b52c5e87583bd2221287650e9163206e287650e8d95053a42e250ec29b053236724daca1d136a3f8c14d8fea943b3f0c81b82a1207d26d614b8b16935b17b4c0749a98496003401080c522f9267e7db84db1f59262630a94c492fb3ddc4bdcf750d5a3dca4bcce151c760cdc6eb4975a082439419b8e9e92e70dfc4d4495d8b8a549a4abcc9b086e24ce0e18bae925310dc5d748a9915622a2488c7e124824fd2454caa503862ebc454882502664812454c5c51152178a455d28f24bd22a60fb85530a7a151c2a68a1d195e32a465184c322ce2fcc084842f2a922eba44dc0e700de366a448c0b3022a4cb23bac5930ee922260e2802691071714585488183322e2a3ddd219286917e6220870506ba17fc010938e844307c4110412d8bf204b4454899511de5e0c48f479b80023dd234ec3d92ec22fecae545f9825a1eec4c4897a825b1a7409685f913121e6a43ac59b18ae484ca33479b8f7622a44b881c31136166c29985c10bbe20c43f181cf18ae255a2fcc7bb131225d2096c12d0d3a17e43cd88a90a7a1eec4ba86a528b20464620842b0f4d1e6e34e879b02591e9ea35975e8f3722a429985c10bf256e42f145f991521a942fc88a91222222429984592ca65c7448686b50c821e9c04f84b28bf317fc2fc87bb12021aacaea453f83e2208228bc599203d04b634e88750abe006c010812d1152220429f87bb0bfe17c4348888302263adc444851712521e6a444c9110d06248a441c5f10bfe1a444ba897d120204443418eb690eb1a743dd84590026006c2af898910ea25cc25884af0386195c05248819152222429985ff0be2157c44886910d0648647db469d91061a74448869d110221fc45485c3110e046421b887b0a7a549a440c69d110e070c43b859b11221164aef882917f6073c440976107b206248f889cd24ee21ea441c69d1106070c11d801b0d3a00840e1812d115214fc00980250bf2044c73c81c7051e39ac455955304ee23dc4d68560915722a4089853f1156004c01280210036253c6228082915710fc28b4883926622ac4c48882915722a429f88df11564f04412813311264eac44b4933926625e40e7859b115214fc4a785df10621d5c4148bfb104a004c01288df03721a7400d80a70bb215844ae899f0aca353446b848500ea49ec40b83b71b45267e4cf8075136935364148bfb033237bcbb0898092bb004c012802100362574041896300ea06646a6493392661a7411e493392f2073c2cd88a90a7e1a7422c8013004a008400d894f11be177c0dc882917f6399c49980830c0e22f432b84b300d2078c1ec88d49267166c22c819912c6181c4998657096601a40f183d91321399e010801b025e399a761c3b91d85399e45481131ccd25e644190110f4d24a634d842b1881220e34e87bb1152220c29f887512e63c3c4148bfb1e8a226c49489010d4a470a494c59b08b2073c4ab86071252195c259806903ba06248f88979033223327a2c8a90f761a7444188cd129e3d142d881c32d2624027a2c53f1e1e20948f48f45104d47a6b4d921a9e8b25f47a281f124353c3eb62897c90eb1eec45488830a7e))))) (q (q (q (ReplayFast.packedGroup 6 0xa947cf5571821e2572ab5c1c12aa94f0e2a993c3229952062a9948122993d8e73d83ce9e9b4cbcaea8e7b8c7a4a3a736ce7b066e39b273dcf631e9a0cac73d52d389864b4aaaecf891efa0de41be837b1f4a3cac1d18eccaa93049c8b45419882a506420d54fb865e39c2838c5b70b660c2c838546d8b6e081c8bc850ca51f0a240e8828aa4e33cc47c783791f0130562e9857e918f231c5c18b7915b62ddc60a8a5d0df62dec60b8b751b822dfc79b8b81251e453a6e0c5c3282a151c9cc4c17885a49c49e39700982b5d8c5bd48c7842e231c6e08c17182a3064611915b02661f648e74c1583e2174460a8787187e04cc4128781240e10ec0f885d1282a407c9df9227183a306ca2e8c209b83303c6038dff1811305e57b878715f1300621d915b0f021f3c20b834d240e17446e081891801305660984351b82456c0c48133277e209460b96c52fba151c60a4c01ab82489a463c8c718022ffc6018787987e10ec3c348c7918e5524a3648c7981e51b4aa48c0718121bec21888c729f551b6a368af6aa935a549048c12aa7711fc2c25539808e34c4a9ad1c120f13ef6bab8fbc900b152c3418804a5db130c976533f8a8e4cfaa93d2ad0e21197637c865d0e21542e9298d410d9606242f0509d904e5c7a83cc705083d3fb67f6907905d638e2811c5d10a96036c341880525a93f76b0a84489cbb06ec96583a69b470bc46d14e27af56389c21c843f1769389eb3f8ba69c1339747138fdd05de3822713c2f105da389a72ece5d20460bac84e4ff19c0a0bbc1788fd885c30b848b182e29fc3542c7f090b106f23fc27f0c38706fa3f82a85d0bf1fc60e0485354fb83fa10c441b844c8bc317442f054f1aff24bcaa77c59d17f6078a95ac443256953ae309803708c55386062812e9ae7183c1518d72a98b151c52c54bb8d4a29527b0c3410cb10d961b286c89bfb00046fe8f6105d63cd2a41c5d3252151c624093198ba64c62a34c623057219624cfc99f1bf150fe2e2974b041920162d485ab100a13829eac1f70b414da6a2581ba918f07dc9cf8d610f020dec46343ef87de3df2941cc43001650fa8ffc00b26d1439e3e69282947f155c29247758a8e4f54a0a4763ad3e51a443243fba3fe1c04382842328e21c5c1fd83b1069e0dbca4143fba8e228fc87383fb23fe07dc3b18703038e1bd464e8775193617442da92ef104e178c2ee852f0aa6151c64a8a1918e2325aa4ec5992af150ee1d1943aa8e31d8c51f90e707f647fca388c5b18f607dc0e18b97187e10ec9df878125de31e2a38c1c7147f1d8ca388a3f18b62a3c382842321ce52740dd8c79033251d4766549d947e1d8c63d8a8f21ce0fec8ff81f7284d28fe87383fb23fe07dc3b18a3f157a212c55d85d10e0616d497788270bc6177429785530a8e2ad44e48c71156d212e2c9884a947f1d8c87391ff07f651c451f8c9d03ee20843b98133039e4ea45e44a3f87f6439c51f91fea8e347fca38834f0e0a1c041d8836f08461c5ca41c43921dd51c687383fb23fe07dc3b18a8f18f6518463c9427a5de509aa30c1bf22ed4d660d1819715754a560069358a3ff1d8c3828c6921ce0fec3b191ff0e0a07c42da8715198654fc66092ef104e5b14297853d0a4a32fa8ffd1ff0ec61c1466151ff8ec61c145da81c307f6439c2e887630e0a1bd42d88aab032e2c2c8ff86cb19820724a25528bad4a177a873c763252a2be49458a4f163a1c1459d842328c2071c596834f07a6439aa30c7050e02518294ac7632516293c58e88d50e0a2cec468842307f61c04381883b0de61b2c38a8b510b86489c437924128c2170c0e38b2d069e43cc87b86b10bc54a2e3b192950e0a108c1fd8b3b16a2166c46a88d103aa1c0438186f50b6255e4ae186cb169e1bcc2bf944d10764644945546d95b6482457a54598a9a5b2294ac763163948860ce8b4ea2db07f4b15470ba2da1c2a1fdc3fb0ec62d4a1fdd22103860fec3b18bca942b16642a6885687f71d8c37a8a150e0a33141fd8c9f038e48869108a150ec633cc38285c5284e46e494a8cc4a50710e493852218ec62afa1fdc43b07f649c2809c45903ca1602638d00b2f7e494c07c932298db1714a384c61887a1f9250acc7d0ec7404c382876308462ca46308a15190a31b45d1870518e210c464281f72bc531b63828c710e2e31b2895c59b07b210b4a4c4c6d885e473c7cc87e1046a490492f8a9898c3404c3b18b290e0a31c42178c85151b1714488c911089d20d691087108ec720d489587052026108c3b181c3088e3e643829013084644ac3b188350386111c38a90c1225216d411d844f02da05543ec91230a523aac099851318da318461f8b9c906b1c14809912b0ec651b454686f50b6220d45248a970ba2113c3ed87e12372481c920923d0e1e453c0c486cb0b062a5241ac705202644ac3b1946d151a5d8c1ec8b27106a07dc6419459250551b6382901322561d8c6328b19151620b492f5459a5de1f6a546cb1b151a31bc9f3c3d92f751d8e217843318b105ee0bd80330ec60d6a895d12b20261c140e78437085e2e529e9d0c7218a459635890caa2571c1421187171f32071ca3a5013a02606148b250138e0a108ca2c93e728da1c5c9e990ef047a0dec1be83791e2244ac80983a3280a51f61a090c0a8db1c5c0f28f110e021c14881837b21de) (q (ReplayFast.packedGroup 6 0x5ee0d3859102f6497c41887e3104a04cc9d491cf039e2f1a0bdc3b1157610bc8e787d90fb61f348dc920702f62b5a48ac43d10b3209441387cd2372481c0bd45919596069c4548a9524be209c90391b9104a1f34414859b122a0ddc0fb85c50bae10e49f3898b131e33c437d930927ee1c3cad18711082e0fdc0ca818b0c2219ec1aa82d30db6214c42c85e90e3e1d24318827d0dde015424680e7051e164409b823d1a252a560fb85c5157610e48e78a8d0fc220dc4e6924114de407c56285e293fb27f49e391ce922b2454636912b18f1245654a8d05157522a64548c9a834f2b2c0d38915038e2cd45a7843316e627342a98b6f170320b4b624b73966a2d3c21981c315da2dcc580827707ae4b243ec884f0f824a9a5b9c09d16e616645ac855b2fb52dce59a84332de124ce6e58b7329a9245648a81a71266070c5dd4ad18bc6258641887e312af10cc227493383e2258c66049178232498248ac1a7159625840e38b811872255c2e281c31266245448b8433089e1f8492085dd0bc62f4429e809f15a22f7a5c0cc391702328c4abc9cd195e255c5464caf97b22732651c5c503862ebc5cf8be708665c043f092410bba5b145e8853d1a322f7a5c0c1c30b8a2ebc5cf8c2b170130e60e18bc6985710cc1e8970104ee1f643f087c124824a9c97e4c0d87ae4e225ecc433151925860d38961159526369cb87e092c3071c4b0876713192e360f885c5106e085c65b9499259204cc61588250bc64fd42ee853d139a33fc68c8d0c931b17144c6899119364be409988250bc617742a9853d19b62734674809f15a34c7cb4586390ca21a9c3e24961838e25824b1c4372bc525864b0876718f125864b0843f12ad25860f88837089e07c42e28c9b19e24bd43c1813324b22094b8596c50bba162c2a9853d19b65a344e68ce91a323082472c52d025914fe7da886e834f069c29f81cf14ae2d3c2cd8b6f2bbe20c43f195dd15d914fe0d381cf11ca166c29f8cc119a6577c41281332bae2eea29fc1a7039e14fa470c8310fc6341a29fc1a711ca2b2c29f896124be20ac4268827240e209409995d717ce245448b95d508824cbc7a6863d11c21bcc36592370e1a19c4342922b08422e324b0d25f104a04cc2cd8bc7228e04248e5810f12c233a229fc8e524be20944138831026646e43f1853f2bae341c5cf453f99e231e429f8bc692c358c44e648e5834e073c55d8a6f0ecf10dcbf941a795962f6456881a7191e2d0c7c18cc0834f2b2c0d38cb7166a497c415884d10621f8c4128133193625844b195d7175e1c1422190f908a60f8c60692570d3623843b388e51afa4cf41a348e5868230e4a9696b50a9a32bc9368ca28ecf1d9c03482c691c31a6c4704767966a497c41887e31936113c41281332bae2ebc6be81c911ca1d9a6bec9cd0f7604249e148e592c2258c04a80a128824c14651811d02d2153481e83331d351d9e6be8d55066608a469f41a7834e2dbcae28b4e83f303c496b41a79f06069c0fc84430e0a43e43b3925f10562134413920724ae1a6c47289cd0f76154c084952d0d764f0c10d8641267b01a467cc25b0589239692b869b132226341028cf911ca02540509305029e05a40ad81c9288a510426380cd2dea0b6433891830a1217ac3494cf98682086c342952d0e1a153436591e119b5239634d8991131a0b1c470c6410de2194c32b954d274633e435d47678e0a26444c6925f10522fec102859b18420f6c303827703c6273403c8cdb0ab640dc1a2842101f2106c16c82fd03f71424236849283f33e0c67841a78b360ddca1688e111ca2dbc5a78aed2bbe0f6421a8767104a077c0f1925d026600b40fc81fb2c9a069c02b933ca9332f9c8ad8cf0a85b497c412813325f23e0c5e352a5abfa16acb4e4c6389ea0c9a568ca57154a2b5c55d8c6308662a3422789cd0fc249045684c6394ae2aec53784352fe52f66631859b17b22c945b78b3507aa2d3c95295de97b3318c5ec925f10522fec3198f8318f1338ea19882498c72b2c52b8aa515ae2a542e28abb2d2a0f44537970f139a5e24568d6c5203e2b1629e8ac524da2b425ecd25f10621f8c64d8b619a0e318a565cacb17b22d846714d2383fa10f4654d42d27512b2e6718acb039e32a2683c3df08a534161e8842d293249cc2c58d230fb12b2e6838d0516c22f640e18acb2b8b166c7bf95deab871f8c62b52c1813e4c7a5b0cd05086e5fcc5b0417b83ee105c2e8934326124fdc960817aab835fdc22953a5a27a40641788e529aff0a5c6bf537ba8b64dea251c59d00f2128a9acd3a508cd48869ac9221149d37966f28f1705de3bba6d7c2ef1b5d56e6ba992fca01b40341ef83d114ed403660483d514f13fc6a1784c3020938167f8908b1c0a0bac80655af8b661072082c00b002a0412a58c5af0b6603329fdc45b0a4a04b28ebc3612379171e9fd826e8b2b171c2ca50d58a8626aa83ad0b31dea0dec8544fed803a003c0824fe787123ce27eac017001606f26f6cf252cba37b2710cfed1c420bc47ea4e219c020bb47104fe3a0ea3f9a0c3c00f030e475a76dcedb1fc63bcc1bf90a69fc70e141bc8ef09db73f8ca588edaa0eb435417690749e0b0034782558f808206da905c1fd241630faac6c5e1104d354eac68d531e815636ac68f9105263ccaac6c29705363ca2abbcf891ab6) (ReplayFast.packedGroup 6 0x5d848dc92f312a225549038825100e04dc36692ad22ee0834388969d0b5207d406780370cf21a0c33d8c8b01ce14243a385570ab61ca46468c890d42551240ad63329e232420efc1990b2e073c92b869b03be497c440882910561b2c5fd884d2ec220544b28cad245e57c24b2c81524be06642cb882917f65d8492b869b24be20ac42688810d96495465986f30a7a4eea40ac8810b96497c41391752532185c0cc859710522fec415884d240e46e492b869b026e4ab48bb820d2d3a1c440fa80370d06039c3a387eb08c645540ee84990d75077e0cc8597039e58ac40a81cf2c66077c92a8caa83bf58cc92b869b0332165c65889650eee1de45fd8813109a077c91283e30d961bcc60791e10c8257b46524965ac66165caa18c6524ae1a6c0cc85cb255a25942cb8711261a21b44b3c6cb109a48bc35b49658332083406785cb042207d44b2896712d2110c38282052f5e04dc33c86850cf630ec21097c705b2460c24986310052099407383270e920d0440c8c0f07c64b42b19c59703321a72b0fc1990b2e172cbb0961f0ed219e48ba850908ba4a6240ac1990b2e073c40a962b8d3a32e240ad2570d3606642e586832c564ab4106871110de21b440a884d2532135c35c562b8eee1de4409884d244a5b9caa5561f8332165c2e597610ed2549e8dc92072a4d58561a08320a677192435d4895aff248f2251c53909451e462ea933a88bf117c3c885cb112a58545388a630b2625864b092fcac2b1d9cb09d211154d225622f87910b965e6c5398a710b264bf4aa18831105629843f1884d112a473c5324895912e225422095d5265e1a6c31e8f4d275a1a9c3388a6d24565ad42108a5e8f23572c3c881990b2e172c5ba925f104a209c4148807237245d49038bfb25325d8422e8bb317564ab4108820d0e2216a406786790a12156c2ab95fd97522eb48afc6a52a892dd60cc85970d3a2ec23c8c2392b9606642cb85690f2206ec5c4925f10621f8c766842908a63b1c1ef83e306822dd25c4cbe92a862e823c8c3770472572c0cc81370b9615a48af925f1102209c41886cb237245d490387e325e64a6430b8791177e4ab4b4e8453042208345c483e303ea00dc5bc80e704b60d043a38f250f1e095a3c8c4412baa0d749978f4d039607448f090510de60abc15a926b075608340dc80cf0f21457e5ed953d1236247c22095d506ba4cbc7a6863d03a24eb43328671245641e421091c1171e098407b8dfc9bd7457c6f58cb8a75b48dc73393acabe3151c35d49238a8e1ae222fc45f12465e6c5f495f114e11dae1ec876b2ec120d63418834abe3165caa181990b962e8434195f10422083495681ef01c21c445c7886f275e1dbcbb08bb0abe306642cb877723722fec40987db2ec248948e3844f17621b2c5e9842b23c23d32af1c437243f46e490f55cb886e0d5aadcc6cb2ab1552e34186b69247117c491953d14ca1fe4539553daa7a46e43ed91cf177954f69798bbc92472f8c56c8437089e4a6c4914be3886e5facb988cd492475054559492184b6535222fc4d10b9615a42c995b9104e20a441891b922ea2fec3f1954b2bba248c912929903322484365845f0a66572c5ea91e1170a0f8c93b49238a8e54f2490c56909a2164cadc882917f6209c90391752372172c912929903321b2c22e845f2ec2248495695cb09aa1c42490cbe317aa2ecc49089230ab212bcaea8e672baf19449d155cba55a083426d92c6aa7b15a426885932b72209c8dc8a730d0654f4ad1d2070ffa1a0caac856d2665552e2b484d10b2656e441887e3239e15a426885932b72209c8dc876714ca2efc2a381990d0654f695692c6a9ab105cbcc9308925310cc4944fdd81b63f72a16c27b04fa4d22a06c3df17214f9e35281132fd1455e0fb9156a7c707dc10953c788861eea6becd7d28294e5e0cb820ca59f114c967960ca713063c9a4533d8ba207dc37d842d24e6305c3ec87db0f821f34903841707ee4d0c38883550cbe19fc36d88530bd21bbc13e83c4a40717449524c8f8d4a150408986b90a32050433c92029153323c4548cb49f73590c7dc52d7a39e334a438d7cb23810bce19782f28ff35054bc688708e6f128c03c87370ff14a362648676a5171904960524f8b32215a905c25b23d13d160848f448fcb10fc3f24d7d90ca1a942c64d1381b63d12400c6830a962002686c5472d8933fe2da85b7083132be90391b92819328e2a38683180130e60fb960c98030ce435c4bdf83ee17443b14bd18ba25a7494695fc8e6b121439a4b9f8b861bec94541a78aa65b7a0bdc1a7038605ea3afd24f0f9a0fd43af83f68dff1c647d145a58b4a1bfc9a4848b102d2e3606c96168f0f5e2c1fb41a782f6071c0d3817b03aa07dc1f688a90f0e0ba42128bd1085a34145cf8b8d17ce113c37d929b2d392e36454842d18022e325cfd5e3173d2f465e38cf1187e1bec9f1969c8f0f22a45e8837717be10b43c385c517ce30e448889cc98731bec0fb924f0f9a0fdc20b85c5026e1d7e0fb91cf05a6585c3ed91b9247a00cc3af97688f0f1e1c4544bdf91522f441bb81f70b8a0fb45e38cf12cee30fc37d87810266358490591b90f9e209410984170bc600cc05a97690aa61d7a5e8cbd11a0a1e1c5cf4bd1978e31e49048cf096e716c42da8506958b155c2844a95813e54f22c8d54b0755))) (q (ReplayFast.packedGroup 6 0x20540e381f12bc64b14632425383862e845f481a30daa17843ed8957038e2ec20d0c12f04a6070c0d081c72f565c420d0c377026e172c0e18919123a2ef45f491cf03ee10bc3b186fb24461f643ed9617106a1f348dc841707ee48f416981910342039c3a387b706b60ec402a4253af36070c0e38bb108662fa44ab87db240e094c36586f10e1a19e43428b8f0842254434f834122a22e0c0b6816b2aed25465f48685171e10844a890c70d471ab486542538386071c5d889570fbe21343ed920708662fa448f891b0de6553432082530d3e1a8c5c7834518761a14657883b0d4a1af45ed84c517c227b629785248d472ec421083412a222e0c1eb827720951a7e3ef884d0fb6481c5f4869b0e3230ec5c784210682440c1eb8b8284a71bcc32081c71762255c3ef884d0fb6481c2198be912a2094c61d8685195e1a9435e8bdb2cfa2f82129c91d12320ddc5c784212166433486583d70da21b34351869f170620e412d879504a63f924a8c7df109a1f6c9038be90d361c6461d90c108422e3a40ac4350ef91f264638b848f530d34971466197622e4c5d98281834650aa0efd5db0d7104be0ef812f0cc21ea43e485930b964bf44128133102a4c442c985cb25fa20c43f18827240e46e444b8a73239e550c9018a6514c2297c220835d1e9a4ebc210828103de4aec1d248158ece27023e4c9cf249a29c23d4c5cb0f52164c97e8825106204cc3f187c92622255c53147c9938a456c4e047a9ac2629c2330c12f03be073c330823d0b26172c97e88310fc61f24382844324ae50d487c869b0212164c2e592fd1056213441887570fc6114c4ab89c51552154cbe8954302861aec5418a8b00d20a943208cf914ed19860e78aa70f522acc21681f7139e22b411e85cb0aca455c5c6844f15b2034406d8a870fb21f6c37d92230f9a46e49038c170e221b443668a970cf6205438c866112420d22330cd151eee1fec35284c18982198240ac42d089e1f6c90391b90fb21f347cc8f6d06121a823d4caa7047a110c2198f991eda0d1c2108a9703462542097c1df0f5204bc0cc823d0b96205492f888127ae209c41486cb23722fec97989ed13e65c3c1f18b7923c237bc5db49edabaa1a6c92f882b109a209c90391b911021b2c9eb81990b2e172c10892ad03de27b42a9923293db2804aa1969d13de4ebc4f64815902a2f8ca9e48158b2e572caea8441123627fc5c4891f265e3d3431e93ad0d4e19c40988be12456044c21095fe8f5304bc0cc8597047a172c2b4881524be22049eb8827105220c436591b9240e2fec3f1976111fa23ec5d989f12a86480c227970f04222e4c5c3842b07c607bc5bb87a925e62e923d4c25b23c21c143d4842108363b3416d948726b620ecbd848159bd62dd2097c23d025e073c0cc85970b96205492f8881104e20a441886cb23722fec3ab92f322ee5d840f78a17151a5c3c21583e30466301c084880f23c2322244cc113296904be0cc823d0ad21c142219257039e50d47848109025e148444c88b303763b4c507819915463b32507c8550aa60f641ef8a0e954710a40cc859710c23b1c6428c65061e587a459d2570a4222cc00984592552564425848b3840a1c1494884c324ae1a9c35484432f5e518c91b8d950f52575cb9048998332165c44c88b324be215441483d917f6329c0ee48b3997229046808433187922660cc85cb1132497c41391b922ea481c10692ad23de4a6244cc1992c66329450f9541256637ba097c443039a0724a1a81cf040a04bca70800d2f8e41e40dc86c706e2108430bc3471d8d12366638cc9198e14e4667445f8bfa1aaa0efc45f039e077c24685930b964bf441887e30c2e1f264ab875ba39e2a6a350c42d29a9185e2c985cb25fa20ac42688310fc6209c30b81a30c6215ae2218705040a43e492b869b2f5e255c44c8a8b08a61a842b58421256a5f1c1b182db0e4e29dc39485470a9a14f45508a9f24da2a8a394c6bb054a0a6c6c08f4302d24172393c3412f2d1a86b5a952d195e2a8c2a68aa1024a459c54f4617a4ae1a6c2c985cb25fa20c43f186170c63255c55446179046164c2e592fd104e45d42b886171056213441887e3240e46e409b942b255a0834108969d0e2200dc0fa868301ce1d1c3e487eb08c645544ab84530d7619241f4456b92ae2a0a246c45f03be073c3508ad9154e2acc45888ad026e2b1c02a88b285ab0494b564055834206442168bdf0df607dc2e5856512ae455c91187d90fc215ac36686d10f9a0fdc16a82d301ce1d1c393872900aa09ec31886ef091a1a8c147875b1a361c6468e4ac78df610b42e5883491672a9c55985cb115f10b490f923c8d43117c0ef81cf154e22bc45985cb24ae2b6434d86a1159a255c65987db0fbe568c426852f0a6a1514aa58ad3158e19040929445012e12d2784c2050f2208ca659c43312ae591c41a49518ad206ec54b83d11e111a860ef81cf154e10cc221870521f22b6492b869b12ae1f6c3ef9207109a1a840d18a9712a22a1c61dc68512cb1adc4aad6e70e19254621090c120b20d04abd46a1a40e46e422185cb0ad24ab410685e10e225a7406786d50cf22a1c54b8421256a3c448608f992596013cb5c41df839e165c0cc81df102a497c413882923722fec9799761192622042e5925f104e45d494c861708ba06642cb882917f6) (q (ReplayFast.packedGroup 6 0x324a34ec59b0b8a174c2c19253031248f4bb08c8922be32321cdc4d114fa237c4a9839b039e108c34e894913460f64783469d83125bdc4d197cb0d39252e3468d868737073c2688a7d0ba6237c4a983fb0b76131c9488a7f1a9a2fdc1cd8c291293065c6328c6f1292252c53d8c8498535cf42118ee91e02268c1da8f0694ff134453e85d311be254c1fd85bb098a48640c49675134629fc370857d0c0a1a74603c55b2ddd29fe929869c92a7174c90c97dd0dd60624929895303de073c53f85c5237d254e0c481cf14fe17142cd925f104e20a441891b9240e2fec3f1923d04225d846448c9312a616ac2a687112d3a1efca1f86791866301c06783410de65e3c32786752c4d29fe0c4869d134732e464889a18ba2225234ec69d0b3a33244d18d01134229ea53ec05502f626cc4d8873717fe334453d81cf115129ee02a83d926790e6e096824909250e56390869283f70814268805508861c1492b97af24aa04b40fd8bff0ba60e543368fa50d5617dc31c863d039e124c92484751a9a516c2bf84b303121b2c1cd96cd256a210417c8a1d14fe2a0453d8a7d0b865634a534bff82f62b520fdd25500aa3ddc0e781fa8e6f05ec68841fb9f4a110c92a812d040a1c14bd7925703f61cdc811844324aa13440bd8d11196a33f44ab84330ab61f6c8dc88211906283c21091831f32430431c816709691cde7d281fb08864954268859d17fe05ec6888d0b196a4fbc29c843307b2320c39b842128fa30a27d2c0f9023a131c16c917283f716a47d280f90886495409682050e0a5ebc92b81fb2047174c5ff866d0b361aac31c8493249211d46a6857f096606243658ca51a022f8e2f08be283f716ac2d1812d09a205ec6888cb519fa255c2ad87db240e1c4433c81fa9f4b495492b869b0e0a0814268859d1f4a174c2dd84c717ff495c2219255040a174c33686ab0392073431c85f70e0a43e409697af0926492423a8d4d28b615fc0c4929729665b3495a884105f235a4811885507b20f7c5ff50238cc24aaa7d2c17b1a1632d44ab84850a724cc43ec4f77839e495c34d84d100aa0e540bd8d111eee32d4342896792ae10cc1ec87df12ce557a1cad2570e0a08142e985bb0cda4ee435597c7108218e421483950de53dde0bd8c5297a3172c5e84c05980a0e9a7acc52517c13b4e03c81da98c310846304ea98f362e3a330c661181e0f746324e8785e237ca6f5c2772099360698988809a3b0cdc7434d1b84ee3456ad2903699f310dc4f24cc7812a3d9a653c5472aad02be3ed80ae88d72b4c284850b08d64d82630c25b2a5e301695b83a49713068c5c44be38fb6255a5e8d1ed238d2e3630e926a97131b542f04b87886624425c2c6fb10692dde12d8b758f020d6e8dc87cf06b52b4e34794d8958f4a2c35e4aa38b26279248bc539122d2a363e683f09517189c25b4a87886e3db2541c6cb110129de2a6965a94bf059c0a89434942f07241b84a139d9a3e6c2b68fa4941f1084be349519d2e479c8394921a0fe3a5a420c443040a107a3decf3d1ee60a746aa47299d52413c19590868d3f13a427c85ba8b2334c4a4b445f952e0f44553438f8bee117a0d0c189019e04be33c859080ab01540d0812f0d3e08ec1c785930b964bf441887e30e521ef448881c72f551ef60e386a08e53164c2e592fd10621f8c0e386a10e52154c0e385930b964bf4415884d10621d5c488842b18821a6c35d86410de61b2c37486e3104606240f680690286493447e88fb2746044c5d647298b26172c4b046a192ae1d9c4f8469f838604ba345c42f142d0d6e90394d480ab06840978055038e070c34585cb0d4249345d08be9034624641ad433d867a1ec43ef468b93fe284ca988a1e8cc30f5c1e88c0480ab068409781c7038608ec350872905221a7c22397ab00aa3e647b68661084a4ae418482f9061e33545f48fab1e5a3d646fa8c612f3e210434547298d4208ec1a48f690e521edead28f3c8e530f5c1dc971117051a7e34f86a1943e49345d8469f8d3e29049268be88d3f08ec04c8705242227fc48f891b0866255c3ed91b9240e408c9018bdb171e108412d8f990e323e8c3528be12d162f4c2a88f9d09860714296812b2382031405d929109ee0c92330d211177a07dc21686fb17a2113c5c787d90fb6096c3e691b9240e1a822b9c0691ecd0cfe0898541067e050c35d827500d2571a02ac5cb14822894446888b0df610bc457883500a9094e8dc87cf240e24820d0c12f0342094c0e181c70b26172c97e88310fc65eac22742538386094c1c7c1c70b26172c97e88310fc6255caee866084a7070c2c985cb25fa20ac42688310fc6209c90381c7071e1bc437486e304a61c144ab844f08a610ac21b8c412f8623f45d988fb16ee1a6c9d18c3b175a2e1c29e84210e51094e2c985cb25fa209c8ba838f0d96567422e88230312071c0e1882b109a20c43f1809d188e0714b60870512ae094c227842b086e51545d482c5058e153424c839f02da36e21c7c1c70386164c2e592fd1056213441887e30de655341c6c64112ae094c2278651085610dc62088fd11f61a6c9d186bb0a7a2eb2129c957089e10ac21b8c4125e22ea20d0c12f0342094a1adc6d508660f44225955f0fb21f6c341867f0cf61f043de9175071a0e3c2b987610aea0d4c01e92a704fa4ec2129c25303e2) (ReplayFast.packedGroup 6 0x2aba298d21d03862acc56c8aa7159a10b45c240df8dd6037c08b85310b1b497c41887e310ea473c6494531a4be209c90387fd2372166c56b4117a4be20c43f18f83239e322a06fc45f0dd6487406f8cd5137226ec65c81f7239e22bc1ec92cf0fb21f6c3ee9157031206540c587b90ffa03542c185850b5e117408b8d0f024a553c68091ab29de01a403c8c2d20a20d047b3800b08fd045e40384bb0a6a1a94a0f956509ba49142c681170c1219f424496bc81bf1bac90e85ad07b2037c092853081bf1bac90e80df0cc210ac3ed844c8b5b32442178b848a630f6429885a5a82a4a6c93945319966255c0c487db0b0646e43fe92070b5e11bcaa7959881bf1bac90e853119aa26e44dd8cb91a1e07dc21683d90bb212ec29a844d0fb21f6c40391b90ffa4f8c91e80d501be06240c585830b0a16c422e871d09ba1a6c34092450b1a16242c784890dfa1692298c6eb243a1a0c33087db0f7e14c46488cb1181e07dc29a85ad20a24784ab9855d1a4114c61ec85310c6119868dc87fd240e11bca0a8535199d18c69709273183114c682891e12ae615748889119085a123222fccab199634244d389a514f509ee34e81fb243a070c29881cf04f60f0422f86038a8e178c413883123721ff490387e30c6215aeaac86cb08df1a0c568871088bf070c0e78aa108de2a4c21989570dc224941e889e50fb20d342c58bf08783487454b8ad908be2a9c45888ad159a1a0c2198cb324f220d4aaf818f033e1f643ed85ab0dee1be436983830f8246e410983bf01aa50b213dc27b24be209c903827d0ad61b2caac83c08ad7497c41392070ffa46e42cd8ad70783497c41887e31f06341c633427da4be20c43f18f831a0e317a13dd2570d361c14221827b21f209f433084530fb61f7c8dc9207109a0f0432086f30d96556465c8c2d086637aa1e0d54b0d761adc64284d9272d09f613d87050886081487c92572f5e09f4aba86e10dce1bc43018341058e01a4050856b07b20f04a6489bd2ce515aea068c6487831a0c1ec83c10ad5180e21492b507830724a59427d87820d04221827d197210cc1ec90b484fb09ec90e868304fa31940cb83df08a6549c3ed427d84f61a0c1e083410e0a110c10290f924ae5ebc1ec81c9114e07342fb85fd0c0624949cd86ab147609f416c84052d22124a13ec4cb04f925a60cb8cb2914f1c1422181c906e24ad442083050ad51b3e293812c8ad72c5c82943c1a4ae110c0e184292f8e4ad494e93b90ce20b8c0e4800d252a0dc42c285ef0d8e553c23f427d86420974249427ba43a31fc6558d09134e26941e881970866255c5c888610fb21f6c2c587c12372481c2f083c50782208410692ad0d9e1b4c13e827b06a207d401593dd0e2114c692b8705088648741bb81cf0dd6553429890f912d211bc45381c30a8e178c413883110561f8c426856b15524b8454048a78d36282437986410a8e2a7ca3985e288df1c1410284432f5e495c0e18aa1114e10cc4f2844f0b321f8456092410bc614f456481252a9e4e8c2d7846e94134144ab98a0892d3110c92b869b039e1bac38290f912d22a9492f88310fc6209c90387fd2372166c3df8ad712ae304256bc5470d064b1c568d333255a2ac622e91d8954b25a492f882b109a414437995730c82282454fc547267e555c3dc496992d2497c41887e30f7e255c6054969a3c24144ab98a0912d23e0c6564a0988420d0412d8f6b057e056c1934969a4be20ac4268f83194230dc2a6952c92cb514c2f145318dd6070c22192570d36073c382820521f22a6cbd7853112d22a9c34189570fb61f7c903884d12c914c6aa68cb912ae10cc3ec88070a622a7c6164531937a1a6c8f090511a024e8c2988d0e92d3070c22192570d36073c382820515365ebc4b481cf1412114c3ef884d0fb6481c92b869b0d0625924b4d54d0d36478482886f32ae61904552896922d632949d18545299a32c2552c3d90d0610cc8884a9b959a32ac68483d912ae10cc3ed87df240e213454d4a9f84ee416481d842106892a6e8818c3b0842313a504c3d907c6303a34ec1fb00aa1a74565921d153e070c54d8445154a497c41388311056481c3f1884d25ae1a0c2a3871114121ae2552caa515ad2a6e565869d038648744548f8315352a966e08ab0953f015468887f919a11a760e78a9f0d3a070c565921d1536497c41887e31f062d8254fc1c30d3a2b2c90e8c831a222b540cb81cf196632d234ed2570d36070c565921d039e1a7454f8cb710ea2b5a54fc96115372a9454cc54715a1258692f895390562134491c68312451a760e784430386344456a8cb50d060f6493c84330fb632bc6298a0f0842430417e912687370f6442a41fb838607ec2688a7d07361a744b083fb039e29fc36586e1155a254c5548a9b293a2a7a4a9c5c512a610b4682922315312ab62e9921911be35042348c072cea1814af5924694ff17142e9858324a6062444a8953153525862e297dd0dd60624929889512a6073c54d48958b8a22524a9caad129316644b0469d95662b6421785d113425f64911439b89a229f446f89530736171492f8827106246e43f1869d03de08440cb8f83039e473c62c469d87f6174c94885bb0972073c92f882917f6209c90391b9104a201c2cd85c50d3a1b2c4a481971f06319c9a18c58929346e491e97610bc2)))) (q (q (ReplayFast.packedGroup 6 0x47848d583af1dca3d9a445c6212a9a19042d985b108b2222c21584332f5e1c745d5869b2746151caf8971d1759222e2d7845913ca113c2cc87e12482178c2a3853d121e2f345eb8d952716553a43bc681018e13743b388768bf31bacaa685f890ef08e43ad887714e622ac5df48778dd620145328dc114d6494cbee8a6903125d1480f4805a4be20ac42688310fc61bac3798641100a41448f0864f239e240447f8bb7089e29d42a68a84900b497c41887e3104e481c3fe91b90b3617143758ad70f7e2dfc5bc97df24791d6e375954d0eb617e6379835d088257541e797c903a218f49479051055e0eac0da85f90b6659ec8e045f9abaa11041ae87050bf2107c9d191828eb71bacaa686f3100a54443ad8a63181a2972402c6f30b8a47843ad8a63129229a23add25f1056213441887e30719176629e898d25c11376bcd86810bb21bac93785af18aa117406381c717623cdc5ed8be90ba21bcc32086830866255c41a87db0fbe169c3fe884d09ba1adc29785350d363d622ecc0c717d2174434086eb047229c439985d9177a1bec21789a1106a062439bcbf717b5176637586f3123e246c22085d92baa4cbc1f1863d17064eb4ae782b30cca19c47544733818e29c411c8be9123224745d88a7b07b22ef42eccbe90ba21bac3798f8908422e3c0fd868508a62f6c7c987db0ba617648a4468b8b8a151c2f188271056481c42695590d961bcc32095d50d364cfa340c055018e1a2c399817b0ece1a045f3473380aa1a2c0638be519a210c4b88468b80aa031c224868b2baa071c34d876702f62f9c4b08a6e8d172f940f895f317c91a066e08bba8c632f9c6888737196e17142a396dd22b511262248929089e1f643f08133248218c45d78767196918c690894991a1a2f92224c17b17ca484465a435582f62ffc5f28cb507b2468a06fc6eb2fad035e03983e303c5031e06380d701be11241aa458d8d06151c4b244498386073c22481178b8a16349fa88310fc61d6c8e785c527ea20c43f1882917f6324c2d08453022e0f7c62c86eb2fba494c0c48def191116362e2868b138a117e2cd89e48893073c216cbd9085a44ac68284490dd6270a224c42d0b8a44ac53f8603139510b67c189c686ab037c1aa81c3039e2a9c4d1842d032e3192216c68119565f7c4d1435583860d521decfcf0de50d561aa83bd19aa2b640fb842d07b211243ec87db0fba1f048dc8bfb25aa163493d8d09190a25dc68043bd8ba20ec42d083bd085a488c22786cb0fb646e491e818917ee117c56643bd8ba216846658ab307b2114cae087db2a1633221aac0df06aa073c50f435581be290406f888d1116289453d81c3139d035e063805501be273406b817b01b61714b8f882723724f8c109880519a5035e02a8cd101ae22a40e3805519a2344406f89cd27aa29f206bc05501be273468885d103ee10b406b8ad5077a0f647ee40d780aa037c4e681d5085a015468885d10df6305c9119157089e035c3ec87db0f9a46e49038417247a1c441aa97690cfe1cca1dec05517fe01546888055136226cc53d40c780aa037c06383bd0c6119f690c85d322fe5e4a1ded3c702120ef433e81cf0b8a151c2f18827106246e43fe92070eae15ac8ae8a208cfb0ef40e193c70212495c11e867d039e509450d8aa10aa65fd4a408f9d2fa2317c2108a06877b0ef40e786818b9e287c2d08cb8877b070c9e3867d039e32aa063c05501be18c434080df018e070c1de43c18a660f04a1043bd89a24f1c92b94250762085411e85472c863d1c1dc8f8e818f070c06f84d1278e495ca12823d018e036c2a58f711f3a4cb46fc40c7847a110c0e484d1278e495ca1280c70762085410287052f5e273c520888f07b21a0c0fd8a0b077a23242a29463146a4d7c21983491ed90ef61d896431f3a3d1c7db8421077a4e6c1b88f808d031a0431846d38b5212e497785ba8d03070c3409257278e08f433e921d284a2e1c369486987b25c3a3afc4710b091b4e1d892570d36110c5668a9b086631fcbf096428cfb110c0e682050e0a5ebc92b88df0cf91a060e186808d3b174c43446818886081438297af24ae4f1c0e686811f0621dc33e89ca8d03110c0e682050e0a5ebc92b8a39111e19f690c85d30b765a24bd946318c6227340e78cb7196a1744330c5a102f518c64e68631243a2b2c06d85a11a223d149e345a181b620142d046318c6213440e18bfe8c63075411e863108861c1478492568c6307541ec89cd040a13440bd93c708861c1492b95c108a6042434d8cfd0fb21f7c4038753109a18c468585211166320c0dd84332fc2065c78d46318a8214640a186bb097201a432085bb096613c425a45d9a37216b62d981ef2c911696b1c87248b1b10b47a94543a55e4a9a298c5432d910f0699a85e284f7151c2f1882723721ff4903856a83f732bcbf140df839e09ec0fd869d01be487402a8531078216340e186028b1b16346668cad1a0a32022c6c58d03862a822c6c1370bb2341431843c183860f02298d21d0a62169492f859b104e16348dc87fd240e19822d2c5a519aa32e46428197115d16962d683d90b4a25a46374661ab722b5a298c45f0a62317c6368c8a8a63497c4148bfb0c6644ac63540df839e070c90e805501be14c43018377026e176431881c3159d18c621781f713fa1bec3af45d98386) (q (ReplayFast.packedGroup 6 0x714b259708877b08ec4ff8ba117622fa41e885d10b420fec2298bdb0fb21f6c3ef88072372481c3a9884d08660ef4365870d0de23e2c7c887190d5a3e521dec5d313fe16b494897b7191e2f821cdc4492f360e6c2e283bd085a298c5c983df2e1d10b62e2842d1e762982216c5c510d10ef64e097f513dd0e6e43b8bb086ab357c0bd4117818e077c11d8055022e112413ec6eb03663cdc62a83bd03d9045ebcd80c703be015413e873304761d6c216811684fb2734318880106a907ee33b96fd0b5e4c0c2c141df818e1a043e4827d03f61d9c0ef438d8b3215344d5427b8b8a09ea0efc1c70b8a077c5d9895708661f844f292410b32178c5ea85472eba2f720efc5c50d16077c21184472f56440cbd583d1174a26841c4922283bf1a2c1fd856b071a0e6c0ef809f0ab2176637884b483bf17140ef842b089e27943ec858b0b321f045be8ba907ba4a7a0efc6e70dc21b2c2e28c410de21a6c2fd81df0bb117ee2e985570bf64e8c47d88f512160f442a68649222d17eead288f7202651bc47e439b8b8a0e6c2fd8bab18562dfa2fdc5d30aae130c5fb9291285e06ac0d882090b5a223caa991b911ea1f6c97045d9979a25245d5438d8ad617141c686cb0bf61b4c215844f0fb6481c2f09559031235042ec46d38d96171462086f10d3650c42ec81df8d06151c0ef95588bf71a2c2b5838d0dc21b2c09683fb0da610ac62088610ba650ec39b85fb03820714a59888b08522254453c1b11a9922568e0802705b241e2445c1c5083255748e081e51a991cde09681c10d56460c300866f0cca19b444a820908524a0439b48618b8a176467a93992ab11cde2d980f928da142c190816d03d90e362e2839b0bb2494c37986d30856310431c838c8ad7171404e87370d961b84373856b10c2222c215844f13ca1f6c3f08599240e4904486890b2ab2178c9d1967d1799222e37386e118821bc435386a9101a53b4445456b813a1a2c2e2865728620714445842b096a14bc2f18827106246e43fe92070fc615acb808baa91170feca2a888a912b1054a0d841a90c31cdc04e88610de22032430c6d30856310439b809d0de2218431e888b858e0b141a084291bd20cd49444861838252cc43046d38b8a1b4a430c1c1025a1c648c1841520f210a42d9820906824dec44447378d160fec2e2839b23c21bcc327838d0e6e10ac4f2859912162f344308bf68e6f027439b96412c5e5d3a39bc6f30c9e478404e83fb0e6e10a41a0886117ee16140e2828f111521860d88861111f174c2ab84c3182a4a44a17845923811cde8f0873717ee16148d58f188e6f06ac0d8873710c32eac5e6843307a229da39bc5d30aae130c60a9163285e1164013438d8b8a07041c68c4108561b4e22789e50fc2166492096e9179d0e362e287190d56460c2fe837120f216b43bc91b9109a1f6c1c645d997562f5c2ec8b7e8d1717145c9895708661f844f292410b32178c5cc85472eba2e6a0fdc0c70d021f2413e979b038e1a2c0fd8ba117620f443698b832b4a51ba369cf892c5e3da2345cbe90ba22ef437d842f1342488c41a81890d961cda0fdc1c717d22e845d883d112ae10cc3ec87db0fba1f04903879f03f62e0c13b83bf0d162f6cbae8bd30c920a9c1c0837f0bc11a2e2e88cb3070655620fdcbb117d22e841e889570fbe21343ed92070866247c48d83fb0d1607ec36585e12ab206245ed81c51a9a174c8e081c1234107ee48f891b17420fec8f090510de62f4c320864f0e321ad45f081fb068242cc1fe83ff124a3f843028317251907ee5f48429171e42cc0fd815502da5aac5ed46b58d4a57b2345d1032c5e42d2237c6b510c621242d38bf884fb031c34087c910c21d9c13e439b8b8a11ba13ec86104fa29ccbfa8ba284fb09f421183fb091a1b2c370860314ca3704abc839b14d5180e2e2925f1616209c5ca9207244d12361fd8239091a29946e08a6b17ee062444a448d8b8a166c92f882723721ff490385ad15ae180c2e98bf724a6305494885bb0312139491e848d1f39180e5dc8c6d173509f62e283fb04fa1104aea869b0c061b2c37086e70d165f24369889714d64e8c5568a6d14d2407c4128827100e481cafd95448da71a6c2e283fb24be2c2c412882711f22e6c403920727462ab43878b9d27b22e62301c5c5111a180c2c68a6a8c07166c92f8827106246e43fe92070fc62b5c6838b9a84fb17141fd827d0d961b84369860314c610cc53589e507372ab41cd46d38b8a497c58588312b862e4a13ec5c504fa180c531843314d62794929839b8b3229a213ec5c50b36497c4128827100e46e43fe92070b5a2b5c13e85d317ee494c94886d303120e6cafe4861af362182446c5d317ee05fca254861974229c41ef819717d2218436585e12fc521865d08a7107be065c5f485d108a61f6c8dc9207255a1c44341886117b521de5d08a71032e2fa443b86cb17c521de5d08a71032e17444308cb317b521865388ba124a62f4c2ce88608f931a0406384dd10ee1d9c3e4488ba3c246ac15f446f8a8e178c41391b90ffa481c23747c9838e3cdc2e287c917662a645ee47c98dd6171479b81c718aa49bc37981c111161f245d28dc117551f2637585c503663cdc0e38c5524de1bcc0e081c511163f3c2d897ab088e515444687c907ae42d482691031b520d14184964e911b) (ReplayFast.packedGroup 6 0x2f366958daf1b192efe19883371af52ef65de8ddf027e3ae2434c49b2a1221a25dec13d0272397a5ddcbbb1c5204f46ea4bbb827204fc7484bb98a8e28a25d7c59b228d040e27d81028a6317042984a7b94f62eba5dbc313068d2ece27d85629763407474183311fb52eae74782eb1d052ea65d58d2c88cb00c423248eb975223aa58bd56d246d1c6e38d8b16975f44d46dc849922592eb667a89b89757363c1758d6e975301544c946cf88b61b3a5d2c05519d50db6007836c8197147c0654ba3895652425d0d0191ca60bac84a4b9db02237ca5ccc2af171d2e56a8389509727431c85982a51b2d2e467f28d970546431a512ca251b2d2b3e5678d5a971f019ca7e4b878016478a5c2c2e905c52dfe0ad942296fb262402c950896f302fc18093e096c3166486a4b178b7610340649160944b28948624b0b891e158a56cc1551f412b5e0b68fa095ab05847d04ad18c72270a567cdf3027239ca566c0432af92ace17480fc941301645044aaf9c32390414c8d2c955b16c48d94aa98b624dda552d221151d2a862d99392953f08f41194a9b8476000254cc623235d2a5e6c78dbd05de34b2549d05d21260cb489c4a9189264792545c32b212d2a061c3913a94ff154467b4a7da91a0dba3aeca7d0eba412a53eca7d052a5e8c8024a7d9ade0a4c6d34a6b8986530a532ca6514d6441c149901893e3002c4f84a7b94fa44bc24d8db694e329ec5384a7d892a125c6dd42ed85da44f253dca7b1d120ca47474a7b86660cbc8194a7394e63fd41bd8ee094e70de41c28f0094e33aac82c832b211d29ae5358a6494c3298489b4a6f94de40646b782a5200929be537829f054236ea537d1070546369a536d13f212a0cc47584a6b85360a5c8024a699d6637641788e8285db4064176909494cb417c7e482a12095298e89b901705e23942530d09305da405a520c67126fd28ce582827716710396059813901c9226644c8e30944b04f474b4a218ce2460cb5d82e6943f46ac98c91a6943733cc64e8c7b279e33ba505c0c5046204d226ac4d526b103b6160863d2b1503a6021951a800703a400180ec941300ac03f4a07891e11fa501c137025527f633889fc94032804a0794be940300d48e649fd85f64f2a4fdc43517d9040e0b28313020527e625391aa93e751cca3349ef8aa627ba4f8c5eb0515118e01b919708c527be2a389ee81cb182426d80e493df153451949cf8c4e4df24e5c6912f822a2a4e3cc9d04ee308a4e2c5971bed270e290918293830ba41a549bd937a2cec21c8b2c937b10bc2198b2a937719ccb9c49b9a95e33ec2a28d029367151451c49b19362043c08c8a2a936327d40898bc4935719ac33a83e705cd269e61885ba934b25a467949a38b9a20d24d0cbc30d062f2a4c6cb710d062d8a4b4c68319c925962f785fd0d2525865fd8dee929301549ea8bc281b701544fa80db178524a60db96f72b3d00060008fa0923f390480282eb210524767d08e871e55246e242846e9233174ca25490f8aae130cb1e9290921b1a143438ce69217407472b82eb213124060e081c503f123fe6d5924291fb174cb0148fb8c9258d2387c70f096123e626197be911b45fc44648f78016097466348f58b2e550a472d73d289922ce3418ab69163066478848af8ba614322fcc4c30aae50bc2fc48ad86ba3182455cbeb0a824b32454c3491e7922666cb81391d2d225e08185d31dfd22561a48d54867f1a9419f488f95a61422433c867089d22369fc841a91171ba482844658c1a119243fc0b31b4521f68228d5090ef0564a1246a186f61a82420c705108121a60178d7290c3136ca754805828e39aa3e4c5cb25311d9e0189264800f012c003475b82b24a12069c02b01a5121e22b84868e6f17dcbca4733ae9e5b6a387c45914051b4e2a8968e8d430a64548468b80d25f12340c5d11d6d1986bd68e6e8c6335041d092528c070814bc845fb836a35322fcc1f902e516867da87e08ad7209cb6244dd88b62392246d10b21060cc475344498682597a216cbf72a750ef621a978484f703e40b941df814248b208bd113200e0e0487440c780e6356202ac117018e077c02a842d08921d9c2e283bd04f62e8c500970f07be071c539427b84f6071c26e84230b8a4fd424688270d96481c301922714c913762e295d50d3611049fa85532e1e2094413882b100e481c42697c90d76190437986cb0dc21b9c38785a709ba0f7c44b93a3113229b226ec8f911324e8c5ce427b84f627e40e389ef0b8a270458586cb1119112602a80c703be045c216979b08922e844ff8be909ba071c53844dd8ba216845ed83df032e114cae087db17a651742f04449939a49345f2442d822e031c0ef805509ba1d9c216435586aa2732216c1c708590ef61de8be6885b17142168be7140224442fc93e4885b0ef42fc842d0b8a2014a358910885b17e440289c0877b171433089cc873746e4903870f2fb2159a08bc055018e077c08b839b08920ef43b38117018e077c02a839b08920ef4908924d143d0ef61de85c507f610b447e8bb311f627c448893f50aa609ec2158825104e20ac5d5871d100e481c42692190d361aec32086f30d961b8438793a30b4e22645d6442d877a17145c383fb077a171450089ef04f634144fc89f3085a20c43f186a0885b174c43e887f0bc6407c29e89f713f6))) (q (ReplayFast.packedGroup 6 0x166c321842104361bcc365877b12de2d4a3bdd25f1102209c6788caf02f5190e6608b3b27ae2ed2179c3ed084a096c1798abf149e190c53342f38b360bccaef8825104e04cc90384a526264d0a097c1a102f501c6320812f0c9e195c13d807086bf1b8c1af4071979233744ca899319e601c45a8877b084a58dcaea8ceb0d4e4eb23bdc42104b6330c321c43d16ea4ea219cccc5197608362e186852a8d04be13d8071047204bc1ae84210882575410d9263079e0acc157879b1a6237b2097c27b0cae01c4212825b025e2aac55f8a4f14ce083421e896a825f195c320859b025e331459d8cbb176a577c2a68c45257e20ac19c902e825f166c12d865705e6577c37d812f104a209c1a082b3026646e425281f706b60684984842b06aa06241e797dd069a348c4a444a5a7522b92179cb532cf23192097c5c3025e2d24b388ae484f7073c038c071193a2af46798b5104f62f2425282f30d961bac3898cee85e7108410d85d10d0a0bcc3f98cee85e7108410d843f05e621149618ce4894b2d441ddccf31986109461f843b16ed09ee0388cf316a2174455e827b0d961bac1cf8cef244a204c43592271986108444d427b80e233cc5a885d1132a264c8f08cdd04f6108492b954d04361a6c34286f30c82194c9d18ceb0a72246a13dc071094a33bc8f08cdd16a2327455e8cf3198610940fb8199189e2f441dd806900ea33946758a2f024a155c1a0827a877707dc37d81990aca16745ff93090ee61f3493e83b707760fd2252c07123c233746798b510ba226544c9888b0de6190432784a50842081492b954d043619f434d93a30d0a33ac4dc891a894b01c46798b5123c2337455e8c9d1986109421c825b06b61da4252886510de1f343bd84170f524c22252c1f70df61744a0a871119ca19e45fb8189261237bc3b98a2f0f9a0d0407c8786834307dc8bb407180e2086c25281a1157e33145a9925f104e46e48ba8a851796190c36586eb244a33c2321cabf16a6497c415884d23c2190c2a68cde950b07c42b391772c1a062467897dd19cd190e91a925683431294038821b0c862aac54e8a4f03421bac1cf8abb113650e453341a1949e47840d08ab5294620944158133109a2a1497c8a66950b495c34d952c8c87166c038821b0c861b2c4b7d6012bbd226e382844324ae1bc487c80ed058a297c1a3464380e2109410d91e10b36577c413882b240e2134321922f0b861a142b987110d36310421595252a8e2b9a321c59b2bbe20ac42692570d361bcc32085738d0a1ada252c071268106868f0854d156904be37d81f70b8a497c41288270f9a46e4903930927ee4d0c3888189019e1b2c0974071884206845a98b3b137a293c44d8b4f0b361bec2e188d3119e577c4128827105220c43e6920725d22fec3ab92270e221b2c36886cd0cf247845a480710eea153433d8b4b0ae627746f780752a8206342b684a502160434321457384b60d0407c832105960fc41a683ab0312521c2b981dc91372cb48b68ae50b36170c37591e10de62d2432085dd0eea15344148b4b25d2305422e84a5093a01d424289dd24aa2d320d0c25b084217140d08abf198a497c0fb8827237208446f3818919e25f743758ce70de6161496a864f1f9e28c47d696188343096c21081f50342226c54e8abb0872453c4b5c35b104d226e0fb925f104e46e41ad8de70872326a0d0c42103ea1bac8f081a12d621bcc32081f704b60834413882b06b64bbc4268a8483431bac8f0825b068207dc37d85c5041a209441387cd2372481c9fb930903421c42106d25f2bbe166455a41f58b8a0ba44b78aab12d6166c92f8827105246e48ba920725d22fec6558cc1110245dc0cc87c90d9616ac0f981f503ba083401891e10e2232ec26d8def113532ae2cd825b0dd647843798cbb0c82193c2a68fad156201a403a82bf0682288a558c4a515620772652cc65087a2d4c95f8abe9943291c2108a4c922b24545334c9399e6324602a8b70991f33e45704c8d995e4272645c9d117d7174464547ad97d62ba2179c0e103e258343b9877902661eb49cf82f32485322e50688272372481c9524c89ad46497a642c3471bc5320e13b90408d03364434048ff83e223fa640c6fb03ee1fc250bc1cf142d31fe1ed95b498df30941ed8c9e98d731ac52483d1149531ae1ec83df16312a962b4805503322a92633c1fd16752dae5b5805519d931965e5805515e131861cf936e98bf14d42e886fb03ee35f262ccc9707b63072629c59703320772627c5971bce066469c4983900e245a46cc98300aa2362576cbc700aa2bb261dc05515c5276e511805513b527464fa805513a12b9e5e0805515cd277e513805513bd30de432870c9867478432b885b096530c60fc85088fe710fc1ab44a38c921fcc2514c2d8b2e066469c9308985707c45da4c2987fe1e6a60cce5b0d663962459c8b3157d305ea70884098234d54a1a4c0fad76476a606cab70c622ad2605c1f10b96066491d927697ff0664a27927692932ed44a489f484b302d412c4bf980aa2c4c5f28aec97e310d45f24beb8c622b9a3fcc05515d21fe45714be9886e2f925f3c46d09612f96342844f0efa168cade45cd8b9a10dc41a85ab0ef9031e1f180c68feb01e43fa4be388ba2f763fe920726652f6e37882c497b30d1c7ba4bd7aa92124a5eac13f1bad) (q (ReplayFast.packedGroup 6 0x12842eb80390b860bcc44e8a4f14f2299c0fb84a5157615942c9972f229e1dd436586d10d9a209441388290266176c8dc920725d212e498493f70cba15b405b8487156a1bcc32093b5276e19fc4e481092a9e2ae2243c54d0c92121c24e44a58b860ec42b486eb122a17742f18547293d0bce01c807109420fb421282f30b36170c97e827b104a04cc25242f38b361bec2e186eb24ce4bf44128827026646e490384a526124fdc38881f70b5a062406794270b0a5f74179858306be116431085af0ede19343af860523b60b740668109228e26823b7c621235646bc1d583c90e3912860e78038832b01e42a6864926f100e6038803919e606545e48c9d157a308c1ed8b510472302c67784a1198610844e383450f6d12862e88bc9193a10ec61f88450f0207860c492072fba5054672419580e200e455e8195198610843828443193a308c1ed89c7068a43e481b41958072327455e807118460f6c6798b510ba207dc0ca81e1145e08f40398c2d25ee33bc0c486eb0ebe0734052889483c306545a88c9d157a308c1ed81e1132a264c31881cd19ca11cc62f8cea88e72fccb5d85af01bd07865ff8cee832b2d4455e8cdd1846192403c859d193a0f6c4e3843905521e743d187c10ede1fdc1e281e10b1e06240cc84a119de11747af403980e200e40ca8abf153a293c5338a7903e2170c3ca8aab0842086c34296e1156a038455b8c0d02f6164c8a793bf228e20ac2158109109a31048b3869b2d6a2ae2070c68501c2151c239479583e230fc21d87811ac24efc903818915765054bee8ab6832b00e40ca8c9f16a6319492f92bf104e10ec8dc8cc5150a4eaa0cac0390b36577c4139207104a04cc2e18071032a2cb4572916d0fea108410d86850e2216ac93a41958072166caef8827240e46e4412813300e206543fa87a90842086c657969d0b564ab40c497dd2c5a2f0a0cac59b2bbe209c90391b90b861bec984827b0e220624bee859b13421dd48b68c968073065401c879515562afc527842124ae086c34d8beb1392499c55d88130a8e1b6455b4813a78251cca9646d98a9a14f436c8ab48f2b00e40388795184a327c6628b53262e108492b925f0312066410d869b105633c442697dd194e339a3cac59b0072065403887f50842495c10d869b10262cb457c95df105220ac5fd884d0c0e54b44ee854d0a8e14f45a487951695204e03892670f511fd62e18b3b190e304c92f86fd07b6215435a88270dd606243188585197a11742a387f38d062f7201cc039149e2afc2e18071153a06549338abb0b261dd455b84c10f4a209c9039313244d1e9650685df139214f436cd26d157113062c987750aca29e444e8ab50c9210e4260403987da10940ca80710072309464f8b53262e06649338cf08073166c1f685c324ce09ec5968b4f15f20f6c3ba8b4b137a09dc36c8b490de60e7c01c914d0bbe277429e8795a4da2d3201cc59b0eea2d2c1ed88d3119e1bec2e182e9104a209c41487c122ea481c5fd83bf078a489c38886070d821bbc308867b13ba206441c80f90ab61d243ca9213000615c460c80390e32383470786b11c211b6603c85dd0c920aa43d28830832b01c40ca86d915562afc54e8a790842495c10d92630d0a54441a28c828db3065432080710db231bc6628b5310aa108492b925f0312066410d869b105633c442697dd121a1ada36cc19500e21b643d48b2d15f22cec1ed842124ae086c9318685068a42ea3d4d25f104e46e490386fd0842086c657817b03324ab4b4e46fd990e304c6d68cc08db3065432080712a221b645968af9167609dc1ed8421068a40da36cd25f1056213437e86310db21e1e65e854717e91bf692f882b109a170c35a86d98842495c10d869b0ae51ad66438c1328b232ea0cac195149e07dc0388a79153a227455f86410db22aec2b285930eea2adca8882770872130455a867f1572130c5f9823d115119fe29e86a51fd113060fb86fb0b86175c2a685dd2a8e2094413882b0cfe19ec3e68c81240e213420b83f7244e1ad435d86c105a6130236cc071157e1904375825915721b642478631293e22cca0a854725b51b6655f85c3113e228c3208ab52a8e22cc90c85fb235e2f5a12cc5c304b246d4a4f42598a7a170c2cc85dd090a1dd44148ab725d230d20cac3ed084a01c41bb859b04b2266c6378c25132e327c5a993170b8a07dc92f8189033206540c58827105233c48dc8bfb0dd65f742c1858504265b1c0f18ce70b5e28c403680790a8e035438f8cdf10a62fcc2538b6b2236347cbbf86fd0db109661bb878704f62cb457c83db04ee544481b82f9061e0c2418883492062385c7e39053026e096213dc59b24be209c8dc827a8f0f166c32095110f0e2cb457c877507b609dc5a590372fba174c318830f06220d240c496032d0e2d243fa8b4c8f0f1bac37d85c303ee497cb149427104e033c8dc920726121c440c486792fba160c2c285af08b21884179877b08561c641ad839105fe46ac49286770c9a18123bdcfcf0c4211640c495110e3a18e48d784a70ebe07241f6849328c6460c35591730bfa08a408e837506925d0c0eb918a85e7093412383aa84f71dd4097407180e20bcc13d8bc9157a499c6778b5126261c4a179c27b00e2499c179877b15562afc55d8421229e086c41386f30d0a481cbe7477ba4ce) (ReplayFast.packedGroup 6 0x170c2cd92fd10621f8c0e78055137a48c45954071839e00e402a8071085e296c59c83d90b3601543b5921710ea062405bcb6f2fba2d92038c0390df6170c217845f00b7170c02a883513ca294c2c9859914ae18c4528403980b6071c01c405b816e01c402d8c2301c210841a2839081c3016c0388421043633cc34289c7068a544482086972c4a1874931865920865a2c3528cea816f01c46798b510942016c2128c9d19862f2421d8c3f0f02308c1ad839f06121bcc13b84472a2240ea038c07116a6128463281f1016e108402d8c25193e00e41a2839104ee10fca88903b277e1bc41fe827919e101c605b8421043600e402d84a1068a083403886f30d961bac1c880e115f10e46379839f048b56944da40e183e21a14070870d23f205ea038c6f100b654443208039094202dc210820d068a086c0388c410d36498c1228391165a2be41c9c43f25410e460f8868501c205ec8a7882b109a1ada122c421068a086c79b887d04f210147f18e21019e091421f8b2c848b170c0f882130ee61de4099884d267e58b2038c421043610ac1fe827907222d3c12280708723086c9cf8781026632bc412914f02f509e60d9887d075508361a285c304362b945bd868519165b84573809f041a569450e420d96f613341a2951120821a5c931968b20861a945e240b7894202dc1238959133224144b6839311a102de01c84a1041a02dc02d823b088e0d247138f6c841b11644ad8971129a242462a843b041902de01c805b094202dc37986e30dd20e7c24388c7088e389c13c93a32a0e354c4da816702da532c88784b52d0d09e638e8a7504cf569431f42458b564efa0fec59329e502de25084470942389c05b84250072016c3788403118e389ca8386390d3619041bb839d06120e44133865b07420ecc2e185d70df607f497a878102661e243e79207104a0fd412292270e22577c8a786c10c22161c2c4858b0db61fec42984570bd209e431b43a1899a40ea1cece27073a027c1d084cd090609dc64344838df607f424183ab069a32a2266c277174d0e868268fcb053e360a1cec3a103120e742418d6118cd0e761ce8bb4890f327c6628c650876100a133c2670722249430240b7884a00e402d84a1088e389c38e96ff0de216c42da85b908065f5446380b707420c54184826505fe0c5c8d3850d0382071401380cd023e5a1c2ae90d0874358141d040b78312133424380b6899b2cec6b08bb4890f07f4241c189036635849df8b4e8807327c5a98cc518ca30fc2e281f102664efc4128cf10bc63cdc2a38ce687430e8459d8bb5071a32ea1d0c6fb073a07f4654439d95ca2f041ad854d104e528a05bc5c30dea175c4818bc715ca2f042b28593229e07dc2a68b9f0eea55e4412882928f219e430889a10cf61b343f892e9019e02dc554845d090d016e02d84a1179232746798b5103e20e74210821b087e0e84517868125e90e8621f842104361a140f892f50f021e148dc92071016583467283a107775f3c37943a19116264c4ca865719ba245c675855709860e8438c8524873b016c5a884a117920eec64e43938876176a02dc0390906016c1248247133225b42e18421043623443428beb110a027416286410cae551c4bf405b8072128402d845912b623544848c5503e210fc106d3bf1321016e01c865d084a086c250820d04760d1c1ce805b01da562c62096251851016e01c839d11160d1c10d84a10cae5ac41c983a107fe601c3cd805b2f4d0e761ce8c6103d90e8662086f12a9a4e8a1c9c561136204c473c420d8072027432e821b0942083421583930de61c6436586eb07420e7c62382c902aa05b429584b52d0e100cb0096c488072d4c6328cf103e248021c9c65d084a08341ff840100721c140e086410cae0e4c1cf82612a9a0714013883b0e32133433b85bb0cf21a5c02d85bd29624e2cb4392df0bc50e4e32e8425041a0ffc1fe842b0072086c25087190cae1c140e086f12a9a0eac41d8189035e190c3b78679072614bc20196868edf190c33b96fd099233d448683928c872d4c6b08c648727170cb628825104e04cc8dc92070e2216ac95692f515c9083601c809d0cba1094382820d0de60e7c0e297b0841b19742128c4100721bc4aa6883b0ce208341c88261038a54d2106c65d084a3104378954d107619c401c888b2746498c10d820d188e37f40e283932a71083632b96870c82086c3b7816d0566058470286431c120ee464f820d19291dbe04e960e8cbb120c01c84a10842096c6438b3b176a171432e81a713b519761a0952b142a32ea241c3ed0942111c24146439f9a419c1788e1a8907190c1f68039052212840ea8377084a08ec174825b04fa389c7c58f2d07d61f1c3c694d1047e598c6fa8fa709063eaa321c03907da0274212825b2c21176e5ba8c3e8943070c01c43b3990e304c13b903b206e0ecc81a42f3849a092c420896c80e316fc34296a5229d00e617980390942330a01cc03900e21292250c2f3157a33cc2508bc9087a2d442e881e1a73e0d5c422878103c233ba2d6c5c323d50bce179803900e216b42528aaa8b5b00e41798071039e16b425286428b5b166c93386410b5a2d4c59d95df08425754415821b0d3621342b945ada4ce190492f8827105646e442684a5176a159c0c48cc52fba1e1a252c4411e990bce2508ca500e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d42a68def1562276c03483411ece005424943f98dd60154643896d12e2171435a8c1324a607349d38cbd13b6248c23986a5197d07d602a81f50df90ce612981cf067206841a2925f104e46e40fb86eb0072171402a821103125f74673854725aa28c42ed8c9f184a569413b8f4320ba05b481c434580aa497c4148bfb0b3633c4440819927d21b2c0ee8c6f00d2096c8f083af19be521c6f78f67068228c219cc1f724be209c90388250f9a166c0d080390b8a1becb14934300da1c4406786cb04f6062433c92ef2fba160c2c285af067209341a6841707f210ac165832504b61dec37943398b3601b40c4925f104e481c9a186cb07510966269873484a701540e78a9d15562afc0d080390872096411e89c9141a209c7b582530691096602a81cf157e2aac37d85c50bae09644598ab70e221dd462f88650b0e166455c8735156a12e45f9425980aa2aac54e84390df607dc0d085c501f21b6412c82cb0cea0fdc3e992410bba4f0455a900b157509660d080f909a21bec0fb85c500aa0ce455d86eb0ba6527c2ee8827240e1c4433c960304b22ae219cc0550db2068407c8a9d0df600e42e293c1104e481c388867906460d0453c84c104ee156cad2905c85c72afc4598ab70e22151c29f405b8bba016a0d0c1a1068a01540e783ed00724ad4be3925705e619c4171802107561bac7df889a8343015410d83450d2e497c41391b90b8a01540d086eb23c21bcc320833903ee30e464482112fbe339a0d0c1a100aa33c46448cc08343497c4139207237201540cc81a1255a5a7466246978b8a015455581f7039e2a7421c8763157d18de5ca8688868b0d143c680550c6e30940e7839f193e31bc9754637868a1e3402a803904360d142cd95df104e32bc0e786970c6e4a749e392572f8e19c469882e3001a49548c185eb2c4a09bca4b46378b36577c413920700aa086cafc86cb0f2a18dc37946978436243462c8697221118de01c921924a617ec32c826f0c6e17dc53e479580aa09ec37e478d80aa086c01c85c5157e29e45f5868513925b848648ab50d2e156c36c90c48f1309841d747878a9251fa3b7c6cb03120eba3b5d25718225f1a39ac5d119011ade01c8d9c8d0300e4a4646778072555232ec0392bdd196e36794448c8700e49a3463780723ec2318c05518d5184609b8a7e8bd3018c50545db807256a22b2cff1170d0ab601c94c681d30ab407444a1807248aa248c039261d0eb601c83ac875300e41d443af80720eba1d3c039074d0e9601c83a4885300e421444238072108a243c501139d120e01c97a088bf00e4ab64457911206da088c111112107ee2f681fa830f00740c3443b838e55aa212c039180910862ad8c70878317041e044038aa21cd21fac30d20e10f1602c932a87671d7c24943abaa9a5b521d0c0a12a510e7e0e68286873b164c2cd8a568723044cb10435b8aca06643e488170922077202dd46700b50b4e26185572c0650bc0fc42a991de01544ca4279993a015459b41ff97ba209a0cdcbc900aa2bba0c6c5b317dd01b6ba295de80b72adc3d28ab48073016c0368c91007101b60c6803900aa016c036819b17d22bba0c6c18d0072015402d806d03362d140e7868524ae2cdc34d896683372d142108b1480db01b402d803900aa257c577406d80da063602d803900aa03860e18a5880db0fb402d803900da1092038c64900f20aa2036c6fb00aa01c458183e30f7e1f643ed87dd0f821f349038bfb282a2d8c13c8b6d0b92579c38886cd0da219ec21780e10b2e0f8c02a88ed11d21dac0f1818d033601b413b83c50dde4d2416981ff07ed09e6bee863103123b4c5ad407180aa10bc0388b6d0b2e1724070825b0df601541ec876b089a06243ec87db0f9a481c91394150e221b2c5b1867923c20eac5ad834d2b820fc44f382cb01f25852038c0550dd647845ad859d00e203860e78b3680e301541ec876b089a06243ed97dd240e50545b1405b80b601c401c805501c2071c13c8af1167210d440a844f0b461f8442792410b26178c5b785471e6e2d9213cc1c704f210dc2e1805513ca113c2c9883717ca2c4c2d58f37106a2c3a13cc5c300aa2b84219895713ca1f842c9859924822fe468687ac81c300e402a805b00e210840708af11bfe2d1a070c1c70b86108402a8e2701c237fc4f285cd0b262cfc79b8b4281c3170c3fc8f3715462bb202dc03900aa01c402d8af114b6166c21b96f080b700e402d84250e0a0fb40388279088257541af97c9094a222c02a80e10b36290c5f48ca081c3170caef89e51056213421b869b00aa22e49d180e084f3170c1f6805504f2166caef88310fc6315c647427980aa290c6508bf11495038602a8add2d6a2baa02dc42100720154038805b15e2257c5a3405b884201542e1805b15c629342cd8cf880b7015437d80b7148610c402d40b78b36244a038c1c3007201c421281cf0886495c05b80e1047a1eec10a9355068e3cf47a883291ed902de02a8a5b1672166c1ec845325561f840c49241229e519c05b40e18b86495c34d83ed00aa03846508a4b0866255c4f287df0b2616644268a5714a254b4318820da98a294a070c0550b36577c418882b0fc6213462b8b072a5a5ad4070854d1666346459740e180aa166caef88310fc6114c1ec83e315e901c621082e9007201540388b471942) (q (ReplayFast.packedGroup 6 0x15fa3caca4b00b62a9a3c6c55511f11e26b04821e8e9f043c3a787268edf46346e545958b2a1dbc9c6470b8d061c2ca33477b85821cdcac5476d916a48fc78c453f99fe14fc20a476388b212ba39ad17f2382009c20c836b11191cc61d78183074d1c9e2a981428e1f459ca6b968a8dfb154cb62436d86da3eba37bc7a10ed914162db85b30a0e0c6428246ef84ee2b82372c4f318c50776104801d03b91b662f783708da3559c80846cd808224a235ac021002a003400e85d8878709dc1e146978a7a154c4f14607a89a46f4a2545fb8d66431a2c1c1b30dd60d148f083af0b060ea22ecd6412afd16a62cd9315287916362cd930a8b0f1b94aa64583872e5fc229fc505060e141a291c54719c65b1228cc547267e51ccb6244d38e1a1b2c0c48be30b091306793837b1e5112fe2cd8c4c897b01b4bec957888d711a49298c070ab61b84235449f893e497a25cd64525f906460c88730891720a45fd88272372209409981f10332490cbdc820e88e706bc23981ec891300e48eb4473808601041d74417870e3b021fcd6bb0e1d0ede0d7878887671ba41d7435b83464e321a2c1b30dd6315479b91ab075d0ce62a3853d2eba3382179c55317710b8e1268247074d09ee2ee854d0c92591202dc1c300b5065635690de80df19d42dd405b80de166c0e7827b00b6015492f882917f64fac50c8c9f11ea0b8c64d406f80b601544e481cf032a0fec13d823d00de081492b93c70d36042455f8a0d0aa60a04400882515762adc40385d3290616ec55c84b90a3101be02a8a9d155607dc037834f1abe2aec55b85d3084623947be42e38b36497c4148bfb27d6065c02a888310021b2c64b925312c2325213dc19500b608f402a81cf18b609ec22193c724ae0854171810914222a3c92f882917f6181c601925f10621d5c02a954118e6344c9e1865718ea01a423484b285c7015454781bb18f22a949f48ec31d9d077616c9418837f07247c2406f834617140df923c80b7073c037819507f6171402a805b0b36065c92f8c6d104a209c41488072372481c5fd93eb190e081492b8c9f0d36220c47a8821255a1b2c64d85a90e221a0c64b85d324a64a4464a95451931016e2e2805503ba016c55f9255156e22cc17185470b565b1441391b9240e2f74108870d08ba47da0eec05511422274037819507f6171455c805b157e14f40ee820524ae1a6cb8e96c5104a209c40391b9240e0bcc55b88b305c64ffc99f924517ba1c3437c86f7255a00dc06a860b091612249c442f39146227c26885d30b7612e42639545156a527c249855b012e17620eec055039e2afc55586fb00de2a7455c853d2d8a439c412405b80de171402a92211576164c55f86d5269e016a037c055032a2a3c92f882b109a09ec92b8c7d0d3601bc4918c7482fb05a4257406f832a01540e78c5b04f6495c34d8c7d040a0fec037925518ed01be02a8a8f24be2094403806f18f2174c2dd84b92a8a31cc2ad925308d23722037c055151e497c4148bfb104e45d441288071062166c49f89430bae2a9444093e90f921b44366931703ba1b2c0188c0323c231cc1ad954500de1bbc1db85a9097a12fc0be934884f701540ca8a8f00aa31a492f8827240e46e463e93432612505413d86cb03122fdc63a41f58a7a153456141a18a8e14f45644195834207d401c97c705b24ad41b18705039e081422190f907da0154179833924be20ac4268195047a4f1c92b806329c2148c34d85210b760d141d984730dd6174c1fc8585252e2614491899c87f31164249847927450ece92f882917f6209c8ba859b00aa06643e493e903ba117403484b12d62590c1dc8f46868b256c50c93a30aa6105a0cac1f5034200e4be382db05b24ad41b18705039e110c87c83ed00aa0bcc19c925f10521e7c92b869b032a13041a286eb09a60fe44ce8c6f184a09dc42a807103120ecc66f44d384b60d0439382bf002604b40b4814f0cb50fe61f6805505e600e4be382d924ae1a6c26986eb24be20ac426893107f214fc60e44d38dd6497c415884d10522fec2cd8055262e0f6c0c481e32fba161403c845912460ecc66b4345834207d419c83ed00aa0bcc0e78705088643e401c92b506c65f1c16d92570d36065492f882b109a0d14269892302f5134e92f882917f6166c0cc931703ba01a4b0d925f27d22204365869b1056213402a84d318b214fe917933e89a70154498925f104e45d43e4845d01f2360431c86ab15a62b12260c3ed00aa0bcc3828205088600e4be39257286a04948c1812d0c724c146c084730dd60fe40da875f0aba5a1c7ce44738f2213440bd4195a4be20ac426882917f64ba4413917500aa256c64f87271812248c64b80f907f2326c44087c9032a117464a8c070ab6223a19cc1f5067201544e4823d1146227c01c92b52f8e4f1c92b836300c653842a985212746105e7b8888b06910ce60fa80551146227c0d085c5157e0ce41fc8ab724ae1a6c2c643f99f4a17ec249433980aa2afc55d914f1056213402a81f5039e228c44f81a10072110c38292b52f8e495c87c836305b20b6c34d872714f2248c55b86d910562134451889f0d7619242498ab50ab6025c5f3425380724db20fac25300aa073c19c8cc5034201544b6897124be20ac426882917f64ba42cd81f50dd60fe412d91e10de60ebc65d86410312) (ReplayFast.packedGroup 6 0x1bc42f884230e0e24941fe871c8be310a418b8311007217c470586f11fc117fe02a817b2a7e2dea2f8d5d50845148e0e481cf06e221021c0c5231c960e0471e452386f20e1c71f44e389c642341bc908089c70e1c1c0907c89bb00bc14a8b7c88b706e433b445988b2116c8758383223d116e22c838906f643fa22ccf1f1e060df4786434b85662e3a056c0ad24e10c7e7fd902906fa4022056c8c9015a14f42a08a38815b232451b85531a0500660209684802323ac00c831f113e166c4cc8941048e008c008824d11a206dc02d8197120a08e47608ec906f202b218fc31f003226644a088eb11a25c0c2e18247049a016c48281f1087e069c93a8d61110a04cc0c48825114a177437892c112fd0c7e00c88eb130e14f4429890511a20aa608c8c4483cf453c5fe89c4825b0464041c12d089d00664758019063e0154125824d1196020c42088b68107170c02a843712c633e422781ef0b56164c09689a30e0a238c08c88d92906237200cc2a907da015430080230022007c124824d003221140e784230106079c1a7871921ee3a8c82342a991d637fc154431f80aa23c2154c055116d0876125824709c6502c10d41db863e502410d41458bd6515a096cf0f0fb103f633681fa81af004c12593de814f362482a829f1fa1009663d8055164d008621a85931129006e4f989228027004c096801b0aae1b3c08492550552008446a8909014e54dc4c0854d188900861548013025a006c2ab93fb0d9e495422c8055117210dc010815502a2590c258854d11ad008615493fb0e323db4868854d128e08e200dc01b038e070c01082a9130a23544ce89090a46256a010c05511b623cc2e688b8803717c42ff86910552004c096845908b6006c01286cf0212049405380550042236ca458547133d029e05382a8804b006c154894f002604b42ac8025021205640928021014f24244518baf11a90096154812d08b614b434d80a700aa235c46d802511e5029e4c28981133a00964a985dc804317c42ff869100aa236c98088f2803717c42ff86910552004c096845908b608e45f9812500b614b436788d711b623cc34d816902da1a0c28c8d9f0932435a009c8670026228c02a88928027051405381db0312185ca9988c5004a006c0098021010a165c46a80fd043a0d2c4148bfb01ae176c45e421d828a029c0ed81890c2e54cc46288f3004a006c0098021010a1724365859701fa219c096845905520d2c2a98827106220ac8ba92070eae2134af388cd043a137434d86bb0c825c8446b8649101e22f408488ad278e074a26ec12d09ba5a2c084880f11ad087615488f30d96009400d80130042021446d85d5043a248c37a869b235a1e7230bc14510ce116446f858511e60d2c46d86cb104e1a0cae441db8312116402a8199032e26447af8944828b21ec02a8886814f029c0a288d5117a0f8c03981db17f620a41a5c2a9129e166c2a985de828b029c02a893100e60d2a053c8670026006c0a28069014e195c3b1852f0552253c96e4145828a01544db834b8552253c2c6414588b20aa44a793f510522fec6f7889c81fb219c0098025112206e407e8055047a0d2c0a286168697224c43d8013003602941a595ad1179051607e805510ce224c012801b002600844488085033a231401c887b129e0aa49fa88310eae154c11e821b1142051406e88db2552029c6ad48a181fa0154433889310f611640348075113b5bec46b40fd9122219c00980250372008407e821b110e228c46a899101b2066464248918bfe17c4349886711be08f449c8bd8911f4ca4191c3230435219e0e38013004a008400d81c3129e219c02a88ef10f6020c0d388b890cf221c4ca8909034e256a3dccf411e7e0de4790470b80aa10dc56f4325864a381c10d45a1886a5b92229c86712c50ece374850f075d098e13183b2843b164c2df870a8437087402a821a88430f549f6421d843a086c210843715b9108610d821d039e10cc58343478a7a1684229421d962a086c3dc821d161222446ff8adc843b086c3dc84290a5e0d1c46088bf0e0a14f458885470a9a22445878b0d15ba130c68c852522ce50bc10e86a726aa21c4210841b111e11042c98b07112b213c9644891868e14f42a3854d16222c3c9368b0c8f731ee45c0821a868f275410d8895104a04cc4488add0476372c9da8b07068e2c22448c1c30436225441887e3148e315c4484895962a27542a98894868f11041a38a8691374d9425a4895ad8a1ee2448c1cf160d223e10d805516250ce619c8535911214d4446cba516d12226672805516c50ce629e83390a8e21f602a8b5e90d7330c21e8bc890ab264c429c05b11a121164a08055118520e64968055117520d612593f8902f2dec02a8ada832b065486d90e10d5e438a0cac1950d661ac48724195832a4372345c68b1b8e47546ba4417882e3b2a40ac3811e51204e0b4814f0d9e51020bec17d096516462c894088ff7166c2cc8a5083eb170c3fd41a1834235040fa47fb8dfa50f44df47f98b3a31fa3fbc9af16c91fd60e5944a88d703e42e9846a8fe3166ca28477f83e21dfc9cf47dd8dc2399a3e9c6cb1869077e234855b03bd1ede2348c068f5b1bac60a47a9801e00948ed47a592960c9a3d1c4c3147d184630889ef136628d23d0c10f02262baa3ced27f09b91e6e8c8945b2afa))) (q (ReplayFast.packedGroup 6 0x22e645c821a92e7573c10d439585d20e524b8c2e922f5171e17485c692df482c10d496d941e086a4b5c2e91fd915961748564820b0ba4082496785d24f821fac3f5043520161748804830f0ba40c342e185d20b824b0c2e92495256e174928292a74d3410d494f85d241124a6c2e92e19252e174926280770ba401d494985d24ce24a3c2e925390b9617482e4928b0ba4b92494185d24ee249cc2e9280524c61749322925b59bc10d491babca086a48bd1e904352456174958290370ba440d490f85d2560244ec89d04352426174950e92030ba4a8c48f985d251da47ac2e926a923ce174918e91df0ba4621425585d20952476c2e9280923a617491dc91cb0ba469848df85d2465242fc2e910bd1a661748698866b0ba419a468d8d1a086a18bc31704350c6618c821a861b0c3410d425d84ba086a132c265043509ce174827286130c2410d4315862a086a180c30104350c2e185821a861f0c3c10d43138626086a07dc0fb04350c0e181821a85ff0bfc10d42f785ee086a17ec2fd04350bee17d821a85b70b6c10d42f985f2086a16ec2dd043503ce079821a84b7096c10d426d85d209b2137c2e904dd09ae174826a85bf0ba416f4327864e086a190c32104351a3e347821a84bf097c10d431d863a086a349c2e90d2510a6174842886830d0410d40ef81de086a07ac0f504350b6616c821a81f303e410d48db8e323aaa46bd4b306e217bc2fb86590de523561ae83a6919b03dc44344e389c63f5c7ef837d1fb1232612d83a484af542412b48358ce21812009c013106911ae009846a8e6b004c39a48c780265e02462c01328c91a76009869c8bb3004c2ec43ab80260eaa169c01305a5230e0098c0e9183004c54848bf80262c5a45ec013121d22ee00989008bf3004c2fc44498026112245cc01315a5037e00980de8cfb004c33e41f9802607e222bc01308ad22de00994409167004c9c548a9802657aa249c0130925228e00992688f8b004c3e248a180265b5a399c0130e651976009865c913b004c51d48958026476a41dc0131075224e00994a49123004c8e0488780264c1243dc01322f921c600993a290cf004c91b4853802629d2422c01322fd18160098604804f004c01348239642016c5cd48139b721ac46dd45f38be6588a3cec1c122f11c1e0098c308aff1c14be1420780a60ddc45a8f191c16130402786f5040e070c0dd857f0ba64e6a103cf190982002c10394068deb3c6410386f306ee1db478c84c1008e0c9400688b51c161c1c204871d0c2e0c9c36386f5009e002c2fb85ef280e1e745f98f608f3b22d419284090692478411e943515a2142430893068ec71c7428e86c68deb0ddc2d78f190982013c2bf8207037513061bb8f19116a060c26081b68c2f463c19245ff9502405a2f8cc9f0d06325a273d00d07a60f741f08a9c8983081c78c4417978601545744401931a01544d243118026018c8e09187004d081e0f2925a83a75a1c66e853919d5014e103862500a6074c21483170622108c01c8401295a47c41fd8417080e3b6a200c1d308520c5c188842308020ff476d44178f6615dcad044019882108a133c013092608a48b9420780a6074c2148317084644345fb85850c4e55ca029c0530386004c029803907f6074c21483170622108c008820707fa101c27386f30e3a187431c8665295a1814733826704760c1620b8305070a3f9a182cf9707163ca2133c0130c72199430e8605152a1302103c01300a6074c2148317060a0c44211803900222294b6c85f727360c6c11d840120f2071c0f78209040e1bc494082c9051207144da887104ce2be435d8adb13f62bd2200c42906220c5c0e988a500725b649cd84d10de21002260c1c50c2d0c6e2f889730981014e0e98429062e0c44029831b1db517c67648ecb06f23b0218dc429062e0c4401c84e70be1014e00981d308520c5c18284230072004442084e70de6495c30e86390cca18147338053063618c47cb8f290716105a18dd221082d014e21483050846210401c83fb062e0c6c008823d24ae004c33282050de6187431c97c10c0a1ecc7d2836b0bfe19640e68027012e014a2ffc0131026014c24945f18472105c792838b070a3e5a20bc4171db1099e02a8267184630841ad8c1a89cf1894b7941d3802600e40e981bb1faa17c40c48429062e0c14188842300220fec37986cb0c4a5b64b79939b10821344200871d20f2071c8e0804105920a344da82671602208c5814401884600e421584410ef6091413386bb16022be490b8b0284cf01542ff8c2283a7139c2f8801308520c5c1828311084600e400886f30dc215ec2008ad303a6110438c844304ce52ac16441d3807205fc37a8e0b108241e410486cf001606c40e946f5839e071c11c8f6889cf004c2f88429062e0c4418d82e9084600e400883fb0de61b842be857b08022b4c37a84410e3a169431e8407136a073c0e385bb0472139c7b745a5879e0a0c7b14401aaea10042d246f5848a565495e86f4848b0a4412246f58dea05fc36746f583624dec80646cf8026004422b45f1802617c431c8039002218743328605295a108c8bf8429062e0c443788e67124a101c0c187b3182a3f540de80410c2d1aee35d8af907a62cb235dc3dd07a22bd230bc7b30c7218741c78f672522196427b84b08c035ac4b898a2e8be3) (q (ReplayFast.packedGroup 6 0x1cac5b44033886a00941e88429089a1f8492087d90f822fb42d181ef00aa00e400896cb2dd6178c019832314b608341ce81f4864700e401296eb0b1616641fd805527ea151c29e832313de520c5aa432380720fec214802507a20154008832313c611ac19c4323a906278468c963b15f900ce21a802507a211343ec96eb0b321f849208bed0b46178c90b81332c9a042402a8b590a8e14f4565916716cd009601c8025064600e463e8323007200cc50888231226043c2e181a718b62c745d781c7151d062e0e382388067185c02d891303e20c8c01c803318f2062c62d81c712d9062e30b805b122600e41918033287231e2019c61700b6244c19180390066316c87681890c2e00e40198429064631f462d805b1226108c0c58c750a8e134c2b5418b8e0a004423585d31a9a22f46399687249d00ce21187050c2e016c48981f10b8a00e4191893f128600440e38c7d08522a3c5d7925f104e46e42b38213031200cc0c584d318ea04442e98d4d117a31da269d2070a8e1a0c269496da8c22a3a286c9490a19208e02d861793220c8e02a803912da2c7c30b82170646108c1028429002207344e28a0f1046494c23586e1278e2886a708522941f00e402a861708462ca42218c410d36015400d859b038629224e2c3fb00aa520c59081cf03862c6443a8a4892db00e402a8617042e2ca419185c3084608142cc85dd104a201c1fd844318821a6c4b6801b164125b62e994830b76581c591461780aa00e459484291226004430b89d712da164c2cc8b25163e11ac4c0c5cd164125b601c80551652170c67c89128647244c4b6898100b600e458e81c30645264601c8b1c9303016c01c8b2492db073c489c039172e015456f48cd8b12594442345f9aac654b2037c4430e2e01ba2eccb1b00aa31a22e3ce9b027238d22dbccc307eb01545a243b38c521a4a18bc719062e0ecc1fa88cd0b6e070c02d97c7039e26f43fd910287eb23e42e3842925690ece38c8715062e091c01c83f50ce22e1447c8203256a54841cc86f3076618e43e243f5848e00e41fa826112d90fd618b871912260fd412382d713f6176444781c9132217e40a243f5848e010c2494317862e0bdc1fa8265048e25b62498913823a27121fac31706820c3407c919107ea14240b681590e3208ca18bc7191226091c18b825d110e08d412d85b700b6073c3fd90b49227073c12385b700b60c5c12e89bd1302124a3fdc631149e2c741ea8b2c864718c4a89431781f2091c19189810ff60c5c284891305fe4ad42e382650925244e2ab838f12da148a18bc31706065f1a3fdc24700a2124a191c0f90b6e016c34d84230ff60c8ca6b81c3141e244c5a98a4f0b8609ec5a4855b22ce05cc5a680690a7a073c8a58b2c9227091c2db805b084603e43fd832303860e74507867512262d1c52d842f07c611443f09241203e4bf45ae85bd0dbd244e2db805b084603e43fd83230ce20b9c0e18a0f002a538c2db85c3048e016c21180f90646070c1ce94d70d3609ec489855b144205d431c95df1062073c11587e3137a40ec869829b08a1244e4898b3c8ff7070c3fd4a1b8c9240fa3fdc5b700b6283c33c85b70d36091c3fd805b149a2d1cb6185c3105609ec4268b3d0d7214f49368b408ff7016c1ce96a916a6296c21783e308a21f84920901f229e2d742358b6e873b0e743fd4a0f95f2291458280b715ed282ebee91a68b6f16dc466c0390852108c17f82050886171c83c48b194362af22e3c1cf03920dc492a838e887310cc21c8cc28b6f1c642db811d0b8e23cc4fd85d98bb21c1e0a48155111d17660908247119a221c0e48051111e056438345c78b6e49541c782470b8e0134028825d04ca010c8f896e3204e2a6437945c7823a124a2dbc71924aa0e3c12381c90b8e16dc2638233092607340e181cf009a01245058d4d0bb205b413288b106e24ad22e3c1cd0e32072492a838f048e07e42e380270bb2099412e94e3141e4ad40e78370941f458453845d991e629c431e94e30d560aac332888e8b8f283c1238719039207e438a9255071e003410196b71352070c338918302da073c2f585bb0ba6522445892b50bb23efc1b883ab0b8d22c613c8a3500aa330c6778abd087222c2507c2470e3207240fc871524aa282c43d80270386073c11196b70b7646ec8c185d30a1218e48d384b500d2059c05088df1302283c51ac9bd2181283e02a89b3198633bc6168abc9417091c02889b70e0e18a44d2830c93f718a44d2439d88d60e724f9c5090a0e18a4262869293df27945b4853916b527962a6853d16ad275635e94730bc9273e02a827907b229624e2c0f11373080cb5b49b78092010c0b949b380aa016c67941a98352311a4d7d1f52b39232636385228bb3110c2ec46e9853240e230bc437021e020a287c50f0dd20e9a10dc8c904350ba61748616934b0ba48e245f385d217ca4cfc2e9282123de47b821a8027004c10d446b88d6086a3d2c7a50435164617485908e6b1cd410d45058a0a086a4ced1850435160e1748582918f231c10d46e58dca086a0eec1dd04351ad635a821a8bb3176410d425384a6086a3b5c2e90ed5266e1749624932f0ba4958499585d254324c8c2e92a2d198e174866292cb0ba44b2498585d24d8a44bc2e9112d22b6456821a8bb7176c10d44498892086a4c0cfa50435) (ReplayFast.packedGroup 6 0x27da51cc05b15f1262615e8151069102ee05d8065004d254e448841c922f25948f896d890ff08e448b48358c7220d23b5c4430ed519f63db8617115219f2405c35d07491dee64e805b16591d0e517805b13b90e064a0850a863f25340b9412d8ef604b41c0880b116904b64bd88b500a63ffc3a18ffd025a1ab4800412d92f61d0c7fe887f09c622d402980cf06423ffc359831f025a134443b8e81065e2622096c8b512f6014c43f84e30e863ff47ff86b3063e254c05a88a506ee04b451c4953819e0c8401580371ad63fe44a994e509523f142b0852106563a0251cc0b514711d0e45a8053019e21fc19084e312f63ffc4528377147628fc51e90010e8602d45358ff9006e28e6073813714ea3a0409c8a3894eb1484bdb8fbc94d7188425391af06820af42b08d6b0a4200ac740813901cd28fe4bd88b500a63ffc51d887f09c602d40678321114a0c7c51f874301ce00ac01b8d6b1ff20af45d1474392f622d40298fff10fe138c05a812d825a1d0a51fc137027e04ec6b58f271d020af402e94849477229426884db147528f6198832d1d02477c7e24a399e4e28e46b54a3b89b23fe4628831e90ff21fc45a49898e323fda4bdc8b5070e0de43bd897b0f6a420443fc2f91fc11ed61c088b500a64bfc1bc8387114a0b2c19087b51b4a21fc0a8898890ff3a9451d816b21fa21fc3578293220253948244a3b94723e1a4c4c379070e0d241588a3b209244041948a3c8f6b02d402992ff053e26243c5812d8f6a04b4bb84a3d8e3243ea51dc2b1065a41224bdc8b50ef6202e1878fe08ef710a445a4381870228ea1cdc5c307351c4e09988250f0a202cac2858926a518c60f885c5147a0092056c0390c6202b40e381c1296518c6012863100aa00cc0cd8a430b362bc447095de8c631b2c01c8011004a108c05686c507fa31043188a4f16a22d4c572859b241e170ca1e85ad169e20942d586e7026621c410c8119122518c6365803900220094318819b157a33cc389819719de1784373878110e2472c1fa46318d9600e400880250c62299ca9f8abb0dce21c455c82a98a7a0aa2318c0251106065c92f968318c906864228013083d02b63788a3f00a602b418482ff04ba06840e2897d007200442118719112241e20d0c62d0d9600e400880250ef6245c37084231d8e25ec4be88710e3241e40f7889103a218c45358197157a2a745338ab90342171421f949b27a129ae5278b51169a2cb4572859b087e5b42318c0390c623da248bc02514ea1ee69108ec68ef700e4b7b842320f21c644be40ad8de228fc01c8011004a0c6c3bd9295015a0d04164817f116d02b601c8011147e1dec53584230de2009418d86e70dc247fc02987b9122e29f4aea88710abe02b253ec025280e0c6a48bc57d0af647fc94a80112d5e12cca03804111291ee601c804702fe06da3bdc025147e0c6c3788039002207143dc891710ba49c42b185610ef6130c46384f903020fec2dd47b9814607048bc84b28ef728fc0e2802506361bc4029803907e65abc55485090b5e16cc2bd84230ac23c140e3877b02560be4ad8841f0f721c647364a75804a01540198aef1486483c5764a6b804a00e40dd831a947f08e40e3823b068208e404e805308461bc41638fad004a18f462081e507fa28fc85d90ad06f63be251fca3f148e0dec77d86ad1ded291e85c86ad217928fe85786ad215502ae24780aa9477380c1be8e12947307ac11e49eb93d604c433047498e92000a51bc015092528d609d8d288b8f04f42e349f797aa3a6a4f5c9f713d528ae41b89ff00aa2dec6048c1d183610fc5b0485d8c0200cc42e819a941f20dc4ff805516f643b460449ff95b600cc57c49f780662812029c05300490e2e6b68d4b071636ca4e2c54519b920567cb88151ef52646535828e8adb00dc8db856d0fae1d2c075898d80aa05ec677496d9f763e3c1c38f3092c713dc990494392863b8c81483892011250e4a18f1d070e3c2a4a1c3850716446a49fcb8b02a635a2179c93f05e6180249fc5470a9628ba179c93f10465a2c179493f99ca5a2c4114913969a00cc575485d8aa615344fb45a18a8e14f443e85a0906f2e0c0198c229047208c6758541145d208e2a9853d14551fd6012953f02f51cae0e9805513dd185e37092528b43151c29e8ce08ad72f2429e8bc488a7074c019845307ea14e45e944538a9a14f45e743f597c200cc675439d93fe00cc5174347a11244741778e46806700cc096c3ed084500ce01981c7025900ce21b80330846015459c870504f2170c012839d15ea1aecbc39217068e20dc59a8b3303de520cadf868316610e760198055167200cc13c85c3073a1b2c229439d80aa4784597859919f104b609683f500aa15ac1ce8a568ad70fd402a802503ce296c42e85ab12c50fd602a802514b22db48f98b70825b0fd4096803304f204b410b8055047229642208437004a0f7c7c5412d825a0e7621b839c825b015452d803300aa00e452595d50d3615ac02a803900221b84373887114aa10dc096456b8fea1bcc2e986410a32294a1fac43700aa0fd21fcc05516550fd61fa8a4d073b00942cd83df27e10c8e0d5802683eb027c2ac83f8806700941e8843500aa2fb42d1803316e256fc4c680550066009421a83d116e22fb42d185a10daa2db422687d9026607bc01c83fb2906)))) (q (q (ReplayFast.packedGroup 6 0x357419481168da30df43da83dd07a617c481543ff838e13521b7c6d10846110c1ff86ef007217bc311861f06de3f540c483fd085617ac0128653051e13346ae43ff8dde00e42f786230c3e0dbc7ea802507fe0ff4271837d004a188c1fe861f025a0de42f58719205a0a3c1968fd28ddf10ac310861f0c4617ac01285850312108c214844307fe11041fe830f0ca6138c14484cd1aba0df43da8fd2899b283c26c89c70a3e3584266451f84ee2cb226cc05500661bba1b7c025007244341b788a489ab10a401c84d50c3e188c2f7802509b206ec50b88a489b3135421182f90c42187c2f78039108216140e78e0a89ab188430f861d0c4617bc01280390472194418281bb23fe135428f881506e6474c20283fd09b228b4411451f885200e4012861f0c4608e418291ff145a147c012865309ce1b4622084228a3f187430f86210ca200e4012862304720c140dd84d5061e136417c882289b30564bdb85630a3e22ba26ac039004a187c31182390ca20c140dd856923fe188430e84d912da194ca4884e7084610a422095d505f2538c36884d51aca0e1c6a744d58fda0e1c14f84d51f651b467e083871e69136611c861f0c46009418288150472188430f861d0c46009401c81890306474cac7850912da37c47c98f8d1ab24da426c8401092e16f43688ac09047208c7aa8e7106563d02411c7ed070e3d9473e832b1e9d1fb67968f2106523c8a35bc0390022399c35b86048adb136c2b647e7842a073cafb473f8136124a36cc69700aa208a34cc3fd0d8d0df61c3837d15910dee34c838906f642c234ccefd06fa3bc2325c3fd1881037624c80dc8c1303248c444839846015458144598d96176a22ac31d13560c9a135c2470496076a120c26b04810d4e27d980486a32dac29c89f6859f1d0c4fa89dd145e2864876874313ba27d450c8351139a10fc1674347943228c44ee874313ea07c4517884b139a0d1c1a8c189145e28c42e892f90f0204cc2698825145217746a08a26868f28bc3a189f521da277219ac9dd144628bc56f87432cf227d2167c1f1277e28ba152c03911610a5e5bc8a9a84d709ac83182951b8509ae1518296848309048104243853a3c82120cfcb053a35c20c9c5af1aad03966a782a51e65034e51c8c2280fb0a6c1528d66806338141a38e2f01a600c45e684831c820bbc841403181a6090c7178e05006212640c9824105de218481887d721060aac3a08039004a253c1368eed0bd64694746813900ae03940cb807c8483385c1558e41007209b44f8826a8327034c121803108aa182470282410c6a01640c98f5d07620cd4711865f06520b3c7208e43004a1a641a88e3c866b034c1218059053a12640188e2f10c21f5c3a0807f05a304dc05c42439c5e381412182ef210a2b4c84142439c5e38147228e2315a6275a0c9c7990fd21a1c3f640d39c5e38148458e49048602d4884802509062b4c5e69115093200ac22a860d08b2447c8ac88ed05220aac786905300b20b443cc80d30fd2064c23242d180b218d41218f5d07620b4419a90eb06a30d441a9934888b3442456991150c1a009401c86cb0c96253c136826b1e1a11642f5800b204a1b643f383b123363d7414590528c97126414882ab20a6037631a864b093220f441f87e90e7e1fb406e8a0895c71b844384a7394e656ca374cd970dd242ca53fca7f133319c433281da91e323c402a899895bf272402a89be95bb0ae416b4adb82c202e255bcafd16960f5c5984a5394a6015455b4ad3807225241844ad199ce2aee02a8b6494af2aec02a8a56951f020c54749e18a8e154c4f04ac9825a3fca281c3950a06601245ac377116a474c78c4ac390760b12559ce951d261ac47484aa38392231443d49458e3a31044a249d7a2120bbc720469793ae1a5c2a08b688dfb06043d9450d92821bf42864a499352124a4ebc69713cd26067c98f4b0532358a454c2a5221120b65d58dd887cf250420682df928225141f382de8f6f020c58e472d826e2aca36cc26b04da003c36c471389f6600a385c03f008e07b237ec971001a5c5a299c53326351b761f186dc8d3b0f6490a45e5886e0464389821e81071a7437e95d50882015404189d70bca2b7c087870b164e08ec39646fd80aa2ca404189d70bca2b7c58c8dcb0266209437e8b268e5b154c7d492851ce91a7602a808313ae179456f95610bb1020e02a8b270bca1c2c02a8083105a00448a7901f150e2c9458f8b2111521edc34e408380aa179456f870b0e5a0424041472d80aa2c9c02a85e50e162b7c5948dff163626043968b1f0b325b44b568b228e5b0044add867d16461cb459245e580aa073c58c81c314922c9c2cd8aa31efe1792551c5470aa6153429e8b211546275a553c44328692a8e58f926d16452a564238851100e49048af859f0bb924462e1891095230b341a04a878b825e72450c2e3114128061758a00950b5f2444a47a9803a1ea247bc34111ed1db61bb876c9503566c5354a7fa92a076a51ac13d146907ce04f961c832307cc0c84a7d8a72498205dc249017520d6125883494eb38841904a6ba8160c72171c2e30021117e22f8010947f09343628604894714e4251443b807210ea45fc039117d0c9ea4b8326947b16c4ad74a3b99b201545ab4297852e360a4fbcb5d00aa337a134c5c704d228d469f45c78b8e) (q (ReplayFast.packedGroup 6 0x7e01c801f04c2096c02388f9020a03b4116814681db091c44389fb0e0d011e1238039256a5f1c1cc86710755007e01c801f06822664023824b03ca073c95a80ed06c620ea0f2d73903f5011e1a080392f8e0c740fd8149028d007e01c81c3003e17f433897c7039e011c34086eb0392116a00fc31500720c8cbe3801f039e011c0f3812503c9011e01c800b001e02549a58677058a011c4a58324803f00e4124801f05c617cc174815d17b5079e01c8323062a0d9c1b5816703cd0dae16287190c7a221c355816d0cb50d9e327894b0d560c9438c816115450c8e18a8039049623cc47c801508864ad452f829506c62b0a18ac039133216444b289610e660b04044829483f7041401c834114fe07ec01c89992f8256540e7958a83f7041401c834101f229ac3d28015052a0b0492a8a40820b096c01c88f9062e07ec1558295020a60144474295839e4d2a0fdc25b11f200e438c8a70828f073ca6b8215024a051c123826103cf1c6444341478072079415f814714d5079601c8341029605144d2832483b3070c52641b1949e016c55e41a181a6271c02d851e833b06740fb8c2a833b319c572419383620c8a096c2951b6103fe024862304e503f61bd919081cf07ec012402981fa061407386570de200a4211842900a62284202840701fe04b401c801114ea06740c9889d0112019c15f4193804a08ec0c9419d804a03e434f823b10ba25b2096c0290de2039c32b80fd084610a402980ff0c960ff4202836f004a49ac1a0823b10ba25b43ad882281ff192c1fe8405030a00e400880250386073c0e683710d3203fc18783410f7608f4096852103764c64308896c81ff29d47b3889d118e03fa0c9c85d0ac625b2096c025047a0c1207ec6f1004a00a445280e70c9e0dbc01c812d01fa16c436484230852004c420412d8de2009401488a5025a079411c412d89aa0092073c0e7084503f60e481c326d1039e3788029004a039c620864b24ae5754215910d2a2206242668d5d06fa04b41bc8fd281cf014c378802906de00948d7871901ce073ca8880fd00aa26cc02d80d30ef60f4c4e3905320ae100436a925319dd03f68d784290c72064c0e695111082014c01286bb01fa0c5418783490386297c0e48137091e1a6c0298039002200941b8838f099649540d097e5092608340f3838b08e206740ec8b6d1596006c5b743158a5e00e4008832103922274463945f0f7503f642080fd0642061401c8011004a227446387bb284a31744a141938026101449240fd80720be44209511069203f409288c881fb50d40b6872881cf1c641b791af0c72014c21486f10052039c0c9842905f20c3c38c805300720fec008802506925f0c07e892506d60e3c2ac96bb0342194c4a181c5013e009cbf2875f08da0db4019831506ce10044e38eea86db066c2a3841686cf009418a8b51034633ba18ac54716961fd45e141e787163b9c76f84dd1e190686b5d85590022006422b4117838a009a07ec03907f61c64be1805308520044012860501fa19bc45281a109c606242d98a0f0dbe045a0c9c2f9007200440128e6710e2071c329823923fe4a54a7181351045039e01c80e71cce20d419081c703263d8a073c03907f60094be180e704760c140c48a0f29565fba073c0390022039c202832101fa0dac44e81c50327474c32940fd80720ffa073cfe1004900a601c91a901fa064c8c8973f001e013401481ed038e070c1b6837104760ff407388d68053079c01482390072064c8c8973f001e03f48d4836f039e0db41b883fd0bee1964073d7e50d8d00a6378803903264644b9f804d0b0a079c09b802908520c2418a82ff00a600940738ecb1eaa37c47c98f8d1f2e02d42b640e79ef20e246f08ec51dae3b4405a865f09b6039c3a3874b0fd6210c6e241e78072064cb9f804d232203f42148309062a46a41b78011004a190411e86f10b0a108c3258f6909ce073c1b488712ab627ac1c1866107c227220c9c42904ba03f4184831505fe00e48d4836f0022064c31c87190de2195c211840706e60d9c1ff836b071e148428e80cd004e07147f5842d0926009411c816f0cc2273456f834703ce0e721ffc18506e10d9e32b803900220094320836906ce073c0e388711fd608e421687b9070701540198aef122619fc5764373807200441b98369039e2a1435b81c710e252c411c817702610dce0c2803900220dc41b9849309960e3a1b9c03900220dcc031802707064e041c7438390ba08ec7b84373804a05cc13481fb93a200cc1a3419381fa192c21140fd80720dcc026973f084610a402982ff00221bc432b88a10d9220ec07e85b303261c6420f40fd80720044450805301fa07ec33681c5112107ee0fd81c1037903f6b7b80fd03750dee32b91a686e710a4378830906e63bcc012830906f50dce012830906f60c2485f8309004a0e0c853436f87fe0dbc30f861d0c461b442f780251fc2071c1b946d1839e071c32944d5902a0df44bd8f3886e700e426a83728ca7009411c830489ab10148e98a7487ff009430f8623007217bc1ff8e0b06de3f821ffc5ef0c46187c01c8025114a0dc431180250c3e0614452436f8846188c30e861f0c4213541b7865307fe0b5c620803905f20c3c2f78025069205140e181c106e241e445284e30b6606240f292ed141e1b4440a41178da2) (ReplayFast.packedGroup 6 0x21a20fdcadd061907ce27a804b121d07964d68b84839b19ac34941a586ea0dc416c8265004d067e0f681550a4d063e02f8026822b434c24a90ce81db0d8401340e5a2123c5c87a90611b7a1a840168059034903562fd90c4815b3eb402f82c680a719ac498403980123daa019c70505c900a60e28192801310a400480d5005202b2012c2e722c2504a004c42300a600cc214802501aa0024014803904720454b9382ff23220e8c5668a1d0b0216c42d995a5079a0f2c20f405380661b2c01280d5001200e40dd887e806700a437940258852035401480ad00a603b4004802509ce10a418480d5005200e41a4816b02da00ccaea811500fa0394a7182a1070a47fc76a4033804a139c01983dd07c201f45558a67087a0f34a6540ed81aa002411c842900a60d24004802509ce0c2418780d5005203b2019c025106e05f401983df14b905f66098a79184a312c5bd40ed884657540768d53022b205c24189ff006618c453c40eda9a653940b84053822a1c640298029069203b40b68f931f2a1ab47c84115869210a417c80ed02da05647c594fb1ea903b606a8009005203b411c8f910d663e3a076c05304723e4a06ec60d01b901f66bb82a100f9039e07780f5092503560c7811501ce03540048039002200a4211842907f6110c92b81cf039250d43fd81cd113a05f40cf816903ca0a3450e80ec83cb110ca1a8053039e00e400881e510820c8450b825d0ec6099a0f2c44305fe43e4161419f80a600a4a64418f81aa002401c8029084610a40e7805303921fec8c0817d805200e417c97d31081045607393c70845039e06a8009007200a411481cf03920734073842308521fec92b811524ae1bcc7c794b30a42305a08ac2150072004408e8125071e148c17c82ff127e0794076c02515f229145818af508665afa073c0d5001200a40768231045e08a401c8011084610a41fd925700a604540be8125071e039c4f7417d8a5e279c34b854b0aa22a8c444889b16b504562148053007200440128553022a1e440be89bf139a47cc4f4417d8a5e0494443889b13c9045608a81250481045634b8111a9062782076c231039e08a406a8039002200a40128b5100a614bc2a3853d0aa60d1c092888703a6226c67040d5801201540d8805b0052035466e859d004a01540d881971366174402d8039039e07243bd93cd27de0a943b485ab240e178438886cb123225a206ac02500aa06c40cb842900a6108c221805b0072004406a81cf0f760724a1a877b07aa05f4152846b08e210040db8f0c81ab108c92b842901aa04941c780e7823a108c01c80110452124c291809705f212cc48d8d950c050356211820500720fec02d89b300aa1d0c0e78801039a0a9444494830c2e2882004c1c3038e03b4004842900aa00a405680d5106e327401283d30692346a06ac02901da10a4056805500720fec00480e70476014c00880250b8a154c5068825104e04cc8dc80d503e254fcb49856706aa357c0c48111069258b44be921915c62fda088c0251932307ca2383d31f1d035611d805518ca205c4008281082e05ec45380d5136204c41a48e6e81ab1e34ad283490eca1ef2004c00901da015401281f319e654fc6788429005203542a681ff0481035602a85c5054e327a004c0ed03e607c4214842300aa00a401285d1015a07ec10883230a7a178c41288272372159c109819f031e00242698245183a24bc495839b02225a62004c0252372159c0c7819f240e14f4a9f80551316263c3fa868301aa07f45ee870d188a123c62481150011091607685d10bc6209c8dc8567104a04cc02a803903e200a426995a52c5a174c3cd82451aa6059c0b6868a86470094a9f805519d2326412082a799c6178a120c03900221cac23585a084230094a9f85d10852014c02a92c10482014c6108211145509060f880550482325497c83d302661f0c412858b2e15090602a854d0b325b8442b85f11936084607c88fc83f702b42e881f100aa009464e883707a607ec1fa92c119ba271c324843f25f21e043c191b90f3e496410882a706fe0efa0fdc0ad106e07c402a8511048207ec66e845311f5090621592f5138e1e1408c87b12f7907ee04f80ad106e015464e803907f607ec18497c3087e09020fdc055015a20dc64e857f072507ce07680551792319421485d1174e00a4056881703e62f149608ae72b4a1534324827720ca40fc0b68f4883e7205c29e85e310562134352892304f6105c0f98ae681db00a401281fb006610a40e18c6515de170c0e38ae107a202b4b8789ff13a200940198ae107a22bbc26c843308961f643f087c124824a9c2ee85df01da14f4960891283fb14f40fe8cdb28a2260c412431590b61bca0ffd2c119bd07ee5a88b530b8610a446788d3005207ec0e18ae5038e2cb405689ff062a244c29e83231692027c0f98b4b0d0612ec0ff86a5263a1ffc4318809100e183432287fd240e209427096b30e1a4f0401b86f90d7e4f6a0ffc5c30b1212cc2ef845d03fd0c8e29e88fa862b070c4ff8ae516a2170c0298025258203b42a685990bba209441487c125d25a3432496e10b1e1a0c24e8b4b08ba03e456240ad815a1bca0fdcb5116a6170c4ee81c316a22b940e381a71659079e21785b683cb22dc161414781ea221a082c547138903b657380331691011e02c87971eb9))) (q (ReplayFast.packedGroup 6 0x1de600492b487df00241f74777801260423b9c0092f8d1dc6004909e8ed30024bbe4765801245423b1c009128d1d7e00495d0864f0024193474d801259023a5c0092a391d160048a728e7b00248b1473b8012523a399c00914d51ca6004920c8e430024944470780123c5237cc0091c311bbe0048fc88dbf002472946db8012449236ac00920b11b460048e4e8d9f002475646c18012448235fc00921211aee00490c28d6f00247cd46ab801244ba34cc00920b51a5e0048eae8d1700248994689801244e2337c009219519b60048dbe8cb3002472b465380123ad2325c009225118d60048fa28c63002480e461f80123f6a30bc00920290c9600483248c230024795460b801235ba0edc00903b5180e0048eee8bf7002476645f1801243ca2f7c0091de9178600490f08bbf002486045918012448a2c5c00921dd16260048f988b0b002478945818012345a18ec0090639106e004841a8833002420c457f801242a22b6c0091b69159e00491348a4700248a0451d8012441a289c0092199139e004903889c700247f244e18012417226ec0091ca1136e0048d2c89b300246f944d78012405a26ac0091b7113360048e88897700247a1449d8012412a245c0091ab511fe004910488cb00247c4445b801238c222bc0091b2d114e0048eb088730024741442d8012376220ec0090839105600484148853002484c44238012424a20fc0091d1d101e0048f56880b002481943ff801242521fec0091c490fd6004909a87d3002484143cd801239ca1dfc00921650ece0048da6873b0024881439b80123a5a1c5c72107650e0e342801686ff0024726437d8012431a1bdc00912a10de666e805b16910dce11c833c86e3015402d8cea86df0024416436b8382009a1b3c0091f390d660048a6b09f6076a1aac0f701e207b4367818109dd0cf60048b9c8177072412480bb10f50c8e07c83488613002478c42ff9826015457b42ef80124e72172c009124d0b4e004842b082a389a153c7b70106016c63d42a5a9525f747e742a1937a015402d84390ef509fe004868884e31c144dd4257a4ae0b9a08dc00905b60c2495a40e9801238641779032802f00247d080170476070c00b823c81cb07a407440e38012012407d88f503b5011e004863d2546270c192403580aa2d6a017c04b11dd00ae24783f2802f0024191802b054e05b48a88009054236f4153832301c600ac89e801720360bfc7598057026e05b489b802f06aa0c944a08e55006a183c06e91310936095c17488f9001a032438285bb008e4184993893b2a9e18ac2bb8480808f002417f80471d65038e004802b227a005c80d832305460dba06ec49709ae52e4b9d402b80120c8c17f8eb3069641840159143008f1c6419991268057002417f83371d65005e00480170c462e640239060802f002413f80dd05ca0d5472a82a11b7a00ac17f8eb300ae039478b804d06d6091c1918137227a0cf402390610556467ca719507074609bc1389097002e0ec48a28377072e442430590f50d820dc489880e300fe123c1528a1f09e20b4a071c6c101661ce439d873d0e9a1dc43a288030f96046c1ac80e306ce1b6a1b8c02b00ae02cc24c973b0e721cec39e874d0ee21d143f487cb02360d64071846506cf0d5c1f4433d80120bfc75982a11b7a0dac1aa8e55064618bc89884992e761cec3f4981506cd0b96004832305fe3acc28880dd2286144c1b3427f8012450c17f8eb3067a00248a1832305fe3acc8cf82e481bb00241918145008e41841558e7a808f0c8c1b8800906aa39541508dbd00560bfc759805701ca3c5c026836b064604dc13788ed04e60ae48a28377072e442489e90f501ba18d430583b50d8244c413f80470f32123c4019819234d0396004832301ca0aac8cf909705fe3acc1988e7b228503960049061064603941b8c34106e103960049061054236f417f818906d63acc09b910903ae039419583370666425c8a19127081223e2150c00905420c8a1b8c00906460bfc75982d705ee2a2a1b5c00906460dac1b7c2a11b790dae004832306d6425c8cf9061053244221b5c00906d644f417f8eb305222e3c195906086d70024454436795ae44da1aac00915aa0c8a19ec33720c10c8e00490c886432404180430f830a05fc1d443098c3e28fa17fc0092192002456c42f980aa2d52172c331212d0a9e0048fa0854b0024247849908fe44c2150c1671f41083e00482cd20e6206c86440d983860024150823d0ed603640cd8beb18c9036602a82a101b22afc5f58abc81b30a8411e81f101b2015438282a5054e172c2cb8199041e122c3bf87730eee1de4215813317f6213438e924318a61a6c92f813d2a5a33ca153c05519de33c4646898c854b002406c8705112e37ca150c009047a1dac56f826713a201540f88a2f1462127c92e8685059e51841aa8a1108563e8493384a1051b19ac4b0426795be08f44ee89e704ce2744b6589d92baa11042cd8879086e5b447b6884f13c60d2405c95d90d4e1aa41ef808310ce25ca133c00900aa4f1c0e797c724ae04244ec82cb0d3610cc19e8c5684bb0024862424580123e7a000c00900010906004823b1ed508be004891c842700248ce42118d4e4a3203ec07d1aee08446bf8d6c84230a8c6cd41ff86820b220decc150379079600681e483fb08e49ce402f805e) (q (ReplayFast.packedGroup 6 0xef4648440b8d4a14dc99d827b108e167c403915e877b00d480f88310fc6070c02a8a5b18ae0de60e78b3886ab015452d83d914ed053634e8936816f1a0c00b4035816e277c01a814d00aa0de4597843312222d7205bc14d00aa0d540e18ae7006a2d7421b8be506f22cbc05b87b7068a2d64010896f020502de0a68055016e0d540e18ae706f22cbc3828b5d006a5bac1de8dcd0b9a164c0f78a3b16aa520c5ac4379838e0d560a68055016e1c145ae803514a25b0c41887e318ae0d5459787b72baa11041af835d092212842d284a5041223cc4458012816f053402a8b5d006a2cf41bc80b714a10de60a68055167a00d46ff81c315cd0d5647096c2867b165c2e488ac84c3096c0ff414d86f22b9c5a48261192a10fc0a642618762098419e8ab4829b00d44bf814d257e2ad219ecb4906f22b9c0f8803512fe337c19e95d50e0a2ebc24f811918e628ec1ae835f0a1e21c219ec37915ce2d2401a9679197509860e38c94829b0534099837916924be4573414d904a00d41bc8b4915ce17148a78a0d0bc6336c4ef81d304da0d142e988a719be31cc9048cbb07f622f201ac03519b90416ae994148207040c02a8483107204141308433029a205c0be8a45067a164c2cc8b0115f62c142e18be5034e274c2358afd0a8e2a1c34185e510562bfc4268ac6867b040c241810504c210cc0a68817109e255a0bec59b07b24fc20a6c103020a098402a8483160a070cae28a44820b073c0818055102e10dc0828af70882071c11c8588820b205c0818dff0905040e0818a79020a071c1304105820629e457c80d316f607c424185c524ea10fc9df8133184220942f192fd0b32306c5438553183a5d745024103820630740698b7b15f2120c92f92bf175e20ac4268ca31849040e0818af90906034c5bd8baf0212459c60d81d503e2309424f8c0302fa2854252826082072be40698b7b09065b3c5d7403b80762ecc3008bb704b900ee19e848706f2040c08280f9028e486c16b819f0075051e12e8457092e1aea082c33d02060c1c0c3810504ba18745c6831310be1fd2081c307020613ec0b1814d06f609fc38c86630492051a19ec48706f2228408184fb176615740b1814d060e0dec13f86a90e320924443800b039e0a3a17fc9b316a50b7ead281a109cd098657a80551811061e5a5805b111100eec02850101ee05740b2814b030e06a401d86f12d5612dc395816502c20d9a0d4c3af182a1e420c3c161300a259428083fb030e47448f896d9108606a20c3c501030e13bc0c091f10e8a5b640d4c0830f3e31e20cfc341300a17cc04e819f05be09840b0870b01e206a408b42df933619ac8dd8971038e258400a951e84c3067c1a09805133617cc0e0888b134a214c38e826105fe195c37883a72f4a102c4b182df0e750bfe04e82c5038a071c1474261868217cc4cd819f1116214c4d2871d0b06070c13081fb0de623b47df8c47038a20f445a419f8682601404e896507f6014c1aa82ff114e5b64379894b067a155c0cf433d86821bcc15c844502da0cf217fc341300a02741fd835500a6266c2f9891505fe4cdc38e844512c6071444897a486ab05841aa44458e76226c39586b10cae21e217fc341300a17cc2ab82ff033f0274261834112ca34640cf84450de6252c3d14445adb20fcc2bd850680a7014c82881cc85ff0d040b0809d07f60bfc1aa896a85ff15940fc980485f3079c43542df8e5614bc04e82f905be06bc1db819f0992219a17cc6f105c50b7e39581c50a5e4e04013426dacd6151c2a682f884830edc0e081e5875622ccbac40ad83ca18b4056826d04de237c4ca839905be1bc417f84a50ee620fc12089f30072055c31b42ff80161dfc4cd828b143a19e410782fe85bf0b7c0f2c73300a60c9a056c62d03ca0e6413082df0efe24c44fd87030de21c74458877f1336087446b88c9088a07240568027296208b401c48d78efe266c10e8395119211140e48203015a009a464c039116b5e9411c48b1843a1dcc41e81c50e7b08e401c42df91620f9c16f873d11e62512458c1e5073246ec37888b10e421c648dd86a2916323e4351c0170a1b1a8c1be41e591da252445881e50ba614320f2c8ed129222c40f289389163245c3bf48af90761bca004c009124122a600493d29143002453d40d5801203520fec00903f91a8e00486a2852f002414b489d80122a5a44dc009121509ae004826a913300248b244558012115244bc00914fd223e004891e8dd30024374487f8012299243cc009174121a60048a6890c70024512485d80122ea2421c00911690bb600482ec90830024530483f801228f241ec00912a520de00488da905b002455742e980120ba2411c00914dd20560048a628983002426046f580121bd2409c00910251bfe00486fe8bff00242ff421d80120872401c009133d1e9600487a48ebb00243ae476d80121db239ac0090e6914fe004853e8fff00244ce46cd80121b32303c0090c0d1b9600486e48feb002454941dd8012077235ac0090d6918de00486368ed700243b547ed80122e4a3f5c00917211fa60048a708f97002444c448d801212323e1c00914d91ef60048bb08f77002456747b98012239a3dac00912511e7e0048a128f3700249d24799801237923cbc00920e91e460048e5c85c30024170478d80122a023bfc009111d) (ReplayFast.packedGroup 6 0x28e21a80550e0a100c07289e30146020c1e8845117da4fc43f081ef0b46164c92089cd0222178a051c27d0e322734b4580210206028c61981ec880710d42c443f18e8601544f481c3090e073c4ec43e997da1cbc22643d5a2ce00d2157c2af145a0c9a1e9cbc500aa2baa1decedd19890ee6126824b0e9a0fbc46543ab8d4e1aa41c3c86707550d8e09f842c858735a4161810285470d8c41e4243929a14aa0d5d4930546090a0c9c1ab0ba6064c463919886e323940ed434f8f660c9a18bc57d0dd90b5612488952b490b36352801b119a248a153c09f00690a562a6803484bf0a6481e420d9142079e25b803483c72d0402a8cbe822b028c01a40e5886e046429e86a50f4d034e2ac88c30177025c9ae4075803257d2038c9b5020500eeae68922803f20dc329400981c2073c004807105fe007c01d868506820a9c3bd81c3036208f41ea846480e301d403883ed006a040c32481cf0ef6068405d849d07b6076205dc81d2a0e54443e1400981a6007c03a8071039e0a9c1f6877b05420d3c10a857f2e2a002201dc017054e01d417f8071006a00ec05d874301ca045416b40e586820bf4186810301ca073c24683d30ef503968a9887f29ca208a01dc01707f601d403883ed041e00ec3a1860104ba158c5d984f70f9626ac22a827f01ca00e201dc07107da083c00b82a700ea0bfc0e7877b05420d3c01d82cb23760fc43b687cd0d9630da01dc37b0c6e09fc332820d0c7a55bc01d4115802e0a9c17f83ed01761d0c0e1834103620b3440d83e907aa073c3bd40bb802e1bec1f681370aa2045405c8b5105fa0c342e881f70e2221b442686b90d36073c24687bd0ef60a841c387d4803f01d403882ff0df600d400f87430c0202ec08a8b510ba21c44432886d100e21349f386b901ce1a6c0f140bb85fe1a0c0c3868504b619e400f807500e20fb40f38719020a080c8b083250fd203ec05d8295038a08f20f3c01f00ea078c30080e70ac2111200fc2ff003e005c34281e6803f01c41f68075003e073c150825f05aa1cac07386a50c961a2438b84f713560dec548842884bf5654c02939b04b60d0434086f12b15079e33c868304a603e40c341e3a50e14aa069c1cf05bd01d606981250e86042403882ff0df600d403a8679022a2d442e8871110de1d540e19541036104569b3881e80eb005c06981250e8600d408a81c3036208f403a86350072122c356898904890456069852100e20fb409286010e3216440e782a081a7042403882ff0df600d439580e70d4a29f440488070f9e481c412884729464cec5a880d30ba207dc62f969d26861c440c386cb0cf204543a1922f080504561f6811d068203e43d2877f062e0b2c138937105420fda082c1c3153d01c6070807105fd039e1b88b4c80e304142db8071020a03845a88743006a4f1c084877324ae1a6c30081c3047a06c40e787e70b3a01d428d954104f20dc43a8852117f6590c7a383b903c501c608a80e108861c1438e81c303621d343b98035039e1dec0f380e704be0d0408181a10ff20f6c37b807084bf0ef4382844321f21c7401a825f064e040c0d08a9914350ef6382844321f21c743b9803505fa097c08181a122a6286a0f3c685002e0734c029255028904562db810580b6045408280e1006a110c0f38c4084bf1dcc16c88f708861d3424941e78b861774415884d0a9a1a6c2cc801b04f654b435c818701a619e407c831706820c9a08ac0350b3204549e3810901c25ac43a1945110621d5c40781d9838606c208ac05b020b2cec070c1050e56045424183bd006a03840ec859928a220c43f1805503ce1a948e78b4083cf1664a28882b109a170c13d952d09de19ba0ecc1050e560ef401a80e10b325144415884d0b860454241869b04f61ae4a9681030cf20d0444b825d062e1572070c11503ce0154241810516d21a940ec8105022a0ef40f3821500aa2da43958483039e015401a8b3701c2128c1ec8103089617e41a041d98e5619bc325868902da1bfa082c11509060ef402a803504be132416a81cf137a07645a28889080215149e28105002e19244e7819f0205076602a85c30bba209c41892070fc6076459f8b312d3e4b24277c341020507662e185dd104e481c02a9415165621d40ec44c98e32015426484ef168a14dc2c8854524aa2d8a29bc5571112073c0e189cf020913be2cc95e0899301540e789bc84bf120c092811504be0dec33a852c84bf04540e7825e863b1dfc39986290d21097e02a89bd042b1c642ef420d863a1dfc12f83170d21045624183bd00aa00d422187730e9a070c6208671039e08540e484c90a5e1cac9c0865b24aa23cc07a820d0a6e26dc0b98327116e0114348861d0206045427786dc8a6f167402a8341020601e436e83e325ce13be5fd88292d8610cc59b44c9842a073c2418443286a1c1487c84c909dd143ec02838289df0e6c2ef833309cd13260b686970b220ccc2704215839e120c092872b088631043b98125230618e43bc86c7042a04843b1874d0e0a072439481a5003e040c03e8151127d120e0e78482808f2bcc0234483877a015424189d90386121e02a89e715be099cbb189da8907015401a8483166e10cc61e80e0890700d4a5088310fc6120c02a89bd089d120e01a94a110621d5c3f193c70212203c4ab81c30f2911163528688877b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c26d8017005a02f403d820c817b001c1788add0c1501ee0b6848a806704f41b1403189aa030434b402d805e001c016816102ca00cc018921b0eca27f40004031805a001c218816102ca012c01980170d0e1a1425188f109fe03c427680310c421bc432b864f001212044298bf7117616ecbaa96f7042610441564031802e1d944fe88410d660bb2016c033002e1a1434384a3005a001c01880df064a005c40a86b30d5e1e6c05e86210c720ba48c1800d2d7651c2018c00726e6237a016c033002e001c315802d064a01ec05e867105ae00c43628a3f106a18f41624031806600b41928017000e1a1434384a300f602f417480c911f2037c018407b8d5a1bc43cd402d8066005c34286870946001c4a488df057223b41cc802d01c601ec3b240e391e6032447c8949006201ee2ad8a0a80632ab438c8418805b237c1488949073223b400382b90556014401980170d0a1a1c2518137006222743cc80e903ae00b402c807b2fba1ce49c886a10ab6178435985f081bf05b411740bd8cb20bc43184033805e038c01980bd0c4e001cc02899b27fa17cc4d2869309e611a423a866701be0fcc37994690e761bf439588b30a51037e019980508ea13cc31389a501c602f400380df10ba19b413782b91025037e019980508d200d423a84f30c4e266c07180bd000e03dca3480de81ef03dcbee827281ef1cec24d887881c7189c0e64033817a189c01991a7090211ec006804f09e625c406fc035000e1cec42e849b134a21e444d8b8d111e037c071840505d61be2071c32d07fa180c09f83c50c321bc41fa40df8c3e0cb43774033806613ccc024033817a189c01981cd134a1cec44d86b110f2195c16b80068067189cc02846d006609ba060c13d02721372019c007057212d2017c0b9000f00cc003802f017b1404c0240ad896600d2024c5a10a6900be01780330292001c1a9922d015900be01980a3005e218c10680070c3a00e42818225047500be00387130065001e017803301be012400388ee805f00cc06f802f000e038c27c8967052e02f406087170209038e00398030065037e0ed803311ca19bc00b8373089a00bc01980073006115c0ed80bf130a17bc268801709c607cc35d83bf070a59943c987ef08ce1bc43dc402f800e028c0198863005e600c47780e32d16256a017c035000e028c4318033005e051a003c0170066001c18f832101aa09fc07b80f102f65dec27f80df01fe0dc206fc0170d0a09ac06f856506a209720bdc31f02f509fe18f800704fd0c7e00380170066052432b80d4836306c4533427f806a00cc22b825d028e126c1a1837c800f001c00b850d0066058c4728000800f005c3428687094600cc003855b02f700cc0568163007102b60a38034806709fc246831f002e00cc34284b70aae02b460a8b6b192609fc00b8685071600246328687006a0c7c2cc80e516a60bfc632817b23f606243dc44b784fe005c343868509472aec486438b84fe00cc25181730efe0e2c00b44a384fe005c34386850066156c568431f84fe005c193877f0066237c18f848d0ab2129c2869327058d123613f877f002e00cc0b9838b91ea0c8218fc27f064e46ac8d385d3129202b49378039001208e213fc31f0e660e2c2469523091a00d413f8402891b12341c5427f871609fc246c0330ab6601213fc38b006609fc0ab803884ff0c7c39996d304fd0e2e18f8733006605cc0bb98050946252427e848d234e0e2c11283450e791236251831f091a1ccc32b88de8947051c24ac4b100690e562dc8394891b0c7c39989fb11510c7e019831f05c3601433584f705c100ce051803307ce1f2c4a687330c5200e410e89fb1336214c9de871c8067028c3e583e700724ef405187cb0efe23d406280330e39121e246848701720c2a246c2c70205121e0b282c70291116e245824509321ada201c45708060df21f3c45704ba04fc22d42e187ce0b82241c45309321b3a225c8b3014505be0b7866101450c8612e86af0cdd0526241844b02b6040c21887ed0642052413f84830896056c08184310fda2404077804905a9120e22584310206056c226c3bf08ae0a7c271444b886200e2222c3cd0662101a218c16102ba122c0818445002e05941b386b3048a486c2184445899e10c6308829f08c90a6e14d84e68807126435d43f186ce1adc24a8244879f09741be84950d750dce356837c85a70e5c1e782d2868f0d24081834706e61a6c35287a316990d1e1a3869b0d4a5a2c5a6434785ae0d2407c8b51068e04dc08188d1119e234c5a98403169a0fc42358b4e88070d24468968b0d4e459c0a894490c721c54bf286f10ca2181423686c9030a22ca1f8c59309a214f433f93c10c8a209c4159175109a1ae433c867b0a1211742b788190e9213721b9c03516a209ec1a3c5c316a5014e0ae816706820dcc029822e866b12d401a42cf864e565c3994267812200d212ac30d0a11044612a802505ba5ce2041c3df0105028e1f889d101462b7c088805513ce099c4ed84312f9a27a2088c0a3066a277451883f113a207c4517888501462b7c16795d5175e127c50884a5075626c2051c3f1047627440518a2f13ba07c40e38a19068e284413e94371399028e02a89e707e208ec4e880a3006a407c41887e3038e276421a844e8147015405181c713b1028e0518dff13b5) (q (ReplayFast.packedGroup 6 0x2daa071c09900aa33cc17f8c6501c231f407481f10b8a0154210843f24ea069c55f93bf0266028c67888252eba038a070c09900aa038464f82ff18ca33cc47880f5157e4afc215843d01e2331207ac09900aa0384074c1c7193d0386070809900aa0bfc63281f119e610fc93a92bf277e04cc55f8cf1104a06cc6a080e3950e339a070c09900aa33cc2e280350b324bf4412813305fe31942a680e301d2327c070842b088225741de8109021e2dac05185572cc1038604c8055006a03a464f8cf30a9a171417f8c6511e203c4662882f01c103c6aea835d094219c42d28387094903a604c805519e615342cc82ff10ae3192071c09900aa33cc01a854d0b320bfc6328ce701c6215c64f40e38132015467980350a9a17142cc92fd104e46e417f8c6503e223c407180e9038e08e455f81d10dd603d40c4883301e103d6b0685da81e32ebc08481f10b8a06240d6858d252601a422480a281d300d408181c70c92026402a8cf30a9a17142cc92fd10522fec9748abf00f21bac55840e38132015467980350b8a166497e882722ea33c497287c901c3071c55f409996a6038c632809916d60384051854116e2073c59c8433029a070c52d40e381322dac5a980e516e103865a9809916d62dc407080e518c903861bc8b5308662d4c070809916d62dc429e80e301e22d942ad80e881e32d4c5b881c310ea296a074c6a51f7102665b88b5301e2028c07188f101ea319421b80e9006a407c2a6965b104a20c409987e3043e042407b8b39187e4b841aa83d1168e040c3db8099075645a403d40f796a610dc0e38a5b240a4bd41ef8b4703de12443db40e996a6038c07a8c65086e156407484c316ca2a1c2a388252c8604ccb05852a81eb2d4c070812522ce070c0e78b65020a296a074cb5301d231945f980e081d32d4c07188f1086e03a459c80f5021203dc06980352caa087a07bcb6f229e3c3c41240f5aa9e14a401a854d2c8503a65a980e301ea05f40998a5b2c9a03a408496430a5103c65b880f1006a5284412883102661d5c0048c650da6372c07b8a5a81e3154c07180f10aaa0d9a078c55316a623c45b280f114b603fc1ec83e307be2ce408187b723c2195c44592670d961b8c5b7935110e206240eb9375117e35249e140ff94b62d4c07f810590ea2ce207fcb532326073c63240f196ca2a1c4128133038631946e580f681c7038c07880f7838e2ce207acb530fb22094964914f150e407c0818b6f16ca077c01a40f196e203c409b823b0386038a078cb530866038c47880a3046a31940728b6b01d203c401a901f2cb620941eb83d10266040c3db9205043e0d145a3810916de0eac120852b0d96155c3fb40f196a60ec407192c11a321564a88810314660f5c82740e996a615342a3803516ca5d7468c8b6f0042040a071cb5314b651d459c843316e208e411e80e110ea05345b2853d24da2daa06fc3bf05360df206ec59707ca15c2064c605108a0a8a060c74d0e69015e16487eb020500be193802f01ea015c16482bf03b602fc135806780e2019c01340bd95c201545d3407f83620154521407b8382045a038c6f10e61015e193802f01f2057c0ed80bf16fe3dc40ed8327017e00bc07c8b7f01ea09ac7ba86b31ee61bc4398818e80670b04038402f864e076c0198457017e00bc4cb403380d20002017c15b007100b634b8689066e1382003c5bf185d0006003803300ae27f4016894b000205840174057800e02e402b800700660c1c03d801702c20594357836680f7001c03d803280af00cc0038057017201ee0b0863480af001c05c8033000e052c0b08444805b00b4019800702f20832019c0bd00fe030421c80330c3e015c19586ee80af00b402b820d0696001a02bc0c1017a00cc02b807b00fe10e409c80a30192001a019c03305c200cc335802d12c20832060c0dd006600b406080dd051a00ca06ec00701e2015c03d807f017a0dbc09c80a305d600b435f861b1a5e001c06e873b019305b43bb407f8066001ca608057017a02e40aa877680af001c16880070146038c03d802d0da2001c10684dd092e00d432b82d6806701ec01680bd1a5e001c00b80c901be083440a8767092e1f5c3a080e901ee00cc434805701e201fa07bd1df05ae02e437c8291026e016403f40e9802e1d9c3eb8741092e0bc409f80e910d2477c16b86ef05222822074c61301e2037206fc0bd000e037c05c40e382da1362064c6d105e2185a05ec0bd005a001c071802f0192083441682b9020503262978007049e032433c80e305ea1eac42480bd0df2056421683370d71038e003807b017a032407181fb005a001c10680e9005e056424140e98c5200d405c81590ab6133434a885f083e0cb432940e380f6032431480bd005a001c09c80a301d203dc106816d01c600d42ad885f09760cdc195842881c7001c051802d01c6083207bc0c903f6001a074d1bb019301ec05e802d0192001c00b820d01d2038c05c40e981d21a6435580b902b21ab436783330d161c6436040e9817204dc0ac80e910c21f5c3a080f708a6133414e8a0881ef21843eb87412e7603c614882d681d310b436f86f90d5a0ccc32c871906fd038e0b6845a81932b7400340bd800e0aac16b407b805e02f442e889d005a001c03d81fb041902f605e866b12c202f401680c185c2083205ec0070172) (ReplayFast.packedGroup 6 0x155c07096aa821b155cb368099013a222c0e081f9021a1bc41db8481116614240cf8172821b027437986cb2bf20982085c43f0ab6027c086810b2fb6040a085c27702150436084811922ce2232085d72d2f7a1a6cb45888c81eb03a401e8055087e134405c898d2ea2026497c878122ea036c2e8823b01ea1b2c08581c5021a15d422e812b0cae5b02095cc2306920a1c96c410d831255441a480388217028c02a92f90f0245d401a86010ec258fc3b740f58476028c074803d00aa10fc26880b9131a5d4404c92f90f022e2463d80db0de611cc3208217111a03d48f0968b1846541c1a48719072503d62e8977b01a21e7a06dd75100aa0d5c55e40b98132174421f805501721b2c375801107f6036c0d38a15257e028c01a8fc32eba19f455540db8dd6004436585d30ba210fc0f8805518f61b5c3ea8abd0b6e4af406d80a30476043c0e2812b0799036e45385d32eba22f402940d18312400a05ccbf7031202642e8900280a700d40f88055111a074c6fd403d81b6066c074803d00a6040c13b80b901a25414070c4bb02aa139a068c19b00aa0344ad284e081a315341ea856a8173155c2ad83d3081600d2029c0990172042401e80db00aa066c0688a670472497c029892d104a00d4403854d14fa0f4c2ab836681a3042402a8905013a00041a088f7046e096c1fd8b9705022bb40ef85d3006a166480f84bd104a2ed440388bd14fa0f4a05cc03d01b6134402a819b017208e404e8099000203e41a080d102e6174c27b898d04a60a045cb40d1813a171402a80f9068223dc0b9852f0aae156c2f183d3006a20943528a95090a201c28a85a701a22e5c79b825b04a605840ff864110e503462e285e310524ba42cc82810b5a1f4c57640b9807a036c07480b900a6026205cc19b00aa03e4496834100d605bc01a809d203e299c41480b917f618cc5cb40b98682134412d88f70dca1eb40d48a831319014e3428017007200040cf82b700a501ae07c834102e900f60cd80a30476154c1b3819b047603d414880a3141a20c43ab882917f6154c02a80db09a203a401c80b90132042c393814101a204344c68281172e096c070845d007a00d470a8555026239a201ec06b00790436051872700d20154482810d07f62e5c31983cd14ce556c098806303da224ca41410d92ee3cdc01a954114cd042e04c819b014628344148bfb0aa6015411d81091362043408584c322ce00d42cc819104b600f422e84f109ea13cc19280e115da12f41568413176903864d780e1126900f60cd8599141a20a45fd88270b8a00f435b419180aa24141fd8b97050218cc5768a67114e520c25e81c511222ed201ec29109a20154483890304b600f479481910f5a2bb20c8c37722ea01542308425069a064439187c715120faa01ec37722ea00f412893590f16109438f834d032103d60f280e881b703a407a823b01b6079608183492b4a4b6206dc19b00aa03d420b8a8710621d5c051878700d2036c11d88270ffa0db40f285630cae5d6c22e89a109bd07967b88df92b1226847db40f58336105c02a8a8710522fec413920722ea0db42e2890501d203d45338633172e02644d09415195e2ed4112810304b60d0420b88f7074200d4110859507a62bb437583ab0e620792112c59b0a62452c166803500d227548fe83d281eb066c07a82250d36066c20b8055006a08841e985c5134208bcb708102845f00d402a841703362a1c4139207013250545da89a12372171448283bb0de209045cb835b15da1c4426992ac844b105c5438827240e015404c89a112aa1462110c6a50a2d03d60cd836d013e03d41e9821f8d4a105c0cd8055150e209c3fe85c5043e1904259845d134214ca10fc519013103d620b8a871056213402a92c10c82268435e40e980aa1dec05e821f044203d405e8055044a2a7413c80e9229e2a1c64d975d192d089695f8278844302f407a8279071a00d210fc0a3043e09e210bc6a5115503d602a80bd1c4e10ac04c827918820aa410f869b1932028c10b86a90c82088411c8a9d24be2ebc4158109066621344918c970aae26448b38f3d01ea00d2110c21f014601541548c9901324b0401a85990a9a089210bc69b013201544ac82790a32325c10b85990b2600d433e8c9a842f015413c80990a32325c2e882170212459c14a84b8842f171497e882b109a2094099821f0146015404c82a91932256410b8baf04422a742158e2718821a6c354822f0a5e15342a38035192e027cb5d92c12cda12c4320846d0c4215cc39a422f8d3608962e292fd1056213402a89232a5a12e435c8c970c8219e407c85572582142498c8035234e4cec2778326843f043c2a98c4481ab035400b41f3948e42ea0d6c269033b05cc051418f85ca16120bec0ff0e6505ee07b96bb009105e66a784991e5d05862799668829b13d48d8414990fa338209ccb4d0a7a2d42082cb4b0a922d4207fc909000103de01a826d0a8a222207ac54d042e075411c836702d60004245834100f2040a078c4412f9203c2071d3a9042e067465e925d19460862070c18908b1026604c805505fe31940f88cf30b8a038c01a859925fa20940999275193e038463e81c7157e065c8fd40e9904a04cc9cf40e3813201540708c7d05fe319467985c501c62afca5b8197175e040c2c6810f0232195c03480a3263e))) (q (ReplayFast.packedGroup 6 0x123c23d410d891e1202085c48f08f900d6257803481ef11c401a40f58aaa00d2074c4a70069039e254803481c711a401a40e188da00d206ec55b0069036e2ac8034812f025c01a40a1814200d204dc09b0069036632a803481a7193401a40d18ca200d205dc4ab006902e625680348117022c01a408f811e00d2053c0110c09027e64b80551661027654e80551495024665e8055167d01b65558055149901ae1fc8c8680cf30ec5da405b9572015452a4053930e015446e403d86722eb201dc8030f49007e390853e80130154029806700760f4c5e48009172e007c04c803d176a024403f859b093e07bc2d596a70e0a520c4d0403d8076019c02a8009172e2f24636809114cd007e02a803b00ce00245cb8aed03462f24a1580988013026402a806700762f24048807f24be209c90391b9104a166c11c85d7001200f45da86fb27ee027400f403d8012074401d8067007a2bb4375835d075206d432e401f803e5a9c2c08258807b026402a806700762f24048807f0b3600242b4888103321b2c0368bb506ba23541d49487009a197201dc009038e0024033805500762af404c85d1007a03c42db82f903c100f62e88055157a264c033823918f60fec0cb85e70bf623fc21582f90f6a47fc3668109021e0ccc38e800f0002028c25d844929c500ee04c809f00aa00ec01e925f175e12fc412882b0212028c099884d2c62038a01ec03b00ce08e404f800900aa2aac44f843d17be358401e858903121a6c02d806b01460bccab8406b80d600d42cc854d0eea0d9c2ab8a5280d75aec1e4889504ca0e9202dc055113e171400483b1151e2a949108859141a177402d80a2807700240338239013e07c422095d501e21d3434d803b151e212c52b87dd10e248643738a53245e146201dc0092baa1a6c22085c5013e07c402a925f175e127c25f882b0212028c426803b18ea155c8b380350a9a09eca96806b0205027e0f8805300120154446809901222ae495f849f087a31dc07881e28123071c004405b81a600d2029c05300b6019c11d405b80ce014c05181130a2204c41e640538a220154352805300b614f41548091028a029c20b83c12e3a027ca5689a118021c647d5409f80a6016c15480a7082e088401a8239013e087a053c0910012014c154853d0b8a178c41391b9240e016c02a80990e2a1c6404e8bb501e22e5c1408aed038e174c0d886070d96220a04ec4d100aa4d0c98486cb03122fdc0e3812f03610246029805b00121a940c5863480cf073c00440538012073c00480530b6e071c03340758cae00d2033c055179204640f88009157a490c3c0809901e246e44108c7a80a700243528055179210f40e3803d847200be37f8588803f01540c384168033029c00c8d790532403a00cc2930259004e04e80a28013004c02d80550032028c017803d05420264400818700121c6438a90f900a5002605180092d1622343528113003e19bc32592fb0dfd014e00980090032028c017803d05420264029865700aa215407487190fd21b540339757071e0dd42c583b50739019e093873f2891014e02d85b70df607dc02a82cb07ee1f443e687b110ca0e44a0a80e70e1e061a01ec0090cae015442a93c701b2110c3bc877324ae1c1406290f9007a06fc29084b50136230201ec6570756096ca708091058900be00c801300aa0d2416f40198026070c07480130032002402d805510aa2af4017803d18460684ad283db00a611ac16b84e680a7026402d888d0d4a01540c380490802317c35c85b7108e1de43e08807069a49142c783c2807b0264009805b01d20064446800900aa028432b81df0002061c1a08c5f0b6e110c38290f9058d00be00980e900320024017855b0026015402d888d030e00f42db8c5f013100f62ea875e805f004c02d8055157a33bc0cc85cb01d200240178c2303420f6c01e9511093900f625a84af00d2117406e402f8026002405097da8033002402d805510aa04942ac8bf31a3256ec2d78c230342541c0e1865b00ea2af400c8cef07b60664773401381d200f421f8053002617140d38a15257e5d44051803525f204cc4128a870bc6294c56588d90a5e05ec05d807a802703a401e81f100aa004c21f805319ca56dc44687e5014600bc0338c7b00aa271c611899301722af411c83db2b4a3d0205cd6bb013e4b0400081c1038a009c37881af04ca0eba033c0e9007a07c421f805300aa3394adb888d005e1f9405185590802026400989c713261b5c55e8017013e4b0432889cb2ae65444a5681f52eb24bec273402f80a6100402a8013184600f4074803501ee192435e9433108d004e074803d03e210fc029805519ca56dc44687e50146264c05c8abd04724be43c087831a3246e49038bfb006a16749f58c7b01325834a0a97310682096c47b85b719de00bc2c386eb2b2a1bcc44583ab00260b3c92880ef00cd02e6029805519ca00f407489930fca028c0f8843f2b6e223497c8781240e0264a0a85b7013a00041a084010b9e02e468c88f701a231ec44581c104b60eac16788b302c614aa068c03525f21e04903805519ca173c0f8916f19de400c00b870d03124e8449e40b981a2311a029c05501d200f421f84d101722634ba8899301324be43c08785240e2e243d88c7b01b603d408580530aae59b408689c7050e038438c86d481c3) (q (ReplayFast.packedGroup 6 0x1dfc20d8155050e0b2e4c083670d5e1bfa160c0f905ee035c05193950911021e0438151029f053c01c40878e0a096c07c82bf010e1ecc0f880510c5e091c02f80ed0eb20b640ca80270e321222076c83d2d6e03b2043c0f900a2091c10288911542021c186823902e90afe0b482b582d600e2157c5530a822232154c2b9271d0a9e2b684990d8100260048346854b00241dc4139801204e2082c00902090a8e004851e8543002455b429d80121fea14dc0090f410a5e0048462852b0024a5d408580120212075c00901d5000e0048002852700245a6428180122d9a13fc00911c509ce0048a5884df0024596426d80122d3a130c009149d094e0048ae4849f189c3494235836201d418a80ac81ab17dc2f5824f0dda174c11a864f0022096406a81a304c2510c079849304d2094c071803484d34c94132c0631405098611a825901aa068c2fb85eb049e1bb42e985090a164c6423a80e3098e094e2a880090022124ca6f87a10d2d093e11a85f70bea004445742358012094c284824f23221edc081823504c209941178649066a4e3c0b3830484cb08d408182530a1246442fb85eb00221bb42e9847501c6142c26382d500fa017c1b580aa84c3094c28485f70bd60c5c379823580121edc12985092322034c11a804f0056130211ac0090f6e094c28491910bee17ac130850b098e0c243768475046a1d12130c5f70bd6174c376830884a7094c12cc3830131094e19180d5835e18e406a424f849e1422128d38306cd087e29d821e831f1544015818e849f464419342418aa208f60d48366847706a401c42358022061444a94b280b7223449b805a845f1c1c2914191838e0642112c1e9066908863a9884d0282204435e41af8642005a09fc8c5264904f69c78038827701d437940d98c764e1a05fc1c1004e06bc04981ec807f154409d938f007e01d405f403f81b204ec16882fb044a4e3c09e803f027e088435786b106624282110cdd10d66373a09fc2b3177e364c1958d88827703641cd813d007e36843578d9f060e0cc46c540bf81b202fc35786b11d3a089475d40bf81b23af43598ea1044a3afa01fc0d9027600fc05f889921c502fe9c782d10562089417d80bf0d6641b419590a2817f41bc19590a4807f081c2a8854b044200fc09f80bf0e5a02ec86c83011fde385414894ff20860a4c85e413fa0f6076c5cc813e84430894337413f8656410a09dc0d90a5e1abc358813b060e04fc1128221056a3472112c2d1062508861838220827f0c1c9c7813f04430cc483b413f860e53fc68e413b82764e3c0ca94ff12e904ee09d8195056a25d209dc2d105620af417d906b0656428206cc5510a9604fc1108225027608d435786b101b239841038e3881b303649c78e37171e25e206cc291047638dc05d80d9057638cc399822f1c0108ee16882b105fa0af470e832b1c5508d609d8e3b271e0b4415882bd1c3e398c359832b1cca0bf471642258a5e002409f82210a9608946ef8ea1271e0b4415b8291057a3a1475e86b30c1e3afc50082fd1565089609f82210d5e1ac41128ebb040e3a7a112c6b10a5e154409f82210a9608949c7839a844b0a441128e9d01760aec06c8e990e6639fc117c1cd1c29089616882b105fa0af4559832d1d1504fe297813f027a171c5de938f05a21abc3588ddd1bb60bf41598bbb065a374a110c2250d5e1ac4117813b146a34d4699938f05a20bf4159822106563492117c6b10d5e34fc6a28d43271e0b4417e82b304420cb469d42259a6e04ec6a342219a4e04ec69e421f8a9e223210bc4f3140d084631c9386840f0af49c741ff80122d420fcd3870c724d5a0fbc1db0a021cca0fac009140107c65d182a483cb00245a541e380121eda0f0d5d500a9077e05f94da8157017c05541bf87de105402a41b581a600d2036c627134901ae438852480cf036c2954055837e015403585b7036a01b42cd81cf0132019c2e18cf883a70694225819c836b06d40dfc009167506d602a81c700d50246315810c80ab02440e18054812301b40da85b680ab019c2db96cb00da10d402a809917ca170c0df93f307d256fc2cc86cb0d0602440718c14837f0ec41eb83d10206176412d81b3038219da02ac0550b6e2d0c2c985bf037e33e403341bf8b6e06d40e1806c836b0f6404c97892d8504de09b9800815304dc05441b1826e2c2a095c1370255029609b80a4835704dc2af41a9826e08f20bbc1371381028e0bb80a282e305c4051417582ea028a06ec0dd0145036e06d80a2812f025c05140a18142028a045c08b0145069e15380a281f303e405141a58aae028a0abc1570145058e0b180a282db05b4051415982b2028a0b2c165014505560aa80a282cf059c051415382a6028a0b4c169014505ae0b580a282bb0574051415f82be028a04ac0950145068e1a080a28113022405141218242028a091c1230145049609280a2823b047405140ef81de028a0adc15b0145021e04380a2834308d405140938126028a08fc11f0145053e0a780a282a30544051419f88560b4a0ccc24b034900f601e86d8832f01a40d5411b82361dca0c8c2070de9062e3848d84830f0abca7e40078b26001a0bdc5b1072905ce1508e26829b1704299414b84962922098c14b2b4d008e01187a8825f012c0a6412d8e060842054c48f015104ae24785608227) (ReplayFast.packedGroup 6 0x4dac03a80fd0ba62fdc120944b289a03e437e89250139019e01e802300ce01943788087047201ac12286b301be00e2043c1cf053a0ecc23f851d09360cd2011c03d00ca008c0828247007a01940118051014e0a740e48a37004e08ac0ee8086820b0a7423240a7853a029a066cbf70219008e0e780650472014401e80672322008c378808d055600e2046c24505220b1c24381a3061a1eec00b875b0d5a18d2011c23903c61da401181b680cf00f4032919100a2091c15b82bb00ce52f427984f509e213943bf808d053a073c39e408d811a029e11c8464811b03340b4815310f61c6c0f94067807a0194033806b039e0a7423f406b84720d9a033c03d2322078c032806700d602842a681ff07be09ca035c067007a078c032806b020a0f7c139854914a501ae032803d00a2464415d86f300d6087c969813680d700f48c882b703c6019407181bb1f7e1e5a033c065019a18bc01e919105760adc02882470142281c086854d0a724604379888d09d61b840354065807a01441238067011a13cc27a84f100ca4e140b6877f038a070401383fb0c110196053803d00ca1e740f640a7807a4644033808d09e213d427982470de60ae407e877f17ee0fec3048028811b029c01e9191027600f48c88067020e029c3178051048e04345fb8193011a00f48c886f300c60ae40d6886301f1041e0538067007a18bc0289191048e0c6418684fd09d604ec0868bf70de646a40d6806307f6224c2dd40a78c5e014401e9191014e043407e80f1822a0cd2053c067014e13ac27e868d061a0c64028803d2322091c370883b07f616ec0788013042a0192078c247035a0f9c16381c30382030c0e994ce814f00f403380510c5e091c053810d0ba61b840e281170139029e01e9191022a01d419a409d81aa142c26280a680cf00f48c8862f00a2281cad58099048e019c03a86f30d9615dc0e281c30382089401393830a5e058c1fd816d0c121dfc33c87252ae61c340f7842b10ca21bc099924125ea5b140cd4067807a46443178051140e045403a86f310b607b2032c03d23220adc01c403d807a0bdc18580652b56019c028825b048e09f4bea81c1271e071401381552961021e0b9839c807b0194ad5806704fa4e1412d80652b5618bc0288a0700ce071cad281b30dd60ea40818247034e070437981c501d2009c077819d023e00f485b825f020d019e032825b0206021c13080670e7a073c081877b07b60a8c68a406783fe09842cd81e5013218bc0288a07013a151c00d82cd0d360a4c03380db02aa0d9a04ec261035204140398367297a122a043c06504b6040c04e8087019b06a4232409d813256ac03c83e307ae09cc04e92670c82151c07893c500a9021e032825b0132021c34180cd01be1cf2066c06500a203344fc806524ce56aa090c44300a9033604c825b010e1a0c06680df861a005a06bc77900a90336123825d0092049432d40878206294c44496c310621f8c3df407983ca0f8c529406581ae0144123808700f208e40328121015704740e4802680cb014412d80df01ae01e411c8103010e03e403280ab0272131c10180cd05ee073c115839f02e6366485a8299207504e602880d700f208e4123849281bf021c06e80d700f208e407c8051048e08a406f830d05ee2a84093d6b70925037e12d808700f2035c11c8229048e014406e80e3020603e4032819d2952088c24981cf098e033440e80de80f3021c07c80d700ca096c01c830d05ee049c02a8051048e09ec0e888950396131c03c80cd02a2056408f83670a1604e42e981b90bf61194245895f03ae01fa03cc10300a218bc0f78aa101ba05ac08697dd24ce122c0c38079033e09843be807e84f7111c0b98588824f00e417b808701f20144123849304060474b5b4087810e00e40d480d7848e0afc13d808f01ae045e0e088c681af0afc13d81a704b6049c073806501ae131c285830d022e097215fc2bf04f6096c12382c107461b0c0e081ed038a070c463938301ba2ab411280d311710b0615f827b0c5e091c37980d310a50afe12382bf0382071446342bf84f6049c02881c5048e070401384c70b76030c10182bf27061eea15fc0dd033a0c34550427b8c5e014479b810c842b088c9c141278c5e01442e9810d04b6040c27e84ff09e216cc03280d7024e069c10482f72d6e04740e3950502e6111c2b686d505320e72104c77f018a06b2093c25b022e4e3c12e41178aa615044469325024e4d5c9c782f90429035e0e0827a80cb096c06b938f00c9035e06b824700a207043828209022d0a562a8864921b5082610480f305b21ecc3bf427b80a2091c08b40ed89e257a206bc0d70476019206bc065010f096c9c7406580ca1c1412d8051048e040c04380dd09e213940d282bf0b7608144488099038a08e4245807904e60a542e1827a810f03e406b80870339035e07c8705061a0bdc0438aa1048e014407681c502e21dcc11c406580a2091c03280d700c6224206bc705010e0b0416581550382014407c87b30efe018c06b42cb81f2028c18682f7154210741cb81ec85830704028824709e20c42032c06502b2055c01c4065810e03e4032820515420c341694065810e03e4382825b0582048403282cb05ee0b4e11c80a285971ecc081877f0836055416542c189221c143d9825b0206021c07c80510582)))) (q (q (ReplayFast.packedGroup 6 0x44e31c933681ab05141c78639106a4cdc06a8508821712ec245829908c903f608580fd05ad042e082810b11520414085811313364cdc4fd8665264a1ccc08f8b848227041428483270efe065446f88f5008d042e04c8685002e18740e6817c820b03e408581050071042e0ad8000820b03e40ae800081fb028400040f7834e1252074c21d0f1a0c3c01340e78f2200aa052c0a50a1103560118324819f18e415d9386819b017c031819c81970b6402a40a78246149a052c023064d000e00194f90e8d01be444806ba6ae2232032c05f03860292025c62103e202ec7e780d5270d011e050819c801f495c02a400b8d4a0a4a003c00f0046019403781030016011c9c281c70096001c03581c3033501ae07381c704f203a46e587850ea61ec4426833f0de607b444680f510b5001e073845d038607b40c48235000e038c07a8aed01ca0a02025c1c3019d011e0ff80e901ce11749c281ed0312001c136857d0de5002e02380650352002c00780e9014d011e00780e701d201bc0818023058a0194005806b019a011c2178054808f003c07380e900de040c01182c500ca002c03580cd035210ac06580cf101a575438280470d6a225402587ba819f10dc21980bc819710ac0e78173286a48e4192814b009e03dc07082ef0196078c1d285d5082503362158275035214bc0ff8261126e166c412883102661ebc3ab80cf039e0332067c253283a4ed4499810f019e0154137832506765752066c173286a1dcc92b887701c2052a053c245002e1ab4017409d89260992005c00f01ce03a4032809d00de040c05380f7101a033400581c304760bf4265849281bf0a9455140a78016019405381c30351029e27994010c4e008c05381e3060a26b434840a789e6500403781030016003c31380e901ce008c3488665058a0e9492b81cf2391002e007809d09e6189c032802301be0584005800d1406029c34840dfa70603a406f80fd05de078a07ec6eb0055037e2798314819b003c07480e700460c4c02b40a78cca5d6204ec4f303560192037c06500de008c00780e701d21faa037c291271d019604e800f01ce03a4032802300de041c081409d801e03a4379806f001e0374011862b10b602748d8812f0016003414582870bea17dcaca86ed064a202c173409d801e037403780e901ce008c07b8577013a5654947409d80ae059419286eb07f6182416a406f801e039c01180e903460b22032c00f004605b407480e700ad003e011800f00de058c0b686e500c9021e04886f280df003c033d385035100ae18483af03c5003e04e8023001e00ac04381db064a059427a94da8057003c011800b0096011419287330c4e13cc0d881a302065654324828b270e524a007c00f05b6092c04e802b0046019c005804500de029c27884e50dca11dc23a80cd034604ac50180ed01fa1f1432780de81fb078cb79831a81db176c07e40cd82064e3c32481a5019a078c18486ed0d860e3c206871c819b0ebc3788244814f019c022804b0016008c0d880650346040c32480a72766044c2f5828b2925029e0d880230056019c025806529ee003c23c80cd034631043549387014d033620480cc80cb0c9c313806480df019c011806f01da056409286e529ed03b600781cf040a0114025800b0056008c0b78233034610242078103050e033407693b300f903363a281e30dd60eb2037c00f040a06c409584f109ca495c290840d0465019e125809d0926008c015806700de045c0f1406f8e8a07f41bb81c729660c12033c1850636078c03383ac801f02740158023019a003c17391610bda19cc503810d09e25f740f181050e3a08040374105838207f2066c0cd008a002c04e802b0046042c08281b109e2139423b847505ce45849c785fd0ce604e437683a50e3a0f1c5ed41398bb6078c4d388a4820b068c08182e70bda17d49c381048217012c04e80232b260c9a066c09d0046033437294e8819b033404e824b0926082a066c09d0056008c06686490206068c0d8812b05ce13c43399290813b00ac011800d003a021c04e80ef064e0c940d182d902061924066c11703c6042c31093450de2033208bc067075d042e1bb822f084e1d1204ec00d010e0054015802300d606c409584f509ca0c9416e82d9018a4e3c04e80df026e0bbc21d81e281fb0c140f140df80460b1417795b10506078c1d7821b0c5628fa04ec621021a0bbcbee81e28057037c04e8023009e021c07e84f5064a0314372802b02164e3c3dd82bd0de5042e06f809d0046013c04380fd09ea1b9400a81a302d6040c08581870eb9042e01586f2820f065c2454105851601f207ec0df013a013c0438023140e4d142f581b101de029c19340df809e13c42bc810a813b02740d8804f013a281c2f59345010e008c053832702be015a053c1a302d6040c324928f29250276015804f010e027401184f509ca0c9438286f3081a104c3108c410d9220d204ec023009e021c04e81b109ea0c9412582e722c219cc095929103025d5446296a080d7008c372806a813b013c0438023013a13d40b28a0729ce076a04ec04f010e008c1938325034605ac17381030bda17d49c3928f00f9021e313821680d70c9c0ed804b03bd019e375809080cb281c02582ce807b0c9c0ed86a302be4c9c161402380ce0144317803d23220fec01180650de6) (q (ReplayFast.packedGroup 6 0x7c00c80990d7a214492094a3111a1a9433740198226187433c86410a5e05ac0d1830d0d7a040c06c88512482528c44686a50031005600f80150346040c004816b02da0094378802b1732042a00ac0250012007c00380f91552069406e83270efe188c520802d04b64e1c2fa85f70de20ea438e840905ce005400e83c9033100b601281e30de217bc1df83890a2500960168025009a002400f80070de205fc0de40258012069400f80f9000e2aa401680250efe29040268623048e037412d93870bea002400387ad01f21dfc554871d00660b6492b807b0e7900ce17397a5291100960268623048e002400f800701ba068c17b942904221eb41cb8025107a1c74bd2982a805b00b437881e3003e00240038c15032206ea016c01f01f20c9c0d18103001205ac00387ad004a28b43ae4025838a521a00fc6410012069406e852f001b026434286bd108e214440392412946223424286a50a2a167c237400980120034045801f004a0264016861d03f6190433c800d0012041435e884710a2201c92094a30066068c06a82fd270e18ec44686a520d229f2019c1cd0e7500b6006800901160094006801f001200cc0d1899b00024cdc0a882b1005900ce08186490acd0096004801f001a009401981030c92022c2b3403384b2068a012c01f004a068c15e8000804b041428486210096007c00493870c76041416b81390eba040a006c01f001204140068025057a07e430e86210a1100960068009020a00cc28493190c4204340278051004900ce006801f0012187402181f8801b0034106800d003e00240b383f0801b0024082800d008a00cc98c80868067002400f800d0066068c081864902a25aaca7282fd0ee100ce00f803302a25aac0228009020a0b5c009803b00da4c6201dc09101cd00ce01182b711bd0036006803b0c4e00cc00f84c3014e4d5c4d281a30206538c08340438002068a01dc105001a05c408f8009263200ec08680510eca041426180a7008e007a01dc10502e2007c2f585ed0c5e0c9447481a302064694083400d803e0554006862f00025aac26180a70076007a006c10500864c6400f81552d56130c0538009021a0034028804785d200ea021c01f02aa5aac26180a70c4e2694011803b8346040ca71807c8067000401140258de200aa00fc10500a60874012801f02ea028c08e80450925007e0828053004a026400f8443044e00cc342805680671c5c019401f820a014c0128009003e010c05080a50d1e008c27e810d0e6600ec0e4860907f61c040e783750559010e3828c41040a1dcc019809711e60d3c023820880671ecc052401f820a0094004800d008a014423b803b033a0c9c39981cd003d009608285090012010c39980970d1e2dcc02e8053012600340128033029e007a019c71d033a073c04a97c3042200ca049c105043a142400480430e66025c5b9805d0e3a014c04981110cb6035499380328127017408280090a12010c399809716e6014c10e86b50925017638c810500a600240218443007600342848733012e1ffc0ba81a116e611542e988a90de2039a02bc20f00a9010e08280930a1246ec029821d00ae010c02e8126812716cc4f9850480bb0174055405780a604140ce82290145014e082800900a602ec049819d0182007e052868f0e0a3104062801f00ae1414181841a80af1ccc02b8211106a0da411b40c58e0a02943478c4109fa13ac011873300ae20d420986f10d9103063ff8023028d024e08280bb014a1a3c029800901261ccc0118b730e3a033c1e74093820a002402980bb014a1a3c8dd80c902ea044402e80c51882537435480c101261cf2064c239002607ac081802b0c921bc41be40bb80a6041400480a18002011e0508509064e011c9b2862f0ba60432050c0970e6618a44fd817b0e39025e3358961049e0f3a029c10500121c640298097000222a40d7890904861cca04bc25d0117153429c888c80a71c64029808b115204143998023014a19e400486410de2033404b8135098e141c2de9547111a58dc0cd4097820a1ccc01180cd0a0a0674b5b8043057603a2045c1050bd206740ba81e90471014e38c9356808f1dfc1c080a48013002407e808b004607dc0298105014a1a3c10e809704e2214c0ce8047034e02ec39e863f039e540204bc10501fa0024052808b09d613f401181f700a61c7420689aa811704145b980530e3a041400480fd014a087404586f1182a028406481a7012e039c2498231060626e2064c19d045a028a050c0f70e79022e02980091151014e07e8105001202943478053264a130c0918125023e1cf40d380f7066a008c0fb80e109fa18e43ff871b0181014e00480fd020a035402980a103ce008ca7a81f680a7041407e810300a6008c28481b5266d014e08280fd01aa002439993271369002607e81050272045c0a8932500120354a7281670346354c0814009822e05449928097034e022c08280fd0272068c081813b0a122dcc0da80990cf21a3434782fd2a06002438e842b00a603240f183dd2abe1b2c60a80e681931814064886706be0d9422389b9004d014e47580530a7a00b209dc117012e069c08280fd034602ec071813902760924a8095030e6e2254a4483cb074904ee43f81028273008c12a4117866a03f40d184950046045a097c2db00a9045e0818b8f0eb9) (ReplayFast.packedGroup 6 0x26d200ac015043a002400680a50e2a007c0018027055e15449928267013600440158028803f0024001801f005d00c60e18250805f00140048334805b00540048031000500ae06187b28053124c5014015805200540134029801a03cc07d80090006154c157932511d60272012c009000608f49ab82ae802b00240018015003f154412881c304810056001938f0012134400a85410aa60abc475806f003e06a40049325001a03ec0028719066a2a8c914401f800a0024078401580120d9c001938f000a002407881a8802300140048034800b001400f800100520754004802b09aa11fc001825d002a135c14f801102060acc27080590102078c32082510de2222c79b81cf076e0144086802500860cac110402b8006007c00484d10aa615042a882af00de01d499294d302064e3c3744029803e00240018029020600ac130807307660f840f186f10c86154c0ff402b8052040c00f80090056097423f84d5002a0a7c26b402b8006040c2a981a9018e09ca014c0090006090403a401f8006007c11d801f03d200e200fc20700050056004800324360ae40bb8138800b007c00a8029000601140028551270600bc01c4029808e1c6401e401f8052001200ac003000a15042a9800909a201bc00a802d003e002401183030a11007e00180050aa218e400a91830196092c004803300a6007c01580e100821252019c003001209a2017c075271d00b600a80cb0496000c002800901f600a431c9183013a4c9200fc0150012007c09f4029800615042a9800900d5007e06b8053030600aa00ac005001200541468029003e23940d74029802a0a3400185510012142407194a90001005600a801f02f900560018029002a03fc0ed401582ee0ae400a40298006252c0008805007d0016004800504ba007e1688002800b007c013830b00220bec1898009084611fc26b80170cbe185401485e1000a0ed41a584e08053007c1268027061600440f18037118e002426b847f05f6108c378805f00c6190c34b829f0656040c15984e080230024008401f803e009e004825c803f002409c801f00231bc4008401f803e078c37882e3009e1a34001883b271d007e00480a5000614240118325271e04bc3108aad1542012c03a864f009a078c0c780118bfe11fa004c0030022040c00f80270256002405c80328013000c013812b00fa02b40018009001a004400f80fb00ca00ba013c009001a000c0088103003e03ec07a807708ae017c054401f803e0046016807d004e1eb40088087001200340798028805b0024006807d004e1eb404380fb2dee022c0044027810e002400680fb0112009c0dd94870372096c038800327060a4407a802c80e3000c004800d270603ec03e813700e2116a013c009001a021c0c480fb01e614bc0e281c1004e0214475958705c5022e1fd869e8113021c0c4852f011223ac171958704fd0226004800d01f603cc24940878006019c0068087049a086c00840878112000c004800d010e13ec274808b025600e418582fb01da04b437881fd03c6098c371886710e218fc29682850261022e004800d010e0a4407a8039061600b2044c009001a03ec07981c1038a117c0134087801a002407d80f308be124a03ec00d000d00961f6802480ab2a9c02a407b87560152036c18b00a901761f697a480af0cf402a405382360152028c3ed02e5013eaa68054809b1f1402a404b8e960152023c70500a901161028054807b106c02a403786c20152019c003001a002411d84fb04d603ec27c845700ee03440698853114500bea8a8038803f4e3c0014009803e136401780b3079a00240018265016200be0018009003e003400384d10d6e136401b80eb0e8e1e3c01c80070d6e4e3c148823f0c220aa415582b70119002600f80330012132c4d487192a91002601780330006002407a801f001a001c01e82a908b500f600f802f000600f408487ba807b14bc0068007000600cc00f803d039e05cc021884d0ea600bc004938f052203d426881430282011c02283cc808f19e417e86bd0932191c0bc81f51eb5011601981290a42007c01e81cf005e000c004938f001a001c554818d064a520c12b85f50bfa0a3c5ed871d01da5e940dd947b074d00be019801f000600249c782b100d214bc0e7803d02e6010c3a9814309760cdc017404381321f7c41596c5089e07fa01ecaa70a42495a01dc075015900ce00f84d9001a001c35b800309a204ac01c938f052201d470a82450c22183417b8297016a101a016c00d000e000c26894df053639a470a8e76804b01545ed876d03c60e9c1a680252792113a012c1ff29422a34412401f80ce000a00ec3d1077d005656d8212801b000c16880098006019c01c4003803e005400481a501ba003400e802d06b200f4279845b0026000c39e876b1035000e00e800901ba005400f800d034a00b41ac803d09e613ec22d84f70522134401289ab07f60ddc271800309b1009612587050012022404a889112c50076006801500120374081864906fa05ac411400d802a00240d280dd0a5e00940818649001a001c1be815902d60bdc22983ff065e00743e1402580120094016c16b0085009601c801f803e0024003816d02d2005420180dc803f00240b48000803b1c6415386da8033071405f40158012069400a86790c8214bc06e80990226))) (q (q (ReplayFast.packedGroup 5 0x3c04c800b00261fc40ec400b8006003c14981ff0016145a009c0030d060a4c0ff88270ffa053422e882b109a481c2e080130de600d405686cb244e01140a9816900a9004e001864100164cfa007c0110386000c007869b03fe09842cd8012801f000c00a801103fe003c29685b50e3a017404c804904c100560ff8011002a000c09285470a42070c11e401580220054118871c802b1c040238271045208c40e48101037d004e00d80988023000c0ff8a87104e481c41281330b82094c13792750b56505c04c400da4822a1a004c04f0669000e04c8009000600340198dff0061000e00680030472005400680330086002421b802f000600c407280110026040c01b92c90096150c9f84013800200140d18013003a078c445825b00f6010411b81630a5500560e3800d0472000a006c0090002000c0d08031002a5b0c41887e318ae073c02140038012001400681d5000200e40d1810300061192006c03100120014000802f002a01340f1827d0032007c00681c3006637fc06581c700da010c010810301de068c01f404d801211941e881c70085012e13b80428093166c3ba403b8c4e4ff401285248003019c000855306ce0124025804d000e04f408a803a809700042a9836700920134003813d009601d4056806900a60144019807f150e21d41ef8827106202f40f191750fc6499c04c8aed239e015a028c00100a2043c9e1405180a21d3a029c0010aa60d9c024813d009a001c03a80ad00d2012c04c96c50b8620c42d487e308a2014621b807e809700042a9804b039e01444888098809b001404c40018062152c026819b270609440878437027a012403a800100d21e22000c0490002013a026c1cf0099013e00380ac809b09e4018854b0386273c93c87db240e012ca0a8098809708f40d4804500aa14840074003800601e2024c0030361011600181aa8087000c04f404180060b3a01fc003063900f60018048806f000c15040338006105a018c003111100be00188d8805b000caba402b80065f02014c0032b29009e0019572804b000ca56402380061a4200fc003159500560018a528023000c0a4400d80061752004c00303c900162878003800a0024001800d00224e3c4544011801a00249ab80150006004400f81c329bd007e001800d007e00b200ac00d00490046006802500120054001400d8012000c00f800d271e004400ac1150aa200c2008c01f0e3200240068003271e0014120823d0352026c2a982af054a037c37981ff033609cc35386a910ce020c8c9400d8006005400f81030476004404794e3001900460028009052a000a006c0150206003400280110046) (ReplayFast.packedGroup 3 0x5ac9e2938703c2036c144875d1706003c6134009801200e2006c003000e1904341852f001900260018683002e004c011866b02da0094004400780061a0c00b8013004619ac012800702da00260ab837a800f000c341852f000a001c06d86f30d965564437886d24822134004917100b500260d38008800f001400382b508b5004e0018683002e1894b8240118016000c00880130856048437d89a28027009c0169704802302dc001400d801a1af2007c0030232470a006c00d10a1002e001800f04a607fc2a3800b038e0984ab48825105604cc42680990d064d9c2d5952518020862007c1cf0017000c00881ff0a8e)) (q (ReplayFast.packedGroup 2 0x1e12e834b0fe9001600180010d06005c0148005000e097417e8009041a018421187f509c21c6419485908013000c00580070d06005c22e86270fe602bc0134007800600043418017000e00ec01e40078006151401a8001801600040018683002e004c012852f0052004400280070c82003400481a3061a) (ReplayFast.packedGroup 0 0x9900061a0c00b8005005619a4335861d004a000400389ed0079)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41354 : (runProg 6 (evenMask 217) (s41354,get4 s41354 0) p41354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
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
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6371 := (m.poolC false [18, 30] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [18, 54] [46] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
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
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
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
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h56 h64 h75 h78 h87 h92 h108 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u107 (R u75 Z2234 75) 107)
  have u111 := (R u107 (R u75 Z2237 75) 107)
  have u99 := (R u107 (R u75 Z2239 75) 107)
  have u123 := (R u107 (R u75 Z2240 75) 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s41354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,Z7441,(R u1 Z3 1)⟩,⟨(R u109 Z657 109),(R Z4782 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1495,Z5341,Z1495,Z1495⟩,⟨(R u113 Z2517 113),(R Z6934 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z165,Z4004,Z7586,Z165⟩,⟨Z970,(R Z4950 u126 126),Z970,Z970⟩,⟨Z1781,(R Z5630 u126 126),Z1781,Z1781⟩,⟨(R u56 Z2746 56),Z7071,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z296,Z4212,Z7730,Z296⟩,⟨Z1127,(R Z5082 u78 78),Z1127,Z1127⟩,⟨Z1988,(R (R Z5809 u112 112) u126 126),Z1988,Z1988⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7239 u30 30),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4556 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1316,Z5202,Z1316,Z1316⟩,⟨(R (R Z2203 u105 105) u108 108),(R Z6797 u30 30),(R (R Z2203 u105 105) u108 108),(R (R Z2203 u105 105) u108 108)⟩,⟨Z3462,(R Z7347 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,Z7463,(R u65 Z30 65)⟩,⟨(R Z750 u11 11),(R Z4847 u126 126),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1550,(R Z5376 u96 96),Z1550,Z1550⟩,⟨(R u113 Z2551 113),(R Z6959 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z186,(R Z4083 u96 96),Z7623,Z186⟩,⟨Z1004,Z4994,Z1004,Z1004⟩,⟨Z1861,Z5672,Z1861,Z1861⟩,⟨(R u56 Z2793 56),(R Z7115 u24 24),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z331,(R Z4246 u126 126),(R Z7769 u30 30),Z331⟩,⟨Z1144,(R Z5119 u78 78),Z1144,Z1144⟩,⟨Z2032,Z6657,Z2032,Z2032⟩,⟨Z3318,(R Z7293 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z477,(R Z4601 u112 112),Z477,Z477⟩,⟨Z1352,(R Z5242 u112 112),Z1352,Z1352⟩,⟨(R u45 Z2300 45),(R Z6826 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3512,(R (R Z7366 u16 16) u30 30),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R Z7508 u24 24),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4896 u112 112) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1611 127),(R Z5464 u96 96),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2628,(R (R Z6992 u30 30) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),(R Z4132 u78 78),(R (R Z7652 u24 24) u30 30),(R u65 Z227 65)⟩,⟨(R Z1037 u92 92),Z5021,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1913,(R Z5711 u96 96),Z1913,Z1913⟩,⟨(R u49 Z2902 49),(R Z7173 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4430 u96 96),(R Z7789 u30 30),(R (R Z377 u16 16) u24 24)⟩,⟨Z1239,(R Z5141 u78 78),Z1239,Z1239⟩,⟨(R u56 Z2059 56),Z6742,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3359,(R (R Z7310 u16 16) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u107 (R u75 Z542 75) 107),Z4734,(R u107 (R u75 Z542 75) 107),(R u107 (R u75 Z542 75) 107)⟩,⟨(R Z1383 u11 11),(R Z5268 u96 96),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u45 Z2331 45),Z6857,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3572,(R Z7393 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R Z7535 u30 30),(R u65 Z117 65)⟩,⟨Z923,Z4924,Z923,Z923⟩,⟨Z1746,Z5591,Z1746,Z1746⟩,⟨(R u49 Z2693 49),Z7027,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z267,(R Z4165 u78 78),(R Z7678 u24 24),Z267⟩,⟨(R Z1090 u87 87),(R Z5061 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1967,(R Z5761 u96 96),Z1967,Z1967⟩,⟨(R u124 Z2975 124),(R Z7193 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z393,Z4490,Z393,Z393⟩,⟨Z1286,(R Z5166 u78 78),Z1286,Z1286⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z6774 u16 16),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z3417,(R Z7328 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R Z589 u11 11),(R Z4760 u78 78),(R Z589 u11 11),(R Z589 u11 11)⟩,⟨Z1427,(R Z5293 u112 112),Z1427,Z1427⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6901 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3618,(R Z7423 u24 24),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R Z7447 u92 92),(R u1 Z18 1)⟩,⟨(R u109 Z664 109),(R Z4803 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1503,(R Z5353 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2523 49),Z6938,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z173,Z4020,(R Z7592 u92 92),Z173⟩,⟨(R Z984 u87 87),(R Z4964 u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u43 Z1801 43),Z5654,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2754,(R Z7086 u30 30),Z2754,Z2754⟩⟩,⟨⟨Z300,(R Z4216 u96 96),(R (R Z7737 u30 30) u92 92),Z300⟩,⟨Z1132,(R Z5091 u78 78),Z1132,Z1132⟩,⟨Z1992,(R (R Z5830 u112 112) u126 126),Z1992,Z1992⟩,⟨(R u109 Z3151 109),(R Z7249 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z459,(R Z4564 u96 96),Z459,Z459⟩,⟨Z1323,Z5211,Z1323,Z1323⟩,⟨(R u43 Z2212 43),Z6803,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3467,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7477,Z35⟩,⟨(R u75 Z755 75),(R Z4860 u96 96),(R u75 Z755 75),(R u75 Z755 75)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5403 u112 112),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2555 113),Z6965,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z190,Z4096,(R (R Z7634 u24 24) u30 30),Z190⟩,⟨(R Z1014 u24 24),(R Z5000 u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1876,Z5681,Z1876,Z1876⟩,⟨(R u127 Z2830 127),(R Z7131 u92 92),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z344,Z4272,(R Z7773 u30 30),Z344⟩,⟨(R u23 Z1159 23),(R (R Z5125 u78 78) u126 126),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2046 u111 111),(R Z6719 u24 24),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3322,(R (R Z7297 u16 16) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z488,(R Z4644 u126 126),Z488,Z488⟩,⟨(R Z1356 u92 92),Z5249,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2310 45),(R Z6840 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3521,(R Z7371 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,Z7520,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z5468 u96 96) u112 112),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u56 Z2647 56),(R Z6997 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4144 u78 78),(R (R Z7656 u24 24) u30 30),(R u65 Z237 65)⟩,⟨(R Z1041 u92 92),Z5029,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1930 109),(R Z5720 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2942 u105 105) u123 123),(R Z7177 u16 16),(R (R Z2942 u105 105) u123 123),(R (R Z2942 u105 105) u123 123)⟩⟩,⟨⟨Z381,(R Z4449 u112 112),Z381,Z381⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R Z5148 u78 78) u96 96),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2064,(R Z6748 u16 16),Z2064,Z2064⟩,⟨Z3378,(R Z7315 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u107 (R u75 Z551 75) 107),(R Z4741 u96 96),(R u107 (R u75 Z551 75) 107),(R u107 (R u75 Z551 75) 107)⟩,⟨(R u75 Z1398 75),(R (R Z5272 u96 96) u112 112),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u45 Z2335 45),Z6870,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3583,(R Z7402 u30 30),Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z7554,Z141⟩,⟨Z929,Z4928,Z929,Z929⟩,⟨Z1768,(R Z5598 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2713 113),(R Z7053 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z271,(R (R Z4169 u78 78) u112 112),(R Z7689 u92 92),Z271⟩,⟨Z1095,(R Z5065 u78 78),Z1095,Z1095⟩,⟨Z1973,(R Z5768 u96 96),Z1973,Z1973⟩,⟨(R u124 Z2987 124),(R Z7206 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z397,(R Z4496 u112 112),Z397,Z397⟩,⟨Z1293,(R (R Z5173 u78 78) u112 112),Z1293,Z1293⟩,⟨Z2155,(R Z6781 u24 24),Z2155,Z2155⟩,⟨Z3433,(R (R (R Z7333 u16 16) u24 24) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u75 Z596 75),(R (R Z4766 u78 78) u126 126),(R u75 Z596 75),(R u75 Z596 75)⟩,⟨(R Z1437 u60 60),(R (R Z5305 u112 112) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2505 49),(R Z6918 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R Z7428 u24 24),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R Z7451 u92 92),(R u65 Z22 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4828 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1509,(R Z5361 u126 126),Z1509,Z1509⟩,⟨(R u49 Z2527 49),Z6943,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z177,(R Z4044 u126 126),(R Z7598 u30 30),Z177⟩,⟨Z989,Z4982,Z989,Z989⟩,⟨Z1841,(R Z5658 u112 112),Z1841,Z1841⟩,⟨(R (R Z2781 u120 120) u126 126),Z7101,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z309,Z4224,(R Z7744 u92 92),Z309⟩,⟨Z1136,(R Z5095 u78 78),Z1136,Z1136⟩,⟨Z1996,(R (R Z5855 u112 112) u126 126),Z1996,Z1996⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7257 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z466,(R Z4568 u96 96),Z466,Z466⟩,⟨Z1338,(R Z5220 u126 126),Z1338,Z1338⟩,⟨(R u43 (R Z2225 u11 11) 43),Z6812,(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨Z3493,(R (R Z7357 u16 16) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R Z7491 u92 92),(R u1 Z39 1)⟩,⟨(R u75 Z767 75),(R (R Z4866 u96 96) u126 126),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1575,Z5435,Z1575,Z1575⟩,⟨Z2575,(R (R Z6973 u24 24) u30 30),Z2575,Z2575⟩⟩,⟨⟨Z194,(R Z4103 u112 112),(R Z7641 u24 24),Z194⟩,⟨Z1021,Z5006,Z1021,Z1021⟩,⟨(R (R Z1885 u99 99) u108 108),(R Z5688 u112 112),(R (R Z1885 u99 99) u108 108),(R (R Z1885 u99 99) u108 108)⟩,⟨(R u56 Z2846 56),(R Z7140 u30 30),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4276 u96 96),(R Z7778 u30 30),(R Z350 u87 87)⟩,⟨(R u23 Z1164 23),(R Z5130 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2050,Z6725,Z2050,Z2050⟩,⟨Z3327,(R Z7301 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z500,(R Z4673 u112 112),Z500,Z500⟩,⟨Z1360,(R Z5253 u112 112),Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R Z6845 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3540,(R Z7379 u16 16),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R Z7526 u92 92),(R u65 Z71 65)⟩,⟨Z904,(R Z4912 u78 78),Z904,Z904⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5486 u126 126),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u124 Z2668 124),(R Z7003 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z249,(R (R Z4150 u78 78) u96 96),(R Z7661 u24 24),Z249⟩,⟨(R u23 Z1046 23),Z5036,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1943,(R Z5738 u112 112),Z1943,Z1943⟩,⟨Z2963,(R Z7181 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z385,Z4469,Z385,Z385⟩,⟨Z1257,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1257,Z1257⟩,⟨(R u56 Z2068 56),(R Z6765 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3394,(R (R Z7320 u16 16) u24 24),Z3394,Z3394⟩⟩,⟨⟨(R u107 (R u75 Z558 75) 107),(R Z4751 u78 78),(R u107 (R u75 Z558 75) 107),(R u107 (R u75 Z558 75) 107)⟩,⟨Z1414,Z5279,Z1414,Z1414⟩,⟨(R u45 Z2339 45),Z6878,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3594,Z7408,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z156,Z3879,(R (R Z7568 u24 24) u92 92),Z156⟩,⟨Z933,(R Z4932 u112 112),Z933,Z933⟩,⟨Z1772,(R Z5606 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2720 113),(R (R Z7058 u16 16) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z277,(R (R Z4182 u78 78) u126 126),(R Z7699 u30 30),Z277⟩,⟨Z1114,(R (R Z5071 u78 78) u126 126),Z1114,Z1114⟩,⟨Z1980,(R (R Z5777 u96 96) u126 126),Z1980,Z1980⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7227 u24 24),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z401,(R Z4516 u96 96),Z401,Z401⟩,⟨Z1304,(R (R (R Z5185 u78 78) u112 112) u126 126),Z1304,Z1304⟩,⟨Z2177,Z6785,Z2177,Z2177⟩,⟨Z3439,(R (R Z7337 u16 16) u24 24),Z3439,Z3439⟩⟩,⟨⟨(R u45 Z622 45),Z4772,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1487 u30 30),(R Z5317 u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2509 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,(R Z7432 u24 24),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R Z7456 u30 30),(R u65 Z26 65)⟩,⟨(R (R Z746 u11 11) u16 16),(R Z4839 u96 96),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨Z1515,(R Z5368 u112 112),Z1515,Z1515⟩,⟨(R u49 Z2531 49),(R Z6950 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z181,Z4076,(R Z7602 u30 30),Z181⟩,⟨Z997,(R Z4989 u126 126),Z997,Z997⟩,⟨Z1853,(R Z5665 u96 96),Z1853,Z1853⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7111 u24 24),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4233 u112 112),(R Z7755 u92 92),(R u23 Z320 23)⟩,⟨Z1140,(R Z5115 u78 78),Z1140,Z1140⟩,⟨Z2020,(R Z6269 u16 16),Z2020,Z2020⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7263 u30 30),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z472,(R (R Z4582 u96 96) u126 126),Z472,Z472⟩,⟨Z1342,Z5238,Z1342,Z1342⟩,⟨(R u43 Z2247 43),(R Z6821 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3500,(R (R Z7362 u16 16) u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R (R Z7503 u24 24) u30 30),(R u1 Z43 1)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z4878 u112 112),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u23 Z1583 23),Z5448,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2602 113),(R Z6978 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4124 u78 78),(R (R Z7647 u24 24) u92 92),(R u1 Z206 1)⟩,⟨Z1028,(R Z5014 u96 96),Z1028,Z1028⟩,⟨Z1890,(R (R Z5700 u112 112) u126 126),Z1890,Z1890⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7160,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z354,Z4340,(R Z7784 u30 30),Z354⟩,⟨(R u23 Z1168 23),(R (R Z5136 u78 78) u126 126),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u56 Z2055 56),(R Z6732 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3351,(R Z7305 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4701 u112 112) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1365,Z5260,Z1365,Z1365⟩,⟨(R u109 Z2327 109),(R Z6850 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3560,(R Z7385 u16 16),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R Z7531 u30 30),(R u1 Z91 1)⟩,⟨Z908,(R (R Z4916 u78 78) u112 112),Z908,Z908⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5587,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2677 u120 120),Z7010,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z261,(R Z4158 u78 78),(R Z7670 u24 24),Z261⟩,⟨Z1076,(R (R Z5049 u112 112) u126 126),Z1076,Z1076⟩,⟨Z1959,(R Z5754 u96 96),Z1959,Z1959⟩,⟨(R Z2969 u60 60),(R Z7186 u16 16),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z389,(R Z4474 u96 96),Z389,Z389⟩,⟨Z1276,(R Z5159 u78 78),Z1276,Z1276⟩,⟨Z2082,(R (R Z6769 u16 16) u92 92),Z2082,Z2082⟩,⟨Z3403,(R Z7324 u16 16),Z3403,Z3403⟩⟩,⟨⟨Z580,(R Z4756 u78 78),Z580,Z580⟩,⟨Z1419,Z5286,Z1419,Z1419⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6892 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3614,(R Z7413 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z161,(R Z3978 u78 78),(R Z7574 u24 24),Z161⟩,⟨(R u23 Z943 23),(R Z4942 u96 96),(R u23 Z943 23),(R u23 Z943 23)⟩,⟨Z1777,(R Z5611 u96 96),Z1777,Z1777⟩,⟨Z2734,(R Z7062 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z289,Z4204,(R Z7703 u30 30),Z289⟩,⟨Z1123,(R (R Z5078 u78 78) u96 96),Z1123,Z1123⟩,⟨Z1984,Z5796,Z1984,Z1984⟩,⟨(R u45 Z3113 45),(R Z7234 u24 24),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z406,Z4532,Z406,Z406⟩,⟨Z1309,Z5197,Z1309,Z1309⟩,⟨Z2199,Z6790,Z2199,Z2199⟩,⟨Z3455,(R (R Z7341 u16 16) u24 24),Z3455,Z3455⟩⟩,⟨⟨(R u45 Z631 45),Z4776,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1491 u30 30),Z5321,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2513 113),(R Z6926 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3660,Z7437,Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7442,(R u1 Z4 1)⟩,⟨(R u109 Z659 109),Z4784,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1496,(R Z5342 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2518 113),Z6935,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z166,Z4008,(R (R Z7588 u30 30) u92 92),Z166⟩,⟨Z971,Z4954,Z971,Z971⟩,⟨Z1782,(R Z5638 u112 112),Z1782,Z1782⟩,⟨(R u56 Z2748 56),(R Z7073 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4213 u96 96),(R (R Z7733 u30 30) u92 92),(R Z297 u78 78)⟩,⟨Z1128,(R (R Z5083 u78 78) u112 112),Z1128,Z1128⟩,⟨Z1989,(R Z5818 u112 112),Z1989,Z1989⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7244,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4558 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,(R Z5203 u112 112),Z1317,Z1317⟩,⟨(R (R Z2204 u105 105) u108 108),Z6798,(R (R Z2204 u105 105) u108 108),(R (R Z2204 u105 105) u108 108)⟩,⟨Z3463,(R Z7348 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7464,(R u65 Z31 65)⟩,⟨(R u75 Z751 75),(R Z4849 u96 96),(R u75 Z751 75),(R u75 Z751 75)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z5377 u96 96) u112 112),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2552 113),(R Z6961 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z187,(R Z4084 u96 96),Z7624,Z187⟩,⟨Z1005,Z4995,Z1005,Z1005⟩,⟨Z1862,Z5674,Z1862,Z1862⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7119 u30 30),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z333,(R Z4248 u126 126),(R Z7770 u30 30),Z333⟩,⟨Z1145,(R Z5120 u78 78),Z1145,Z1145⟩,⟨Z2038,(R Z6715 u16 16),Z2038,Z2038⟩,⟨Z3319,(R Z7294 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z478,(R Z4603 u112 112),Z478,Z478⟩,⟨Z1353,(R Z5245 u126 126),Z1353,Z1353⟩,⟨(R u45 Z2301 45),Z6833,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3514,(R (R Z7367 u16 16) u30 30),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R Z7509 u24 24),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 Z1614 127),(R Z5465 u96 96),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u56 Z2634 56),(R Z6993 u92 92),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4138 u78 78),(R (R Z7653 u24 24) u30 30),(R u65 Z231 65)⟩,⟨Z1038,Z5022,Z1038,Z1038⟩,⟨(R u109 Z1918 109),(R (R Z5712 u96 96) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2924 113),(R Z7174 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4431 u96 96),(R Z7791 u30 30),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z5142 u78 78),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2060,Z6743,Z2060,Z2060⟩,⟨Z3372,(R (R Z7311 u16 16) u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u107 (R u75 Z545 75) 107),Z4738,(R u107 (R u75 Z545 75) 107),(R u107 (R u75 Z545 75) 107)⟩,⟨(R Z1384 u11 11),(R Z5269 u96 96),(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R u45 Z2332 45),Z6858,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3575,(R Z7399 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3868,Z7541,(R u75 (R u65 Z125 65) 75)⟩,⟨Z924,Z4925,Z924,Z924⟩,⟨Z1754,Z5592,Z1754,Z1754⟩,⟨(R u49 Z2694 49),Z7028,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z268,(R Z4166 u78 78),(R Z7679 u24 24),Z268⟩,⟨(R Z1091 u87 87),(R Z5062 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1969,(R Z5762 u96 96),Z1969,Z1969⟩,⟨(R u124 Z2976 124),Z7196,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z394,Z4492,Z394,Z394⟩,⟨Z1287,(R (R Z5167 u78 78) u112 112),Z1287,Z1287⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z6775 u16 16),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z3418,(R Z7329 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R (R Z590 u11 11) u16 16),(R Z4761 u78 78),(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,⟨Z1430,(R Z5296 u126 126),Z1430,Z1430⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6905 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3619,(R (R Z7424 u24 24) u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7448 u92 92),(R u65 Z19 65)⟩,⟨(R Z665 u78 78),(R Z4808 u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1504,Z5355,Z1504,Z1504⟩,⟨(R u49 Z2524 49),Z6939,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z174,(R Z4029 u112 112),(R Z7593 u92 92),Z174⟩,⟨(R Z985 u87 87),Z4979,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1802 43),Z5655,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2759,Z7090,Z2759,Z2759⟩⟩,⟨⟨(R u23 Z303 23),Z4218,(R (R Z7738 u30 30) u92 92),(R u23 Z303 23)⟩,⟨Z1133,(R (R Z5092 u78 78) u96 96),Z1133,Z1133⟩,⟨Z1993,(R Z5838 u112 112),Z1993,Z1993⟩,⟨(R Z3179 u64 64),(R Z7251 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z460,(R Z4565 u96 96),Z460,Z460⟩,⟨Z1327,(R Z5212 u96 96),Z1327,Z1327⟩,⟨(R u43 Z2213 43),(R Z6806 u24 24),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3488,(R (R Z7354 u16 16) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,Z7484,(R u1 Z36 1)⟩,⟨(R u75 Z756 75),(R Z4861 u96 96),(R u75 Z756 75),(R u75 Z756 75)⟩,⟨Z1572,(R Z5406 u126 126),Z1572,Z1572⟩,⟨(R u113 Z2556 113),Z6966,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z191,Z4100,(R Z7638 u24 24),Z191⟩,⟨Z1016,(R Z5002 u96 96),Z1016,Z1016⟩,⟨Z1879,(R Z5682 u112 112),Z1879,Z1879⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7137 u30 30),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4273 u96 96),(R Z7774 u30 30),(R Z347 u87 87)⟩,⟨(R u23 Z1160 23),(R Z5127 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R (R Z2047 u99 99) u111 111),(R Z6721 u92 92),(R (R Z2047 u99 99) u111 111),(R (R Z2047 u99 99) u111 111)⟩,⟨Z3324,(R (R Z7298 u16 16) u30 30),Z3324,Z3324⟩⟩,⟨⟨Z489,Z4652,Z489,Z489⟩,⟨(R Z1357 u92 92),Z5250,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2311 45),(R Z6842 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3528,(R Z7373 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R (R Z7522 u30 30) u92 92),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R Z5471 u96 96) u126 126),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R Z2652 u60 60),(R Z6999 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4146 u78 78),(R (R Z7657 u24 24) u30 30),(R u65 Z239 65)⟩,⟨Z1042,Z5030,Z1042,Z1042⟩,⟨(R u109 Z1931 109),(R Z5727 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2946,(R (R Z7178 u16 16) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z382,(R Z4451 u112 112),Z382,Z382⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R Z5149 u78 78) u96 96),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u56 Z2065 56),(R Z6754 u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3380,(R Z7316 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R u107 (R u75 Z554 75) 107),Z4743,(R u107 (R u75 Z554 75) 107),(R u107 (R u75 Z554 75) 107)⟩,⟨(R u75 Z1400 75),(R (R Z5275 u96 96) u126 126),(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u45 Z2336 45),Z6871,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3585,Z7403,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z148,Z3876,Z7557,Z148⟩,⟨Z930,Z4929,Z930,Z930⟩,⟨Z1769,Z5600,Z1769,Z1769⟩,⟨(R u113 Z2714 113),(R Z7054 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z272,(R (R Z4170 u78 78) u112 112),(R Z7693 u92 92),Z272⟩,⟨Z1101,(R Z5066 u78 78),Z1101,Z1101⟩,⟨Z1975,(R (R Z5769 u96 96) u112 112),Z1975,Z1975⟩,⟨(R u124 Z2988 124),Z7211,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z398,(R Z4513 u96 96),Z398,Z398⟩,⟨Z1299,(R (R Z5176 u78 78) u126 126),Z1299,Z1299⟩,⟨Z2171,Z6782,Z2171,Z2171⟩,⟨Z3434,(R (R (R Z7334 u16 16) u24 24) u30 30),Z3434,Z3434⟩⟩,⟨⟨Z602,Z4768,Z602,Z602⟩,⟨(R Z1439 u60 60),Z5314,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u113 Z2506 113),(R Z6919 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,(R Z7429 u24 24),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7453 u30 30),(R u65 Z23 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4833 u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1510,(R Z5363 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2528 49),Z6944,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,(R Z4052 u78 78),(R Z7599 u30 30),Z178⟩,⟨Z991,Z4983,Z991,Z991⟩,⟨Z1847,(R Z5661 u126 126),Z1847,Z1847⟩,⟨(R (R Z2782 u120 120) u126 126),Z7102,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u23 Z310 23),Z4228,(R Z7746 u92 92),(R u23 Z310 23)⟩,⟨Z1137,(R Z5096 u78 78),Z1137,Z1137⟩,⟨Z2006,(R Z6237 u16 16),Z2006,Z2006⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7259 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z469,(R (R Z4570 u96 96) u112 112),Z469,Z469⟩,⟨Z1339,Z5235,Z1339,Z1339⟩,⟨(R u43 Z2243 43),Z6815,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3495,(R (R Z7358 u16 16) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R Z7492 u30 30),(R u1 Z40 1)⟩,⟨(R Z774 u111 111),Z4868,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u23 Z1577 23),Z5443,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2576 49),(R Z6975 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4104 u112 112),(R (R (R Z7643 u24 24) u30 30) u92 92),(R u1 Z195 1)⟩,⟨Z1022,(R Z5007 u112 112),Z1022,Z1022⟩,⟨(R (R Z1887 u99 99) u108 108),(R Z5691 u126 126),(R (R Z1887 u99 99) u108 108),(R (R Z1887 u99 99) u108 108)⟩,⟨(R u56 Z2852 56),(R Z7141 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z351 u87 87),Z4292,(R Z7779 u30 30),(R Z351 u87 87)⟩,⟨(R u23 Z1165 23),(R Z5131 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2051,Z6726,Z2051,Z2051⟩,⟨Z3328,(R Z7302 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z501,(R Z4675 u112 112),Z501,Z501⟩,⟨Z1361,(R Z5256 u126 126),Z1361,Z1361⟩,⟨(R u109 Z2317 109),(R Z6846 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3553,(R Z7381 u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z87,Z3842,(R Z7527 u92 92),Z87⟩,⟨Z905,(R Z4913 u78 78),Z905,Z905⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5494 u112 112),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u124 Z2669 124),(R Z7004 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z251,(R (R Z4151 u78 78) u96 96),(R Z7662 u24 24),Z251⟩,⟨(R u23 Z1056 23),(R Z5037 u112 112),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1953,(R Z5741 u126 126),Z1953,Z1953⟩,⟨Z2964,(R Z7182 u16 16),Z2964,Z2964⟩⟩,⟨⟨Z386,Z4470,Z386,Z386⟩,⟨Z1258,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1258,Z1258⟩,⟨(R u56 Z2069 56),(R Z6766 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3395,(R Z7321 u16 16),Z3395,Z3395⟩⟩,⟨⟨(R u75 Z559 75),(R Z4752 u78 78),(R u75 Z559 75),(R u75 Z559 75)⟩,⟨Z1415,(R Z5280 u112 112),Z1415,Z1415⟩,⟨(R u109 Z2360 109),Z6887,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3595,Z7409,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z158,Z3881,(R (R Z7569 u24 24) u30 30),Z158⟩,⟨Z934,(R Z4935 u126 126),Z934,Z934⟩,⟨Z1774,(R Z5608 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2725 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z283,(R (R Z4184 u78 78) u126 126),(R Z7700 u30 30),Z283⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z5073 u78 78),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1981,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1981,Z1981⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R (R Z7228 u24 24) u92 92),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨Z402,Z4520,Z402,Z402⟩,⟨Z1305,Z5193,Z1305,Z1305⟩,⟨Z2178,Z6786,Z2178,Z2178⟩,⟨Z3451,(R (R Z7338 u16 16) u24 24),Z3451,Z3451⟩⟩,⟨⟨(R u45 Z625 45),Z4773,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1488 u30 30),Z5318,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2510 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3654,(R Z7434 u92 92),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R Z7457 u30 30),(R u65 Z27 65)⟩,⟨(R (R Z747 u11 11) u16 16),Z4841,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1516,(R Z5373 u96 96),Z1516,Z1516⟩,⟨(R u49 Z2532 49),Z6953,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z183,Z4080,(R Z7603 u30 30),Z183⟩,⟨Z998,Z4991,Z998,Z998⟩,⟨Z1856,(R Z5666 u96 96),Z1856,Z1856⟩,⟨Z2787,(R Z7112 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z322,(R Z4234 u112 112),(R Z7757 u92 92),Z322⟩,⟨Z1141,(R Z5116 u78 78),Z1141,Z1141⟩,⟨Z2021,Z6371,Z2021,Z2021⟩,⟨(R u127 Z3252 127),Z7266,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z474,(R (R Z4583 u96 96) u126 126),Z474,Z474⟩,⟨Z1343,Z5239,Z1343,Z1343⟩,⟨(R u43 Z2249 43),(R Z6823 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3505,(R (R Z7363 u16 16) u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R Z7504 u24 24),(R u1 Z44 1)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4884 u112 112),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1584,(R Z5449 u112 112),Z1584,Z1584⟩,⟨(R u113 Z2605 113),(R Z6979 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4126 u78 78),(R (R Z7648 u24 24) u92 92),(R u65 Z221 65)⟩,⟨Z1031,(R Z5015 u96 96),Z1031,Z1031⟩,⟨(R u45 Z1892 45),(R Z5708 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7163,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z357,(R Z4364 u126 126),(R Z7785 u30 30),Z357⟩,⟨(R (R u23 Z1171 23) u24 24),(R (R Z5138 u78 78) u96 96),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z2056,Z6734,Z2056,Z2056⟩,⟨Z3352,(R Z7307 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4703 u112 112) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1367,Z5262,Z1367,Z1367⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R Z6851 u30 30),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,⟨Z3563,(R Z7386 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3849,(R Z7532 u30 30),(R u1 Z100 1)⟩,⟨Z920,(R (R Z4919 u78 78) u126 126),Z920,Z920⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5588 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2681,Z7011,Z2681,Z2681⟩⟩,⟨⟨Z262,(R Z4160 u78 78),(R Z7673 u24 24),Z262⟩,⟨Z1077,(R Z5057 u78 78),Z1077,Z1077⟩,⟨Z1962,(R Z5755 u96 96),Z1962,Z1962⟩,⟨(R Z2970 u60 60),(R Z7190 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z390,(R Z4476 u96 96),Z390,Z390⟩,⟨Z1278,(R (R Z5160 u78 78) u112 112),Z1278,Z1278⟩,⟨Z2088,(R (R Z6770 u16 16) u30 30),Z2088,Z2088⟩,⟨Z3410,(R Z7325 u16 16),Z3410,Z3410⟩⟩,⟨⟨(R (R Z586 u11 11) u16 16),(R Z4757 u78 78),(R (R Z586 u11 11) u16 16),(R (R Z586 u11 11) u16 16)⟩,⟨Z1421,(R Z5287 u112 112),Z1421,Z1421⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6896,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3615,(R Z7414 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z162,(R Z3980 u78 78),(R Z7575 u24 24),Z162⟩,⟨(R u23 Z953 23),Z4943,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1778,(R (R Z5612 u96 96) u112 112),Z1778,Z1778⟩,⟨(R u56 Z2736 56),(R Z7065 u16 16),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z292,Z4206,Z7710,Z292⟩,⟨Z1124,(R Z5079 u78 78),Z1124,Z1124⟩,⟨Z1985,(R Z5797 u112 112),Z1985,Z1985⟩,⟨(R u45 Z3115 45),(R Z7235 u24 24),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4536 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1310,(R Z5198 u96 96),Z1310,Z1310⟩,⟨Z2200,Z6793,Z2200,Z2200⟩,⟨Z3456,(R (R Z7343 u16 16) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u45 Z633 45),Z4777,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1492,(R Z5322 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2514 113),(R Z6927 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3665,Z7438,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R (R Z7444 u30 30) u92 92),(R u1 Z5 1)⟩,⟨(R u109 Z660 109),(R Z4789 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1497,(R Z5347 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2521 113),(R Z6936 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z167,(R Z4010 u96 96),(R Z7590 u92 92),Z167⟩,⟨Z972,(R Z4956 u96 96),Z972,Z972⟩,⟨(R u43 Z1789 43),(R (R Z5645 u112 112) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2749 56),Z7079,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4214 u96 96),(R (R Z7735 u30 30) u92 92),(R Z298 u78 78)⟩,⟨Z1130,(R (R Z5086 u78 78) u126 126),Z1130,Z1130⟩,⟨Z1990,(R Z5823 u112 112),Z1990,Z1990⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7246,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R Z4560 u96 96),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1321,(R Z5206 u126 126),Z1321,Z1321⟩,⟨(R (R Z2205 u105 105) u108 108),Z6800,(R (R Z2205 u105 105) u108 108),(R (R Z2205 u105 105) u108 108)⟩,⟨Z3464,(R Z7349 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7474,(R u65 Z32 65)⟩,⟨Z752,(R Z4854 u112 112),Z752,Z752⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z5380 u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2553 113),(R Z6962 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z188,Z4088,Z7627,Z188⟩,⟨Z1009,Z4996,Z1009,Z1009⟩,⟨Z1863,(R Z5675 u112 112),Z1863,Z1863⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7126,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z335,Z4254,(R Z7771 u30 30),Z335⟩,⟨Z1146,(R Z5121 u78 78),Z1146,Z1146⟩,⟨(R (R Z2043 u99 99) u111 111),Z6717,(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,⟨Z3320,(R (R Z7295 u16 16) u24 24),Z3320,Z3320⟩⟩,⟨⟨Z483,(R Z4629 u112 112),Z483,Z483⟩,⟨(R Z1354 u92 92),Z5247,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2307 45),Z6837,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3515,(R (R Z7368 u16 16) u30 30),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R Z7512 u92 92),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 Z1617 127),(R Z5466 u96 96),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u56 Z2635 56),(R Z6994 u92 92),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4140 u78 78),(R (R Z7654 u24 24) u30 30),(R u65 Z232 65)⟩,⟨(R Z1039 u92 92),Z5023,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1924 109),(R (R Z5715 u96 96) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2928 113),(R Z7175 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4432 u96 96),(R Z7792 u30 30),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R Z5143 u78 78) u112 112),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨(R u56 Z2061 56),Z6744,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3373,(R Z7313 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u107 (R u75 Z547 75) 107),Z4739,(R u107 (R u75 Z547 75) 107),(R u107 (R u75 Z547 75) 107)⟩,⟨(R Z1385 u11 11),(R Z5270 u96 96),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u45 Z2333 45),Z6863,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3581,Z7400,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,Z7552,(R u65 Z126 65)⟩,⟨Z926,Z4926,Z926,Z926⟩,⟨Z1755,(R Z5593 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2708 113),Z7031,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z269,(R Z4167 u78 78),(R Z7682 u24 24),Z269⟩,⟨Z1093,(R (R Z5063 u78 78) u96 96),Z1093,Z1093⟩,⟨Z1970,(R (R Z5763 u96 96) u112 112),Z1970,Z1970⟩,⟨Z2982,Z7200,Z2982,Z2982⟩⟩,⟨⟨Z395,(R Z4493 u112 112),Z395,Z395⟩,⟨Z1290,(R (R Z5170 u78 78) u126 126),Z1290,Z1290⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6777 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3420,(R Z7330 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R u75 Z592 75),(R Z4762 u78 78),(R u75 Z592 75),(R u75 Z592 75)⟩,⟨Z1434,(R Z5298 u112 112),Z1434,Z1434⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6908 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3620,(R (R Z7425 u24 24) u30 30),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R Z7449 u92 92),(R u65 Z20 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4811 u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1506,Z5357,Z1506,Z1506⟩,⟨(R u49 Z2525 49),Z6940,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z175,(R Z4031 u112 112),(R Z7595 u92 92),Z175⟩,⟨Z986,Z4980,Z986,Z986⟩,⟨(R u43 Z1804 43),Z5656,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2770,(R Z7097 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u23 Z306 23),Z4220,(R (R Z7739 u30 30) u92 92),(R u23 Z306 23)⟩,⟨Z1134,(R Z5093 u78 78),Z1134,Z1134⟩,⟨Z1994,(R Z5841 u126 126),Z1994,Z1994⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7253 u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z463,(R Z4566 u96 96),Z463,Z463⟩,⟨(R Z1330 u30 30),Z5216,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2216 43),(R Z6808 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3489,(R (R Z7355 u16 16) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z7486,(R u1 Z37 1)⟩,⟨Z758,(R Z4862 u96 96),Z758,Z758⟩,⟨Z1573,(R (R Z5410 u112 112) u126 126),Z1573,Z1573⟩,⟨(R u113 Z2557 113),Z6968,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z192,(R Z4101 u112 112),(R Z7639 u24 24),Z192⟩,⟨Z1018,Z5003,Z1018,Z1018⟩,⟨Z1882,(R Z5685 u126 126),Z1882,Z1882⟩,⟨(R u56 Z2841 56),(R Z7138 u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z348,(R Z4274 u96 96),(R Z7776 u30 30),Z348⟩,⟨(R u23 Z1161 23),(R (R Z5128 u78 78) u96 96),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R (R Z2048 u99 99) u111 111),(R Z6722 u30 30),(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,⟨Z3325,(R Z7299 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z495,(R Z4656 u112 112),Z495,Z495⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨(R u45 Z2312 45),(R Z6843 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3531,(R Z7377 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R Z7523 u92 92),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4910 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5479 u126 126),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u124 Z2662 124),(R Z7001 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z244,(R Z4148 u78 78),(R (R Z7658 u24 24) u30 30),Z244⟩,⟨(R u23 Z1044 23),(R Z5031 u112 112),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u109 Z1936 109),(R Z5730 u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2952,(R (R Z7179 u16 16) u30 30),Z2952,Z2952⟩⟩,⟨⟨Z383,(R Z4452 u112 112),Z383,Z383⟩,⟨Z1254,(R (R Z5150 u78 78) u96 96),Z1254,Z1254⟩,⟨(R u56 Z2066 56),Z6758,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3382,(R Z7317 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u107 (R u75 Z556 75) 107),Z4745,(R u107 (R u75 Z556 75) 107),(R u107 (R u75 Z556 75) 107)⟩,⟨(R u75 Z1403 75),Z5277,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u45 Z2337 45),Z6872,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3589,Z7405,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z149,Z3877,Z7558,Z149⟩,⟨Z931,Z4930,Z931,Z931⟩,⟨Z1770,Z5601,Z1770,Z1770⟩,⟨(R u113 Z2718 113),(R Z7055 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z273,(R (R Z4171 u78 78) u112 112),(R Z7695 u92 92),Z273⟩,⟨Z1102,(R Z5067 u78 78),Z1102,Z1102⟩,⟨Z1976,(R (R Z5772 u96 96) u126 126),Z1976,Z1976⟩,⟨(R Z2997 u126 126),(R Z7217 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z399,(R Z4514 u96 96),Z399,Z399⟩,⟨Z1301,(R (R Z5178 u78 78) u112 112),Z1301,Z1301⟩,⟨Z2175,(R Z6783 u92 92),Z2175,Z2175⟩,⟨Z3436,(R (R Z7335 u16 16) u24 24),Z3436,Z3436⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4769,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1466,Z5315,Z1466,Z1466⟩,⟨(R u113 Z2507 113),(R (R Z6920 u16 16) u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3637,(R Z7430 u24 24),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R Z7454 u30 30),(R u65 Z24 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4836 u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1513,Z5365,Z1513,Z1513⟩,⟨(R u49 Z2529 49),(R Z6947 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z179,Z4054,(R Z7600 u30 30),Z179⟩,⟨Z992,Z4985,Z992,Z992⟩,⟨Z1849,(R Z5663 u96 96),Z1849,Z1849⟩,⟨(R Z2783 u120 120),Z7104,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z318,Z4230,(R Z7750 u92 92),Z318⟩,⟨Z1138,(R (R Z5097 u78 78) u112 112),Z1138,Z1138⟩,⟨Z2017,(R (R Z6247 u16 16) u24 24),Z2017,Z2017⟩,⟨(R u128 (R u127 Z3239 127) 128),(R Z7260 u30 30),(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨Z470,(R (R Z4572 u96 96) u112 112),Z470,Z470⟩,⟨Z1340,Z5236,Z1340,Z1340⟩,⟨(R u43 Z2244 43),(R (R Z6819 u24 24) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3496,(R (R Z7359 u16 16) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,(R Z7501 u24 24),(R u1 Z41 1)⟩,⟨Z808,(R Z4871 u112 112),Z808,Z808⟩,⟨Z1578,(R Z5444 u96 96),Z1578,Z1578⟩,⟨(R u49 Z2579 49),(R Z6976 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4116 u126 126),(R (R Z7644 u24 24) u92 92),(R u1 Z200 1)⟩,⟨Z1025,(R Z5012 u96 96),Z1025,Z1025⟩,⟨(R (R Z1888 u99 99) u108 108),(R Z5693 u112 112),(R (R Z1888 u99 99) u108 108),(R (R Z1888 u99 99) u108 108)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7142 u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4330 u96 96),(R Z7782 u30 30),(R Z352 u87 87)⟩,⟨(R u23 Z1166 23),(R Z5132 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u56 Z2052 56),Z6727,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3337,(R Z7303 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z505,(R Z4676 u112 112),Z505,Z505⟩,⟨Z1362,(R Z5258 u96 96),Z1362,Z1362⟩,⟨(R u109 Z2325 109),(R Z6848 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3555,(R Z7383 u16 16),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3843,(R Z7528 u92 92),Z88⟩,⟨Z906,(R Z4914 u78 78),Z906,Z906⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5497 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2670,(R Z7005 u30 30),Z2670,Z2670⟩⟩,⟨⟨Z256,(R (R Z4152 u78 78) u96 96),(R Z7663 u24 24),Z256⟩,⟨(R u23 Z1057 23),(R Z5042 u112 112),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1955,(R (R Z5745 u112 112) u126 126),Z1955,Z1955⟩,⟨Z2965,(R Z7183 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z387,Z4471,Z387,Z387⟩,⟨Z1267,(R Z5157 u78 78),Z1267,Z1267⟩,⟨Z2076,(R (R Z6767 u16 16) u24 24),Z2076,Z2076⟩,⟨Z3397,(R (R Z7322 u16 16) u92 92),Z3397,Z3397⟩⟩,⟨⟨Z565,(R Z4753 u78 78),Z565,Z565⟩,⟨Z1416,(R Z5283 u126 126),Z1416,Z1416⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z6888,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3596,(R Z7411 u24 24),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z159,Z3930,(R Z7570 u24 24),Z159⟩,⟨Z936,Z4937,Z936,Z936⟩,⟨Z1775,(R Z5609 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2726 113),(R Z7060 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z285,Z4190,(R Z7701 u30 30),Z285⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5076 u78 78),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1982,Z5789,Z1982,Z1982⟩,⟨Z3105,(R (R Z7229 u24 24) u30 30),Z3105,Z3105⟩⟩,⟨⟨Z403,Z4524,Z403,Z403⟩,⟨Z1306,Z5195,Z1306,Z1306⟩,⟨Z2180,Z6787,Z2180,Z2180⟩,⟨Z3452,(R (R Z7339 u16 16) u24 24),Z3452,Z3452⟩⟩,⟨⟨(R u45 Z627 45),(R Z4774 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1489 u30 30),Z5319,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2511 113),(R Z6924 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3656,(R Z7435 u30 30),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7458 u30 30),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z4843,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1517,(R Z5374 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2549 113),Z6954,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z184,(R Z4081 u96 96),Z7608,Z184⟩,⟨Z999,(R Z4992 u96 96),Z999,Z999⟩,⟨Z1858,(R (R Z5667 u96 96) u112 112),Z1858,Z1858⟩,⟨(R u56 Z2790 56),(R Z7113 u24 24),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z328,(R Z4235 u112 112),(R Z7759 u92 92),Z328⟩,⟨Z1142,(R (R Z5117 u78 78) u96 96),Z1142,Z1142⟩,⟨Z2025,Z6391,Z2025,Z2025⟩,⟨(R u127 (R (R Z3263 u111 111) u123 123) 127),Z7281,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩,⟨⟨Z475,(R (R Z4584 u96 96) u126 126),Z475,Z475⟩,⟨Z1350,Z5240,Z1350,Z1350⟩,⟨(R u43 Z2251 43),(R Z6824 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3508,(R (R Z7364 u16 16) u30 30),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R Z7506 u24 24),(R u1 Z45 1)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z4889 u112 112),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u23 Z1586 23),(R Z5452 u126 126),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2614 113),(R Z6982 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4128 u78 78),(R (R Z7649 u24 24) u92 92),(R u65 Z225 65)⟩,⟨Z1034,(R (R Z5016 u96 96) u112 112),Z1034,Z1034⟩,⟨(R u45 Z1904 45),(R Z5709 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7164,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z360,Z4424,(R Z7787 u30 30),Z360⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5139 u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u56 Z2057 56),Z6735,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z3355,(R (R Z7308 u16 16) u24 24),Z3355,Z3355⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4704 u112 112) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1371,(R Z5263 u112 112),Z1371,Z1371⟩,⟨Z2329,(R Z6852 u30 30),Z2329,Z2329⟩,⟨Z3564,(R Z7388 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R Z7533 u30 30),(R u65 Z115 65)⟩,⟨Z921,Z4921,Z921,Z921⟩,⟨Z1731,Z5589,Z1731,Z1731⟩,⟨(R u49 Z2687 49),Z7012,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z263,(R Z4162 u78 78),(R Z7674 u24 24),Z263⟩,⟨Z1078,(R Z5058 u78 78),Z1078,Z1078⟩,⟨Z1964,(R (R Z5756 u96 96) u112 112),Z1964,Z1964⟩,⟨Z2971,Z7191,Z2971,Z2971⟩⟩,⟨⟨Z391,Z4480,Z391,Z391⟩,⟨Z1281,(R (R Z5163 u78 78) u126 126),Z1281,Z1281⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z6772 u16 16),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3412,(R Z7326 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R (R Z587 u11 11) u16 16),(R (R Z4758 u78 78) u96 96),(R (R Z587 u11 11) u16 16),(R (R Z587 u11 11) u16 16)⟩,⟨Z1424,(R Z5290 u126 126),Z1424,Z1424⟩,⟨(R Z2456 u64 64),Z6897,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3616,Z7415,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z163,Z3982,(R Z7578 u92 92),Z163⟩,⟨(R u23 Z954 23),Z4945,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1779,(R (R Z5615 u96 96) u126 126),Z1779,Z1779⟩,⟨(R u56 Z2737 56),(R Z7066 u16 16),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4208,Z7721,(R Z294 u78 78)⟩,⟨Z1125,(R Z5080 u78 78),Z1125,Z1125⟩,⟨Z1986,(R Z5802 u112 112),Z1986,Z1986⟩,⟨(R u45 Z3124 45),(R Z7236 u24 24),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z429 u11 11),(R Z4548 u126 126),(R Z429 u11 11),(R Z429 u11 11)⟩,⟨Z1311,Z5199,Z1311,Z1311⟩,⟨Z2201,(R Z6794 u24 24),Z2201,Z2201⟩,⟨Z3458,(R (R Z7344 u16 16) u30 30),Z3458,Z3458⟩⟩,⟨⟨(R u45 Z634 45),Z4778,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1493,(R Z5325 u126 126),Z1493,Z1493⟩,⟨(R u113 Z2515 113),(R Z6928 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3668,Z7439,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R Z7445 u92 92),(R u1 Z12 1)⟩,⟨(R u109 Z663 109),Z4801,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1498,Z5352,Z1498,Z1498⟩,⟨Z2522,(R Z6937 u30 30),Z2522,Z2522⟩⟩,⟨⟨Z172,(R Z4012 u96 96),(R Z7591 u92 92),Z172⟩,⟨(R Z983 u87 87),(R Z4961 u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1792 43),(R Z5653 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2750 56),(R Z7083 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4215 u96 96),(R (R Z7736 u30 30) u92 92),(R Z299 u78 78)⟩,⟨Z1131,(R Z5090 u78 78),Z1131,Z1131⟩,⟨Z1991,(R Z5826 u126 126),Z1991,Z1991⟩,⟨(R u109 Z3150 109),(R (R Z7248 u30 30) u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4562 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1322,Z5210,Z1322,Z1322⟩,⟨(R u43 Z2210 43),Z6801,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3465,(R Z7351 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z7475,(R u65 Z34 65)⟩,⟨Z753,(R Z4859 u96 96),Z753,Z753⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5398 u112 112),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2554 113),Z6963,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z189,Z4092,(R (R Z7633 u24 24) u92 92),Z189⟩,⟨(R Z1011 u24 24),(R Z4997 u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1875,(R Z5678 u126 126),Z1875,Z1875⟩,⟨(R u127 Z2827 127),(R (R Z7128 u30 30) u92 92),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z341,Z4256,(R Z7772 u30 30),Z341⟩,⟨Z1147,(R (R Z5122 u78 78) u112 112),Z1147,Z1147⟩,⟨(R (R Z2044 u99 99) u111 111),Z6718,(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,⟨Z3321,(R Z7296 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z484,(R Z4631 u112 112),Z484,Z484⟩,⟨(R Z1355 u92 92),(R Z5248 u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2309 45),(R (R Z6839 u30 30) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3517,(R Z7370 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R Z7513 u30 30),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4906 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5467 u96 96),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u56 Z2640 56),(R Z6996 u92 92),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4142 u78 78),(R (R Z7655 u24 24) u30 30),(R u65 Z233 65)⟩,⟨(R Z1040 u92 92),(R Z5024 u112 112),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1925 109),Z5718,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2937 113),(R (R Z7176 u16 16) u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z380,Z4444,Z7833,Z380⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R Z5146 u78 78) u126 126),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u56 Z2063 56),Z6745,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3375,(R Z7314 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u107 (R u75 Z548 75) 107),Z4740,(R u107 (R u75 Z548 75) 107),(R u107 (R u75 Z548 75) 107)⟩,⟨Z1397,(R Z5271 u96 96),Z1397,Z1397⟩,⟨(R u45 Z2334 45),Z6869,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3582,(R Z7401 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3874,Z7553,(R u75 (R u65 Z128 65) 75)⟩,⟨Z927,(R Z4927 u96 96),Z927,Z927⟩,⟨Z1756,(R Z5596 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2712 113),(R Z7037 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z270,(R Z4168 u78 78),(R (R Z7688 u30 30) u92 92),Z270⟩,⟨(R Z1094 u87 87),(R Z5064 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1972,(R (R Z5766 u96 96) u126 126),Z1972,Z1972⟩,⟨(R u124 Z2986 124),(R Z7205 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z396,(R Z4495 u112 112),Z396,Z396⟩,⟨Z1292,(R Z5172 u78 78),Z1292,Z1292⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6779,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3432,(R (R Z7332 u16 16) u24 24),Z3432,Z3432⟩⟩,⟨⟨(R u75 Z593 75),(R (R Z4763 u78 78) u112 112),(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R Z1435 u60 60),(R Z5301 u126 126),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u49 Z2496 49),(R Z6917 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3632,(R Z7426 u24 24),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R Z7450 u92 92),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),Z4826,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1507,(R Z5358 u112 112),Z1507,Z1507⟩,⟨(R u49 Z2526 49),Z6941,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z176,(R Z4032 u112 112),(R Z7597 u30 30),Z176⟩,⟨(R Z988 u87 87),(R Z4981 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1837,Z5657,Z1837,Z1837⟩,⟨Z2779,(R Z7098 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R u23 Z308 23),Z4222,(R Z7742 u92 92),(R u23 Z308 23)⟩,⟨Z1135,(R Z5094 u78 78),Z1135,Z1135⟩,⟨Z1995,(R (R Z5845 u112 112) u126 126),Z1995,Z1995⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7255 u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z465,(R Z4567 u96 96),Z465,Z465⟩,⟨(R Z1333 u30 30),(R Z5217 u112 112),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2222 43),(R Z6809 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3491,(R (R Z7356 u16 16) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7489 u24 24),(R u1 Z38 1)⟩,⟨(R u75 Z761 75),(R (R Z4863 u96 96) u112 112),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u23 Z1574 23),(R Z5433 u96 96),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2558 113),(R (R Z6972 u24 24) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z193,(R Z4102 u112 112),(R Z7640 u24 24),Z193⟩,⟨Z1019,Z5004,Z1019,Z1019⟩,⟨(R (R Z1884 u99 99) u108 108),Z5687,(R (R Z1884 u99 99) u108 108),(R (R Z1884 u99 99) u108 108)⟩,⟨(R u56 Z2843 56),(R Z7139 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4275 u96 96),(R Z7777 u30 30),(R Z349 u87 87)⟩,⟨(R u23 Z1162 23),(R Z5129 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2049,Z6724,Z2049,Z2049⟩,⟨Z3326,(R Z7300 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z499,(R Z4668 u126 126),Z499,Z499⟩,⟨(R Z1359 u92 92),Z5252,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6844 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3536,(R Z7378 u16 16),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7525 u92 92),(R u65 Z70 65)⟩,⟨Z883,(R (R Z4911 u78 78) u96 96),Z883,Z883⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5483 u112 112),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u124 Z2663 124),(R Z7002 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z247,(R (R Z4149 u78 78) u96 96),(R Z7660 u24 24),Z247⟩,⟨(R u23 Z1045 23),(R Z5034 u126 126),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1939,(R Z5733 u112 112),Z1939,Z1939⟩,⟨Z2953,(R Z7180 u16 16),Z2953,Z2953⟩⟩,⟨⟨Z384,(R Z4464 u126 126),Z384,Z384⟩,⟨Z1255,(R (R Z5151 u78 78) u96 96),Z1255,Z1255⟩,⟨Z2067,(R Z6764 u16 16),Z2067,Z2067⟩,⟨Z3392,(R Z7318 u16 16),Z3392,Z3392⟩⟩,⟨⟨(R u107 (R u75 Z557 75) 107),(R Z4746 u112 112),(R u107 (R u75 Z557 75) 107),(R u107 (R u75 Z557 75) 107)⟩,⟨(R (R Z1408 u92 92) u123 123),Z5278,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u45 Z2338 45),Z6875,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3591,Z7406,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z150,Z3878,Z7561,Z150⟩,⟨Z932,Z4931,Z932,Z932⟩,⟨Z1771,(R Z5603 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2719 113),(R (R Z7056 u16 16) u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,(R (R Z4172 u78 78) u112 112),(R Z7697 u30 30),Z276⟩,⟨Z1105,(R (R Z5068 u78 78) u112 112),Z1105,Z1105⟩,⟨Z1979,(R (R Z5774 u96 96) u112 112),Z1979,Z1979⟩,⟨(R u43 Z3019 43),(R Z7218 u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z400,(R Z4515 u96 96),Z400,Z400⟩,⟨Z1302,(R (R Z5181 u78 78) u126 126),Z1302,Z1302⟩,⟨Z2176,(R Z6784 u30 30),Z2176,Z2176⟩,⟨Z3437,(R (R Z7336 u16 16) u24 24),Z3437,Z3437⟩⟩,⟨⟨Z618,Z4771,Z618,Z618⟩,⟨Z1477,Z5316,Z1477,Z1477⟩,⟨(R u113 Z2508 113),(R Z6921 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,(R Z7431 u24 24),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R Z7455 u30 30),(R u65 Z25 65)⟩,⟨Z724,Z4838,Z724,Z724⟩,⟨Z1514,Z5367,Z1514,Z1514⟩,⟨(R u49 Z2530 49),(R Z6949 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z180,Z4056,(R Z7601 u30 30),Z180⟩,⟨Z993,(R Z4986 u112 112),Z993,Z993⟩,⟨Z1850,(R Z5664 u96 96),Z1850,Z1850⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7109 u24 24) u30 30),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u23 Z319 23),Z4232,(R Z7754 u92 92),(R u23 Z319 23)⟩,⟨Z1139,(R (R Z5100 u78 78) u126 126),Z1139,Z1139⟩,⟨Z2018,(R (R Z6257 u16 16) u30 30),Z2018,Z2018⟩,⟨(R u128 (R u127 Z3241 127) 128),(R Z7261 u30 30),(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨Z471,(R (R Z4581 u96 96) u126 126),Z471,Z471⟩,⟨Z1341,(R Z5237 u96 96),Z1341,Z1341⟩,⟨(R u43 Z2246 43),(R (R Z6820 u24 24) u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3498,(R (R Z7360 u16 16) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R (R Z7502 u24 24) u92 92),(R u1 Z42 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4876,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u23 Z1580 23),Z5446,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2600,(R Z6977 u24 24),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z201 1),(R Z4122 u78 78),(R (R Z7646 u24 24) u92 92),(R u1 Z201 1)⟩,⟨Z1027,(R Z5013 u96 96),Z1027,Z1027⟩,⟨(R Z1889 u108 108),(R Z5696 u126 126),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7159,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z353,(R Z4332 u96 96),(R Z7783 u30 30),Z353⟩,⟨(R u23 Z1167 23),(R (R Z5133 u78 78) u112 112),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2054,Z6728,Z2054,Z2054⟩,⟨Z3339,(R Z7304 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R Z506 u78 78),(R Z4688 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1364,Z5259,Z1364,Z1364⟩,⟨(R u109 Z2326 109),(R Z6849 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3557,(R Z7384 u16 16),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R Z7529 u92 92),(R u1 Z89 1)⟩,⟨Z907,(R Z4915 u78 78),Z907,Z907⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5501 u112 112) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u124 Z2674 124),(R Z7006 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z258,(R Z4156 u78 78),(R Z7669 u24 24),Z258⟩,⟨Z1067,(R Z5045 u126 126),Z1067,Z1067⟩,⟨Z1956,(R Z5753 u96 96),Z1956,Z1956⟩,⟨(R Z2968 u60 60),(R Z7184 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z388,Z4472,Z388,Z388⟩,⟨Z1275,(R Z5158 u78 78),Z1275,Z1275⟩,⟨Z2079,(R Z6768 u16 16),Z2079,Z2079⟩,⟨Z3399,(R (R Z7323 u16 16) u30 30),Z3399,Z3399⟩⟩,⟨⟨Z579,(R Z4755 u78 78),Z579,Z579⟩,⟨Z1418,Z5285,Z1418,Z1418⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6889 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3613,Z7412,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z3976,(R Z7573 u24 24),Z160⟩,⟨(R u23 Z941 23),Z4940,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1776,(R Z5610 u96 96),Z1776,Z1776⟩,⟨Z2731,(R Z7061 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z286,Z4192,(R Z7702 u30 30),Z286⟩,⟨Z1122,(R Z5077 u78 78),Z1122,Z1122⟩,⟨Z1983,(R Z5791 u112 112),Z1983,Z1983⟩,⟨(R u45 Z3111 45),(R Z7233 u24 24),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z405,Z4528,Z405,Z405⟩,⟨Z1307,Z5196,Z1307,Z1307⟩,⟨Z2198,Z6788,Z2198,Z2198⟩,⟨Z3454,(R (R Z7340 u16 16) u24 24),Z3454,Z3454⟩⟩,⟨⟨(R u45 Z628 45),Z4775,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1490 u30 30),Z5320,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2512 113),(R Z6925 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3658,Z7436,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7459 u30 30),(R u65 Z29 65)⟩,⟨(R (R Z749 u11 11) u16 16),(R Z4844 u112 112),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨Z1518,(R Z5375 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2550 113),Z6956,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z185,(R Z4082 u96 96),Z7620,Z185⟩,⟨Z1003,Z4993,Z1003,Z1003⟩,⟨Z1859,(R (R Z5670 u96 96) u126 126),Z1859,Z1859⟩,⟨(R u56 (R u23 Z2791 23) 56),(R Z7114 u24 24),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨Z330,(R Z4236 u112 112),(R Z7764 u92 92),Z330⟩,⟨Z1143,(R Z5118 u78 78),Z1143,Z1143⟩,⟨Z2026,(R Z6545 u92 92),Z2026,Z2026⟩,⟨Z3317,Z7288,Z3317,Z3317⟩⟩,⟨⟨Z476,Z4600,Z476,Z476⟩,⟨Z1351,Z5241,Z1351,Z1351⟩,⟨(R u45 Z2299 45),(R Z6825 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3510,(R (R Z7365 u16 16) u30 30),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R Z7507 u24 24),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4892 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1589 23),(R Z5454 u96 96),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R Z2626 u99 99) u123 123),Z6990,(R (R Z2626 u99 99) u123 123),(R (R Z2626 u99 99) u123 123)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4130 u78 78),(R (R Z7650 u24 24) u92 92),(R u65 Z226 65)⟩,⟨(R Z1036 u92 92),(R (R Z5019 u96 96) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u45 Z1905 45),(R Z5710 u96 96),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2898 49),Z7167,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z366,(R Z4429 u96 96),(R Z7788 u30 30),Z366⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5140 u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2058,(R Z6736 u24 24),Z2058,Z2058⟩,⟨Z3357,(R Z7309 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R Z511 u78 78),(R Z4733 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1381 u11 11),(R Z5266 u126 126),(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u45 Z2330 45),(R Z6853 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3566,(R Z7390 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3861,(R Z7534 u30 30),(R u75 (R u65 Z116 65) 75)⟩,⟨Z922,Z4922,Z922,Z922⟩,⟨Z1742,Z5590,Z1742,Z1742⟩,⟨(R u49 Z2688 49),Z7024,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z265,(R Z4164 u78 78),(R Z7675 u24 24),Z265⟩,⟨(R Z1089 u87 87),(R Z5060 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1966,(R (R Z5759 u96 96) u126 126),Z1966,Z1966⟩,⟨(R Z2972 u60 60),(R Z7192 u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z392,Z4488,Z392,Z392⟩,⟨Z1284,(R Z5165 u78 78),Z1284,Z1284⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z6773 u16 16),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z3415,(R Z7327 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R (R Z588 u11 11) u16 16),(R Z4759 u78 78),(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,⟨Z1425,Z5292,Z1425,Z1425⟩,⟨(R Z2457 u16 16),Z6898,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3617,Z7421,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z164,Z3984,(R Z7579 u30 30),Z164⟩,⟨Z960,(R Z4947 u112 112),Z960,Z960⟩,⟨Z1780,(R Z5627 u112 112),Z1780,Z1780⟩,⟨(R u56 Z2745 56),(R Z7070 u24 24),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4210,Z7728,(R Z295 u78 78)⟩,⟨Z1126,(R Z5081 u78 78),Z1126,Z1126⟩,⟨Z1987,(R Z5805 u126 126),Z1987,Z1987⟩,⟨(R u45 Z3125 45),(R Z7238 u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z4554 u96 96),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1315,Z5200,Z1315,Z1315⟩,⟨(R (R Z2202 u105 105) u108 108),(R Z6796 u92 92),(R (R Z2202 u105 105) u108 108),(R (R Z2202 u105 105) u108 108)⟩,⟨Z3460,(R Z7346 u16 16),Z3460,Z3460⟩⟩,⟨⟨(R u45 Z638 45),(R Z4779 u112 112),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1494,Z5340,Z1494,Z1494⟩,⟨(R u113 Z2516 113),(R Z6930 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3671,Z7440,Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41354 ok41354)
