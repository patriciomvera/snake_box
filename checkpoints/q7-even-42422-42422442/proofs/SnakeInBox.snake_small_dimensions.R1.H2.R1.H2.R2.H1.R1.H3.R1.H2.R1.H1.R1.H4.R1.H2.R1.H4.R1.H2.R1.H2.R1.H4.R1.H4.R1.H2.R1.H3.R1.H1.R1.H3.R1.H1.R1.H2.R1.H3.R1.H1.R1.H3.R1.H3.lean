import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 103366038847538) (lf 57349)) (node (lf 57727112241161) (lf 8264898033328603856920) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 113262583201856) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960523) (lf 7674485120582419595272) (lf 7449960523) (lf 7449960523))) (node (node (lf 110511187370117) (lf 3195235) (lf 110511187370117) (lf 110511187370117)) (node (lf 130854635782286) (lf 131952938975260) (lf 130854635782286) (lf 130854635782286)) (node (lf 8855446076609906966728) (lf 9371873836529263165504) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762366017742) (lf 103363488645132) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269907) (lf 105564055535644) (lf 1269907) (lf 1269907)) (node (lf 106115557187765) (lf 6862999530218191224862) (lf 106115557187765) (lf 106115557187765)) (node (lf 2056395) (lf 116009215311886) (lf 2056395) (lf 2056395)) (node (lf 8523800679) (lf 97867272749106) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357615247) (lf 16912449571) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 1080962878159061044) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 1004417077522071594) (lf 7315726437) (lf 7315726437)) (node (lf 2072801) (lf 855787294299766820) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1597579) (lf 3440961) (lf 1098982770468175928) (lf 1597579)) (node (lf 127554691580068) (lf 123155503644696) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854107422429315212) (lf 138552156323916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930661) (lf 747672308155727880) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9597722763) (lf 3342703) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376486105250) (lf 16912449564) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 16443482325) (lf 9371954905720602493000) (lf 16443482325) (lf 16443482325)) (node (lf 13577312604388730732592) (lf 1071944681774759950) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 116560313385092) (lf 878304192522305566) (lf 116560313385092) (lf 116560313385092)) (node (lf 69823216705567) (lf 7527136360068471586846) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 116009886548010) (lf 15101305037) (lf 15101305037)) (node (lf 17114833147) (lf 127555966599272) (lf 17114833147) (lf 17114833147))) (node (node (lf 123158188531870) (lf 954868685058244672) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729259970569) (lf 1080966176693944378) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 129757338239024) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 103365233541158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 1099005865044639848) (lf 13221601413)) (node (lf 12550758539) (lf 8855364980474223640600) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 139654889193596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590605) (lf 9002812823478508863496) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675319574692) (lf 1144019866924613660) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728663) (lf 9372081013107238862932) (lf 1728663) (lf 1728663)) (node (lf 16846348531) (lf 765702107344224292) (lf 16846348531) (lf 16846348531))) (node (node (lf 1261056275853262856) (lf 116559776604244) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028280) (lf 9371954882630858309662) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 1004393987374891044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 747687701318516772) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413531813) (lf 1135019269370642508) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035209) (lf 105565196386356) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 122608701374532) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 936852087995236394) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 1008893184392282140) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436448841) (lf 9372026955618059157562) (lf 5436448841) (lf 5436448841)) (node (lf 13503584177088541573222) (lf 720654015100207116) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3288457229) (lf 10201096216) (lf 3288457229) (lf 3288457229)) (node (lf 11585104751532957843482) (lf 1144037459110920220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761883) (lf 122608164077576) (lf 761883) (lf 761883)) (node (lf 16443662517) (lf 1044926383753330726) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671579275) (lf 13691543628) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 9297996775047603634216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 950352991003951142) (lf 1892581) (lf 1892581)) (node (lf 14093884494345342271550) (lf 1044925280483147812) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10847144904496058220550) (lf 1144052856904466556) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 9371846808334429126708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257865) (lf 1071972723750453328) (lf 15638257865) (lf 15638257865)) (node (lf 3309861) (lf 107764756545584) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 1062952878098710578) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 927836091439497240) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724033677) (lf 138551351017536) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 855771899257929736) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803497552822404) (lf 3342691) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62126769446953) (lf 864790088797028380) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670280) (lf 9371900858127027437632) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 9002812825677532119052) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013756563) (lf 116559171977244) (lf 12013756563) (lf 12013756563)) (node (lf 139100906021037) (lf 112160789856286) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810525) (lf 950352989393338382) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 936846589766008882) (lf 2023655) (lf 2023655))) (node (node (lf 8191075032088930599054) (lf 17046986878) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 13423181896) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 1098994318964588586) (lf 7852630117) (lf 7852630117)) (node (lf 1974497) (lf 1071960076413943844) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1089541) (lf 3547567) (lf 936853188714823742) (lf 1089541)) (node (lf 127554691563656) (lf 7084387477402337886232) (lf 127554691563656) (lf 127554691563656)) (node (lf 100949364644900102929465358) (lf 131955220676686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148749317144652) (lf 8560036922513145774088) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10403045515) (lf 3457393) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 918836583665713180) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 8855365009061525962828) (lf 729159) (lf 729159)) (node (lf 16175194345) (lf 936826793187737614) (lf 16175194345) (lf 16175194345))) (node (node (lf 1677910023) (lf 954870333990141982) (lf 1677910023) (lf 1677910023)) (node (lf 12953575611) (lf 8855301933377975222302) (lf 12953575611) (lf 12953575611)) (node (lf 16980353229) (lf 122607493185586) (lf 16980353229) (lf 16980353229)) (node (lf 17114816755) (lf 936853186835775550) (lf 17114816755) (lf 17114816755))) (node (node (lf 352291) (lf 1080971125838446656) (lf 352291) (lf 352291)) (node (lf 99135754491495030974873608) (lf 1144026467081896012) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9003074085041038983332) (lf 122607492333618) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244301) (lf 1098969576328593446) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3391821) (lf 7674728344649111994430) (lf 1105927)) (node (lf 95119232770189) (lf 9298239960631389061144) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 8855301948771138011194) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167116) (lf 1071931485487300616) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112161729912964) (lf 3539325) (lf 112161729912964) (lf 112161729912964)) (node (lf 35737953443865) (lf 954875276826345500) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023623) (lf 9372081028500401651824) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 103365100175396) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 12080144436) (lf 10805780631) (lf 10805780631)) (node (lf 12953575613) (lf 102265856147496) (lf 12953575613) (lf 12953575613)) (node (lf 1585320401457315920) (lf 950357388916310052) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16980598973) (lf 7674593222366639472676) (lf 16980598973) (lf 16980598973))) (node (node (lf 125906229469349) (lf 1080980466318344259) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249747592) (lf 123157382692916) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076870068535266164902) (lf 127558315638888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 97860293378096) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1677795335) (lf 3391835) (lf 1677795335) (lf 1677795335)) (node (lf 11476983951) (lf 837761893560287260) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192777) (lf 8265042170506912530496) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 7674485122781442850828) (lf 16175194347) (lf 16175194347))) (node (node (lf 5436219407) (lf 1008913529116033048) (lf 5436219407) (lf 5436219407)) (node (lf 138001528627387) (lf 6862945487022662680606) (lf 138001528627387) (lf 138001528627387)) (node (lf 104576584825608356753915930) (lf 1062972116733624328) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549845) (lf 936842191719497770) (lf 16980549845) (lf 16980549845))) (node (node (lf 837756402512576650) (lf 14227767331) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840344261) (lf 8265006128515753967656) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 122608164323366) (lf 1925351) (lf 1925351)) (node (lf 17114816703) (lf 846774597486788644) (lf 17114816703) (lf 17114816703))) (node (node (lf 15503515783) (lf 918817891967795224) (lf 15503515783) (lf 15503515783)) (node (lf 59928551710733) (lf 9372080995515052818484) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241481) (lf 1071986468652433516) (lf 15638241481) (lf 15638241481)) (node (lf 3227943) (lf 130854501072944) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 104466221613112) (lf 1335429)) (node (lf 57728186064937) (lf 1144008873553674264) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306960629957) (lf 123158724870216) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 6125057697579801018376) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502148) (lf 3342697) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466419) (lf 12482723868) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 9372081002112122585152) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 1044938477039058956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147957893) (lf 131954482479132) (lf 12147957893) (lf 12147957893)) (node (lf 864795044787683500) (lf 131951999451166) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6510321693) (lf 122608164126734) (lf 6510321693) (lf 6510321693)) (node (lf 2023657) (lf 107762877497400) (lf 2023657) (lf 2023657))) (node (node (lf 8191210140077751713934) (lf 918841538850160698) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 15033794656) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 14161510448) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 9003074047650059616292) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 1098982775300456510) (lf 4630618117)) (node (lf 1342130965958639626) (lf 7527136356769936703512) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405666967751) (lf 131955623329876) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127639757) (lf 103363220209672) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 3228021) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 1144016568389681180) (lf 64325255864357) (lf 64325255864357)) (node (lf 679959) (lf 8855392031758801862734) (lf 679959) (lf 679959)) (node (lf 132507057856721) (lf 936852086116188174) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671562903) (lf 1144021518340046878) (lf 10671562903) (lf 10671562903)) (node (lf 17114325179) (lf 8855337962174994251806) (lf 17114325179) (lf 17114325179)) (node (lf 778319) (lf 14966816928) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 1071964474192019524) (lf 16846250171) (lf 16846250171))) (node (node (lf 1400995) (lf 1135014321366990912) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 1135020367338766414) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 14966816824) (lf 7986864231) (lf 7986864231)) (node (lf 3457297) (lf 7674701309857208188966) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 8707908152260916215888) (lf 2617368583)) (node (lf 130303739125901) (lf 810734797835190300) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 8265042167208377647162) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007367613317292) (lf 7231979435594699227144) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113810124955787) (lf 3441023) (lf 113810124955787) (lf 113810124955787)) (node (lf 1405158271937216536) (lf 1080977167783411740) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 6510288981) (lf 1004392885984198664) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 1044925284241702948) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 87971199107208) (lf 12482797626) (lf 87971199107208) (lf 87971199107208)) (node (lf 1597507) (lf 113260972589096) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 122608164306980) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 16980484285) (lf 6567806592340562624548) (lf 16980484285) (lf 16980484285))) (node (node (lf 6641602578041397330052) (lf 1135030259721961507) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7181295691) (lf 7600896326860307644468) (lf 7181295691) (lf 7181295691)) (node (lf 62129453998121) (lf 130856850522222) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440927) (lf 12616925232) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4899151881) (lf 3375457) (lf 4899151881) (lf 4899151881)) (node (lf 16040419471) (lf 954855485616750620) (lf 16040419471) (lf 16040419471)) (node (lf 114912858317001) (lf 8265060184905422045248) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 103364831576076) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436219401) (lf 92369915805724) (lf 5436219401) (lf 5436219401)) (node (lf 105015911211163) (lf 9297915704756752678942) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056413) (lf 1004393985764278284) (lf 2056413) (lf 2056413)) (node (lf 16443416757) (lf 12617777200) (lf 16443416757) (lf 16443416757))) (node (node (lf 1279072873654468620) (lf 15033172003) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377247941) (lf 8265060171711282511912) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 116009885630506) (lf 1990891) (lf 1990891)) (node (lf 9408965512754617893054) (lf 8781451909986754379812) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31338833174565) (lf 1134990677302804504) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344237589254090412032012) (lf 113262180548666) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145129) (lf 630578717843881992) (lf 16175145129) (lf 16175145129)) (node (lf 3244331) (lf 1044942872669356080) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3309887) (lf 129754989428792) (lf 1335431)) (node (lf 128104447402149) (lf 109961363914776) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 113263388508236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 846766899026231304) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033271307) (lf 3309933) (lf 5033271307) (lf 5033271307)) (node (lf 102816485367955) (lf 13825064988) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632900) (lf 8265069196502723313736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 738678309348737038) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 98966248243332) (lf 10603487262) (lf 98966248243332) (lf 98966248243332)) (node (lf 1564735) (lf 7527109338470707314718) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1071979316391034894) (lf 8389369933) (lf 8389369933)) (node (lf 8523849851) (lf 134151156957240) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454617) (lf 900827140743299136) (lf 123708011454617) (lf 123708011454617)) (node (lf 40136939708425) (lf 900822191598796858) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 114354779979824) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 855775192826642470) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3424585) (lf 1071971073140834384) (lf 11074084997)) (node (lf 15772000427) (lf 8855337958876459368472) (lf 15772000427) (lf 15772000427)) (node (lf 131405532717199) (lf 138553498501216) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 1044909887320358920) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1946263557) (lf 3187075) (lf 1946263557) (lf 1946263557)) (node (lf 12685058213) (lf 954868679756480540) (lf 12685058213) (lf 12685058213)) (node (lf 974871) (lf 8855446078252865290324) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 8560226076996030562318) (lf 7852679219) (lf 7852679219))) (node (node (lf 711652314142883974) (lf 1409187) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1581121) (lf 8265069173412979130398) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 122609506451536) (lf 1827023) (lf 1827023)) (node (lf 14020088513050675347548) (lf 1098992669026058320) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10773348927599102173218) (lf 927851487487967304) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 128106595147913) (lf 1080987067414872160) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 134155384815672) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 1044928579018031146) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884109) (lf 900806791724777500) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223439) (lf 8855364999165921312826) (lf 6510223439) (lf 6510223439)) (node (lf 62129856897103) (lf 8560226073697495678984) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13892706439) (lf 1597475) (lf 13892706439) (lf 13892706439)) (node (lf 67624193450027) (lf 1080980466318344220) (lf 67624193450027) (lf 67624193450027)) (node (lf 6510288921) (lf 116007603929096) (lf 6510288921) (lf 6510288921)) (node (lf 13724936101522781798452) (lf 91270202916902) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1946378251) (lf 12885450816) (lf 1946378251) (lf 1946378251)) (node (lf 1630403) (lf 138549740404776) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 1044957720103157796) (lf 827459) (lf 827459)) (node (lf 2089087) (lf 90163711967268) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113556504708) (lf 1135039060579942512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 7600923348458071916596) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960348811304) (lf 1062972120760156228) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3178789) (lf 129749620293680) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92919001325703) (lf 3490145) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040583311) (lf 1144006672784883740) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595529) (lf 7822347334334842257472) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 6567779557548658819084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225023082331226120) (lf 1335324) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9224227824150620029082) (lf 927836091842150430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826971) (lf 122608164110348) (lf 1826971) (lf 1826971)) (node (lf 134705544077493) (lf 127554087092272) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613777399830) (lf 16107044899) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 9298167911833444024360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 116011094589482) (lf 1990819) (lf 1990819)) (node (lf 2089153) (lf 936838887815708708) (lf 2089153) (lf 2089153))) (node (node (lf 26940786663433) (lf 7084261376612771282968) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 138550948364346) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 720654014831771656) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 1098992666072973360) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 855781789896474674) (lf 90117)) (node (lf 31339370061861) (lf 11543969816) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871693) (lf 116561118134336) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960491) (lf 87970057420808) (lf 7449960491) (lf 7449960491))) (node (node (lf 110512261111941) (lf 3228003) (lf 110512261111941) (lf 110512261111941)) (node (lf 130854635749518) (lf 139649520484380) (lf 130854635749518) (lf 130854635749518)) (node (lf 1008921229322191048) (lf 8265096213702441074752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1974385) (lf 855760899175481356) (lf 1974385) (lf 1974385))) (node (node (lf 1466515) (lf 107215269134364) (lf 1466515) (lf 1466515)) (node (lf 106115557187757) (lf 102265185058846) (lf 106115557187757) (lf 106115557187757)) (node (lf 1663131) (lf 122606285078542) (lf 1663131) (lf 1663131)) (node (lf 1684415537856004198) (lf 103366039699506) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 105014166282395) (lf 16912769148) (lf 105014166282395) (lf 105014166282395)) (node (lf 6912811079) (lf 1144013272942362676) (lf 6912811079) (lf 6912811079)) (node (lf 7852597349) (lf 1044951123436044330) (lf 7852597349) (lf 7852597349)) (node (lf 2072769) (lf 936852087592583204) (lf 2072769) (lf 2072769)))) (node (node (node (lf 1335443) (lf 3473729) (lf 1044949469739221048) (lf 1335443)) (node (lf 1044928033423917192) (lf 131951596797976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898083468) (lf 139651667968076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 747672308692598792) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403029131) (lf 3375473) (lf 10403029131) (lf 10403029131)) (node (lf 1089970077883973778) (lf 17046683676) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16443416773) (lf 9372026963314640552008) (lf 16443416773) (lf 16443416773)) (node (lf 132507192107241) (lf 6567779558648170446862) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 878307491057238046) (lf 1237015) (lf 1237015)) (node (lf 1432179870104240158) (lf 7600923336363444011038) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 16980386013) (lf 122606956314666) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 129754989854828) (lf 16980599027) (lf 16980599027))) (node (node (lf 123158188531864) (lf 954870336271843392) (lf 123158188531864) (lf 123158188531864)) (node (lf 57729796874249) (lf 927851485944463432) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 130856849883184) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 936839987327336486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3293515) (lf 1071986466303623276) (lf 1351813)) (node (lf 15772115115) (lf 9371873814539030609944) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125265038) (lf 7527136375461634375738) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590573) (lf 103363220275208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 94567463469188) (lf 3441021) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737953542185) (lf 1008916274136809500) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827015) (lf 9298240000213807661152) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 90170691289124) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056277933662230) (lf 131954482970736) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 175926223028272) (lf 9372026940224896368670) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 950352990869733412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436585663037532) (lf 6567788577942053109796) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 95119098552453) (lf 1144026468625399884) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044949476249747652) (lf 112162266251316) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 116012436914256) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 1044938479052324906) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 1134993975837704220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 7527172407557188288576) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995278) (lf 639588116121894924) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5435940877) (lf 13087473688) (lf 5435940877) (lf 5435940877)) (node (lf 11585104749883086422042) (lf 1135039055815114780) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007691) (lf 1004407179635572744) (lf 1007691) (lf 1007691)) (node (lf 139104664576213) (lf 93469226172458) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550660251) (lf 13691805772) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115941660810297348) (lf 7379562412976084877352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 122606686961702) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 1071946878650023972) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10847144904496058220550) (lf 711652306021744664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 8855364995867386429492) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 1062977070374420584) (lf 15638257833) (lf 15638257833)) (node (lf 3326245) (lf 114361826410544) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3326265) (lf 1071960077353467954) (lf 1106053)) (node (lf 57728185999397) (lf 954857689203769368) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960662733) (lf 139650862661696) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846266603) (lf 936836692550746120) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812293645844612) (lf 3178857) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583703081) (lf 918833285130780700) (lf 7583703081) (lf 7583703081)) (node (lf 1080987069898653896) (lf 8855446067257749012544) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913489) (lf 103363488710668) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147957907) (lf 116561319460892) (lf 12147957907) (lf 12147957907)) (node (lf 106115557138605) (lf 113260301500446) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321749) (lf 122605076348942) (lf 6510321749) (lf 6510321749)) (node (lf 17114783987) (lf 1098976176351641650) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140627843104918) (lf 17046683715) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 13691617356) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1099000916034355242) (lf 7315693637) (lf 7315693637)) (node (lf 1974465) (lf 1098981674178215972) (lf 1974465) (lf 1974465)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 1044939579771912254) (lf 2483101701)) (node (lf 1400875) (lf 8855274908481676066840) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 138552290541646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944845590604) (lf 8781397851398063046664) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 927843783054671900) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 8855446073854818779212) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 846774596010393614) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080563219) (lf 1080971123556745246) (lf 2080563219) (lf 2080563219)) (node (lf 106115691405471) (lf 9298023791147809767454) (lf 106115691405471) (lf 106115691405471)) (node (lf 1135030266232471756) (lf 14161281080) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114816747) (lf 1044939577892864062) (lf 17114816747) (lf 17114816747))) (node (node (lf 417827) (lf 1135012667535654947) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 954876382243618894) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 1098994319501459506) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 882808892198256678) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 8560172060188781084734) (lf 1006706695)) (node (lf 130303739125925) (lf 9372026936926361485336) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 9298023806540972556346) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167084) (lf 936852085713534984) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 11511056563710483300376) (lf 1008918473160097820) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1630359) (lf 1004380791356112904) (lf 1630359) (lf 1630359)) (node (lf 68727329415253) (lf 855774099891798052) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10268893321) (lf 864790095440904244) (lf 10268893321) (lf 10268893321)) (node (lf 12953575585) (lf 105564391079976) (lf 12953575585) (lf 12953575585)) (node (lf 15101305041) (lf 1004400584444756004) (lf 15101305041) (lf 15101305041)) (node (lf 139105067245757) (lf 8560036937906308562980) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 99517413499013) (lf 1080980471888609364) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249731208) (lf 131953475846196) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 129756533588076) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 103366038798384) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1677795333) (lf 3490139) (lf 1677795333) (lf 1677795333)) (node (lf 16040419495) (lf 864783491727163420) (lf 16040419495) (lf 16040419495)) (node (lf 6510223433) (lf 8855337980866691924032) (lf 6510223433) (lf 6510223433)) (node (lf 132507192058063) (lf 8781289767206029213708) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288440841) (lf 1080971123154092056) (lf 3288440841) (lf 3288440841)) (node (lf 103916399648939) (lf 7084306415907579953182) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827037) (lf 1099000913752653832) (lf 1827037) (lf 1827037)) (node (lf 16980549813) (lf 1071950180540858410) (lf 16980549813) (lf 16980549813))) (node (node (lf 156132597514252) (lf 14228414548) (lf 156132597514252) (lf 156132597514252)) (node (lf 112713432342661) (lf 8855301938875533361192) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 1004407181648838694) (lf 1990887) (lf 1990887)) (node (lf 17114783983) (lf 7010564478907416199204) (lf 17114783983) (lf 17114783983))) (node (node (lf 1035920284480454790) (lf 927825091356753944) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162629) (lf 105565599039546) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241449) (lf 1099008066416705644) (lf 15638241449) (lf 15638241449)) (node (lf 3326247) (lf 134153036005424) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 107764756545592) (lf 1597573)) (node (lf 57727649128457) (lf 98966247473176) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793800333) (lf 131954818023496) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 738665108900970504) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3178861) (lf 1138699) (lf 1138699)) (node (lf 32439150206995) (lf 12885426204) (lf 32439150206995) (lf 32439150206995)) (node (lf 1990867) (lf 7600977402648716738632) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 1062952875548573708) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295441541) (lf 138549404860444) (lf 14295441541) (lf 14295441541)) (node (lf 1135012671898730676) (lf 138549069316126) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6241820749) (lf 1004417075643023374) (lf 6241820749) (lf 6241820749)) (node (lf 2007273) (lf 114359947362360) (lf 2007273) (lf 2007273))) (node (node (lf 106113677910169) (lf 954870335869190202) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503777927) (lf 16107536496) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 14966816816) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 9003083054849314373668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 1062957276816310340) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 7600923333064909127704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912858267791) (lf 138552693194836) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639725) (lf 855758700152225800) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685058227) (lf 900825483422728220) (lf 12685058227) (lf 12685058227)) (node (lf 778263) (lf 8855446074954330406990) (lf 778263) (lf 778263)) (node (lf 16175177937) (lf 1044938477173276686) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893319) (lf 13087604776) (lf 10268893319) (lf 10268893319)) (node (lf 140200551866527) (lf 9371846796239801221150) (lf 140200551866527) (lf 140200551866527)) (node (lf 1040479) (lf 116011228725310) (lf 1040479) (lf 1040479)) (node (lf 9372081034555501134010) (lf 1044949473497514064) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1466531) (lf 1144019869408149568) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 1144027566593523790) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 127558314950712) (lf 7449927751) (lf 7449927751)) (node (lf 3522833) (lf 93462246850602) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 8781695128555888640080) (lf 9597689991)) (node (lf 103915460010125) (lf 10603446300) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434569) (lf 8855337977568157040698) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 7674701293364533772296) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3473791) (lf 13892706443) (lf 13892706443)) (node (lf 11511056563710483300376) (lf 1135020364117164060) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973385289) (lf 1004393985495842824) (lf 5973385289) (lf 5973385289)) (node (lf 68727329300533) (lf 1062939682751217700) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 116559507521576) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1004407181514620964) (lf 843877) (lf 843877)) (node (lf 16980353213) (lf 765702100364902436) (lf 16980353213) (lf 16980353213))) (node (node (lf 8412526040113757855906) (lf 1135030259721961539) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302214667) (lf 8264979113515059462196) (lf 5302214667) (lf 5302214667)) (node (lf 13282160193960349040680) (lf 950373883335802942) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473695) (lf 107756703383600) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899282953) (lf 3408225) (lf 4899282953) (lf 4899282953)) (node (lf 12819161231) (lf 1008898681950502940) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573325) (lf 8855355995265201438784) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 855771899526365196) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1225005487863463944) (lf 107213658325020) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 138001528610987) (lf 9371702681051725103134) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810587) (lf 950352989259120652) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 104464342564912) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 156136825397260) (lf 15033720928) (lf 156136825397260) (lf 156136825397260)) (node (lf 117111747289221) (lf 8265069178910537269288) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 122606955397162) (lf 1925315) (lf 1925315)) (node (lf 2089213) (lf 9002812838871671652388) (lf 2089213) (lf 2089213))) (node (node (lf 22542605918217) (lf 1143997876691763224) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827885064449117683724) (lf 116560715481146) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789159081) (lf 846753704886501384) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309867) (lf 1044949469739221040) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 130854501072952) (lf 1597575)) (node (lf 128104447402121) (lf 112160387203096) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 116561923440716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 7674584199774221926408) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 3342701) (lf 2885804043) (lf 2885804043)) (node (lf 133603213615283) (lf 14227767324) (lf 133603213615283) (lf 133603213615283)) (node (lf 12544200349672429731908) (lf 8855365006862502707272) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13577312605488510992432) (lf 87970460073998) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 116558434287748) (lf 10940039198) (lf 116558434287748) (lf 116558434287748)) (node (lf 35738356244511) (lf 9297996769550045495326) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241755165) (lf 122606553661476) (lf 6241755165) (lf 6241755165)) (node (lf 8389615723) (lf 104466222415934) (lf 8389615723) (lf 8389615723))) (node (node (lf 105563922088088) (lf 918839888039215168) (lf 105563922088088) (lf 105563922088088)) (node (lf 48933703852101) (lf 918836590108311610) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 116012436029488) (lf 15638241445) (lf 15638241445)) (node (lf 3252619) (lf 936839987327270950) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 1098992670905106512) (lf 13221568645)) (node (lf 102815948431499) (lf 9371846792941266337816) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532684431) (lf 139653010145376) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091597) (lf 1071931485487235080) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5167620109) (lf 3219847) (lf 5167620109) (lf 5167620109)) (node (lf 134702859460773) (lf 1008911876090232860) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038938879508502) (lf 9371954912317672259668) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 8707800029585975410702) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 1409091) (lf 1253401) (lf 1253401)) (node (lf 35738356228145) (lf 9371873817837565493278) (lf 35738356228145) (lf 35738356228145)) (node (lf 2089183) (lf 129757338665068) (lf 2089183) (lf 2089183)) (node (lf 1711436586065756268) (lf 1062977066146562152) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10773348921001831055364) (lf 1135017070347386952) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 1144037462198173792) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 116011228954686) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 801734195918815274) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 918821190502694940) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7583965263) (lf 9371900854828492554298) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 8707800026287440527368) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892837519) (lf 107212584484888) (lf 13892837519) (lf 13892837519)) (node (lf 11584834533905444192282) (lf 1144030862041055260) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 5973286937) (lf 122604673695752) (lf 5973286937) (lf 5973286937)) (node (lf 13724904574675183108148) (lf 91270202982438) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3959660571) (lf 13087801408) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 139649252048936) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 1071979317867429924) (lf 876647) (lf 876647)) (node (lf 14093884496544902529118) (lf 103365099257892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1368103) (lf 1144046257687216240) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 8855301945472603127860) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960214593576) (lf 1044951125986181200) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3195173) (lf 130849266139184) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 104465014505614) (lf 1409052) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085556937) (lf 8265069192104676802624) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 738667308461096972) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225023082331209736) (lf 548892) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 9224227824150619963546) (lf 1008900885134966814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 1004407179904008204) (lf 1728715) (lf 1728715)) (node (lf 9298262528114529304756) (lf 129753110380592) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777399822) (lf 16107462768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 9372080988917983051816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 122608164356138) (lf 1597603) (lf 1597603)) (node (lf 17114734817) (lf 1044925280483213348) (lf 17114734817) (lf 17114734817))) (node (node (lf 57727649128487) (lf 7600770210677578252312) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 139650460008506) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 639585917098639368) (lf 7449976939) (lf 7449976939)) (node (lf 3244337) (lf 1062977062656868400) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3211577) (lf 855787295239290930) (lf 90119)) (node (lf 26940786647049) (lf 837764098891923480) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301381) (lf 123158187999296) (lf 121510062301381) (lf 121510062301381)) (node (lf 8255266859) (lf 87970057486344) (lf 8255266859) (lf 8255266859))) (node (node (lf 110512261243017) (lf 3260771) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176328683662) (lf 12080021532) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1080978823360118984) (lf 8855392024062220468288) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946281) (lf 936825693676109836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403111059) (lf 112161125400604) (lf 10403111059) (lf 10403111059)) (node (lf 103916399665325) (lf 105563719991326) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056347) (lf 1004392886386851854) (lf 2056347) (lf 2056347)) (node (lf 2023667) (lf 855781796473192498) (lf 2023667) (lf 2023667))) (node (node (lf 88521357582479) (lf 16913031292) (lf 88521357582479) (lf 88521357582479)) (node (lf 4899528711) (lf 12483657786) (lf 4899528711) (lf 4899528711)) (node (lf 7047258181) (lf 1044957720505810986) (lf 7047258181) (lf 7047258181)) (node (lf 16980517057) (lf 1044938478649671716) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1597587) (lf 3506497) (lf 1062963868517138488) (lf 1597587)) (node (lf 1044928033423917192) (lf 138548666662936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465414) (lf 116562057658446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792429645) (lf 846767998537875464) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 864793387331960860) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1098999269653364932) (lf 9372081006510169096264) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175194349) (lf 103363622862862) (lf 16175194349) (lf 16175194349))) (node (node (lf 1677910035) (lf 900827138461597726) (lf 1677910035) (lf 1677910035)) (node (lf 1432213955031851066) (lf 7822284265248361283614) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 14832804045) (lf 14161281072) (lf 14832804045) (lf 14832804045)) (node (lf 16980599019) (lf 130854501482606) (lf 16980599019) (lf 16980599019))) (node (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 1008916279237279816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 134155384815664) (lf 16443547813) (lf 16443547813)) (node (lf 3178761) (lf 1044926379994841126) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3342667) (lf 1099008064067895404) (lf 1613957)) (node (lf 8633913990596238000266) (lf 9298167903037351002136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 7600923351756606799930) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 936823494652919816) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112159649513604) (lf 3473789) (lf 112159649513604) (lf 112159649513604)) (node (lf 35737953542169) (lf 1144024264971190300) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023647) (lf 9372026976508780085344) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 801730904363253796) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988168) (lf 12080021539) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 11544100904) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 1004396186398179364) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599029) (lf 747687701855387684) (lf 16980599029) (lf 16980599029))) (node (node (lf 125905692598437) (lf 1008922877850550356) (lf 125905692598437) (lf 125905692598437)) (node (lf 936859236700815496) (lf 113261777895476) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781927) (lf 122609506680912) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 1062952877561839658) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 1144001175226662940) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223437) (lf 7600959383852160712768) (lf 6510223437) (lf 6510223437)) (node (lf 13503584177088541573198) (lf 846754804666581004) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 3288457225) (lf 918841536568459288) (lf 3288457225) (lf 3288457225)) (node (lf 94905178124557991190806554) (lf 1144052852273938460) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 614427) (lf 950373879711924232) (lf 614427) (lf 614427)) (node (lf 139104664576181) (lf 93469226237994) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12550627475) (lf 13825761358) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943859833552900) (lf 7527136365566029725736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 122606687027238) (lf 1990885) (lf 1990885)) (node (lf 17114816759) (lf 1098968476816900132) (lf 17114816759) (lf 17114816759))) (node (node (lf 11342766215) (lf 10200776728) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162635) (lf 8855392017465150701620) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108608430249) (lf 1099005867393450088) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162407) (lf 127555966140464) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1098981675117740082) (lf 1138821)) (node (lf 57727112224777) (lf 1008900884732313624) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301325) (lf 112163608428616) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726091) (lf 1044923083607834632) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454317793297612932) (lf 3211625) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583834161) (lf 1135006070465789980) (lf 7583834161) (lf 7583834161)) (node (lf 696403) (lf 9298167925027583557696) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 1098955282677432332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295441555) (lf 123156241842204) (lf 14295441555) (lf 14295441555)) (node (lf 139101174472885) (lf 116558836432926) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321741) (lf 122605076414478) (lf 6510321741) (lf 6510321741)) (node (lf 17114783975) (lf 12617777208) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104910) (lf 17047249022) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 13825835086) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 122607492284464) (lf 7315693605) (lf 7315693605)) (node (lf 1843393) (lf 9002866882067200196644) (lf 1843393) (lf 1843393)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 1062953978281427006) (lf 4630585349)) (node (lf 1342104577679573002) (lf 9297996766251510611992) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 100949364644899552838074382) (lf 139651802185806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873101) (lf 7674611221371986198536) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 3506545) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 954865381221548060) (lf 64325255864371) (lf 64325255864371)) (node (lf 729111) (lf 9298239989218691383372) (lf 729111) (lf 729111)) (node (lf 16175194321) (lf 9002812826777043746830) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080563207) (lf 1134996726899245086) (lf 2080563207) (lf 2080563207)) (node (lf 12953575583) (lf 9371810767442782191646) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 14966587448) (lf 1826911) (lf 1826911)) (node (lf 17114816699) (lf 1098982773421408318) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351843) (lf 1135012670153392192) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485861384) (lf 1008919577772163150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 1099000916571226162) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 1044938478783889446) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 8560226103384309628990) (lf 2617319431)) (node (lf 103915460059277) (lf 9372080980121890029592) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434573) (lf 9371810782835944980538) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 1044938476770623496) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5301854223) (lf 3383707) (lf 5301854223) (lf 5301854223)) (node (lf 1405158271937314856) (lf 1144026463994478620) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 2023575) (lf 116009215262728) (lf 2023575) (lf 2023575)) (node (lf 68727329415221) (lf 882795697656070180) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88520954929289) (lf 12482723875) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559201) (lf 109962437656616) (lf 12953559201) (lf 12953559201)) (node (lf 15101304993) (lf 116009483042852) (lf 15101304993) (lf 15101304993)) (node (lf 16980549869) (lf 8781397866791225835556) (lf 16980549869) (lf 16980549869))) (node (node (lf 125906229502117) (lf 1080987063388209187) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 138550545711156) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 129757338894444) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359007) (lf 936846584397054000) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2751537157) (lf 3539291) (lf 2751537157) (lf 2751537157)) (node (lf 12819193999) (lf 918826688060915740) (lf 12819193999) (lf 12819193999)) (node (lf 7583965257) (lf 9371846814931498893376) (lf 7583965257) (lf 7583965257)) (node (lf 16175194343) (lf 87970325856268) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435924489) (lf 1135014318682636312) (lf 5435924489) (lf 5435924489)) (node (lf 103916399648923) (lf 7527028273677414498334) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810643) (lf 1004380791624548364) (lf 1810643) (lf 1810643)) (node (lf 16443547861) (lf 97867272699952) (lf 16443547861) (lf 16443547861))) (node (node (lf 1279072873654468620) (lf 14227767363) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377215173) (lf 9298023796645367906344) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 1004417077253636134) (lf 1892547) (lf 1892547)) (node (lf 17114718399) (lf 7674647265562168016932) (lf 17114718399) (lf 17114718399))) (node (node (lf 1384489) (lf 1008889885857382424) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 109963645616186) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 5239505895649074839560) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162411) (lf 936853181466918960) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3211583) (lf 114361826410552) (lf 1138823)) (node (lf 57728185999369) (lf 102264782405656) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 138551887888456) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 6567779555349635563528) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3195245) (lf 1006739467) (lf 1006739467)) (node (lf 11289920815357093109794) (lf 13422362652) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1728659) (lf 8265060189303468556360) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 8707800028486463782924) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295670937) (lf 138551552344092) (lf 14295670937) (lf 14295670937)) (node (lf 1135012671898730668) (lf 139648580960286) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 8389369941) (lf 1044957718626762766) (lf 8389369941) (lf 8389369941)) (node (lf 16510779624) (lf 127554087092280) (lf 16510779624) (lf 16510779624))) (node (node (lf 123705863954585) (lf 1080971125435793466) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486430125394151096454) (lf 16912842876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 122608297689136) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 91263223595046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3375433) (lf 1044949475376562256) (lf 9463472261)) (node (lf 12550774955) (lf 9298023787849274884120) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967695) (lf 139652204838996) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 882780298319101960) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 12148170917) (lf 918839882200645660) (lf 12148170917) (lf 12148170917)) (node (lf 974919) (lf 9298167932724164952142) (lf 974919) (lf 974919)) (node (lf 16175145169) (lf 1062952875682791438) (lf 16175145169) (lf 16175145169))) (node (node (lf 10671546515) (lf 864783498371137576) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 8855355976573503766558) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 122608298491966) (lf 778271) (lf 778271)) (node (lf 2072701) (lf 1062963872007028816) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1144021520621748288) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1008922876307046484) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 129757338239032) (lf 7449927719) (lf 7449927719)) (node (lf 3375385) (lf 103365501911082) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 8781713142954398154832) (lf 10134560903)) (node (lf 130304812884133) (lf 837756396002066460) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465225) (lf 9371864826031473524794) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574827) (lf 8560145008904202862600) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671480967) (lf 3506559) (lf 10671480967) (lf 10671480967)) (node (lf 1531963) (lf 1144027563506122780) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 950352988990685192) (lf 5973385241) (lf 5973385241)) (node (lf 68727329169461) (lf 1071946882005975076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080612379) (lf 12885426211) (lf 2080612379) (lf 2080612379)) (node (lf 614467) (lf 123156577386536) (lf 614467) (lf 614467)) (node (lf 876645) (lf 950373881590972452) (lf 876645) (lf 876645)) (node (lf 139104664527037) (lf 9002776810074652622884) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412490009117514285188) (lf 1135030264486920288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99740291179273090748661770) (lf 9371783757939645825076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807456308923179341512744) (lf 1044957721847988286) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490079) (lf 114354578456624) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040583335) (lf 1080956277062172700) (lf 16040583335) (lf 16040583335)) (node (lf 132505178595533) (lf 9298077853035035983936) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718443) (lf 936836692819181580) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225023080049508360) (lf 13087637532) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 7010609527555859234970) (lf 11544018974) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827019) (lf 122604942131212) (lf 1827019) (lf 1827019)) (node (lf 139104664461493) (lf 107762877497392) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 9371873823335123632168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 950357389318963242) (lf 1925283) (lf 1925283)) (node (lf 2089201) (lf 103365099323428) (lf 2089201) (lf 2089201))) (node (node (lf 57727112241189) (lf 6198817661073102192664) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 123157785346106) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638012073) (lf 7010393326728413020168) (lf 15638012073) (lf 15638012073)) (node (lf 3326251) (lf 1062963868517138480) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 134153036005432) (lf 1204363)) (node (lf 128104447385737) (lf 113259898847256) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707800064226900869260) (lf 123158993305676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930667) (lf 8560027915313891016712) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885902347) (lf 3162479) (lf 2885902347) (lf 2885902347)) (node (lf 133603213598867) (lf 15033171996) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308438262711230546) (lf 9371873840927309676616) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13577312605488510795824) (lf 103364831592462) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 116560313385106) (lf 10603749406) (lf 116560313385106) (lf 116560313385106)) (node (lf 69823350956091) (lf 9371783745845017919518) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369885) (lf 116009618112550) (lf 8389369885) (lf 8389369885)) (node (lf 8389615675) (lf 107764757299268) (lf 8389615675) (lf 8389615675))) (node (node (lf 123156108132504) (lf 918841539252813888) (lf 123156108132504) (lf 123156108132504)) (node (lf 57729796874309) (lf 954865387127341114) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 127557509644336) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 1044926379994775590) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155205) (lf 3490121) (lf 1062977068025610344) (lf 1155205)) (node (lf 129205167038635) (lf 8855355973274968883224) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297862) (lf 138554572243056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 846774595607740424) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887797112474035109892) (lf 3375485) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16443220149) (lf 1080969471201902620) (lf 16443220149) (lf 16443220149)) (node (lf 1728711) (lf 9298239993616737894484) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 8781587005880947834894) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759301641) (lf 1597612) (lf 31337759301641) (lf 31337759301641)) (node (lf 1441187619047669808) (lf 8855392005370522796062) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 130856850292846) (lf 1826975) (lf 1826975)) (node (lf 1711436586065756252) (lf 1071984265401319528) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 88255274414891845003001860) (lf 927853686511222860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455598217) (lf 1144046258291196016) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 122608298721342) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 9002812842170206535722) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 927828389891653660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 8855446063959214129210) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 8781587002582412951560) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927828394254614662) (lf 10200834072) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11585104751532957909034) (lf 1080987063388209180) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761931) (lf 122604673761288) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 103365234393126) (lf 16980549875) (lf 16980549875))) (node (node (lf 3959676955) (lf 13423108168) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 7084387486198430908456) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 1098994318561935396) (lf 942183) (lf 942183)) (node (lf 14093884496544902398014) (lf 855774093315014692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1324080283297005574) (lf 1144046259834699888) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15772278987) (lf 9298023803242437673012) (lf 15772278987) (lf 15772278987)) (node (lf 16175145191) (lf 1062965524495695952) (lf 16175145191) (lf 16175145191)) (node (lf 3227941) (lf 134148203675696) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261111943) (lf 3539297) (lf 110512261111943) (lf 110512261111943)) (node (lf 130854635782310) (lf 112161729380380) (lf 130854635782310) (lf 130854635782310)) (node (lf 132505178579145) (lf 8855365002464456196160) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911055) (lf 9002749775282748817420) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 1597468) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 1144008873956327454) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 1044957718492545036) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 130852622024752) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777367054) (lf 16107044931) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172895966150788) (lf 12081004596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 950367284923760682) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17114603713) (lf 1062939679261130788) (lf 17114603713) (lf 17114603713))) (node (node (lf 31338833174537) (lf 92369177608216) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082829) (lf 109964048269376) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742795) (lf 846754804398145544) (lf 7315742795) (lf 7315742795)) (node (lf 3326257) (lf 1071984262045827120) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 155655) (lf 3227961) (lf 1044938479589195826) (lf 155655)) (node (lf 57727649128485) (lf 918828892184739864) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 131954281152576) (lf 130306155323589) (lf 130306155323589)) (node (lf 7181262891) (lf 103364831543304) (lf 7181262891) (lf 7181262891))) (node (node (lf 756688309476966532) (lf 3309923) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4362477609) (lf 837768490630152220) (lf 4362477609) (lf 4362477609)) (node (lf 1080987069898670284) (lf 9298113881832055013440) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946257) (lf 801717703244398604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 112163272884252) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021045) (lf 109961766567966) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224371956932425629850) (lf 1004393985898496014) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089207) (lf 882803394237464626) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282383) (lf 17046683683) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302181895) (lf 12886310976) (lf 5302181895) (lf 5302181895)) (node (lf 7047258149) (lf 1062972119015325738) (lf 7047258149) (lf 7047258149)) (node (lf 16980385985) (lf 1062952877159186468) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 1062977062656868408) (lf 7158066364012550996100)) (node (lf 127554691580040) (lf 139648178307096) (lf 127554691580040) (lf 127554691580040)) (node (lf 100948774286038799349235726) (lf 123159127523406) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788193594314408036) (lf 7674593206973476683784) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624254603) (lf 3441009) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376418857106) (lf 900822184887795740) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729171) (lf 8265069198701746569292) (lf 729171) (lf 729171)) (node (lf 132507192107217) (lf 855761998687109134) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080579607) (lf 918841536971112478) (lf 2080579607) (lf 2080579607)) (node (lf 1432213954964701214) (lf 8265006123018195828766) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 16980353237) (lf 14966587440) (lf 16980353237) (lf 16980353237)) (node (lf 16980598971) (lf 134153036365940) (lf 16980598971) (lf 16980598971))) (node (node (lf 319523) (lf 1080969474624847936) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 1144024268058640456) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 116010422566962) (lf 15369543845) (lf 15369543845)) (node (lf 3195149) (lf 1071947978161717286) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 1099009163579523182) (lf 13221798021)) (node (lf 103915460059301) (lf 9371954879332323426328) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 7822284280641524072506) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 1044909887320424456) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112161729912970) (lf 3506557) (lf 112161729912970) (lf 112161729912970)) (node (lf 31339638497305) (lf 927853678659469340) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826967) (lf 9372081019704308629600) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 90170691354660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056277933662216) (lf 12080930868) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 175926222979120) (lf 98967321215016) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348688) (lf 122606552743972) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16980599021) (lf 846768000416923684) (lf 16980599021) (lf 16980599021))) (node (node (lf 99517145063557) (lf 1080980466318344227) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044945627757707400) (lf 116560312827956) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15503777959) (lf 127557510332520) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 7674701312056231444522) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 12819194023) (lf 11274616860) (lf 12819194023) (lf 12819194023)) (node (lf 7583965261) (lf 7822320312737077985344) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090831) (lf 7010402336126691033100) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435940873) (lf 954870333587488792) (lf 5435940873) (lf 5435940873)) (node (lf 105016045559987) (lf 92369580261406) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007643) (lf 1004417075240370184) (lf 1007643) (lf 1007643)) (node (lf 16980549861) (lf 103365502828586) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 13826023502) (lf 12550627467) (lf 12550627467)) (node (lf 117111747322053) (lf 7600923341861002149928) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 116011094556710) (lf 1876163) (lf 1876163)) (node (lf 17114816751) (lf 801730897383931940) (lf 17114816751) (lf 17114816751))) (node (node (lf 15503532199) (lf 864774695634042904) (lf 15503532199) (lf 15503532199)) (node (lf 59928551710789) (lf 9298167918430513791028) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145189) (lf 1071986467847127148) (lf 16175145189) (lf 16175145189)) (node (lf 3211559) (lf 129754989428784) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 9003074055346641010738) (lf 1204357)) (node (lf 31339370061833) (lf 1080958478770372632) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306155323533) (lf 116561655005256) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 1071944681372106760) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812294652502150) (lf 3228009) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369155863667154984) (lf 1144013269854748700) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1745107) (lf 9298239982621621616704) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 936852085981970444) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295670931) (lf 123158389325852) (lf 14295670931) (lf 14295670931)) (node (lf 139100905971885) (lf 123155906297886) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389402717) (lf 116011094360078) (lf 8389402717) (lf 8389402717)) (node (lf 2023669) (lf 104464342564920) (lf 2023669) (lf 2023669))) (node (node (lf 8191210140627843072142) (lf 864793393975787578) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 14228488276) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 14965735472) (lf 7852564549) (lf 7852564549)) (node (lf 1144052859925168320) (lf 9002947946860493013028) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 1071961177536184382) (lf 2483134469)) (node (lf 1342130966965346338) (lf 9371783742546483036184) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 131405666967755) (lf 123159530176596) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 74770549178376) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476885643) (lf 3178869) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412517) (lf 1135009369000722460) (lf 64324987412517) (lf 64324987412517)) (node (lf 974931) (lf 9372081008709192351820) (lf 974931) (lf 974931)) (node (lf 16175177961) (lf 103363622928398) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268893331) (lf 1135014319085289502) (lf 10268893331) (lf 10268893331)) (node (lf 12819325087) (lf 8265042151815214858270) (lf 12819325087) (lf 12819325087)) (node (lf 794719) (lf 14161510560) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 936856485370658884) (lf 16846315707) (lf 16846315707))) (node (node (lf 1368227) (lf 1135012667535679552) (lf 1368227) (lf 1368227)) (node (lf 114912455614661) (lf 1080977171810222158) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 14161510456) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 1062952877293404198) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 8707800055974254477374) (lf 4764803079)) (node (lf 130304812884139) (lf 756691601501437980) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436465229) (lf 7600959380553625829434) (lf 5436465229) (lf 5436465229)) (node (lf 9298226494919463764140) (lf 1062952875280138248) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480971) (lf 3408255) (lf 10671480971) (lf 10671480971)) (node (lf 1405154423310975000) (lf 1008919572671741980) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1108007568218308758) (lf 122606285029384) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 64329148440629) (lf 936838893184614436) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10805780617) (lf 12483584058) (lf 10805780617) (lf 10805780617)) (node (lf 106115624304800) (lf 112161460944936) (lf 106115624304800) (lf 106115624304800)) (node (lf 15101206689) (lf 122606552809508) (lf 15101206689) (lf 15101206689)) (node (lf 16980549821) (lf 9002758795676143108132) (lf 16980549821) (lf 16980549821))) (node (node (lf 125905692565637) (lf 1080987063388209219) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302231115) (lf 139650057355316) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243881) (lf 130856045215854) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408159) (lf 1098976173398310960) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2751668233) (lf 3318163) (lf 2751668233) (lf 2751668233)) (node (lf 16040583339) (lf 927833887449874460) (lf 16040583339) (lf 16040583339)) (node (lf 7584096337) (lf 7600977398250670227520) (lf 7584096337) (lf 7584096337)) (node (lf 17114734831) (lf 87970325921804) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219405) (lf 1144021517937393688) (lf 5436219405) (lf 5436219405)) (node (lf 138001394393267) (lf 8264898036627138740254) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810635) (lf 122606285062156) (lf 1810635) (lf 1810635)) (node (lf 16443547829) (lf 10737877040) (lf 16443547829) (lf 16443547829))) (node (node (lf 156136825397274) (lf 14228676692) (lf 156136825397274) (lf 156136825397274)) (node (lf 117111478853765) (lf 9371810772940340330536) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 1062972118746890278) (lf 1892515) (lf 1892515)) (node (lf 140204578889919) (lf 8707664933691781955620) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 26940786663461) (lf 1080947480969052184) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947140) (lf 112162668904506) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145161) (lf 720652915320127496) (lf 16175145161) (lf 16175145161)) (node (lf 3195179) (lf 936856480001851440) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3244351) (lf 127555966140472) (lf 1204359)) (node (lf 92919941079177) (lf 105563317338136) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629901) (lf 139651399532616) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 738665109437841416) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3244397) (lf 2885787659) (lf 2885787659)) (node (lf 11289920812058490978322) (lf 13690830876) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1744981) (lf 8855355999663247949896) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 8781587004781436207116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295670917) (lf 139651063988252) (lf 14295670917) (lf 14295670917)) (node (lf 1135012671898681516) (lf 7084387480700872769566) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6241820701) (lf 1062972117136277518) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 129753110380600) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454623) (lf 1135014320964337722) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 17047060606) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 116011630624816) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 103365233475622) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122437) (lf 3408201) (lf 1062963873886077008) (lf 1122437)) (node (lf 11611234443) (lf 9371810764144247308312) (lf 11611234443) (lf 11611234443)) (node (lf 131405532717255) (lf 131956428636256) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823949) (lf 936823494652854280) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1946263563) (lf 3449251) (lf 1946263563) (lf 1946263563)) (node (lf 16443154611) (lf 927847081589604380) (lf 16443154611) (lf 16443154611)) (node (lf 581655) (lf 9372081009808703979598) (lf 581655) (lf 581655)) (node (lf 1085498367919587536) (lf 7674728318260832927758) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671546503) (lf 1409059) (lf 10671546503) (lf 10671546503)) (node (lf 1144019871287689374) (lf 9371864810638310735902) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843423) (lf 116012436684880) (lf 1843423) (lf 1843423)) (node (lf 68727732084845) (lf 1071971071261786192) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10773132748219717271556) (lf 918844288233209928) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 114912455614601) (lf 1080980470345105492) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 134154579509304) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 936842186350526506) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 8781713156148537688168) (lf 11208302727)) (node (lf 130303739076749) (lf 864777994168942620) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 8265069188806141919290) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574823) (lf 7674728314962298044424) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 113810124955783) (lf 3539327) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638576115755) (lf 1008922871206674460) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 1004396184519131144) (lf 6510288969) (lf 6510288969)) (node (lf 64328208916533) (lf 1098968479770247204) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1946378259) (lf 12886237248) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 131952670539816) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1004417077119418404) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 801730896981262372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526037914533249156) (lf 1144037461594194016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 7527136372163099492404) (lf 13893214411) (lf 13893214411)) (node (lf 13282128667113555558440) (lf 1062972120357503038) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522847) (lf 127550328602672) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869319544422404) (lf 3473761) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040386703) (lf 1134999473395925020) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573321) (lf 9371864829330008408128) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943823) (lf 1062937482385784844) (lf 16040943823) (lf 16040943823))) (node (node (lf 1225023082331226124) (lf 286748) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9224227824150620029098) (lf 918828892587393054) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056415) (lf 116011094343692) (lf 2056415) (lf 2056415)) (node (lf 139104664330421) (lf 114359947362352) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960965571011592206) (lf 15033983072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 8855446054063609479208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 116009885696042) (lf 1990851) (lf 1990851)) (node (lf 2089185) (lf 855774093315080228) (lf 2089185) (lf 2089185))) (node (node (lf 31339370061863) (lf 86871619387416) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827939109294114897932) (lf 131953878499386) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855486620552901755048) (lf 7674476113383164837896) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178801) (lf 1071971067906097200) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 936853181466918968) (lf 1335435)) (node (lf 92919873962120) (lf 116558433779736) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707854109071898132620) (lf 131955086458956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478797) (lf 8781388844198808289288) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033517067) (lf 3285391) (lf 5033517067) (lf 5033517067)) (node (lf 837768498751226002) (lf 16107044892) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832804037) (lf 8855446071655795523656) (lf 14832804037) (lf 14832804037)) (node (lf 13577312605488242360368) (lf 936836692953399310) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 116560313335940) (lf 13087522846) (lf 116560313335940) (lf 116560313335940)) (node (lf 69823350956063) (lf 7379562407478526738462) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 122606687879206) (lf 15101305045) (lf 15101305045)) (node (lf 8523833403) (lf 114361827065936) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008911880453079192) (lf 927847087293972544) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120437257) (lf 1008908582655885370) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 127558314950704) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 801731996895559718) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3539273) (lf 1071984267280367720) (lf 11074117765)) (node (lf 129204227498123) (lf 9371864807339775852568) (lf 129204227498123) (lf 129204227498123)) (node (lf 8191291231262545068174) (lf 139654083887216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 7674647250169005228040) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835723) (lf 3391869) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443154597) (lf 1135012667535654940) (lf 16443154597) (lf 16443154597)) (node (lf 2023635) (lf 9372026969911710318676) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 747687708834709540) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261038683667218440) (lf 112163273670732) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1441187619047669808) (lf 9371900839435329765406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 134155385176180) (lf 1843297) (lf 1843297)) (node (lf 1711436586065690716) (lf 1071986464424575084) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10773348927598900822020) (lf 1080976073842098252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595131529) (lf 102266661453876) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 116011631607876) (lf 16577847527) (lf 16577847527)) (node (lf 3522841) (lf 1098971775351849002) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 954849988058529820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 9298167921729048674362) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291535) (lf 9002947931467330224136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1006739465) (lf 10939990040) (lf 1006739465) (lf 1006739465)) (node (lf 11585104751532957909018) (lf 1135030259721961500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007709) (lf 116011094310920) (lf 1007709) (lf 1007709)) (node (lf 16443662549) (lf 936839992696242214) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579283) (lf 13423370312) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 7600896320263237877800) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1099000915631702052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544365527102) (lf 936838887815643172) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1324114368224616482) (lf 1144052854756982908) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13893197963) (lf 9371810779537410097204) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 1062972121565462608) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260709) (lf 104466221613104) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92919001325701) (lf 3162467) (lf 92919001325701) (lf 92919001325701)) (node (lf 130853293572238) (lf 113261241024540) (lf 130853293572238) (lf 130853293572238)) (node (lf 132506252353737) (lf 9298086860234290741312) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718415) (lf 76969572433932) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237139) (lf 107214866432028) (lf 1237139) (lf 1237139)) (node (lf 9224227823600260169882) (lf 98966650126366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 1071979316256817164) (lf 1728667) (lf 1728667)) (node (lf 8523800691) (lf 134151156957232) (lf 8523800691) (lf 8523800691))) (node (node (lf 88521357615255) (lf 16107724912) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 918833291573428276) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1004410480452206634) (lf 1876069) (lf 1876069)) (node (lf 2072817) (lf 1071946878650089508) (lf 2072817) (lf 2072817))) (node (node (lf 57728185999399) (lf 7084306412609045069848) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871749) (lf 112163071557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 7010402333927667777544) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 1071986461069115440) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p38403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4442873c0450946047a3c9d0270bed0b4603181ea83a7011485341c99c96074c88382d10432396472281c91c5a06a40f68e3704aa094c72d8df70bfe1a4c04b82310fda1e4c3fb828f067603848738e52a1af435c3f651079c960ae4887488f9166223a877c16702ca009a3cbc32905e90b460e48e271c5a06a40e981ed044e166c16881df0fce1e5c3f78e4b21fa0724716910721dd44460d487e50fda0784879c00504611e9e45d87a685a343cc0e48e2d05a2441e04b910685a3074c71385b51cba156c0e48e2d035207b411887ef0f2e1f9c0ee80511c0209e472981c91c5a06a40e981ed0ab608c43f68793100639141688e3706760b32879c1d3044e166c88b50ef839238b40d482310bfe43ca3c8c791001107260e990ef2222072488bd0fd1c9544560d385b503bd444e0708df6a22343bc887c2d116f944360b282f8a217069c0ef81dd0b6a014472e82711c0144262d691038d1a174a14ac1ab0d720a52458c8b11166225a87fc35706fb10541be50fd835a010c15c81d88fff10441ff850683a7074c72547bf91721ffa3d1c7a30f7d43ee280841ea1db157c44988b910fd439e1398e00a1cb1c4426750db80be133a85fc35706f942f603184ce96ff16dc2fb41d38572074c72f82d11c6e432472b858f0fd2166c2d08e591cb61a4c85e8df7083a0fb45bf8247113638b285ec1ad007e094c0e8489b8bfe06a444d47e9835a43f20e9c1ad0b4a1fa472582bb048e074a3f4c5a5035a436c7258e2d21ce396c2ff90e503520aec12990c91bee395c04b83ed0b164422168c2a905a206b487e87e9220e0b442d091031c5a38dc2cd8e591cb61a4c85e857f0552432472b90ed1137025c1f691088fd30b4415481ad03a616843f442d1a1da0b4416a82a9035a226c72290fb217e38fa879d0e71cb5226e44d8e3f21da0b4416a90f2913739141568e5f21da43bc1688e2d1c96094c6fb809704aa396c2ff82d71ca6070c71b90ff1136086472c85810d26442631488930f261fb4118489b9c5a17fc0f68e2704621fbc3cb87e703be07742da80511cba09e470047a18f42226a882c8b90fc943b60d48e2d21de06ac71f81a921da38b2881d0ef0fd10b4615482d1035a440c2d090e703a5440e15482d1035a43f416891031cbe1fa48778e2d217a396c2c482a92192395c71b859b1cb21a4c88291079bee094c7255105812e0fb48608232a19306b402385a703ad1fa672d82a9035a43240e88e57007e1fa46fb50bd9cb60aa471b81ad0bf617fc72e8e2d21de074401f82712179440e15481ad0b4a43f602181d6a1cb440c72d42d183da0b4471f8e45055a43f487d8e4b1cbe38b40e1825304aa43946fb8e5b0fda1fbc2ff87930f2e224c3f390ff220618a42a9858103be396410c8e26a20738dc34987131cb144064498628a1d743ac3f247e9883a0fb45c5479b8f361fa2444d0e30bfe1fd42af87a1111143ee15481ad055a43ec72f50ff87c60fb48538e56a1fb0aa40d682ad1c96397c12390fb808616940ec50f986b2017c21d85c10729430e8618e2c85a306b4154804305a207642b2905c85a3391487990ef1c5a040c02181ed055238dc725825305ce37dc7298119012e0cec09d822d0fda1e4c40182d0a1ef192487ac60b0c1a141a879c103055206b414f50f186760a3a877c2471c9543b615481ad21da158c2b28e4b05d60a9400e8244a1db0aa40d681d9001a003c86182a50ae20912875c79321d3222c2e950e784aa392a872d0e1045e37dc2ff82571cb5438e2ff822ea1c3025c11650df8fce437645d87eea1b7074c15d8e4aa1b31ffc86bc8b9100543561ab80470b4e0de2869c357008e169c1bd50d18b5e433e0d381de900322e43f644239176200220ec42309de1072866c3db083d1ea63d4882f916620ba865c6bf054943260d680470b4e0752863c897218b22cc3ee50c385d6392a441c79b1106157a860c6290fda22e444950bf853e0a84007856503b142f66fb80e11c01194628f85508c9b19342b18650993723343e64c93a17a324c64b844f1935324e233845b192542f6236846108aa32a2854c04d215102c60588506907722ac41d50bb8a6e42e624784ce9c3b07ec0f78e1ca16f14dc23983d7087d42d629c9088a04f0ec42674fd99fb21a5c34a90269fb33f5c3488fd8a167184c34050b185fa42be398872f0af942b683c81912157058401350a98b5e078a853c3570946168c1be46138c26184428350a590e6176e460885a8bb3176c2a985d8a147058405950a18a2e126c0b6909f90ba427645b87c4a13714440b6854321331f0c84bc8c110e542561e783f0a1270f7c22250918a76133c3b285068edf14ec267876f0a0d12ce25c84b30eb9423e29c838907ae11c421f508d846a0a02845c727046a0c2417d50898712110a843c389210b14dc23b843ea1071c9c3ab508184e20bea83fce211c5e07fc71c507d8a6a057438f817b20f71d743eac7d510f6235217bc15b05bd0bd617b850505e9198e2d686030cc541e609a815f032141de31886410af941d61468467017603da839c6330c8615f2838c163031541be264906d810a0f1a835c68b0d0e40f2834c52f09a2142c2a250679cba396c3448e36a0cb14bc23784d90a91418e286852f08ca418626c8540a0bf028c0538506a0bb040c151505b834a06ea82cc03d0189) (ReplayFast.packedGroup 6 0x21ec3e68879228605e28bdd10f024e21f40bc87d790521f5a8bccf0d1e4e0ac476451778a221364887814322eb21d48b9c8b70f7145c638487050af945be46088bf0e7d45b640e8825119a21ec3e6887902f213842a247bd8f7a05e2328c651119545ae29e832f20e1454e299851122a545a629e85c5865e171289bd1370f99459e39587290af9459624987290d8d458e29d872d06661dc28b0c3670949457e287852f103a21c445e83430a8e1a5439f515d879a10828adc0b502e1456624784a4a2af21ec43c515582060a7a8a9c4d9226615128a8c15b02dd453e3ee87b6a29b0554093864b02f1452e18c8342812304dc1c684ce811f023c0058090a2931f348a3c8cd228b20741a15143895a15128a0c6df0dda44fe33a867b0af944f603883a6a2771b84377857c9bef12346fb51398e3a1cf289ac533226944de46688709c4f14cc71351358a8a21c44668e278f9a232c71350f38a6643ca716c51d1c59391626a848d1c8944ce1a0912b90f221ec4124e598a163962893c87122472334465511d81be05b2889c2430af938b618f8e2ca21f13642a2510b8eba232c466881d0681441e18f853521e7143c3278e57117e12ac46088730a89438e1c483c8a1c3230445f50c38a6a0c6c0ae8178a14f230c42e849ca12f21cc834506790c221ec463873c9cbf1cf4402906890bb22dc42e4e5b8a2e396624684d1093a42948344e578a661c64327875d117e23044674e45893a050c42dc85b11821eda716c5330e32193c45f88c10f9e233c713c17909721d726fbc49d10ba22dc3e2816e912b1cf42a28805a12e22fa3f6c48f0dda184c2be46e78dba1b9c2be47e5a13205ba3eec8c10f851ef61a087958f9a1946466881c8c9f1c6439e464b82de189e3e685c7919a1f022e2c13120e1156e29b86508ab30e041d3441782c2062a0ddc03303750df61ef90868623171c2e284ce85a306bc2e382d083bf077c72542cb90f61ef20efc24503be38dc3258e530392386c72282030676105c3ec87db117222ec409880506460b2c0ba813b1c160d340cd42458392386c064855b1c7d077e71b864b1ca6032471f82d71c5a077c1348e012226192c72980c91c7e0b5c71681df04d606c472582d51c6e072470d90c3049a091472d90670bf2163418887db0fba22ec45987f9112e189c39a87ed051e0ce418a43119c6e072470d864f1c6e072470d864b1ca6032471f82d71c5a06c416a90c31cb6163472582450bf2077c1359067049a06941be81b9112a0aa445d87f9051e0ce418841df8c96394c0648e3f05ae38b471b81c91c36069471381ef0ab238041388e5d0b6a077c3f288b90fb2395c72245599c6e072470d8e2703de032471f864b1ca6392c16b8e2d05aa069406580510506077430a87e50fce22e445d87d90f2a105c14982451bee00bc04a81bb0ab20022122c1b1014a09341224e57819238fc0e48e1b055607c420b4ce5834a0b5c871464b8c961fb60e48e1b1c6e193e1018e448c97032471f81c91c3606943278e2704ce09d41398e2d1cba38043f787f111661f74325437d819238fc0e48e1b082e0abc72f81a5037600a4019837d1cae396c83390a707c618a2327c0c91c7e072470d855b0c9e38b40e48e1b082e07843ec8e01117209e4883464f84de39742da90cf0fca22e43ec80c91c7e072470d864b882e156e1558e44882f072470d81a5036e06e40148033005e16342c88e571bee396c72f8415214d032620b8e270c9e44ac06487d911721fb43f28e450392386c71b8203034a442c0ef81dd1c5a156c8794417882e394c327912b01921f6445c87ed0392386c0d2826704ea09cc8938e2c882f193c89580c90fb222e43f681c91c3638dc0d284171bee0384700827704d2397471686032265105e71b864f1c8a0cec89581c91c36080c06487db11761fe4147868321c238b420b8e0104ee3974833868d1c96396412c85950c95105e327912b01921f6445c87ed0366072470d81a519ca339c04d8e4b046217fc72d8259018e105c01e80c3003a417c36282a6a1c3193c0d9826b20ce430e30780a504a20912327c64f21851d562da91228c9f392c0e48e1b05aa06946728ce705de0bb432780c90fb222e43f690e121c637dc72d911d04b2031a327ce370392386c7228203034a339467382a90562397c887913503761f6445c87ed21c2438c1178df71cb617e488e82590eaa167432751358392386c6728ce7226d03267258e450392386c71b8203056644d2063c0c7001a032289bc5930b1a395c72d80450ffe429a89ac1c91c3606940dc81b70b22443c72f5133812e08c2325c1b302060acc15285710ea2192a898c6c3099d44be3838714a25b06940dc87db11762014167512b9c8a072470d82b11cbe432e0d990caa24f397470087ef8c06449a0f0c051034a1fbc0f085530ab606e489091268fdf06943f287e7117222ec3ec87ef03721554893512980b6133a865c103056e432a893c09b046144962fa8714a24706940f881dea24320043ec483190de20c288fd1050fb1447620184170a0d446e081803d0231446620985068c5717fc3155117871a009a116c1a5013608b43f888b30fba06fa888c31b15fd41760d9905ca21f072470d80290066395c2518103023d0df62ce81c91c3600a4019802f1cae37dc1ab84a306f9441e72e85b50c06)) (q (ReplayFast.packedGroup 6 0x150e2978542a2c314948b052058262062a3b0c5330ec147c623c91f0882f14f420b5155836645523f7c1a90fdd424e29c909283b306b40ec41d7835a075a1bac35706e90dee1ab837a8d8f124c36341d5835a07520e8c1ad03a107ae0d781ea8aa314dc2a843e186b60f821bbc35706ed480e051905886f30d5c1bc443f8a7210fa1cac3590729110629c8440887b14e421e44438a72110a222c53908891dc629d87709c37072470d4e3f819238fa152c1b305490a9e0d982a6854706cc151429f83660a7a150c1b30541063e29e818e831314f40c450718a7a41c20c5c53d0315063629e818ca2cb1c2c8b250798a7a41e2900c0d3004d47fe2f78714832314f40c851fd8716133a8bac17709ca109a830c4d90a5e05148ba9060a3f70f5c20f51f5806a021a8f9c5390712133a8f6c7590e321e3c39e85ef228f1b2438a510f8772133a853c0b506ba186c20e4b9b8daa2e6a5dec5370a4211ec2a84bb98a3a4542502c6d514092ede463884d90f621325cdc48d0a3a2e6a5d3c861118d2e860aa816e973f166c2fb4b9d8e32147439e48958a5e22525cdd0a70e792e0e297910e970319bc8b14a058a3a37da465c131232115162978544917f0f5c2908473083122de46088bf0e7912963b984a490f314d409381789053145c8a8482788a2469a252cb45170e209c8fa8b87104e2d14252877f105221e45cb871f063a1e045dc8a0d05120cf488587b9904212e425588b70f72050a414c82910f3232c8fa852f23e62ef4508828910f1232e2978ba1140a0a241648879a36e443a413c8270f022e42414c781173d209e5c3877f094a2d1443c82c3170a209c08a8b970a5e1c7c18e91ed095613443ae8bb711960a248a348278a5e2e045c182890e3e0c748f683430956209c3ae882911ad2e6639287230af921e62888b870efe12945a28b9910f247cc5de8289068e1f0c40f48798a2214bc5d08289068e209443d887920d2151c5ce84630dd2149c8b08b9a973314445c3852f0efe12945a28b9923e62ef48fd8ba6973314442978ba1173247ee14491b70a8147e627985050ead20e645b8838893712348a8909f093547de8ba813ea3eb0b2450151f3863a1c7c8f684ab22151f2e41487caa29f145c09f914f22a147c63389088a3df233429988cb0eb947b6288852f0a8a47ae43987c391821f0c8a851e98a221c7c8f3c15b064244d689a91e3895a12ac83d50898a7a036c84451e1891a126a252c781094947268e48346a3bb1f7440f47af907222dc3d751b98a2e05ba8d3c38107551f3628d91a6894b2e442528b870f9a478418f91df14051f365c887cd09a22d142528b8723ba2df408a8b8e8f9b12945c38b4523ba478c3938b7d060e04545c791e10a2214d43bf8b930a8a21d445b883910f221ec45688731182212443888cd11961f341448155063e44d40bc817b09c6048c25b84b901961d84329865b171a14e48dc91e70992111427783d70eae2e2c30d91d507e9479e3bf8b930e2a172c8f351b9888e11a48dc51e78a721a8430d875709da14a42678b8b07122e248f2c35f0749478e3758b7ca3bb47748f0c773172d477628881550a6a0c7c8a191dc8f3b0024437879ca3bf14440aa917b8a6a45ea8eec2c30681476e0938142a3b30c7c1a051d787b6141a8eac0bb17151276246849ca3a721cc8e8c8c10f8605c28e7c7dd0f5912963c084a4a383146c8e0486190f621823d9c8290f6547368b987aea3971ed4427c8cd109d46f65c9845b08ce2e341eb8b8a828f46f434f413f828e12b409f45c58a6e06542e251bda246228a252caf5237a0c1c5be84a5172146fe27384df02dd12965c3852f168a0b0c252832f237d47260a18baba2e62082252c5110a5e2d1416181630a7a04c4197819101b6033c06a8287068e209443d88790a8e41a45d5848f0dd2149c2528357008a043449c8026975711645d551c788b2144429783cf238a1eac3d888cd1156213c43b84270952150a8b0c48f22c1471605d844f01ed470e34f88a9915622a28e0c0bb02e546f63b98b97170e46f457a4f9982a605ba7aece331f3207cc7ae51bd865e2e44393816305f60be40d9853d168a46f416482c3127a280c5be81310532064405580d50222009a8dec533237a46fe8e091bf1405470629e81a320e146fe0919176a37b058c29e8533168a04c40c880db0a222e341438459236e151a8ddc4d5028546e685a8b88a0ff3e7410a907ea36f21e443d8825068d46d631d85290ead1ef629a87bc8f2b0c6c09383410f2a430a8d9d0e1103d46c628e816f235f453c0a151ad864241ee299907aa13b1ee484e816ca21714cc88551ab822e043c01351a98a4e1d5a8d3c0bb02d946961eb8506a347140c21051278a5e143c38c9126a3431f2443d88c6a0f741ec0bc46518ca20d0a8cfc71d20cd203e460880e90cb12341af84988977233443284baa33b1c2c386857c868b44ac1a2519b9052209a8ccc8d310ab22ac42a519789ca05c28cac0710289464e1468346a24f1d748938544a32314f419990708a83135c2348540a31f124c283518d88d6462e03881dea313417c01351879012157c44f8884a30b12dc0a04e2780e205022e3c1550e320c840b785c71c4d460e0b785c7119545f629e917ca303057c013517f89ae11ac2a1517d865641c2887c511221d450e40e8825119a) (q (ReplayFast.packedGroup 6 0x44740bb533581c21a7a999c81b0f81217e269885e906702ec05b800986c220cc0045331807e030a997c0ab004d21064418840902b2e1c3c18814a65b0f5c995c0db088929f63fa8230902b2e3c40a8a029417188c1fa484b8e322e6a40ad32b141629ec5c88b95170e1de428b8b8310e61f740b78517170621cc2ed849d0d961f745dc91e10b1e0d4c438912309ce24dc5cb8a7d0972449c3ad86570caa212c40a832294fb145c5c188730bb61274364887522e605040378071168a29f45c4532b971e29ec9908a02a6532ee4993d09917054c9628b8b83264721cc3ee8ba0a643145c0aa8b910fca2e0a98fc29b0af94c7601d90bea6370d6c283531980ce0f2a98bc86f00114c5603980f8a62721f43d980f8a623142c2a1530f8daa44e2986c5cb0d3d4c2e2668190a6130574190871f226917b62f285ed0af94c1e0f2821ea60b18242be530390d620c41b053018bda0da41e1529d819a4a74214529984860bea5dac0cd02ed29f60339299245128363118a7c9417283450584d91769283626a84d1141906fe0df92ff90661f8a97ec6790ce615f297dc59f06f14be60b080d103114bde32d871922464a5c3af80cb0632063a97ac15502f14bce1ca84cea5e305840678188a5df186c1ae8420a5db1f0464d884f254f4a9c0bb52eb8722036485b51c5a38a1a241fa52e980be0e52973c3db08414b9618c9070a5c72e84970d0990a894b7e8ab8544a5bb033474f52db8142030a96cc72d0ee14b5e1c4843ca5ab499443952d390e648b63ee90e124594b4627183f4a59f231c8ab8546a59b0f3c40d52cb8e0a1b1a964c04106ed4b1e1c0920ea58b142c268845d06be48d2961c4d10fca150a91bd23709394b061bd859f083d4afe0c892bd819e0354013524188ea0f5c92052bba5061d5a95cc727060e1d5a880c86d22014ade2fe881aa56b079403252b38856039434f52b18bd615f2957c5a7217d3b7e7998edf03ea3b3a956c4cd02a14aae42a8876a55304c40a852a7896e109a952c44b241d4a8e1ae83c6a543196c94fc42b085212dc94ec4e502ed4a6e1c48486a5330d748f05297a246213c38c865b0eb612d4215529580ae0882949c88b10fe1982932c0bb24c942b61ae9158859b42b416652918a021d5a947c6530eb54a36362905ca51700dc1145289824e03340a08853a2e6214a42dc85b09394a1e41c83a6a30b46141d552858a2a1b5424e52838a021082940c6ed06da456293fc0cb032149f61fa927b90921f1a93cc5f50bd60de293bc0530111233609380cd119949d60449273802e0462938c8550fa549be5cc8506a4db1b2424e526b8e321d6a934c135099d499e01d80350839499628d87dd108a05b427283f0a4c700f4061526189c61d6a92fc4e70eb9497612082faa4b715f41ee8667087949660b18190a4af00dc0445255803a0462429c7d110a62332929c6e922b205041ae9251896e0e9a927c61b0d3910e6309843907c149361c08426a497174c425888ca493036c21f5247866a0642922c3d90a0d490e093815502ed49063388440a47f14442a2815510e2326c0bb523d8c4e05da91dc75b0972050291cd1e1246f176c439854490bf0d7c8f083ef1092217a91ad1e10bb621cc2a15233826a009a918c7190eb948be2818444a45b46fc39e522b8c461a72914c5f522fe0f1a913c8c30e7948962e58714a4470f5c21e5221879e109a90fc4e5084d48762c3905aa14b150c852849ca4370c640c852198f3a21aa90bc0c903920b0290ac59906f1484e28e913890b7216c0a05211993621c42a4520f879e1092906c7dd1121482e2889206a3db17d41e4917f89921c528bbc71506ba172c1d2517587de138c39f516da2b201141bc514d8f8205ba8a1c6fd0e2942b63c88802a1530fec28350a1884a1c0e272816e8abf1c0c2af509b87120f0a83ec059099d397e1b891589c3b13241e14df78e6a47b23f6c6df0fd923362989174911306a444448c18a1e397a2e3c51d0b8d22ee2979176917314bc8b648b58a6a4532459c5171bed22ae2979142914314f4856489f891a428244ec52f2135224628e816e910f0c8483e48858a5e45fa0ddc5930375024629e809090f707e470e4869840242a20bdc53502f507760d381dc8a9314bc2a4429783560a5a118c1a9046108ce0d48232845f06a4117436186a60d821b1c35306c50d961a98364837306940dc41bf834a06fa213c531084d126624684988a8f14bc2a3475d8a661d720bbc53502ed05f629a817c8ebf14cc3af475b8a661d6a3b1c5330ec510b6298842c885714c421544258a621092214c531085106f60d281bc836f06940db486790f6219a3e4c87b0f9120f643d883c8f3322cc3cc48079166201a425c8bb10d120b645d882c8fb722ec3ed48499156212a3d8c8ab0f61210e4608842908b2304424481b919a2112406c8cd10191e7e40d879e9103206c450486f90362242419c81b10650f5643783d48e07227c3814809913e2022436c8b910d91e4645c879090ff22e444e48139172204a381c8b50e05157e442855e90db21fc2af486b910e157a434c8810abd13a643684e890cf21ac274484590ce13a2421c86909d10f5642183d4908321041ea479f908a0f52004c79f00111e663cc8008a35b1c7c0ae91aca41316bc0f1c1a703c51506297854082f314d40bc520789b2) (ReplayFast.packedGroup 6 0x113c2308c9886c714e429b853d0d061a3c24082d99b02339c30187ef0462344c049941e813b37041cb836306c2123428983e30a5a35ec30187ef045e08c4002809f013a2dcc2d9868f07ea211c40d82d91b7a34441398d688b6714b426185b3088e2d441e145b387ea211c427881b0e3e199433085b3084d2d4629c853708ca113c5a885f31965335e67582a9008210542cf8379072e4d9466b4ceb855206dc67581b899af167c020841506f2335c30187d9100235fa66bcd851b16335a9b2c5870d1a16b49cd81b89bcb1a342d685d49b170eec0788d8099af335c1df8d849aff08c404980c499d716442c385930056370420a81d31bca408c675457f834a1fec3fb90c5100206ec0db81b9000600ac2bf85550b0e16442c68dd904a208c46bf8d8b082a128c9b24dd99bb2378aa12d4251b4609d413c8d6303c2342aa12c6030fde08c4685800504e62dcc6b1541b80a22dca6f5d0cf03ba16d40288da304e2342a6eccce91bd6376425193f6a6232dcc6b446a38b6e14e429d86090d461a025bac0a100ba03725b9c5b503c52ba627585370a7a2ba41858d5096e318d42be4ae98342346a275c4eb048e092467c44eb89d62ba467c4b5f82aa14440b64b518a7214dc5b9844f16e12ba6a0d85370a7a0c2c0d044eb84a613ac6c948878a6e2d52275cae9038214dc5ba84eb26222d540ae832102f6326c438853916a22d7c44353118a762d6a5b0c4d1262113ae0e0853b16b6070429b8b5504a6095c0e084f909ee13ac18c82fb169113ae29c84eb097205f464d887116a22d7e25584590a9113ae29c942516be11642758b610a1e1c6499e854689d713dc27586eb0ead509627c84f7056a0bf25bac1c10a7a2b9a574c253038213e427b853d01d250949a98ae916ea293c29e853715de056c28891d30a8d2dd629c853b0a6e03345ba8b7323d229baa12d42128352ba629c853d15d203345af542382760b4aa10c5370a7a06825b3cb6916ce112c5b2541f80a60372a0ecde904ea35baa0dccef04a634c2a0cc603055214dc29e8097046206843f890c5005e0ae468d402f805e06daa0bc53b0a6e5056341878e9b6714dc29e81a11a7935666ac8db31b1e081c6a75413a0f20d2c0c44d599ab2367c1058d469ab3080c1088d58a81f0cb49ec8086a18f1634a0790c70c5150462d685872736503e017905aa81b025c118540b819a1164908817aa8130e042288426a80f1afc1515405806a4f0aa01c6090c91500602a814b27c54ffe29386e922b119ae33593fd871e10f29fdc52507ae11d431b837108314fe606890a2a4df14a493753f7877e166401d837aa7eb00bc103921ca7e7135c2288542a7e304040548026a773135c9dc53ef89ae15229f6c4a9096e150c89b8178a7d7115c32d93e90eb612ac25a8543255610929f4c8d311aa21548ab84250952150a9f3c51122661512812c5eb0e29408e01d8599077e0de279fd0251faa1a4c8114efd9e7e3bf43498f3ca7a722a443b4e218a4e14a485f4e138022007c0614e119c26081c0fd82131c21384e709820d03ea3882709d3d31c254f9600780c4a7c700dc04653e182060a9a9efc00d003a046a9eec00b002e046a852c4d1214947568ea8a7aa7b71ecc43e53d98326062a9ebc0bb01f5498e82f9262a7ab021424453d384023d029e8d32722a146be26c91aea79f007408f4173807a047a0b5c16b09c205ca51ec46508de28f29e6c42909ba150a9e5c50d0a854f2628684630a854f1e06b80d1004d4f1602093c3814203129e0c0a501894efe0f390aea77b06bc0d68222a77708d417a93ab275d4d769ae8872a773143c2a153b78f9e02ec28d91d0a76b138c21253b38a3e4eb69d69158a763058c0ce53afa2b2040c9d6c04502314eae27884f305f54ea60f385c8a74f0e2421a83c8a74b41e49d281911142140c1c8843ea74b132c09b843f27470f7c01353a18a0606429cfc60d07c14a3617d928d05e942ae9c8818f031a04dc8555359807e4d62505c46714154e762728428a73717549ccc86f0fc54e5e2808418a72b058c0c6539389960f1a9c8c15f026a062a9c7c6d51cb148de2859236a71b4bfc1b0538b826a45f29c4c23504c14e1e09388ba906702e4419538590e62e0a8d7c511235e45429c1c435090d4e0601a80c4a6ff112c9bec3cf08514dee0b1908aa32f465c1fa5379846a0bd29bbc16505454dd636282a2a46704dc9195373865a063a9b8c30326a521e60aa8878a6df188c9b6c71d0e7d4dae1f0850690cf219c4634e458a2a3912944c3812511419e833849ca50b1cac3b8519f89aa145436a919f25094da631e8264a6cf03fc09c5365808a42fa944c07125114d8e26f8544a6c30ed426745b98b7616e4267535f887e09e421e535d908a0fd29add33d0a854d662d0825703b14d5e1af91e0974f2e9c32753558d8641729a9c32926a308d417d534f846a096a9a6c23505f94d2e11e857ca693056c28e8170a68f39846fc80eb1d354d162378546974314445d0531da63a0f0a9a1c7a10c514d060ad8170a67f45cc8dd533da3de21c2408c7c91021425e037813e8c771f7484b41218a5218ec20c411d8242003c08e533b81b6423a99cd2ab08554cde2f783c2a647145c9919068902b20545c3878b172520565c3878d1029216e093815509aa145c42d849d10b2218c64d87cb223b)))) (q (q (ReplayFast.packedGroup 6 0x83c0fb8dc919c220246b445b38b66349a0f4c56d03d2009a671c5bd03d5334e02b805304fd2ba6185830519a62ba266bc0cd1a05334e3f1853b0a7a333e5828c0b19970c845f54ae9860a0c2c29d853d066e2ba22abc557052d2d465a88d8f1a8e07c46b14b5196a235041018d6496a307dc0f78d4e9137162c44d4ae995d20ae46a94ae9805e07b46ca820703de08146ea8d6b19c620262de87df80ae07aa2d9cd1f03ee34b20dac1b51ac6336c0f98d46836b06d40f781f919a106d666982051a81027605587de805f2ba40da809d016a16cc017825b038213dc27c9353101236f2574c1b50b660d2c69846058c0a181c4338740805f00bc0da85b3013a36f4136834b0ff3349c0708d02805f00bc29e8ae715d200bc3fc4ae98b6606d427b84f926a600bc5a448098a7a2d2457387f98a760c845ad402f863208dc0da81c10fbe00bc6a847df8a7214f4134941f043d00be154809d005e1f6c3fc87df101206d42d9834f038202d4132823709ee13e49a9833915d209ac5a88ccb01c2363ca118b6e9997342c68a8d1919331a341474b5196a22dbe29b853d03392d460858111110e1c4c1604ae984421a8c1414887836607949f08577004d21fe0f382209063135c63347e38a7a1f8c3f7c31f063a2c0a3f1c53b0a7a2fec18d8b148fc313e427b853b0a7a4d3419b45b3836a508469844eb803615f216cc71922690a561908b6e836b14ec29e830b060a0c3c0da81c109d60a545a4831b063a2bca14ac1e10a7614f419b41b585b206d4185809d052a354c13c826d1ab650646a24295836a351c14a830b060a0c3c0da82d91a8e027405a84eb0b66351412f94191ab61a8c13b82208b6709a41388d411ab6505c2da828f0ff615563cd90ce85b30b641878305061602740e084eb0a7614f44438555149e29a453c8a7702ba0c6c38f850f2269155629e8ae709d615542d5c31b169115560aa851109d622ac2d9834289d714ec29b853d16da2bac5b78b6916ba29ac240c51d0e3a479a16cc1b5061602742d98d46852b0cec6a741b589d602740da830b016a097c14a82d909010a56154802f0fb21efc40091051ae60a543f044eb89d60aa404e802f0fb244142aa85ab1b4619946b180df04d2342a332c04d16e516ae1358deb1ac5155627580eb013913ae18584eb0a6e14f40d08cce89d7027405a81b509d6186c185825f0aaa08dc2d545b38a6e14f407081a11a0516ae29c85370a7a03840d0941f1a0513ae27585558616155214ac2a9057a0acc6d28d8d05ae0a522aac5370a7a068469344eb861614dc29e82d90902068469d4481849e16ca16cc09d036a0c3c18580b50a7614dc29e822b04be50640778db3034234e4353878e83c314dc29e84ea813b0aa4574809d06160c3c24082d904b2093433287d9100215542d58ce91b0e375c2968d1703c21fbca0e47e19ae650946ca45ab84b219943f187a10fb2200412685b30bfe08c404d94170126163431483e3018a002c01a85ab199516ce29b853d0fc1155615485370a7a16cc2aa87e18342348a2aac2a90cca1f6c3fc87d9100214ec29b85550a5a1f8466e45558aaa14ec29b8d0d0fc30ceca0a828e8ccb06940dd81b90b0e16443f045558552078429c853b0afe1fbc2fc85550bfe06e46f48d6f0fb6170c3fc86811b6a1a0c87845b399b636846b9852d0b1a17fc68581b9224215fa2d5c5390a7a024c06e457f813608c2240c48119ea12041548ae9005606dc3ec8801220a027412c824d1b4235cca128d95055200ac0db87d9100233941598d8c89032ba404e830b09020b62275c1a11a691206154802b036e1f6488285390a6e14f407281a11a06028406e804900ba077468f42d98a6e14f40d08cee813b13ac5748d93013a0b64154802b036e1f64882848101ca34441388dd08903069412e825b09023744351857f01ca34544348d068aff03c42bf86a71b8915fe29e85390142037402486090a7614dc34085ab03c635b420793828903120413b8dd08903374429c853b0c12170c34086a701ca03c468942d9813a364c27582d904ba096c2408dd08a5b14e429e852c8903338429c853d090216cc296c0a1283d120629c8537081e1a9c24342d9813a2ba415482d904a233fc3518cfd0b0e06e43ec9105090209ac67844818b5e078c028827119d90b6604e8d9315d20aa424087db0ff20b62240c1b90b1a373216cc2d9051e1a0c29c853b1b9a374434986150d0216dc6e442d98a5a37441378dbc813b364c57485390a7a33e404e80a505b2120406e805319c112061548ae91b2633e42bf809d04a20b64240828f0cca14b441844818d12120467448319ad2099c6de47e18b1a3762332cdcd1a221634a0d911f037116ce68880e91b89120629c85370d061a24346848109120f046f1452d867636c2240c68f0d12377a16cc0a5055200ac0db87d9220a14e429e80e51a2203741348049262102765748d9319f213ac12e8ceb0fb21f84882880110fe20c466b809d05b214e429e852d01ca03c468980a101ba012402e8b731ad90d8e301823085b3019c29c84c30a6e0f141e3840f0d62121a04ecdc10066164c30d809d09020d842d9868f06c6103c16c45b3890214e429b852d05b211542358cb30c7e329a296c5390a6e103c24142d98a7214f416c44818a7214dc29e83e309060b6429c853708ca) (q (ReplayFast.packedGroup 6 0x32c13d53d9863e30ea9e5c44d241d1bce37986430ead4ed61c88064a74718e42d2825ea73700fc878536f89f611129b2c31103d54a562b092949a0f15dc2b9835b1a0d4abe0428226a39b011c95742e5a39a03e20d4c1a903560b920ecc04303b14d5e79f807d04514d4e1c884cea69b0e3485c43f7835a06c412d43f387e613741fb533797ea0c8461d53118382096a96dc29105c54b460e08264a42b0eec90a52b18b42075a94dc60f0c914a562b48648a50b07941115235819a109a915c053010d48460f28226a3cf15942b88648a2fb0e341e4513788964f2a0ecc5a103b1448611a928ca23f08ec17d50ff8c360982878c5a503ad438e1c88444a18f14e41c490b8a14b08d413e506d81b2009a79fcf3f0451419e0388c14a0a701c45f65051900a44e27ecc1cb04c93e26317857c9e7f4a540444eff889631f2722c97b12fe009a716c3c725360f2a708c057011537ae22084450712122a6f4d403250a192258ec31b17f51fbe3f78d731639378e8d983429bbf11dc8714dd99e36153c8144dd7850e2d126eac289168936c66d88f0c9ba33bfc2a78ff89b8b371439f4dc99b663c8a6e2c4df25a1370631180c29b7b3bc46dac54f1fc536ce2a790369b63153c80a4bb395fa03345d942d7a05a3f1416b90089b4b0d6424884ce9b4707a40f54da1826601926cac6af26b208a26b9c31b1ae5364e1e483c51217166485f49099212242c0134d8f91fa23e40134d8d81a6424a6c5c91b123e009a496c92d125e009a6c3c32f2729361623b85509b030c745514d7f8a264d5a6bdc56f035e06c42ba868104f935ce18e8b149adf3f6479f4d6d8daa39126b5c51926dd230636a88c083d306bc0f44d698a1642926b2c13528250f561aa83d48f3f0d543cf4d1582aa38b22d1c53b1a290b762d182dc9ac704c49ec41bb87be4fe20d2c1a50375356e268850b246935060988d409ab30a6c8b24d538cb64ed43af4d518e320c7c89a4d47a29205ea6a2c44308820e449d14d41832645f269ec4510702109221cc507015a10e269dc05907660e52693ca0509ce2e6a68fc1630a7a1c9c29485069a33058c0c44d17879e502268ac49106b2344e38384ce9a2340a419d901492871b54833493f927e188c4a14d0b8a3e4562683c7330a0d34160a584ce99af41447f9868920a521ee7088cd710f63d2c1028e289a070d5c1ac83c699f74e4c0a84ced864226f63ae89b9897205e2178c2f10a0d26de1ab83590be641b2090c447177604844db844b08ba26e24dbc9bd08a226da090c35706b6048266bce111c723d840f98f9c97770d5c1ac93369763142c8e98b60975f47ac9054bad838208a25d1d00b20360aac7c44b6f933a0d7c4d14afb860a29fe0e082c09167119c915447988f2426a16ec4a306f50b6e16e84e705b51d0e2f192b08e77135445940c38e76137c3a1409d813a13dc27c802f1a32030c2aa8b84818714dc0618a7b23d22e42061c53b172d0276017853d15ea29fc061802f1a0e2d1427c84f70a762bec0aa8b6f17462eb4288854710e2326c4278baf176203340bb84b70856109c30083cf172e344495082fb172602746898d0519da1acc8638d16976300bc29c8b8c975f365467d80e102f52eb60178d1496df33e453f802f1a0e2d141a78b6f174b02142fa822895f700bc53d4a7f818600bc6838b4519f2131c1a58baf02a202145d18cef1a4e34e40708bbb1a061ad41398220818700bc26380c31a16347c69e81510a5a0c6429c853b0a7a2bec5d28bb315f22ec469d8a7e974b14f466b8af495f714e429b853d15f6335c5d64ba38a7214dc5d18bad08aa2e925d1c45908d62e8a69ec0c3069633e269dc51102aa0b62691c547226e05ea68fcd0b005e341c5a28cf901860d2c3c28bbb1a72342c26381510a5a349c0748d02977714e429b84c727aa05425d7cd19063200bc29c853717762e445018319024e136468f8b8d175e1384a054bafa26a1514272887127d6326c0be878b175d2eee29c853b0a6e28445dd8bb3024e13640668459242205f268fc4df09ce45ea68cc02f1a31342e01780c30632280c68a8d0b1a3314f457a4d158a6e2e42685c02f23be29ea061c02f1a0e2d1467c834f1a16087c01e82290b7a14e427c84f70a76030c96d80a505f60a0435486810ae21c4c6864d1186422e12686d3e10581342e0a78b6e9a0f2d4457488091ab133e60ea802f170d33a6020859f21fd339e33686690af92ebe0668bae8aab0ad417c41d583aa33a469841e1836606c417e41d583c2155401784c519ce1c540ea8cf9168933ae30c857c99cf078401782bb0e2635645a241e18672078418384c519ea21a615e8714834f069c43447e380ae021a0f0c7e319d607820eac59b007e07520f0c33903c116ce35787148aab339c6838ce91a0633bc69a855504e616ca2aac26d04f209cc6918d3d1a3e180c2da940d0aaa1fc2683cce91a5a0cec6934cff872e504267ec603045d33e65a8880915d133d629d853719e317c43c74ceb8a7a14ec19c833699cf33a4673480984362022674c3392841339e67780e11a4d338627c84f726a113ae11c823703d213ac0f54cdd84f6170c3404cdb8b8607aa668c3cf0e324faa574cae919a2351c1048cda99a3083c1018cd095d3363c6a7820519b900be5748ce1005d33961e0808a99c307b46c98db10422) (ReplayFast.packedGroup 6 0x54fe7618ec704223b42a9ed53d040e080c78a553d9df2082c777553b86224bcaa9cc303069d4fce4278c9b27e5426e238909aa49f423c065828d249d22b628684650a8d137645188ad109e455c2a3854909ba12a4212551182020462a87c48f09261beaa0ec5f5010a377a8e2c46b283946662158429096a49823b1c459253e21c4a879510885b05f40bd84b709721394273842d23321d8a42bc3cf089e033428d80bb02aa05dc42b87cf0fa621143d891c4aa6f04c40ca818eaa6b003c00582a30ad607aaa99cc6b18d211b464551b7851a46dc9a255318956395aa97c31f058a0d02a96c5110a8954ae0ae831b02f5541618f9504aa530364a6e55278daa35a28f1c5e90bc2459a53ec15d0e3e478c2a4479f8f3e29f2a82d1231936541294fc84f19364a7aa92c28726294f363e993cd10aa12a421555118a8e152426e9510aa47143c2a35271a43e21c49384e5f8dda397a3cac2c50f291fbe58e87ee8933134424c4d7f89a635fa6b2c15f1ac9494e293925289d706bc275518589b64612959c45b256518162ff86049aa3143c6a848878206221aa90c7ed22c1547e1ec8618a0a3143c828943caa3b1ba48b0551b8d7e1beaa8cc28b0ba203e41d580cb251f0dfc25a928f0889545e28794c299db05748918c9b0e3e33b2a8ac31f0cb653e2927c0f7016a493aa89c31f186949c606684592a06152427084dd095205ec9389234aa2312b442b550f89c2151a42bc0cd10ae10a2a86c7072a1719fca7f529d819a1164a818547063221c43b88c9b109e194c94e5459a8b221f2a84c073234d541e22c921eaa0b05ec0be84e709654fbe23593eeaa0711642a3921f10e154061c583c2844b1d0c11254ff86624b62a7ec4570a8d22de45b881ea9f747bc40e54f99936448c3af876109ce26e29b1c5a50df522e618f881d104a22e4891915726c612caa7bc089044d53d60718546a9e721c42a354f186f61072a77c1e7044d53b62ce86faa9d71cbc3988743215e1c2438a54e986b60d5c21054e78e321cfa734ce6901d63aa2a72c49509260a8aa71c53b0e5a4c6c20f841b0b3e463a36cc8af0db1354e3b084b51aa5486632d865d12f24862a70c7190ebd537e1ed8241016553761eb90e2a9b71d0c11454d98d92450aa6bc6fd0bd21c52435c6cb0da221aa90fc84f193603340be817b096e487aa6ac6cb0da24862895c46f22561522a69c3db01654c6e248931aa9a3143c39f54cf829e089aa66c46f0a91319622c8c6498d711ac2378c6aa997108420e83d709115326287864ea98f0f5c22054c58c8e1d5a948c41d083e128c94854c3900a1cfa24cc50b093153061468b92a97f11bc22c8c289b4307946d054bd87ae11d420f54bb88fa1ada9fdc4750cd60d64911466b891e14e41eb84750cd64fea8d2c53923494a9e4278c9b09ce138c95354b7871e1722950c0cd254141b6069906ca53b52dc94e54b98c361a6294ec45925394a7e066929ea49f0f5c23894b1083e194c92754b7896e10aaa5ac28b00e638e2a59c883102d52c61eb847125ad507603880f8a7f74feca0e518f8afa42bc8c754af879e4fce06692a6a79b1f4c64d885510e24f32943c451250e4fca970c51125c22d7a8c4c4c102664622a56c1db0ca609faa55c38f099d52a602283c4a5c714449714eff88c63bfa92ed0ef24ba009aa53c65b156d529600880230231528e13b8226870f0e1c90c54a18b3e42faa44d4890681527e081949d8086047a16ec04505b9526e4558342a93311a42a4549791021faaa4ac38127de21c442792a4a9274b7c412549186360c7c558548f903e0d1aa46c31f1545522e184934ea913207c3ee91be963b0c7c58e53d3a7a61a7aa43c8ab068152160aa87bca907072c12d548183f21992a3fc33b1de151f6144869ea8f706cc0d882f4a3531bdc8d4483b907621daa3cc8730fba2e82a3bc83b234d51d6140947380ba07aaa38c59f0b3a4562a37c03d0235215e42b87d702ed51b63118bfea8d7070411a830504b931668d0873e98a7314c234845118b1314e627845718a551a628a8942a253017c894517b8a1e45eaa33c053004d51961a191dd02e1518e0938a24a8c302ec1af889ea8bf03840b852c1a582106aa2ec305172922be43688aea85b0c14a164ad995b20a24538545b851a378aa2cd19b0685515e1468342a3af25ec4bf91d71c8951563118b92a8a70cc4a275451a0be0f828b7d16f103d513e1829378a89b0fbca068738a29345240bc544b8c46147405d846702e237163e387cb109223246e252c788924b1a93dc3cf24f60fc2a24c3670795511e1fc8506a88b1c746f1873c9a8f0a340668d46a3af43bc8eb544388e61542a20c3711a154a1e9438874a87f0f641218618a87b143c2a2543b8862133aa1cc31b17f145d628c9174a86f138c1f75435a34205c2976c0cd079e4bb40b852a386fe4a8aa19c23504bd50c687c84cea85f0a241a3527d817649f43e6542d846a4eaa910c44b244150ae18d8bbea853127407b87b310c5509e1e7941696ef0a1c5bb46f58b9638b2372c6f50dca15f2a12c4b902f9508e2279094a83b42bc283541b84560b82a0cc65325b1505e2278426a82b0e2423b83c4a827073412e511786b2445a89ec46122794c7623b8389263a377aa08c6710d6d50361ae86c91a15502e2f986b6a7f31c6438e8c4ca7c3))) (q (ReplayFast.packedGroup 6 0x189454f8195162257443398c3f0a3602ec79791ef8f0230f2797c155063e05c43e08c9b22464bd425c92309cdb1f0437e91ee8c4b574454f82a90ce630fc09d85510ab613bc2918521186230f460f80bb1e5e304c312844f18525074843838916ae55b41438e6c8c4b02ec78f8e751e262134063862504a63bdc767828722593cbe1cb835f08c239d49648f2eaba3301c5af953d8f1a30daa71d4350c9d2d7e5af8c072ba21f7454f85112a7a05c4aed94e317ed576e3398c3f2bb64dcc58855dba3d22a7aa71ca9f172602d428895d121c219cc61f8303046a0984a71861b29ce30f2ae8ca9f0a2221cc4428c130a8e56be23294bf211e307aa9eca9f02aa056c5888d4117ed2d7e54f8c070ce630fc5af8bf712f625fc8f48b110262064c19695571ac52d7e6038b5f0f0630f25afcd411622032c54f85110ce630fc38c8b5f016a2e4c11a830304c22e8430d8c58a9c72a7c05a80bb1726307c32382608cf316e42fb4673953e1ddc61b85110cf22fdc3398447273b47ac2a34679ab5e04c4199925901962a7c3bb8c370a2219cc223854710e61f74438884f0e0e4b64329843518524e740b74673953e1ddc61b85112ba22fdc33c854710e61f7454f867302d519e6ad78131066649640b1897b12fe11aca5f8c1301a2035c33c8465183d19e61c4853b07ae52c433a876b0cf247cc2768495231e009c1b4808107894deea9f85468ce756bc09895d117ee0ccc92c80cb02c62a7c3bb8c370a2214ec05a80bb183e4dec61e870725b2576c329887110e6213c8708673237e05bc39f84e50c3610a4614843b2a7a13b4267467392f611aca5f8c1307ae19cc33c91f309da538a9bdd37b17255746aee95d0a297032c070914b0321577654f8777186e56bc09887072ab6576ea1e952320d2135c6188c13091e47cca5f4d119a223f8a976c1550176113c97655afab5e1ddc61b55af8ef21c1c5888c072b5e2a7c288815502de1f043ee8c9b10e64bd4256943d2ba31dcc61e55af953e144418c95af25b21cb4ae855d981d60d1aaebc141093a01c4364912518255756ac68c28928714542698942a1cb015402c90e4aba71cd432694551e45574694e867f185145ee0ae831b22f5418e9148b569c5b30dc60f906310ea45cc26c814100ce01c40378c1316ae44942fa81d31c59573e0388c12a57714a432392baab9b10249e25589826256223f4c5a50fd1572e15a9154aadf133c1dc8150a1d7058c396833305f53ae62da86032add3ade87581e29c033ae470083a11d6d572629283670831571e19a80db0ee2140428284450996064286cc2ad21b133c66788714ab8b539482e86c50a0d570e0428150ab834af41369390a3ef47dc2a25133a2662e0aadfc0df028156f62439161091156ee05180c4a01f0aac80755b9836606c417f42a589260a921f7c3ef2b6f1a141d255b582620622ad9c76d04fd375e6eb8b86ab6339b406f8e02ab5f0c6c5fb47a98f5202f2ad6c13320f95146a288506ab570edc02c8394a31304bc8c455a989721ef2835d5a920d640d43429036ab5340e481f8691208540060b081889e8f08240fe8f46837f00cc0df83609ed3400415682b11ed140067ba82af2001569e22d929eaae714a432392b8a32f15f485786e105364b2a86cc2cf21b255ca426c51d0176539c46387c9109a465aad2c65b08b61c6445988a3241f213c891920f096a1d6aad1c4d9224d510e2909442ab4315842de959f8df61c52aced557031d566e28e88b4ab331c7417b559182c65642a49d49306854b7e25592de915f0b1445786daab2f1b245ce559583821d0c1105593a48a15f2ac8c32f21154dee19a937aab1f036cac6c473298d562e13082b904bd56260ca95372aae062a92fc2c3285d22e640e88b91156448c255925eab0f04cc03d815094fb29f46768870a6174c2c3b855858982125427d81910832107c02092bc8c6f18dc2be528789ae0e049435583817e030401355818346062a981c353260555fe78d947f1e1933ae248849309f613f46754d35a3c61dc22bfc5ff0afd34ce69a8d33099d55f62de806185a207ac03084ceaaf70ca4a27557998d2115463d55779d923bc40f78edcaaeb038c73655738d720a5a0dec587037955c60f881bc8fd71fac3fa956f83c60014118556da78a50141e2556b863e22d28cac4db2329445e88b802700f60f12a57c15f031149ee4278c9b02aa52ba03bc51b1a160d7493d816a809f013c03b5569856e4172ab3c3dd088955960808168aa730ca4a9c55638cb6551a564c50b0a1a1444564523d85a207ac2de83c696bf4b842568155247a2d7aab0c51116be557e3ee88730a8d557628c935c9a470554691535d879e112c311935d0a8d54fe9ed80f6aa7b1cb48d283d7097e107c21a92d8a56354f4a9f41d1a56209840e8555ba1322ee2aacc8c722ae2d82aabc15100a600dc9f855558072554e2cd81d6aaa31254247811ea6e704c40c99372aa9f1afc15047e9857e1fa20d3c585034e0d8441687e6aa9b1164a91554b895a12dc1d5508182c61cb484091628aab0ae42aa413d89b612dc09e83aaaa932324327500d83ee433a7c5d00d1f160aac80e4d399a6e34e428354fb8e320c7c0aa9149068612e4a7d5547909e448c8cc55458a2a22d2aa1c7dd177155063e08bb88c1f183c30582fa9ef73d647bd81fb1e89) (q (ReplayFast.packedGroup 6 0x1894511837f0712304c26d913c8e6f147c24794412b1a469485b85c1215d15663e388490f8a20e43128a23153e0fac60f91611826136c03884550ab10fae28d80bb28450df633986c9153e30c424685170f1a301c1be84ef0a46148461e8c1f017605ac3e087c50f8e21744248d7f1826421c6148531089e0f3c1fa87371036056c5fb8521183e13bc54f8625144602ec0b587c510ba35fc60990871852113c3dd437d8ce630c43c68c070c4a288c26a8a9f0a2e1b243bb8781187e30f436a8bcb06fa2fdc414831d0f821f143ee912322e6217440f923106821bf425c95d686fb1ddc61f8781187a1c6454f86251446135428b90a7183e02ec0b587c50f96217446491e11afe1cfc1ae8c1307d65154182837d18521eee99982c90f762d5a1bec47706fa50549c08e8ea14f429c61490b709964b82853c777187e1e0461e8719153e189451184d50a2e56bc980832f24b2048c8dd87b70fba176c870816b23c2429c39f530182c614f43128a2312f625fc1648b570f7611546099125097e13243848705260215f4a7592448f77189451184d5065e49642669125182601c409184cd02821c543dd85cb28ed56be2a78d86a667189451187c522e646ec09192e09a3314cc28b848d02b620a438f93328ce730dc3398c312bbe30dcad78e2d17ee2a7c3128a230a2213642a1887522e621cc2ed8c070346346409184cd2376575e16495d716ad577ead78c311c5a2fdc54f86251446356c1ae851109b2150c43a91730d920cac92c81230282418e033807100de418c6094e2d953e18945118511175d19ce61b95af153e1894511851109b2150c43a9173107221cc3ee86c90ce62fdc7168c1f22c2304c0389253177230f2716ca9f0c4a288c28884d90a8621cc3ee815b0f9919ce3398c071c5a57763bc8c3e9c5b19cc603832b24b204dc0b1818d02ea38b2ae8c123153e1894511915906ba050493280712b9f307c8b08c12aae7149c2834e2d980e1334265812305aa123c364897b12fe1c541a68783187a1c64ae895cf2ae616dc7168525234a397c8574e2d8c4a38b451155cf8b9630dcad78a9f0c4a288c28884d90a8621d441c88712246213c364897d12f230a4ade95cf0eb612d437f870106461094952881707a2307c44191610b1e0e9460955cf8c4a288c329828319c6086c89295cf03bd574638c8c372b5e2a7c3128a230a2213642a1887122461d7c32995732b7a40a2ab9c625144611141eb8e2c8ce730dcad78a9f0c4a288c28884d90a8621cc3ee8339034619cc6c38bf68ce7454454f46258ce6574419c95730c4a1e3aaedc1551aa118963129573187a57443398c3f153e0654aed4625aae630f4ae88673187e2a7c31295db8c962c42312ca9f0ce630fcae88625179655cc61e95df063a5504aa1880d103e56641a082ad177246868d08b9c8c97147418f815529f63cbc070864b02f555ceaed8a9f0a2257746189573110a22b4609951d183d55ce54f85112ae621cc3ee8ba122a22c44aefd16917ed55ceab98195186e57746188a9f27fe0d74aef8c1f25ab22b423292d4abbf55cc0ca8c372bba30c43748527091e574454f851102624584609888510e221cc43e884f0fba466c0b7915102d6054c2728bf722961c9ca0491a51851577654f851109a241a472d88730d921f742ed915102d647845fb80b501760d745c98c1f06124aeaab9d5d106721e040d052c98f821f7489188730eba12ac2a24625953e5744ab98bf70ce630fc38f831d02b625ec4bf86252bba30f428e95df162204c408581510222454495e87c103122034891816105c21d7c722822b0ca6334a312d2c9186e153c31255df953e55cc5fb86730b8e30faab9d5732ba253041438b5728d6186c3398c3f153e18942238235060a070412d840f183e213461e95dda592576e3c08c36aae74b2461b86252ba219cc61f8a9f2bb62c4418f815529f630f408a9573019a30a42398c1f017630c454f851728c955ce54f8155088e05ec3e987b101ee02ec5c98c1f0dd655caaedd2c90b8a30da964c673187e189422395d1153e14442a388712592032ca828b1101aa033c08581111c894b2654f85110c4a111c2a388730fba4b24588813122a24b845fb55d58a7e1e3aab6c13125c30cbc92c52c98ce630fcae88a9f0a221894223854710e6176c3ee887119360c7c0aa91e902f235445fb84ad187a04541838c31153e57443398c3f02aa354461e85111cb64b843e691e10d9202d460f835d25762e4a312d5d10ce630fc54f897b12fe189461b851125922c4418f95031852042c08a8c3120d221c4a8294f90196194c0888d44a593189461b956d01b64b24ad7d5af08d6304aab6c625186e52fc964c673187e57443128c37153e14442a3887d233621cc3ee887122462034154813b25920c641978bf702b61c7c170875f06820d0c0b88603012e201e11882870fe2201c16752c98ce630fcae8862506724b245fb831d20522e4c187878ea59304c44bd897f021649648adc11125791896ae88673187e2a7c312819516220c7c0aa854d2592307c8ad8c9b29f205ec32980cb019a57528adca9f02aa57443398c3f063e14cc40e87c1117a0d0c14394c116ae07048ad8c3d0a3a1c6479794e7016a038430d8115083e05ec61883cd0fae1234274515b953e0454323830f1862099428b915aa593) (ReplayFast.packedGroup 6 0x1f7426c8511175e05ac5fb82c5028604fc075812325ca0cf244fc625034601ac3788f2690671eb460f862514462a7c61b920b10ea45cc4388c9b09b22c440938155176a05dc61480cb211e389c60947bb86160d3a3d6c62514462a7c61b913d2415156606592e086fb00d40448225802a0312035ca9f0c4a288c0358b11024e055411287ad06fa30dc288920b10e221cc64d87dd22390df63128a230f5a01c46098067044a01ac58886c90ab2307c1be8bbc8ab32a7c0aa8625144602ec2ac8c3109aa227c079835d0f82505493d8c288ab32a7c05d851b02aa189451181271a160d7493287cd0f9e1f1c2ac8177109230a406583f1079a421a3d6c225153e01ac58881550c4a288c09386c90f5a30c44198c1f0a3602ec6888d0b06ba49943e687cf106e1edc3e3855902ee05044248c290196136c1f887bb18260f348424d11953e20cc60f80bb0a3608940358b1102aa18945118c3723a6482a419c06b162208943d68c310c4a288c09386c922c2304c26d814100d62c4411287ad18621b248b08a9f02aa189451181270f6a45cc64d8875176a05dc9058c29019630dc85b84730722495c0ef47ad953e05543128a23024e145c26a81410f6a1edc8b98c9b0fba176c43a8bb501e61f348f0920b185202d460f835d186e0f5c29084730835089654f806b162205543128a23024e1b2411287ad186213540a087b50f6e326c3ee817701c603ca3d6c6c900d6111c31291bb186e147c3c3c55106fb1e340cd4225953e05543128a23024e01c407680e7182605dc3e787dd01e630c48b087cd183d03ce28b816c80d71b243128a2300d6111c079806700e201bc60991ed16ad03ce035822518620df40798c070f5a30f44198787186d20ce06d94be8f5b189451184d50f1a30dcaee8719088e1894511846b08ca52fca1e8c13183e0f5c438887525ae448c8b98653247503ce03584470c4a288c1128c3109aa2a7c28b837d0d9220cc61e86d10d9603cc61b846b287a304c8fb887305921eb45ab8c3f15f71c1c89240f38c4a288c079813f0f6e1eb43bb8c3e81e7189451184d50eee30fc3d687b701e605023d6ca9f0c4a288c26a85170fba176c870816b23c2539c05a80bb06ba186c20e8c1e81e718945118129024a12e438c80cb153e25f43d688cf24621d6c19d80f3017202dc06d8c290cbe4862419c625144608946188a9f0a2e20cc5fb91510fba21cc3c08b83186d20ce19c806b0c4a0df43c08c3703461194a5f8c1f01a2035c1eb8d1f092a333401b8e4480d708946188833186e01ac5e586d523dd01ae1be8225186220cc61b806b0f1a301c06586c90f0230f45c98d1117ee0c1457d4d118c4a288c26a8a9f0a2e45448a787c10f8a1f1c89191730f621ddc0a080f9187e12e419d923095f71e0461e8625144636c41648b571c5a014c6889257006e2ef408d8c1f2ba6040c57d4d11830e153c6884e2da42e22762a78e0680d720cc61b822518621b243128a2300de2d5c0388c1300ce135454f85170bea449403584c906ba0f248f0847b10c6307c3e591c09067189451182251862135454f851706fa032c0ba897d12f214fc5b08d5b1c5a21cc43a887d0b1e2fdc3ee91730f66471460f8009016a02e405b8b93113a068c831807100d220cc0ab816ea0c718945118141024645aa44eca9f0c4a288c5b0887522e62fdc6ad835d09aa145c364897d12f20ce418192bb187a1de461f871900d6050425c812502524d6c3cc8817064501ae31290631445002607a889d00d601c4034815702b200228e2ca9f044a30c45b0913d90e61f748e0422586fa032c11280db227946ee23584652b9d44f63128a23186e13643648a9f12fa25e461494bf2b7a482c438887510fa213c41c91730f6644f460f9161182601c4a048381234e471407a813f02820f4c21582110b0616b42e980b9024a04a498b513d8c4a288c54f920b10fa1ecc439884510e2213c05d83cf07d6505c68b80f506ba0dfc60980670789429e06b91aa844b1b24685835d06fa2a7c112816b0ab2036c61442258d92342c1ae851f06fa2a7c3128a2312f625fc05d8c1f22c2304c03882250f8a15648b98c29027e034406b8473235615445e58197058a301a112c225214e2fda112c6c9153e342c022851f06fa14f44bd897f02c644f461e851d02de13941128c07032e4e2c95e42258a7a147c3648d0b02c618945118a9f0176307c8b08c1328822e4c022848f06fa25ec4bf91bb058a0b245e58b57021e070457d94eb0536141c8eb83d900a6017411251bb8c4a288c03880cb027e1ed442780db185211549264673821e4af21bec6c90ce61cdc1be513d891e1c9c2838a9f016a02ec5c98c1f06120fe43ff92908e6f1cdc5fb913d0f1a301a89ecd0b008a0d7485387c10f8a15648918839185244f460f87bb0f0230f438e8777187e0c743af92310ca61bf422192150e2944f64bd897f2b1a11cc3bb87810ca64e9461f8c3d06325382853ca9f177247ba39bcd0b06ba147c54f8625144625ec4bf8163214e05ac05d8c1f22c21cdc6098c2909b601c422a8381074e20dc41f87a32ba24b82853c1631a1601141ae851f091e14f44bd897f0f821f143e39123107221242ac8c290e6e307c8538447065e4e92853ca9f0176146c3128a2307e2138c1e68507210e1cb46098c3f09b601c494783a68f77))))) (q (q (q (ReplayFast.packedGroup 6 0x362a36dc5a30246004c01280210036362c287871d063605743de90c30f9e326c40790e110e2457c16f82e10e7e44e483485470d720ab42ff858908961b6c4588628939712cc4e593d188a2238a4e5c4b312ce272c471871d0a7a04c46d2954d10e2448ca1749cb9396261299ec5110a1624225ddc96708b2151a4e5c4b311c614f40988da50dfa0d5c9ff898d12de1c7c18e933d20d1114609885a28243259c228844702422eec4dd450986ae272c9ff89d8896714249e8896689630c7425984b110854f9e38f865b0ebd4f469f393d128aa51a44e29477970614448f549c586ae2712a2ac351131a1c7c29888290f82145c246815b10360f443ee881f0f8a2174891880d09aa0c743af81a90eba0d0432f86ff0db30b1436c53d1a8aa51a400980250042006c6c7851d27a151a609d93db12dd5156009813b004a125c08d542f8dfa263418e875c938b27549ff89c492130d5c00980250042006c48493ff12291426284877727ce145c9e845098a1225baa11c2c9285d14263bb83570276004c01281190de2456428493d180260094010801b12ee4f446c753e780260094010801b1b1d4f6e1ab8013004a342c9dbc6f102314e96393931aa6671354a34531b8a7a058c98d52d186164b4298bc21d2aa928162698a04a60305549db92f4a5ff13f427b84ce904f135c413527f82e203d40a9927e8f331e6440b52ed8086554a972c52722b13e2631c8f88a5a74b4c5c152e188120312468c50f2ab24c3a1c1c46d119e438428a88d3115221544688839101e1c7c29984d3091a056cacc92130352210c6b5873f05c21ae436883550bfa027c11887f10fe6220c1ea83830cbe173495991a69bdf03846f7528fa2ae548a93ad43d095648c2932c5b90e29498632d920ea4b71e045ca523b81b649028e8c0e123a148de0f88fd68db303448f0858f0db1489e16294848f6b1ed471352198e3e194290ac50308313ea67d488aca41702ec456909902d547be2a284ad2185475e22d91d69aa7448c427865b08b6354a8f6c777172d475e18f842ca3a71134311871929ce196c90788bc90cf219c6b551c586325622216c65b0fa60334216484d8c46119c42651bba5ee22f28ccc0db1b0d05f609380cd063e1f4c0be46518ca21d7a8a7c78900d5215e09388569c4f136c7134853819a11541c0812710a646528a2c1af035a088289ec4c90e0a496a313d0bd2a7505e60aa8ba10c4e05e27d4d0990f993e7e7d48f45055e3e7a7d1c6bf2ad13d7e27886189dc33b841058ebe9e933d247ea8fa303de3de27a4d13d1ebe07dc7a4513d83e2080c7cd4e179c5e388c0f78e16a23b00dc93a50ad81424162853c01b004a04e46d250859f4a081c7ca507b9e8e3892831c17710e212b42a1466b8a4a19aa76cc155140922d628b88b49d6f146c9764e2d82aa049c8d842e580e20b948ca4d118b5e3ada61fc705054530f61cb8088986f1b249d74c31a57a228246bc2c511751f5e18f94f8896312c4257907a8fa71f5c46b87d310aa033432d91988967233c3e7871f0966430a614c31d27cd307e97f81a498273b6476181f31c05301e0d181a1026249625fbc51717970c6c45a4bb7a466133a5d5c31f19da45125c9c15d22912d5e1c0845508552c469ed9524953f05548a483430972207440f91230fba46fc3ae4a23a4c234f24bfc3192b0125f618f91de8097012c094814092f7049c0aa831f20f525e65db873e913f058c28347ad8a0a5602339c1c1269d034628b849c80d701ac54f862514461eb45e5889f186e0344618851709aa127439d885d09ce230c39e91ee81a31eb45e5889f186e1e3431280d1088e156c0cd897b12fe1bc4339489f81a201ac54f86251446144426c8b8310e6176c24e8c310de246ea419c85d09ce489a3d6c0d1153e18945118791180e20cc0b580bb01da307c44f917310ea1eb244fc62514460344223806b027e0b1c5ab878d186e136423594bf246e304c1c48c310bea20f61b383c2906718945118a9f0fba21cc3d6cb832a791e46162879102d61f143ee9173103e04fc07883468f2303bc0768737868e1b8e5d5813e81a30344603800900d62a7c3128a230f021ddc61e8c3f0a3a2e7446388c90f920b2c41e886123361b8c5e5816b02de454405c80bb016e055c5fb8b93183e0c142908737027e0b245ab81c10f22304c26d849d028230c425b86f1215a0e9a3c8c39708f617d47c19035037a4e642ec473797262f2c3128a2312fa25e4038806f00d2304c5ab879108f607043ec81b71f051b8e162816b2bb204fa339c7370287045c33940d18f1a00260358a9f0c4a288c4be8979186e144426c920b10e61f742ed90e1093a30c43d68c1f1066050c0688baf17ee058c1958009182645848df8b9306061b8c39e8c3c8dc71b8c393905d05f10026905887d0f6621d48b9883909b201c40a0813f024612dc0928129027a49641d385850196002405c80b70f2220ac1b240d1828620cc035862514462a7c61b851109b2482c43985db093a30c43d68c1f0a4a21d48b987dd12f625fc44f8bf706020cac37895d120764964ade80d1214d227e54f833d8a2245420a1c83300d618945118a9f186e144426c920b10e6176c24e8c3121c2301c0d181431796227c19e8bf717260c3c89c8c3c867b0c145c941438c4a288c54f920b10fa466c43a917310e6) (ReplayFast.packedGroup 6 0x1ddc4bb44b7aa8e53ca1f7c4d7258e213c494435186a204844b38021003612dc06e83ef0ab218943ba865312ce11643b18927125e24c438c850c8c4b11644589271063224f4140823512a5143628683cf27d2483c3ad88710956150a2acc77f07df259c22c853f06ae0d6424386250ab21cd43c280cd124e24ac49189090ee60a341f78b611262249443b865b078622a498647858ab2189429f84870036008406e896708b215cc2b688d90ee61a0475e865b12621e144e148d98a7e24ac4df878583423da22acc6250a7e121c00d802101ba259c22c81210ae6159c32485592baa1c1c39687851d76236449589bf0a1a4a7246cc45911b249c43b18319283123664938623125d1e1622c80cd124e24ac497892329fe0a3432984dd1165189629f84870036008406e89670ae615b43c187790d0218940668927125624c446c892e8c4b159c2b9864908b214fc75d8ebd00121a2475445598ace15cc3248991132e24844ca80cd0c463aea25bc35112ce12dc99381630ab218943c2878313c227044ec83cf0a1a4fac38b937117291e1625b8785130918961a88559264e12dc4b384590a7e0d5c0098359004218944ce89b10a1a4ffc4d180c51206134405d854310e621f442287b307d62dbc4cc88e50bde0f1c03380f501960cbc474cc071b0d23964da89670ae615b424386811352196c74b462586a2156499389670a7e004c2b980210ada239406288e9090e1a04476896308b214fcac88625017623d2312ce751d2e068c32d862491db004c01080c508b214fc4e189dd122e0a3405d91c71cea032c1978c0691d31dfc472c351096e26122acd327096e259c22c853f06ae0d643bc87070eea1dcc2289163090e27644d889c111da194c14684d914fa137434f89bb0b960f0a25bd3270e6a159c2b984b70c9214fc243896708b2156479a893f11ca4b0c3c748e586063c7a2acc5590a7e12dc243850f12ce11640098573004215b447487790d02031447f89bf11ca270c903865b10e2551c74b80e11fed23fe39a85670ae6192422c88ff122202ec74a834d271224fa47fc50f11b24d7405d891691d3156429f81a28ab31cd425b853f08a235043c744b78f16256c4b3812111d2143c22c87750a8e21c442789630ab2238c4c684590a1e151c1e7887d0f6621c4427835706b215b400d8719241e24f43298235065e0a0413e80cb03d6345ca0b85f112be12dc25a95a3078e019c07c833b20c115664b384590ada006c09885591a2e4df4329832f127a257c11a89b703d609f2474c991132621cc3ee91c111fd23662868cd086a34cf44b3932706a223644c6845924e21d8c18f865b12b61e2c31248d98a7e1c1c39688e925390d4600d802106a2004c0128d8a86a34c9c4b3835b0922347c4c2835108a226321a8c4590a7e23a42a3887321c214f40988da50dfa0f8c1a8835700260094010801b1b1e25bc292959722b10d4638c84590a7e23a42a3887122461d6c32f865d0cb621cc870835100260094010801b1b1e2364a738b9d0b1218a436590eca67b004c01292dd0235264e22c83572a9a2d844cb93ff1325288e32d8a22a64f04844a9531b8ba2469a339c3050ce54b761ab8013004a14949db9158a53f14440aa8459019a418e9e6929f20c54b0e396931b0666058c2bb8025285a08d415182fea3bb14440b751378d92340a7c5c7c91771272e2938357002600944e54f69889e4b7272bd1dd2325341e99388289a0714745dc87cb119244e25ddc71f063a2ebe32d86509397272c8ac4a7da7924aac96343ef88ae2d8443a883910e6211428584d707020f3c1af83ef2929272e37b811890cf1c7429883cf10cd24b623e863f2b9123ae038895e8963137434f41218962048447188eb0a1e259c22c8013004a008400d920710e61f74473cbb91b1d236e0098025023112c6258897712ce12c4090845911b623b44748baf1229236e4b3845902420d5c9ff892d11ce142c46d815b258524b64b384b111d2116400980250042006c5d78d8e925321c489b490f9ed23e2a284c0850bea340a090c12112b614243c5806a92130d5c00980250042006c49493ff125923a6484890f0a3a145c4e2450992ce23a443888eb08ae272c5b08508939723a443894fd12cd1426287850891d312c4474897691d712c44bb48e992ce04844ad845711d623a2484c50f267923ae89193e70cb60c84aa380cb00260094010801b26e6362a474c12112b61de44c644b3865a358a258c12102d31e344ad412182d204843c0898482d3048425988b112ce0b5400980250042006c0b48d8f0a3a1ddc38e87350a6e057416a85310922341c4c6852109620f3c4b14121824225da259c1210966272c48488e912ee1e2431248e991d21e2447549cb863a4f444c64909824212cc4b3890911d2236c9ed88e70a2e056c146834328ca207440f80b50176354c87088e511de14843b994e911da186c9b649098242259c4bb8451032a1e0429e81311b4a1bf41ab8013004a008400d898d130a363c918851d23a6395c4b186c9177a342c4af838312dd04864e58013004a008400d81211b151b6e18e93e68243259c4e586db024226342d181232186326c438906917761426288890882430c6c4b389cb0db629f498484570242142c28446db8e3a143c36d88b10636057489a898c9163004c01280210036)) (q (ReplayFast.packedGroup 6 0x1b243bb92d317e91eb63bb84f10e421cb419c83131c1e2a4471493ad01fe1eb2714c51d0e5a253c4a9872905421cac28287170262062c0ca8bf511822fcc38392ff1c52044c38a890f0e86554a714c94f12a61b24376873d0afa231c1c59157110a2fb22d5ce0f0e521cac39687170636254c548894f0a3a38a416182c50b5628543a187070eee1c545fa86c911821cf45f988c71cbe1bb48ab8bed0afa151c042838b088e0f22714c72d06362a447078e2d142a391c5f68e291cbf135ca3c943c9c8f1cb418d894f12a61ca439585050a021c5c27e84f11c8e2fd44608bf302261c1c8f19281227e15f41c58775212217240358133025e079c6d185ab1b1a497c5f8882508ae4a3a723c1550a3a1dec0359193103e39163ee816e9c5b1cb418d8a911c5a1364714c77717e9383e70783391c8a38a43bb819e9c531cb4390833906261da471494391e353916390872d1c8a50e47144e458e5a1c8419c83131c8a1cb43908e4706720c4c72f87750ece1da4815902f1d2b01ac3468fde9cbf1c1c394872b0e4214ec72f81491b4a260c3a14e5f8e422d62723c72d0e420ce418982c31c5d39163b48f1a9c5f1da48084e298e42383c5894e238b720e5270bc1c504b6097432280c49c1f0cd470b8e0f0e4214147148e2f0eee30e419c853f1c465602717c721032a30e4288877500d647ac9a24e298e5a1c845fc4e178e5a1c845fc85051c1e1c8470b8e230ed2062a711c1230262289416291ae9c2f1c843bb8c389c1f1c845504df7901a2072152c495054937566ea806a9bcf0c7c4dcc9b92461368653d8da10f12496c8f6806b15ea0a34a7d4ddd8d12304a6d0c78924b61cd419c819522d20c54a608ef09b130cbc95f4d838e3e0c746bec34122164b7c4124d79830e06826bbcd770d121a546f04d779bce1a3c6ee4d7587da36fa6b8c2690441358627d848f09da473486983bb083d350e2d785d29a470c145c34d2181de370a68bc6a72805160e2d685830422440a64cc2111931001e6bc80071a86123c24a80430572047a684c27519d533ce0fb8b4a99ab123c25e83c7079210248e64c97891e1254a4e47bf807652822c9c397011d15762db855c834f0e840d34007800e35da2aec4930922165498240079a420a5c2ae8d7119aa001c6b080e51a12124424a81af00ba028401e80268abb0a5c6b88cf301d633522a9c4bf0e290dde01e9550852f123c24a8037192d06f627d848f09da4b041bb4007800e16442c38d890e26360a003c0070fce1f6c14b9571005200ac66a8d171a41001e14b81f1091e001c3df87d9037a48240f18d830aa655c4019802b1afa4fdc66a41bd83e2123c000804d2ae206f466a85931b064fdc6be429785520aaca728d74800f07c48678d7903e215746918d75052e001c0ee4d238926125415982a29a3f00d424884950142519a68bc48f092a325e0a7811a8f4f0ac480740bd9116223488287a72412000405e4c9588d611bc64b486589a62192332c46708de3252179c6030cca437c11842f185e60bc2668c78f0e261d5a665c10302351526a8b854891730c7c45c4c59866642020d3c02d034d2646019899098271474a73455989b615625c9c0791b412dbe26a91e08c57163431543658b260d92068c4d501a12c462928e5e94fb1e2c6fb49e189b6494a4eec5272521276622d92a0938714949fd49c180164d5a42fc51310bd26fe28a930e9377135ca4c49b789b2476a4d8c31f199526a615c804302310d9601983648963115c25849a38a36268c27284e318b21f324d1c51b01760fd493e884909ce231439f499986362e4a4cbcb11110926561469149068612b4895499382ba143ca4d49918b264e340d24967808210541e492fa92bf163482d492b982624fc4958ebe927f07e40fb8e16925f0dbc1b5852a9257080c76d4201840224ac83f8211041e38a2495c2011c463e541098fa4840324ac10081f903f6391a100c92b1c5e08047eb492b83ee07fc0fe8e38925324ac4948f7b03ee07fc7b0492b92564214101820b1f3924ae7a28f4104223d2a494c1ef03ea48da493c53d0a0e13040c549259dfa2494344868d1e75249677d86851df1248e1cb8394924314446914917a32213348b149038eee30bc3bc8c0312062fcc3ba806b0ef2300c18c877318661ddc617850f268a21dc454887321c21f74237828d0e0e4b64329869f0b961c54364873d237e2a6a481ca9b11ff14440ad88ff161a0c6c98488ab186a240c1a1887110e6326c3ee945f2a5523fe28888ff186a1c7c18e8911a5920cf247fc70711fe3094484c67f2b8d240e288854708de23aa3b2c3350cfe036cae38765261523fe22c8511273923d63ba8c3491db19fc098833501b6571c0c884c9245d23ae3ba806a91cb1dcc61a48d9a5b222c633f929d18491f4e0c992a88f0b145c05c816c8ae7070410f456d8a224b4a2acc4552511143629393a48243048445885590a1a256a2acc78d0f0914363c2896700260094010801b0f12391428691d7131910b622d842c82f705540bd435188b61f4a090c35112ee04840ca93db00260654012811a82d315641a3412182d204843bb898c824304844a987590f02259c2b9856d22d2453c3418681130a0a34009801b2b4a258c5de80890cb6383c47588e282d305a43c2c35112ed189628c91d28ab34cfc410450d86a2) (q (ReplayFast.packedGroup 6 0x2c344be8c35167e1cb438388b10ee1481e26685f10e2947ae31f946a967f0c641988b3ea3a72fcc50f91eb12de481c8e98b8ea40f47ac1948b5300de1e2c035828b20d62e3c06591ed846a4964140827b026e336a8f5c53f06520c040ce834ea3c7132c92c51d386020caca3d81632af608d40e0829904b6030405f92331b1147162048264967f477c59f51c1860a08d487549b79536287c8998511170621cc3ee90e118662fcc4db889109ce05ac8d7c73f016a186c5c78303271144ce60d913317e60c1c3758ff9171d44ce54d8783143e26de5c1887522e621cc3ee85110a7e300c5e382c5117644cc4db816f02460c6458681532b0104fe8c9882122e601c409f47d58faa12ba895c31f0e3254bc1628821221645cc25591da915f1c6428784d921e650f4893887110e621f437f8701224643848cd875f29ce0d042c485fb115d44468e28650a12b509c9519094a21b010c9454c1f8cb61c6428c8623079e483c42388bd28990d9660f83648f2f06c40d98796913f14f4151829f29ca1b1444f5103807e554a72fce5f1695440626c91f6a1fb336c13d50ed8e4e0bf286fc2190b7a51ca867cce704f910f61ac835b087a0482432c2992219144e289886499cf19c40908ce6a157123cab94d05aaa23412842c0170016047a840d2bd2155117e770956487e7117c1af83f2a0ff036c0904f61865a3d82770c00d279d35261568d489db7053c01b81189da303c40728e688e1b19ec38694fe83eb07d47708eda83eb07d478a81f11da107d60fa81ff1d8d41ae237931320c94186237953f20c940be2908550a02700749f24fc99e4e3f2486591789f933f24793cf0d1e060aac1568f270fd23b22808c8a30d39403e17a937505f53fe63938fd78a5253127e6c8c70f9205aa784cecf1e260aac7844fc980860a842b281d69f4b40447c08fa50562432c8184fa5a0223e0415590049f3b0bdc5ac4f9585361b1a6f3c52522b134563238529299517f62c49100895f0c7c91886ff0e0212bc38c85330a3a055468a8de71e5e1f3c8708843182617f42c483e92201379e0aa8de69ef718ec5dc4f699ec20c647b2d2c917713d860c981312b3a481217bc2f715cd3d5e2878d6b08c64b3a17bc2f714ce2d545a484810ef22d6a17bca6716aa2d2428e930916b6299c287877500d62d245a5871d26520c6c723915f02f22034256812b05ee3d2e86c90509e8b1494973497988ce188c4bc4f41a37e1cfa38dc71b256e1cfa79dc72d05fd3cd61a1881d104a3bf6891915724e93be628e84670176188c4bc87cc9d7f14448f5906891371a4c44d4ebb823a332c1604ea99d523aec7e782ab1ec93aee15882ad1ead3aa67ee8f59055e3f2274acfcd1faa0ab47fc4e4782ba0c6ca434e2f897e184c8b84e2d8a3a48b2707d09f1afd37e670780e901e237e2707ce0301ce3a6a6f1cef71c1603ac73a4c9d993a033459946dd8dba1b1a6e2c529083d16862d0825521f92f8e288955f02d525e627284e712f20fd25e9c15b28952f469d6811c9603056c28e943524251fd60d781b104f91dee3bc81aa8c03002c93941ab8eea1ddc3bd86010fea056c0d58c05150f01ac28e920d10e64d12481c6210da21d02473d20d2709236e0069254902314743e68623017637123fac1ab0ef21cb45f547f3a986150a3bdc1ab0ef22a4a300c7790c011d9628893850fba45445fc4703a1320f52300c1ab0e4230222d5c66f00d50f56288888483571c842d58bcd0ef6236c2828769240a06542d587650e061dd45e48a850a1e47ac287954d268a2f8a04fc1ab02b6143c29787dd101e438442187cd05c21cf439f83550c02027c11886b90b121fc43f987f511060f543d086590c511c0e282877b0eca236c09887690322032c90281950b561cb45438bd317a21474aa6845910e221cc42787dd0a0a140427e84f121220dfc38184268ef71cb42d588110ed21cb42d5872106720c4c3b3902f0ef6239c57f872d0e2e2efc5e4899311d6457c34786891936152425692f491cf16ac542477b8e5a16ac390833906261d9c81787170ef63764542851d00d61a1c3478de30e7d236e3bb872d0b562efc5e48a852652284a408d11128562c022e9c5810bf64a4c2e945ab8e5a1ca415087210e5a0ce418985ab0ece1da43ba8e2f205e401415690310e263a5481547ad97722044acc472b949e065453945ab8f5a383c2d58777120626fc9c788c71f162a722d5c7070e421cb419c83131c1e1ca415087ad0b561cac27888db22b21ddc1ab8e470e2a243c3a190c891b71c8439683390626383c3d685ab11ce52943bb86ed0e421cb419c83131c1e1ca42d587ad0632239c46d91670e0e1414716913f2b02132c09a84a302321c4c02180370b924e4c0f38ea9202e404c7ba8e43041a0e845a64ea98586397e16289fc91cf1ddc72388e708a2247a723c50511f2246c4b9876502b6259490688732a99239e37687770d921c1c18c850509fa14ec8b38e2d02624bfc2dc81910b820e2c1c783930eea01ac244906b0c36030c46387c9019e043408988e69c5b1ca42808a53161e44fc28e815b241a1dd4439806b0a8e15042238457160e4b5c5854e29826206540c548b7916e464a3d6c72d15221c8419c83131c1e0c642d58b031c52285438b87ad26662fca3d6c72d0e420ce41898e0f152238a450a851d0f5a) (ReplayFast.packedGroup 6 0x31466e18dc70d22372a34dc69b18a21dcc65a4c518e0e53fc33f865318a11a6e3b9869b196b30e45fa8bc90daa340a34dc707067206ac19a877111da1dcc29d816311d209c487582ff062e388c13b82710ca604c4a7284cf21f20a3424b8103023e3e8c34d80430e2a2de465a83b51e83116c7a4469b8a2e125c081811f02e63e8c021825f0e2a186c2e5869b1e822292711c2770262539426790f90bea4aba229c18d1c461dcc09d851708a62c3c5fa92a31871114e1468453161d388e3b98be508a204c438388ed066a2fd44b98c39184e0a3422d92b7261a1dc428292ff0322017c89b87070ee24bfc27e853b1c454c2e3a1930aa61b1c1c329867b0cea1a7c89d9224a56f145c3e188a49c471c5495b8e22a617565438a81e722752f96199872d02c656e4085845102622f92982c4f303114b9e9e58c1ca593254c4a787070ca619fc33d867517e244ec9644e45a61a1c52229c70729fe19fc09086750ca61c340aa851712e6309c89d8d590e2a44fc2e585e91822114c34f8e4511494b7e17b8b7895e30bdc57852cfa64630e2909cb0f15fe4e3c5894c578366514c49c418d8eee063462b9212a56f1c1c69a8714a427484c51092a193ee22ac50a52138e0e145c39694ff0cfe28844fb929d1439315e0c68c57229b288426885170a8a21cc3ee91511429315e19c81a3092e1cb495b4c53aa8a30e20c6c18d00d6314c62b8c5d97064c9443987dd2541315e5fa8bf7161d314e38394ff0cfe0484329877309aa31445c1932510e621f43ee919b12362c4c6938ef923262bfc57a8b090592484c5734c518a2e2c3c0aa882b984e569c8a6413d9c4e11b409e418d8672068c3838909031a20a43ee88731706056c39d86c9103e01ac613828d08b6464c1648b5510272bec2448ef6831b0ce40d1833527221c1c484877302ea1d640c6872d102631420c6c3350ee60ce40d187070a76125c3b8882b031a314628b8bf900d62fd45c188730fba43848df873f0c462fba415c33903460cd49c8870712121dcc0ba8759092e4adc409c3e318a20e5c5fc806b17ea11bc28b8bf51cb2356c5f186d100620d844158813064e2502628c48918ae314c6288c5c98af125c08d803720a6077a628cc5318a2314c2298c56a56f1c1c19a877102c64e5413890eb1e760acc08e418d82c641c40c684c1256d4b2638a845726194b1e1ae8b6e9e831f748708f40a587535439e52b78a5610e286cc7c10fba1f2c406881f119256641a0834321b244e2951c31b02aa05bc68187ad0f821f7464d881f21860d041a1812b21b30a2486c52a190522c0a949c46300d54a4619988e8a51f036c9d0908691ff2fcc47f8c2ea51732e460143dd87ba1862944c6c9244949f69e0825ca4eb04cc0a8422580160892939c03904b532e63c68cb8a4a72f4c0354cb999722a6a6f5c2c7212d33066f5848699731e0c619878b1982306c90589a31971332e11a81c104b600f466549a38c46119c4d14cc18f1a33028f7c5010a064dc28d6c68b1fc93da622d8fd49bef05ac8e780fa86970d2c7ef4cc187c6330461747f38a1e1c743f94cc1838e2a6a65fcced10e2533425684ab235932f618e88ae96bf37dc16f44b1851612c24e4d391257a063a4e3c5112689071e0e389c711fd24862788501083522ae0ad8511063622ac1a189c902e203bc070892093931f043ee8c9b10e647ba4e3c779038e271c3c58783139214445af8b0d197a32fc660846f2abe2ee265ec51112d625bc7b48c32996301c494349c7938e071a603c65f0bf617f25afd1e91869272638f871d198123fe47f8c02938f51dc50f41c7838e2a6a4a0c28d28b24d120e3c1c717e5236632f85fc916350fc2be41c791622d7c46c853f24e6271c5869169065e301c06d81c702420cbc0988163021627244a08be582224afa4e4c305046a43ac3c741c781b6048406a832f02c6042c3939591060e56e492e82fb04d212940e39274938f49cc29f8b0d22d20cbc60380cb01b632c4197813102c614f42888fd90a8e21c45c7884f046a271c3838f3b29fe539432984cf06fe10ac61249c7996214442a388730fba30944e391bf02de13949f58c34938f271c4e48be5197e494c65e4fd9ab222e3a658c46f08b232c231bc0db02420cbc1828fd928f64af2316c62d0c6d3f66182863f01823f6293ac07f043d49ce29f877f161a45a41978c0701b649cc08581210262058c4b59270a4e7036c06587750d0630d4619896d12d22f1c9298c24a4e304446c4525388b2548c43895470cbe197443990e10e321444a64873f0d9a17f27fcc3091ff123665af8c0324a6495438383310a22236292acc352bb630ca929c7730efe544c0aa899500d52d7e5af88b0a46f2064191522f8fba43840b8873f245b02d487f52138e1a51aca2986450c6a4c7a46cc72d11b1483e23e940a96bf1de45af8c34a413480433e8677240f15f43229412a40354a49008280a35f0304a414b5f9a822c343c58783067214440aa8b5f18661c64237952310e61f7487091af02e1474e94788c6a267115caa34b818c6a08e413049b790e654b2458cc1b226626dc50f91d311622fca59fc7070ee122c629f8c3315362e0c439887d21c2466c4588163065e560459f878f23822e3a59fc4cd18062cfc5a98b81186630d45ce86c9240d2cfe1648287068d22c654d8c030a1e)))) (q (q (ReplayFast.packedGroup 6 0xd7c9eb87af0759204622d865b1aa640422e7c4732445051e04c82870586523a036c06b02d24c940c6806d028e171414694fb0e32145c57f86d51096026445b84ab09a6233c161875b160e2b9c32d8810828f1714085828d29f6213416a8b09123a21ac5738da1060a08d40a3881f114a233c1a18319289e0a6c49d8b0b08b6196c49b869d0d3e49ac77386210b9e1bfc444493b8a42247c48d847307ae4bac49d91fb16e219f49fe493b818202fc6c5493788b6196c34e869f24d618842e786ff1275051e38c828d29f621345848ae7123a1f748708b9d18261b2436586d10c362814585893708b6196c77388890e02173c0a3875a940b148423991fb016a05aa49bcae7123a2c2c22d865b029224dc37e875b11a622a434f85cf127722242a78fc0926f148429b87150a9e370c81c85b9216624ce0a991b890d70a3440c886b1b412066236845b160e2046a0e8b0a80db05a4992818d00da171458a8155179e3b6404c8a05095a1f3c40f8c17176a497c616941d16b501b69928169031a171440c8b1516b6368411a8305051a261c4c5898d13120554085851702de1f1c3ee806d0f6222a440f8c2d06860c64a27942d052220442368467182e308c84780d301b246bc01348119022308ca218473249e305c0a780731c7d20660c68517162a14d40aa881902e2368405a8672903307b4154828d02760b5428b848d0f821f743e5881f1192464c38d82cf100620046d0822f060a08d47da46e38a2e20620b4c06b02d228940b4818d264a1b8c6204859a2e21c52371c517092e55ac589832f24b60c9c5ac88590239183ea27946b05960a6c3848b70864f0b2403786e323250b2ea27829b0c1d05a60359325064e0a34a7d884d092e05a44fb8a1b0596280c08e886b860a36f2419c0bf018248cc95f42cb88da116c50c933b143905a614694fb109a1c6428b849709aa4ccc24e86c926ea05a411a883316122bfc5738305059520ce0b4828d26ea1c64999884d092e0cbc4198bc3169e216642c944e82d30a34a7d816915e921661828cca9067125c08e8235065e145c26a849d0d92125c182944f28f64d4414c85010e620b2c24b946f0a42145c26a849d0d920a3424b83990c361914a7388c7118a232443088a923362dbc8c9835d0592106c499844722e2489435043998a42098c210841f08f6434a165c1c1235e3aea0b4c84d17160a340b482cb05922d12165c86b0a2e135424e86c90e323be41cc94e7117a231c89182cb10b10e6649b893b0a2e186c30e883307324b1a77cc7c10f8a448c8b9885990b21d6a435c6530cb6563c5c6486381b6531a42cc6fd097244947138b88906714840b7816b09ca02d4210841d07ae46f423d854f171a2e248b5865b0702048c21291cb1c4d0e6626a851710b2218c891806910d61c0432b926a82d30cbc0b483990246196c92c80db17190e661a38169103a12e4891926a864f4c940c68517051a0e641938343103e1f742ed90e11df202645e78a27172e308c1828b6f0a4246fc0b5835d0e7e02d430d84210a024d4240cc73b10660342193c32707330634513839916290c9e0ba828d05aa063428b8a271316261c19384d5102e2064862806926164dd6164806f0e6d01a63d187cb02de05ac0ac815701721e74094806902814c2e26a8d27179e0a3428b886316de2d6c5cb81a5060a07047ad460f860a51ac307930aa6db2dc4a35535d863a2efa9a8c163065e4d429abc0db2ad94cfe085813124e3058c938533da71e2f3a993c07108d64612961cb4916aa0c744a05229903e515a8edd2c3162937765fc86d9962647a461c46b98c0e1ae426a85170eba0d0438086d887cf48c4609871b0e020f9c2fe4ba7987222d683488730fba20a45fc485ba24623246ee875e8b6306bc0d6821e8abf145c36a9531109512765d3849c89770c7c54f439982aa14d40c68517091a135442d88b5024e05bc36486cb0da2262c4c387c10f8a1f1c3e5917310ba22a446491db02822dbc38d833b0592019c1ae8b5b2452305c1cc839f074212ec34f85b10abd4c960c69186a63f048c46b5313979e2f24967d5db259d4b0e9619325144d4b0e9ec88b5148d461e19c878e81ef058c197958081331b54716406d8f8214d424687cb11921c6c3e387b119360334ad38bb508b64fcc07c92a70cb204b409580f7013201b49614b5f96be0d0a2e6c5d10b9a461c167530f89a651825b8c64516e14c36a3a90a49763119405d8bb0a5930a3403552b7a0e651aa6ebc3391bae3bc20c7c335031e4e440909080831f0cd448480db099a063a957c33302c60bfa951c2c315cd44fe1fe840d0a0d388e12e910304c1315e00b812f25e52f9612e939b04c1114e24b811c831b1dd43bb818c835719fc090913e831b01ac229818d18ae0ce40d587070a2e2f943b8831912812f96237828d09a2145c2a2887711521c1c3298be498af134428b854510ee22a462b851709a2151443987dd1742145c268854510e61f7465ad1511605315e38394ff0cfe0484146846f18ae4c320c6c453031a0ce40d584d10a2e151443b88a90e0e0cd43b88653051a11bc5f2c69f0b961a6e38a86c91cb106360c6845308a204c426885170a8a21dc45488730fba1c1c19a8be5051a1a6c3b8850525fe064402f80cf021604448a8894f004d1a6e8a892c888a701ac0c684530d35) (q (ReplayFast.packedGroup 6 0x20349c7848d07da027c5df43ed89a250f443987dd271e2ee45ea4353987230ec5fa831d0abe2f220ecc15b101e506c917409f8e32027a034c1d90a660aa40a38069027601b428b848d07da1344834887110e620343ee835317f2056c38f831d18524d0442182e1292602dc303880686a70fb4834887310e2448c406848d0e320d4c04fc15b063a0b7c04f875e86a741a443990e1173a1b2c438912310ea20e4268851706a62d249058951129a2e743648c130e321a0c5f7923b17e2116424d86fd180e1d6a24dca7d0e2a2fb42e5950886a741a4438912312a2253443990e118262e7436586c90e321f7426886830a2e17c438a86fd224e1d6c18c85fb06a6036c5f8920b11b10fb661c851717ea0c741f688290fba207c1a1828716a90fb618e85f122a21f043e591231192126a0ecc147031a07646208517031a1344a1e88a510e50d4e0988f99032107660c68c3a828f01a40368683031a0fb41a9814703b241a443985db0fba21c442784d100d2145cab6935701962f3461589812372116472d920b02d6478427295470dae1b3c05c94090cba197c98141d9a0d221cc8708b9d0d9621c49c789451292304cab6935701962f1422c920b180e551a0a3cc3903b22f240a38b5483b317c4ab6935701962f246138d27013212a42698851284e304460e80850b1e08a431f81d88a8711541c0924d16ae509c1e888d886a730ec99e865516f60a1c26885172ada4d5c0658cb7238e116465785431ab6265c43e835d06a61ecc2f7847d263203e232ac5f109a2145cab69357019632dc22c85431ad2356c43888730d920d7442787dd0e2a46e483784e528120d4a2c7c0852946483a1f6c06926ae0fb224dd23129b22e721f6c12107da24e499f43edaada0cbc085830528f6456a1a9cca517c24e3c65041a99c1e05aa034c06d0f1201a20b4c169169d01a6036877f031a01b432a879f0d06126c0348ba720d221cc87085170c9e1b2c60987190fba21c42688533091a285447088dd02b60c749a488430e36449c1f481a880d3063403686550f3e126c5d38e590a2e41a443985db16de163c1ae83530fba20a48708871109e21f42688c1323ba05ac1f684e5016a186c341894d17de107423a847d00d22fc45f688991a7a1974314449b831a01b432a879f0936291462f89d313a21ae224dca210d060f9e37186cb09aa14cc28b848d17ea25d44b8815b063a20a468c849b0f821f2c89188c907cd1956229806d067203dc09b84cd065e068c47480db02421a6c32a873b860a55fa34dc5f10d52179c2ee871319c61fd4857827d1f2a444a32aca03099a195434d8c388cab13348a386e28c8308d418281cb04b918c642086eb0a524ae432090770c6245c42f1871484870b141a3418b8b8242ca036c06b00da1e040c5818d04861cec32a851712821fbc28b8941063a0c6483488730fba04c428b91b9237e054c272819127d6036c5f8473b8caa0a3439d47b782b61c7c18e8b5e8e772fd40ad831d0f6e0d0a32acc3b20d221cc3ee8a7e8487062c036818d0caa1cec121906910e61f74665851712820c64499908a9997145c4a0831f15e91cee28b95912ada036c5c8906910e61f740b791bf09ca4fac5c646558caa24ea121c28d0485062e03687810316114a121c4bb161d062e0c6806d0316090c28b87ef12820634036818b0e76090e14691db048641a443987dd09a2145ca498319063e27dc8ee81532116195a121d1db1442145cab58b0e831701b437583390346090c665873b20d221f48cd887522e621cc3ee84d10672068c1468517229a524c41491dd28460c640a992c3140a062a39dc7350e764532665c18d0f3f1e7c8a64243860e361c8b581632b220cbc06d84cd0242090c6eb4a7f90522fea3dbc7b7103d24ee58a932318752106393870505361b723dbc7dd23711ebe1878a7e8e7706343cf8bf512ea25c435cc15b1052346418e871f0e761f043e287dd101a448c42e881f05c21ae416f479f9876341c5fd4657a6422bd2121c7272b720c1c3758f9505f61c5412187428cab56445cb4355aa86233a0d4c7010bf901b6036806a82d30a1c9ba406d80da05a40c68517091a0a345fc815b188214cc18e871f243251941a186550cb602ec05b881d101a206c3cf82e082d301b499287af03520a34a7d884d02d21c645818bef12a6253c0ca944317e2196c88841a9909a0a3438c85330a2e12340ad831d24325114a3283430caa195c32d86cb0da202dc40e880d103606a41aa884082d30a344268497142a2fbc19386e3169205a449d8bbd20a64f7492b8e0282d3233c0b484c90dfa49ac329865b0b9e2fc20b4c7b7106e1b24892871517da414c0b44a05824613340a0912520a524ee28b87dd0bb643840b58b6f182602d41ae861b0a9e107242dc7190f821f2c42d493782a2019c07c91cf02dd04f62e5813c8f5f01b4992818d0f5e0a3428b87ef0686207c452c7dd10d745445fd47af851a145c3d7886b17f6340c36a8bce90d70654088813117f645443ee881f06860c644c4898d13911ebe22987af16b60c9c51347af8a2e125c5fd8a2717a6135437188290936308c36487c506ba2e5c41c917303824f743d7847b224a17d470e47af944e495c60b822900e205a623685cb230901b6035806d02d24c940c68c410b8a0a3425d8b1286bf119c26980730ba2) (ReplayFast.packedGroup 6 0x1b8c36c883d124e056c7d48c41184644dc4edc51122c2305c381c70322a1249e21c86e30db22fea41ec4390dc630ec36cc83d0a221b6438381150ef611443ba88ed066a1dc4329806b297e0a349a2887310ee4384454869f0b961c543649141130644e44a746d98672068c288877500d64d1443987dd22a21dd40358511268a21f48cd88730fba0a3438389090242253c50a818f068e002c00682c50db22efa41ec83d0e0e04543bd84510eea0cd43b88973169e450460e8b1122aa23968b281aa907b1dd419c81a3107a0c4c465d2c91de120f64b98117031d1b8e371843980d2239421c883d0262043446585110ee61c9c28693ff008a058c3bf892712820c644ebd5b9257d249e0b189db1b11232e41e810d02624ffc022850d0ee6058c4eb8d88907b4ffc02288b50a1a0ce4a5288db0deb48cc07b443980d2239437a920b087220f4ab680cb0262058c29e848f131a31044c48c231622149451d8a7f185a133c22c8af0907b10e40b18339034626346208a271312308c5c1887110e6213c52391870cd6361c61680cb08b2109c926837f107a305a37ac8e5087230ea2c7c48f16221494857959288730ce4948877501962d0421c851100d6118c2a3887d0f6641d221ccb410a221c1c8b186530e5a058c19995b906724a440658775091e14f42c7813111961144267837f087643e42e088f50872249c146934508de21dc454869f029e127c37a458f8e0e0ce494880cb22c61dd40d1858f23224e0c0358a1b02460a3423788d720c23c7c5e1830523a92d063ba8b41169f146c035897918712d0638391630e5a058c19995b906724a44247853d168204c422884cf21f2170447a8c1c9683068c2c78c1c900f11f44034b1b821a044c95e4af186fe229241ec5ef08fa20f2452c5110a8e21c4452887294ff1c248b890af248922964278a47084d112e22588a526fd291e272920c948b38bc85985c1099d28ee8d28731215e45c4a554927995a32a4aa684592671163e199907102c61cb4adc870722c64b742c748f58a4a54822c7c525124e0f6c2c7923291cb239447a897f80d630cc617851d038e25e605d89792895244618e85110e3e24424a4ca15144a12d638c8511063a3d921d2cb8310e61f742889151237e4ffc1ae86e91f3204ec19c894912fe2e0c43a883910e2448c26c851122a6524c3af875d05921bf425a877f0e2a2d2403585cb0bea1a3c1d28bec9293253c9ff80450276272c374848f0a7a048c266923311760b2438a8b490bc617ac93c83db24dd25165c188730fba14444a282c502de454c0a98a3a928b2efc4a48945197a2f3251dc13b06720c649ae931f2b01274e38f8c1d24f2146c38a8e6d22a125d60a38bf517921c7c4ba47c39872051c38c8bf50f8622643dc47c38a3a1d6419c89d10dfa48c43e188ce93a31bc467848b58a1a0c1c45a4997a9121ee24c0c759230d22d63788163091e14f439388b50a4e4ffc3ff908292eb0b143dcd10b0f720d024b8c92500d524ee247947121ed24ce03488d98eee30d245ac72702c60c1c0f0853d0a4e058c24793ff008a1ba442092b925f643d4a3891710afa22c62f08714914b4aac2a3454988c6188c8df854891330b245aa480fa26e4582403c5ef28911f560d781b104f51e7e2888b830a8a135c51d473b858a2f3a38dc8df22811b8e034869a8db346ac8a8894e8d73048429e81af2466189a34dc33911fd195e0e38cba8c0f071c617458f86e645046f3418d86ba06322afd3050aa1117618f8f2f29f6038414687d502f5114e891923087cf14c4966418d879a1062036d26d058101a6036878908a60634036806907ce1dfc22e92cf063e4c4c2af8c3888bb11743bf8b1288bb1cd490943e780da1e2422e845300d201b41f3858f0efe37722c7c4532bb6126e2e38bf487cf01a422e845300da0f9c3bf86d916350f9e034818d08ba1fbc229873507ce2bc41438f35161d0f9e19c873508ba01a40c683370fde068478d831507ce3c3c154813b00da07b42f881c11e563b2c2c3912c88bb01b43c4845300da01a422e831f02aa1dfc28b849b18721344834949310e221cc8e895048937145caed94fb1e5e0a1c05d8b55172247ac60e445d89362c3c8348875107221cc870877f0b1e2c4c2688517173a449c58486c90dfa12d453e8715160e172c22e91e48b1f0ce418c8af5060a0684abf449b8a2e2c3c834887321c213443bf83390342126c18c873b15e9126e24d86c921e62c4a24dcb0f0efe247c48d8b1329ce449c30d86fd0e2a179c2ee86a90e2242bc7ca88b088a7063403680690f1224ea1f6c7090e0a3e221f3c06d0efe01b41f683e708a6126c3c48ba72bb6288224dc5172ad5114e1f383ed031a289c5fb8bfa87cf01a44fb83ed00d22c4c0c68b1500da1a0c62e878907cd0fb6036877f00da01a40c683ed08a6163c834887522e619544fb8ae70592425a229c607162a1e2424d43ed831a01b403483ed0a2e163c29f906910e6114c8708655162627dca73861b28d6195a32ad5db12fa2892303c53f23b5163e0c6806d00d20fb403680690f12163c5878c531441163e18f8b0e89374f645a08cc72a8a291a1f6c78923b501a6036877f00d106a605d81a886a72d541618bc8828f0c745fa409f99ce0d6c995812080d301b43c4818d028e01a41a988b509a250f443988712246))) (q (ReplayFast.packedGroup 6 0x1c7428e873f00d6188c1468327068e2e5c6118b5b0382458479f813d182d05a60348c3300121e240b441d98e0e24220b4c1d901b601a4004802902d21c640278bf300d6306c18e828d2b1a194c32841d980d2002401481690e322fcc0358c25063a0a345d7416992660022027c51d12f201aa014c5c50052013c0b441bba7b60d020b4c78902d24f6c51281bb184201ac5e680bb058a395c0b541bb82c614f44c1806b179a051c14682c520ce1cda0b4c78927b62894378810f022e342c0b480779a16308403580bb08ce0a341938df700ee2d640339067185649e46ef416986ce058c4c1806b182a419c95e8d89051a11b46fb9233016a537a027c78903b200a40b4804f11be01ac4268a1b0a7a058c9ed81470e32147450981bb0d921b7c45b858f058627f40f385e3223a089a0ddc53d02c6123c28f93db162229fc0a3832f275a03fc83c90bb1476280c87c8627214905a60ec802900d6213402787190a3a05a45e1896117160b1409f8235116e303436481ba82d30c9c197851d27b6058c29e81690d921b7c45b82c5128e2d1c5be81470b1e08d40f385e306a6443493b822682d32c449ed851f091e058c29e93ad22c2529400b80ff14fe42ec51d92650729013e9ed8117021e013c0b1832f00d6237c42692bd257e286c5019233046a20cca69404f80d6213428f81630a7a013c49d816928d62e2a027c6f1021e045c9ed832f009e4af48b082ca809f06cc02742cb865e0c9c0b18d8724b2133409b80890a9e0b2c1eac46d23150b2e4ae8b4d05962e221a9d3db0a3e14f483c827b05024eb40f387ec805317143c481d90052306c619884d00d500a6619835300d64cec08e81210a3a058c50f896b065e2e3c014860f11922d4c8cd942286a70d4c1d2c47307ae0e6619780db23c610fa1a9c06b06a6303c50f8071051a1cdc1628bc686a704840b18a1f12d6303c09f832f05922d4c3078b8e83b317140ec8777144d076646c81d90f124f6c0b187770a7a0d4c4ef8cc917d20a3416283470e6e207c03887dd194a05ac0a380bb195d0d4e3bb835300d614744bc8c2286a714f43bb816327b60d0439d806b051a1cdc0388c16868352940a341d98f124f6c0b187770a7a289c378851f091e31044c4806b0a3a0c9c4bc8b5b18462c4453f871529d6178c7ca858e8377147c940832f27b6123c0b187770a7a4eb49d780ff05fe4a3c5228731215e45c42dc838b062217220a3c47b06ce458436f87132a02163a014c30502c60cbc9a88235289e1c5c28082990e7e20cc30d8398801301a421c800903b200a40a3869b2416244437481310a222fbca8e8bed08d60f545f1887110e621f442787dd233605bc7cc84e5229649342fe8bf1063248ec4a0806a828f00a434d8911074a2852014c735138a00a434d8973021a044c5fa814703760b863bf806a83771c7c0ad828d24320d0c329865b103a207c613880d0fba0b843e6816b0456307405a81bb2a52009a014c02906720d0408a88fe86831bac34d8117028e2fd4510899727fe22643bf806b28ae274c410951d107245cc608807108da27820ecc009087201a40ec83530d360d042a18339062612d438c85110896253c5df89530cae21cc3ee90e1173a1b242fe915516360c640b58f351afa03841568eaa8caf22149a2954d17da01ac8f88bf08bfb254c4a781310a224584086811317da4afc1ea90991f31150e1a0894512910d0634d81150681112e90584b517dd0d0634d833903460d041a9c91117f10d06488894d12a2253c50a8953115e0c6408b810f21010a4e162899683b3002403484390d36112c09d811506720c4c0a38bf518722f2438f851d17220a4c03581d9103e233c1a0923106a61bf42f891370e290a4e28e815b051a1edc14990d902dd112e51087c3005325d4510400980d20024393802902623f64286810d02260b92014c3391fb214349ff88b5294a236c02286f4801310e40348657001200a4225898300d2195c36c80288897144419793572ada032c2a186d912ca258422586530fe9150eab680cb022a4d5c197816306721b644b295b928f61164aa68501062e22944388381252e2574496806a81eb2c6cab64029887201a4004865700520ce40d18a25130603dc09186e311ae2f32014c339087201a4004832f01ee048c01481b311be235c4a3804fa89e24e2014c0690872195c0048339034603dc0918d8701b60484065832f2722033c91980290dc620f446b88e111ba287422c954d10e221cc43e884f2a8e4a5c87087b30cba197c5ce8c130da61b342fe854310da02ec8e392210f4a03d4143804e907b284c5c1887321c22e7436493ad0a4a482c5e146e39b0e036c09081428013195c00489730db355b49ab812116350dbe1468b7685cb058c19789d68013195c0b18339034625dc61c89731442147436c8bc9058a1e444cb831911d241c49c880db019e032c091923300124dd439b82e516aa019c60885f506de4e4a004ca2117920b144b989770672068c146828700122e445aa82350be21b8c36f86ed280e433c9df82fe8dc7309c06593ad0a4a307405d816b1e261f043e38483109e212404190948db30ce40d1897312ee050c6c34657985e482c0e3443980d210e436c86570ee61b8c9ff835d0dd24b545fd89db18451b8e3b98c3a8caf1dcc32b8cbb18b6056c7d446d98872) (q (ReplayFast.packedGroup 6 0x2b9c92e947109b20b248fb88bb00ea048c583934d15ea18cc8b844b5867204540cf84dd096a477c51385112612477c08b811513964ffc29386eb142a237c50192b90c6218cca38927910b112d618c84b51639137626e8b1500d624449ff835d022e04544e585270a221bac48d89f7160618c426c8b83257249e458488730c361c5423188450dfa50dc9ad44dd86321fbc25ac3072afd05a63b9843902d22c34a8984b500d6544c28881c70672118c2a3887110fa326c3d992f516a6048c14481a102a2019c9eb416988721dcc586806b2a2614440e3833908c6151c43888ff12de25ac61a8b8f108253e4a8a865302d2309225ad1df143d112e18787af1fae06cc5cc44398ee62c3c9ec806b18760a3454f4169a56e1c240f385e3296d01de0378e0480530b1472b88908047002403480230052112c03b8169067206843ba851102aa10e44558fa9096a31044c2898317f2308418f9503185619c44e184752482488c2659556896b576c4c4898d17f6308c25a84dd185a270ca94811321dd1376a3c954c896b194c338929f1859112e03b8c390eea192c61d4077961e2c342888775123e2c4c48d8b15096a482c5818b0900ee21c4439884f0fba438432786c922c2379c7cc8b0706ba19ac0b7816b08d62c2c272924d01be4a1a03bc8852a9a2c1c58585ef06ce11e2014c0690012008c014844b00ee12be288806b28f24d1203bc009004601a4014844b095e1c6c03b44af80461c1c00480690052112c19c81a118721474035828d095e53fc1898ef0895f0554329867f1055112e19c878f161e1444383877b00d6247c48d8941268a11bc146831910ee1dc44548653228239121a9c6df02f105a60b483530eea1b8a1a9c169161e14443ba89f716262c5496986c906a505a6014816908961d64371444b82d20554225851100d61bd4383877b132a4d1423791b7051a0c6443b87711152194c34f85cb0e2a1b7c37684af0cae4a82257c707058a183c34d444b82d230e42fe8549187505a6587851100d627dc57f82c5236d008e0048069004605a408a834186822c3221cc155059505a60b48439068219543ac8790887305a458686f116260d4e5868759161e14444fb8b83123e247448c891b10e622bc90587dd0fde2c247cc91611bce19ac583835d19622c2a0b4c16906821e8c3ba8c410de205543ca91611f52308a1a0c155185e0b2e7d481c682d31dd458a4023930201a4011811512fd008e004806902d225fc165802306a60d0426e8a4c86a7518c0aa943923be45241468a4886831c1c288872d29fe19fc94e8c2a804725fc16584af12fe0b2c378870700461c541a083530bea0bdc16492a086a710e41a991de887310e44558a2a86a7055418d88e714290d0628891b700d50b2e61c86f112e61e44165870705262c445a78c1c82d30024034860702d22c4c1a983410895181e619860713462cf23d2c313066e55fa3d1c7751875186630c951f09de45b23cfc23526191126224924c8dc71bd4371479582aa1444aed87e50f3d1e463ca87a327b20554ad487908f47226451047958672274437e8791987230ec510871912f51cee26b92e28e6f0bd49bb82fa80ef01dc661471b82aa4f6461c851d187653ec42d816e8deb1bd438d865514991c6e4be812711ae2fa237ad5db144e576c09388d7179d1b8e51081270dc6331c5f3831f244d01de4e689cf00ee3312371d3d92b351a6e09391df11ae50aa32bc7070a76429c38d94fe8c1f251c0bc45fd94422f243ca8bf48a930554383853b1442429c4b9806b024e53fc8a0867f0ca62f246138891058a46c43e084a909b6213c608916125cd150e36f86ed02f113764be8c40895f576c1aa8a26889727dc0358511170621cc3ee8f9910fa466c26c81d506721524a118ae713a21c24382891f1236163c5844439942a2864aad89ba804701ac1aa87070de20754a7f867f0ca6008c46f8a1d13fa0a4c22b84dd05122c4434e862314350d56a3c8b8286a727dc5c188730fba144465a434196261c1ca7f867f0ca60cc438681d5214e1bc46ac872d0e2a172c011806b068227ec4fa845709ba51f21a0c51109b22e0c439887d0fba466c7cc8549284656e42c78aec80471c1c378871529fe19fc33a870d214e35642478afb0e860064011813925e50b2e28e8a2117962fd2149cd5902f306aca7f416980122c3a09ecba102f21f7425689b680ef14740aa9183095d00a619c88ff185e00a438381c718661474a7f865300d6118c311854710e621dc87088a91b824a2434c4029a4aa2c32004c0090f0200240348077032a04f4014811506720c4c3c488ca827b30cc01487890eee065461a8bf3063a494c035835518364f9ca218c2480ef01a4004802902d204f43c4877718824f6c5fc8a25063a01dc1498bcc80ef1bc40878117063a01dc4c1806b257a0a3490c86530cb65634615413d801205a403487890eee00a409e8a27142a0c74aa1881f25920d0a09ec77700520ce409e806b051a21341a082cb06262efc3c88dbc85974f6c3788d0b022e043c1ae82ca86830c74aa1922885970c9c378851d1692253c5f78b85257a45840e08f3f20a62fb42e584db08da0eb441b883f0fba466c3d18f9928ae281490d413d827a2fecaa1881f00d62f3c121c28d048504f6378811717f62ee43e588c90fba207c3e291731072) (ReplayFast.packedGroup 6 0x3c42467c8b11dde232e3c58b5511770a2c03548b79fa2046476d803d1c8603ac74548b586060cac0b1912091630b1c5aa4859a4a2389a0ddc19708a621640dd88af80122f020ddc1bb0012302441f87192666002460141bb8376221244ec44d183d06ee28e80090f1206ec03587b592f22ffa0ddc83f0f1200248a781bb06261ed44078bea8f6b00245fe813b00e211b43da911d11391ed688e8e4a83772c4409d853702c606ec1d2800917fa0024600846d00e2058c09d865b115e153c6c3916b0196048c94b87b4915f4f6c28f848f0a6e22bc85981df0ade00dc5228137011122be88e8e5c896713546934197832e1e0451084b3032e22ae3c08452914b00245f54197832e2e440cb889980121e345c34197832e114c51084b3961e12cc9b987d301b603544b9803702424fc242dc2350226216c097813321de403a42dc113046a0bd4a728ce1251a41748778705099e017c031827a88a7002460241978f1a065c004884d10b204c40ca883f110a216c22983192a6e38a406d84f30f12154403584471782002444c8c03180246ec4df48998012311c62286d525ee22f45ce445380122f040048beb08a6300a42dc899032a04c442d8113063254dc83f89c8913300244ab48858012302242dc78900d606542ad84470262044c247853700122facaa0895b12ae448c97b923118021bf406d92f9099e06241c89180832f065c3c685c510b300245824197846a21348f7832906064eac17a89f7032e4e2c44f4453909626fc2558453117921360048a16907f0024605483d826a057cac0482b9eae01aa40cce3101be3a923f6c1631b111f0ea27829b046a433c31c86408cc318fca5d404d8c0601342da81e3292e19823dbc65b22651ebe85787a583ce433a3d1c083272518b631684188f374d2c17d47958196361a3c8c5b721491c6e18d89928df3010497046f5887a3512371c6ef20490d66227927a813f0d6404f46dd8e5a4aba34dc72f1f29199e38286dc8caf145c5b7465599722ae2325c4ed2b0918c62b595a08c1f51ec92e45b18b62536a303c7092279181626391888bfb1c1c69a45cf836257022a4c5c12b5514d69a395b101ca37ba26ed05f20b10af615e916089770c4486744b5a8d62d6a257c28d1021129691982e488bb1be4a204449860a4d4221cc23526221054a35435788fa0d04ae443458cce08f41ee434187b60d9c23e810d222d0b6e1e7844882fb16b4925409f8ace15dc04f413fa2ce1dc2034c22b05b5008ea068dc08013008c3c480088053048c0a04009804601a40048029027e01ac0be87770f02310414684ba82fb1ddc0aa8115051a53ec5e7817d0686483440f417d8a3a25e43bb828d29f6308c4c4898d163a05f46168327a5d6510c588851f091e14dc089814921de28ea0bec31b0eee2c7428e8979051a53ec6118989131a055429a853708b603345cb817d0d921b7c389834516b60d04886854f064e24dc0a58226868b033422d851d0586497c45b92a710390d0611a853703da3edc6cc910d1fe6181411787f10f360c9c8688f9a864f079c0f281d5a1de163a0bec0cd08b614744bc828d29f6308c0aa8d0b22c20d7460b816f07021f043e287cb19364a9cad3883911922ed439f84ad2b6d04fe035813f0f022c4a09fc11515fe1ddc58a851d0e320a344bc8b09027e1b2432788b7117a231446492a3224622a48cd8819068635cc3f7832702fa0752193cb11123e246c28f848f0a6e194c32d8b0b25d656342e784cb1476044c9f841d58e3224743ad869d0e021bfc57a8621111208d47db417d8e3224742a784731616196c3ad869d0e021bfc57a8621111208d4771413f822a2bfc3bb8b150e322bd428e897916124584583846d021a0a3448f891b02fa156c0a48e951fc60a7c0ea82ed027d05f68b08b0708da342c588828d162a247c48d851f091e14dc2a7847307f22c2c32d83810ca21fbc0be925f23262b9ca75947f0a0e0bb46e882ad1dd905f640e881f109e1f74850402980d601a4011800902fa00a20e8c28d175505f619c83410f021ddc22381d128c63104512831f02fa4c046158473184107460aa851d02de1f148b981d1144e049c4bc8e27184611ec60b41d1863e216ca7d402980461e04035800903a201a40118029064d04fe28f848f0a6e2c448b08a3b14fe189c52290a480531ddc19c854f0f4a14dc58989f715fe1474162802912f204fc0a98b0903762c1a0e8c06b06720024011806903a20d060cd855a83a30024011806903a20ce43bb87ef066e153c1468ef283a30744193c55b0672066a0e8c6f11a162c4c4fb851d12f20c9c5848ae7080e51ac57a406980461e04011800900d22c343bb8c3312d225b461a851d08b905a68108f77055e400a011c0230efe0024011806902d20d0421c84af03a10c1e3ee8873138d07463b981d1162a244458141d180d61c9c9ff804506ae1ba4293891b15ea3fe4184823516121d5c23194710c664bec5f19171016a44940e8934e83ab0b9c8aa416988721dcc0b484b503aa0454183831f02aa144489a871712fa4c2408b811513964ffc29386eb067212941878fd723524beca388633142a237c420907322e222c2183cb5b144e0b249c341d5822a075403589f715ce2e0c14482c90689075608a810f022e272c29385110dd6075418c87ef0e4e0c1c95c891b13ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43840118ada8a271ddc0048aa3229e144c3bb8a451492294618289f49493002419c88e10012515c462c81f14922a5a03bc2c900ed144e3bb8a450e6a0ce4189914f0a26274c5228777229e1a8651586a115b623248cd82428d4329148a78a2b14da207c121c00904862a12289c009157228ac3118adb118e231446488611152466c54f8a6514a2297c312828d08ce1b5452e86a10a26172c6ef8a5895b7002446e8dc1151e1b5456d4ab9801228ac5298a6d103e2a7ea2b8a8b80125232536c4670047188c870802314d92a0600489f311ba0c7ca2d4a7580120ce409d819b1502188c55c812715160b1453a8a9f1ada2b6a54fc62315160b148c9881d109e29d414681270012147c2ad8447153e361456a91c9079e12a491a4ab98012299452888dd058a46cc8c94a9f8c4600240938a8b058a0a3453a91c909b62b12545c00914ea2a3a540c009159a296c8958a8a94eb1c64146831f024e4524a2b84e122dd29b642290e122e9237631188dc9493188c87088dc948f116c90f4a458f02275a3dec45b2ac51ee618f81270f7a139c3dc4a3b8f0227c2515c009152d26660938998943f0654954418d8f8a1f2c42e818c941b002454d4a058012294a4fdc515093927de0048aa293eb002453d49e1801227924efc0e901de37b24edc0ed1cc5275e0048aa093a700244e8c5c513c9273e18f8a52939b273473580ed1d79273607380df1d2d20b6839882c9397103c245490d939624324e2c107053d270e5cc86c720e526fe4e189bf1389272e00489a4939304d4a5749c3938639924e2cea501c63f8a4e1ce8101d23a3a0dec3bf007617dc0de94010b7126fe07780e11d6125be0fb81fb202d20b67099077018d084e1098fe51fa20854718420d905a3d6c718820d1fc9078e0f1896f1c61254e10c83c10072384240cc953103109260528249266125be4b78fe2928f251c77849b7872e122a4d8c05520f9265e2799214932700e435583c10912022c49c94dc931313c487d498389e24a0a4c0c131032125fe5b5800914e925f6645800915b925ee200911892f30ac481d466588da19924bac97520f63e824bac97503e63d1c7ba49759c3207c47214973812e00c240cc8191d0125be0738ea492db0534267496b835a44ec9cd49698a7a2eda4b2d2330321078e0f18e4b01d237f24a3c9471d3920fe41f82288fc700e43f1496185ee29da4aec03f008e108202dc0dd00b6436a4a9c9531be603846fe495381ca03ac732494f811656b4047405b80b603724a4c8011d71251e0728e068427084c726820f202d084e10982111c8520b64168e1904263e12416c207040a3932242c397090917569cc81a486f30e5c1bc41e381e2039475840018b5e1754445888d220a20b40f1800106c1251609793649273014c04546ab87821aaa49bc5ff26861faa355c6ab123524ce2328a6c925b00d4672492788ca32523d4c5af0baa21bc3f5403180621ea41b0491b8b6e08745cf4911872e120a1b7c36f19160a2c5b448ff806a48aa473d4a7158123865498d811521237e5d58ad486435244552832115810d2e145834a91bb1464a7348d991b2324246bc8d718ee0c6c62a48d986420c7c62548d7863e0c8462148d39502283492d48cf8d26160468848cb9196510c09048cbab12510c6bd46178c2e1cca45bc0090a36147463a4859a72e107420c84fb24c513a603884db107245cc42c418d891a195c0c684e8916b123428e87c10f8a1f2c40d885d11920f3432b92ef0e7d22ae0048b171892312c622815506a1226628e94e2907f00d479f479b80122d2a229c46d17f90d5e7c382ab20110c9e0818172850b044c1ab4197832e22645c84197832e0a143c68bc8832f065c142878d0f0630e20cbc197064e0a14229878d02760554259959b112232e418c87cb11922e74364933709370c0c9dd4453850a1e3461d4285832e0c9c004883f180a0a1400483718f023022142c53702760554004851d0e322f044ab895b0966566c4488c03063226c43e087cb091e147c3c48235193623240359243173a1cfc06586c90c464eb46858bff01fe05941b88a3b06ce29fc522862705090c9e1938b910f36114c19381970f06126c61d485b846e43f4140449b893630e23cdc3271792114c1938197187622ac18181550f060ca43cb897718721e6c42d8cb8916343bc01390af223d22ae1938a2088a7114c193c781064d137624784dc90ab00245fe4327832e1e344578009181220fc3c4884d00120c9c3d6c5c717d50c9e0aa800912ae256c604806b0a3a25e45ff835118020c9c601879b8daa46848dc435186a2196c5da89d909722154469926a8d73194c8524197832e1e0c4558196837701c40378b62832f06ec3c68197179116ee857879a832f06ec3c68c39032e06ec3c68b0f172230ec45a87ad116a1c649998cb90d723c342dd88b08d7304ec5fa8d030d920ab43c58b4f183a149440793af223a30440388e3c8b7725cc09d8fd1116e1e2c0078025026a057c6b2806b01b616ec388870f202e56f434b90148b773f44247853d099e16ec2fa9125202e1bb4250868d148a406a2ddc60111b6447435c83950b76089a458c8b111963f423d6c719266604ec1a688cf03da235c5fa8d03055a0ac43d6831927220a7c4d48ec491af147409d878b069201ac9c8897913520464763804506ca) (ReplayFast.packedGroup 6 0x2e42229c71d02b6206a1f9c0bb0c460fca162c2c513c910962f8828714cd0b161628a84882f05745524371991e0024571433f9656002453143218fde333a15ec31d243107464738abc828f337414040f98cfa4ea2063c05500b242ea011d14f00461ddc3c0878d062603e406381d100122a8400482bd1546051c35042bd801229944e78a7480471e043bb80f914a203e44eb878d0046031c07c82bd13ee1c640048a5914910af60048a6314ca066c52a828d063a1884a21841683a3008c4f080f986e22b1429f8b3d0e3e03e20c6c65b234e20d441b88390f7a1f744539335269103e607c87770f1a14743da818d0f1a302a0c6c78d018e1cd418a8b0527f207442a7818d17d5090e26a8140831b14cc290878d0e6a1a0c0c68c030de20af20e8c5210e6a2ef42a8844717d62c74378845281f3008c2af40c78eee031c19f817500461e340cd80f903a21e040048a8d15ca0b143dc41d180460cfc004817514ea07442898a8e83a305d442940f9801228ec39a8624818f0cfc004817500461e340cd87810c4a03e40638ae503a2517455740c780460cfc004878d02ea066c3418243060a193446980c723aa39da121c0090642515c146881f1332438455888dd155103e63c081750f1a008c0cd833f0012510c07c8ae523ae2b4a07cc33f0486019c3c68023001205d43c0819b0c4a14845de94430aa2111c07c8305051a194454140f980120c8407c842515ca074455744258012351c212815d154d03e614680f8884b136c6a384e109ce1092312c00913e227cc54091d713d2510c4f5455f8f1a285a19fc7810c4a1c7c011878d02ea066c19f855f0eee2bc219fc17503361ddc19f81750d0632444558a36867f05540ba86830eb223641a888ab1466510c45a40238f02008a07cc00911be2aaa011c33f0f1a0c4c3d680f90eee008c09d89d31409008e0048aa1153e207c00480230c9e2b32011c4670045193e1468009063e23141a140f98eee03e22e2c5150daa193a07cc0f9029e090a07cc78d0a420cfc18987ad0012090c03394430aa2111c2e287ab14c603e456947ab8f560a34004865114c91eae03381750a4215442239443001203e44e78ad481f30a3406680f90f562a2c52347ad867e18963c68b41152518860048a6514aa2eec52e433f867e291419f83708abf1e0455f433f867e14663c68518884b0e041468343103a207c4108823109e438441c87b10e7e0e9c8d380fb0c360d7434280b522ba109228cc77713ee302a19fc115067d12763ea885b004d0cfe19f830507071e344fa8b86867f0e0c19f441797560d0c8d989d0870706543c68ab915261e340ca8ab90f590cfe3c6885f048600dc20b810b067e1e3442f8383048600dc098810b093a002454b88f911fa188c31292bd1532157c23b84670a322a5224ec78d15b50cfe0988521177a510c2a88447067e12745568009188d127628a849d0b9b0024548449d82422a944c78c45257a4bdc0c487c11f310cfe154833f07072834601433f82620c6409d80670a2a0e0c0048a99152a23dc47d828d25ee134c408881d106a12748d386210c3a0cfc36585cc87070c645fe8a9318020e0c9f3485f8f1a217a20bc78d0d061d64085824310be54dc098803700a6105c46588c31346363a461c8c32b12267400489069187266c004890490bf230c42f8ab915d9217e514944310bd28a655c8bea91872814582485f82ba0d4455c8c008a3314646bf885f10ba138c461873e916b28a451b8a3513f233b451888bd11b91c7e3c68d2284872d1c29f8777032e1e341218d230f022b743c6831504861e2445a806b0a7e1ddc0cb878104861e2438f86f117d60af65a7853f032e0af4229c4531a160d746048bb917fa13a43e2471f8eee1e04121878916a6153c2a68beb169e302c601871f0a6606346044b5396a6111c23385510a422d3c6214b5397d62c745a7cc0924a62ffa58ecbbd2886300c0ad851702de1f043e29173181630245fe8c011c4e048c97b4b0d88da077a56ec78d04862a4c56e8b4095e32b04552832119da10b445e8ab711ba510c55a4add8f1a2c3457848d982aa324446c8c4b085a33b463f87c128862c72455c73513462b745de9443169e22ac6264b4f8b8e31b42ac8c80962f055458b4b0d961a1e341218777170e302c18287ad8f5a2c125a6cef31ce603ac704429595d60a545ae4b4b8e661ffa5a3c24315892d0629f8b3d8eee065a58ec7cd18e92c569c8908086e31e341b84b0d8f021e341218c08916b287c50b418d82b614745dc818d04b222d2578c243152506360c6816e95db2ffc4d18a9295bb31dc2e38c4295b72b1428e87b4958b1e345494a6d80122a5252fc0091509274652d8d6b14a9214e0048a852256294a289c00914ca0ce44f9819b058a2ef4a218ac510a62b52121c24300121ddc5514243948a144c8a78243139f0a34328c3a50e32002453686510686294c329881d2b1a326c89180cb284a48c21d2c009139d090e8a78339148a1cd452f83130a26051e0b18009074a27440908719001214dc1218a8511f22a6440e8821058a4ccc32d912322e62a6c3ad81470972465454a4a5f8eee27dc5288789148a1ddc2898a5f00d62ae6146800914a62eac5484a6d8e320024328865b1531297e528871900d6002419c8a5991c2002414686510ca6196cac78a988047)) (q (ReplayFast.packedGroup 6 0x21c426c832d02ea1444049932900962d240e08d0d0e0a449431080b702da054c0c8812320a6050205bc2a9016e02e45c1887522e614440048951129a2fb48298e27220204a409282cc8c43032c06a80db0f7a495c244918d189d012e2378b8310fa1ecc43a917309b20024145806f12a2253483580fb012a02e40a0804b097204943ce92372b4517f65ca842526522e122fdc44909fa0cb4a27829923de50b411a809328f6058c29e830d09ce144c92c828104f6133409b8cdb0b8619cca3591252166272c1cc451381b6048495e44e78126072c01e825a89c31cc494c4425884a01aa258ca3d08d6116451c933b148110963c1842488a3032c06d8450884b0cb4049842528f6280c11a84490f76271c43884b1149a23bc27084cd026e061413d828119b6170c37190ae89c323bca278299046a024ca3d816324b2362406d81cb235e290c12d8a3f016a5572258c4490e620cb4a27829b0f7608d4049947b0962133409b818504f60a0466d85c30dc6238c2be44b1865a496406580db0f7a2872228c7bd141110964e388730fba28545dc8a24805300a492c43ef89b21ec45fd430f81260d3a186c6c90de2396465c42f7952e2a541f78a9881270bdc049830f13e90bde049830d061e2e1a159c31f0565024e17b800901262a8217bc09305ee3022149c2931809024e0118093153a024c289864c868f29940048b2c843717c435b409381260c144fa821a8127024c2e6821a85130e0438f421b85121e2c69182890f162fac049c21b012627dc04982f71816086e1a3821b0512109426881151419109618e8f350012449c37e84251035086e17b8a93068e056c17b8b870512086c1f4811505950fa62f7815b0e3a143c297848d09a241a440d887110e61bf489184530fba43843ad817129ce194c1f4866117fd086e08a821b0f610d1e228809313ee0d1a228c71d0a1e0a243418023068e002418e8d8321e60c04a73858913c21364164943d224e21c443a86fd0dfe1c04891883922e629f43af85fb11f623dc54a924b264d0d1e17b8a1709b21ec454943158602539a185c2790d6d0c0645e8efd118d0bde3c5828885bf193429942cf964e002453042bb89e6468a144c2890a660a24326830b0512139a159c81d1172326c89184e109be26f2144c2890566221455042b385120c2c5ca428985660a24185830117090ae6011878e85670a2418582b9022a0acc53d42b9861629ec185932914050ace7bd8cb88513008c3c7809385121944049429380122a72144c775012627d4049800905660a4c550830500122a4409d8a0500d6143c723871b02ba0c6c38e915f0512326c40690c305be12b40958f4a8567024c4fa809300120a4c55083050b9a00244f2917b14a50a4e383809306720a4c09882b9062a0ccc8b1925904e20acc36e42b98526024c004877515420c140048a91066a1c1c484850f022a114409d8009055223e447d88f700d652fc54d8a99236e4d1414684d110ea21dc40d90510fe620e445485cb0d961b4430e869f0ca619642fe886d152a200c8d38073059d0a4e049833905720c544eb870702c61cb419995b90eea002414986e31baa279400484d9287a21f48cd83470592299a15cc093060a1734049800915421dd4011833903461c1c4f089090a1e002401184d920a252fc03586c9236e0a34164881314cd024e3bc87750c42348c4ab8c090f6a1eb44ad80930046068417b870705721c5415d92b08573172c01182f70a1e1c1c15c86530ece19fc258929d180112c659484b116450ae63d587070a760c642fe877109fa0ae401182f7034204444a781510266338c495421b89a220c2049c6210126086c691898e8437086c38386e305260c523d5cb05027a2a4a149c70702f21b84149421b8f56024e3d682d50faa1c1c3da853b00460aa418a81c1174a0684085811112ae1db44348c6b12b6178c0f6809302a201e410d8027046e09fc0698489072a34dc26740938276132c0998027012608dc6c684891e6e3c4c774836321ae0b4a3eac2d5062a07044ab87070dc61f5438a82210dc2079c0d5895b027d1f564ab87070dc6178c4ad91670ee21c4c0d582b30d8d1eb63ea87ac903f06cc0d886dd131d206e38a86c920a11f5601187d518091fbe24981aa8fab1fbc3da81150faa142c83488730fba207c834887711521344476833508a21c1c098853b20a23dec364890114d62af438a846f0516172c34f86530ee217f427e850525fe16e497481908fdf1ed4476833508a21c1c08a87d5091a0b5418a802303821b8c088881b191a269455d8c8b18f6145438e815b10ce31c45d28c6909a61fbc05a88211047186c39f8f8b118d1fbe1c0845b02b61c1c58081710d921f043e287c70e2a213c41c88a90b96178c8d391670fdd208624494f090371ed422881150faa142c26888ed066a41a443987dd1036207e8a88abe903721dc4548875107221c442787070dc6414436491250e2a172c2f1955b12022af455b8ab322ce0e0441387ef8ee2194c95947d58046320c32a815b05951ed63bc87b48f73143c44a47b58046301450b8c0915264ca43d647b1aab650f23d6cb870f570c145f5471fa2ee379a350c1e70445194600485328c9f11ac2328c628c9b002431046258cde245a310c0231809157e08a8ba10c7632e2299c0231539144e18584e78046) (q (ReplayFast.packedGroup 6 0x1dcc098853d05ca10ac1bf94e5099d0b96004862c84671c1c1724145828a08ca1f4c07326350b960498c5883eb0b943bf82e50bfa00a425b87590246002404f81f52416266a0fac1ad035e201c2f7814f010a07d449a42e5805217f41f48113068214343938131021a0b921f4c3410eb200a40918009013e269c237935707d117f60a287590246002404f89a120d221cc2ed85fc828b0d040918009028917f6268875902461444004809f135a06cc0d68719173601b44a544b7868200a49ab8123001218dc1f4814506810fa6288854710e20d043ac81230052002404f81af133e55b419780cb28f6551c35c831685b70e445c940f58dda339a04fc3e9005205640918009013e31344da8c9117be4e3c07a8c88813f0fa41198029013e0d04ab68b1b005255b406a80cb26ae0cbc3418159024604c429e851100120b6c5ee8c87135626bc63f84591cb212dc36b86cf0ca6197c32e88830fe21fec5c3822f046a4294003936503da17c4925828f1f710b6e014956d01964d5c197812302621444004865918f2071c22c88ad017621c4439887d109e1f7442287b305b649fc63380670bde17f232cc12300124e3c5e0462d97b24e3c63f43e9846600a409883410216027c9384387990a2f6c9c78c8e868300240918beb02b3048c004895707d219641c3815b024600a4098853d1f52123c05c800902b22ffc23e852506ce45841a086df0c590fa61c3877f070e1dd4091800918120e1c32c815b024600241658b8707d2302a32cc1230a221c0c42a463788d63192272c00918010e1e0ad8123005204c4288800909ca1c1c31b838702de431c3ee88730a8e271c31dc45918f918de0ad81230a22002463587e50a8d10c6218848889cb056c0918511001208cc31d86372a3a13940b7463b8a220024635939c8c6f056c75f82ca8a83123c37493ff204e1c52272c7dd10e622b45ff44b38a7a36942898c31032213fc048449b8e22443a213d27d04c90e1e288816f0c760b2a119c1232ba906ee2a084690ba24f4a0acc00912b5048e3c5812282af0cb458a4123865a00a46b1815300d614443f289c681931a147fb40b98e1247f2014c0c9024602e400480290eea1dcc0358c09096605646014123824602e4004802901922e0c43a81bb0efe30242b686c92416055a0ddc009180612cc3bf8c0882b32e0c43a80090ada268c364815797fe379c8b0835d04662ff2091c0090052032429f8b8728ee2facac8878e819300240148a168173048c014c7790f0606ec0148b8310ea45cc196849b02c602e40648157013e37ac5ca830326a208d4a3d872f16b2403c00e800f1c2e1eba0abc1bb170602e424d8163065a21c40148b95060608d4620806b201e41e406580db0f6e30aa064c0b900522f3205cc78b0936058c19681bb170621cc87087dd10e200a4288853f019215b4259889102d6482c8df873f0d921b4c3668cb909ca05640ab80b50172186c035846f0c3a1c7c38d806b109e032c06d86370f7a10a4213898b130e19641c3471f89e214949b891d48c6f56f460c8b8d13120c0c9a840c9893606ec5c188710052058c196806b16fa0c0c11a900f20f2032c06d80c8893706ec24d87648c4307142be449b8f1606ec24d94770ada12cc90586c919720cb40dd8b8310e61f7443880290a2214fc0358bef0a4a45849d690790c4221aa258c06f051641aa24dc1bb09b200a43d88bbe88a308ec807423388d613a20e5c5ff218208ca0ddc02903761dec0e5816326e2280a0ddc783144a06ec9c78cb908a21e2c0e5832b0052292c258952310e643845ce86c90936283a228c1cb0656058c0148511138e268c438887321c2114451f8a110a4a0c0c11a937105ea1c5c31b445193460cac5ce86c90936281c22885250e3741e49d64641a3a623720e5c7790396285231bcc370e79072e3c181cb02b63ea450d8a25101e286426b87b0839706ec65c84d11d7e28bc4258783145906ee0148a12828b56445c34123805222ba064cbcf0f6e2f12014c71b0e46564438d872323821c7c5c1887522e61364391871b0052024c29f800903461e7419780f7013e20f422482351b0e513ca3d8123026e2c5431b872f01b6072c3e186411f12096c0f385bd11fe4f1491e81bb0906032470681451c0608445b3479d8a7e00a43c747238052002438f947717d51c7e014884c8e3700245c380298f1600a209fc1e704d604fa014c77900d61e0c29f802888a71474229435b889a49821a0c35b06810c162d683048dc7024c68646d180463722365c0231b65199e0118db08cc3024c90b42c580120b12326c093032d0d1639883448c97024c9884631812646ba2bdc2170fc50b0604982c0862f024c18b431381260c4a04fc57b013d1866391866686ef024c1bb409d812602722fec44f212917ee25f8a7e8ba71fd490044918ac6186221cc4910c950d06089834086bf0a2c1af406d812601b2212c49518ad0fbe01b8d04861b131471743058d0a174a166c7090c6105b60118dd882870c1421c4141804636f2094c2a91f9104960118db48097076c49f4029809617ec0258425061a0cb40048029168a205449e8093065a058c270947b016e13340a19258816f1a6c3a1871480532e0c43a917309b20a2c037906b019600a2025c42500960fbc620404b884a17f43b2830d170621d48b988730fba) (ReplayFast.packedGroup 6 0x8d417a8fa3275645648648045251a096c16d825c82b3056408a812a85b71054add41598a7e00a40ce814506520c3a0a2c77902b22fe40a281590f1600a416d920b16310b6e16d8c5518c20b9623194792a450b6e5f7806b08c619020acc2db0abe056416dc78b028a0b6c8f4882b18450b6e0a2815b1f5200a458441458f1605120ddc1550a221c64a6488990f7222f446384ad1936455ca7a8176828b06ec5fc814502aa2a1a0ddc1bb0a1a05120ddc145025612040aa8029101e1ec4aa184ad09ae1f3c4398177138e032c3bc8ca3248232720a2c14500522c4c0958029101e1ec426b954310e6271c3c58b3082e31824340412d8e3213643dc412b8f06003205bc46f166901b69e98544801b32e49918cb9001a4e3c0ac400d801a2f343bc806d05ca00345e78cb902aa1344288854510e61f748708b7d060605c2036c2db001b1de43c5812b001a3104006834105ca144465c84d10a8a21c464d884f00d6276461589852246024c3cb8329021601b45ac81110466183c01387170e62090406980b7050101b600682e50a2232e4268854510e2326c427806b13b230ac4c2815510fa1ecc049879700da30545ca82352af60a6c1e98fa9184104ae006815880db0a2c23783290a2206ec2d18b950ca6032c846400d8f161de403582e5064600342888cb909a2151443985db00da05543ee878510e20024237812d17620b545cb898b130e263461182352af604ac14d8c2d07a752c433e8677064904b61728341064600342888cb909a2151443985db00da042c09643258126481a096c46f065232e40aa84d10a22151443987dd0f0a211443882d50a7e00245cb898b130e263460b82352af60fcc14d8c230c6204ac61684e30ca619f41e88b71096904ae64d950727e62ed41e98325025a04ac3cc43d1851606ea006c511197213441a082e50a8a0c8c438884f1936055403589d9176210a465c84d10a2215144389123193605544dc83190e3221cc2ed806d21c200a400683e91716258cabd829b013a194c33e86770eb644eca6b857c813b08d41c483d0801b0274036812118322e34a9c82352af60a6c2eb800c88530d0417283231972055438c853f0a2213442a288730bb601ac5d888712246326c4dc8319013a12342978843079a11bc036887d0f6621d441c810b012610a425b9539046a55ec088829b09c6194c33e86770eb61bf42e9913b0afa1c540e6859504b9174e0a48da489c708d4852828101a603640f4802703d610f4a3589cb0ce512de0858093171224f45c585fd168a08cc088802721de090427085d3016f194c33e875b22761bf405b44299972055428884d100d6151443988711936213c4ec87dd21c20b940498b8d02e308d40b843e9a962423c32980cb096e1d6a191c34101260b9465c84d1005214442a2887310ea21dc42285db107222a4036832906462d0c498846f15fa54e48f782352af60a6c1f4842909c6194c33e86770afa07345d2825d15e6186c145869c89c70e240148afd046a0f461408d8d07a110a614d802915fa08d404e846f12621444268854510e6176c03690e110e2213c59d800d0ca6187459b85090bae2dc427185c327c210a230ec0bb2ab9175e284861b0c6a2dc4322873922e216dc8a3450981260ad412e400d846a042c049800c87d300a45a18afd285a08d423789310216024c268853f16660fcc59b8631241208d43188b3312622d0c0858b3b09120fa49608af3017e51ac0e080270c6a01e42d8432385ca0d04310806b0e32144465c84d10a8a21cc43b88a921c221c4014800912060c8a1e8c10b214a017408880270a12368a006d0a50502017406e800d0142183c33984fd02924d92191c46f072e1c64194912302160b5448e891915ea08d41e88b0b07120c8c32990a50502363402e81111b150c8e38c875f0eb60c8c38086ff102e223c441861d0d3a1a6414585d687a3448c32d8d5327d60f443ad462180d632e426885110a8a21cc87085db00da188438c8845021600a4004890307e611ac194854510fa1ecc43a883910e2448c16a891d1232247c57a8b0923de08d4abd8631053618b458585d30bfa19f49b68ae68c5b448c4278d5327d6288c1e8c3d106461c0437f94b28c4300a458345fd80e654622d1c28b2629157e8f48c4085cb0b945df855f05ca47a43bc8bce8abf0b9416d450da3d21de4620443ba5fe1dc2172c3410abe0b921c3c23922750d061a0843b0a7e00a40ce9539197213448348387140512de25c923e887732e4268834120d20e1c21d8779144d10ee8f48a14870f21d48b988730fba21c464d8155024e490cadf80f286830d04172437f833a54e21a0c53f00520674a9c802915e90b9665c84d100522c4c3d88b0282e3539c916817085b700a457f423381b20b6a0fac09310c905660148b1280db06cc0d6806c828b00a4581409f9f120d14310402983ea048c00480290eea26cc3bf809e80530d040b1802902620564091853d0a7e002411981450b461dcc3839291103e458c85c80cb0ca60dfc87c843b0b8223d4172920b18e50b96004846f138e21c4427842b18fe268c63742338682048c29f8009028a1dcc9488233070e051438389090012048c0a2877305ca071c4d18c8685cb0d0419981630012048c29f9291019611bc4e38b87046a3cec438884f005208cc38391630ca6)))) (q (q (ReplayFast.packedGroup 6 0x3260648ff48657335c347869520ad0ca6346869720a90c8e1578ec6861f482c5d4430382ce08ec87642f98046193454e42db8de2379a121c06b08d22a520a2c24310f1048e2f194ee801b1e0c00640b989fa13dc2dc8b98803f007c00880c507ed0276864804321e2456203ac9e500522882017c927005d01b63648de6805f199464f8461195500363c6802f013a12dc3c6800d013a01b403a8093005e1e2c0a2832b0246058ca3d89d5017105161bf800d813a01d40178115001a1e3461c40b9889250b49bc946b0ce613843978299017101d604e845100e902760178aa080eb1e2c017877900ea0be41948303013901d63bc802f00ea0b6c0a28913122a2b8c5728aaf197e3d8453140759a8201d217cc2db028a2a8204ec06d069e0674a3d91ef01390b6e0cb8ade859b15ac2f187092b3d0a6e3488fe483d34554487402f8f1a00ba0c9c07d22f9048685790ef004e0be414e85ba811f01e493a402f811e01b40178121028a14745fa871d1046064a090c08f09c600be3c581e9060601b4a9c83290f2e47bc9bc946b0ce650b414d8299005e06749d884e1024100bea9c811106060ca49bc829b0f2e0704017814f029215cc5d6930703ce17ac3888da521de16ea0f4c1e90ef2065c04741e9811e04ac01481e9022a0dfa0f4c78b011e00a403ac779060601b4194807506fd064e38e815b0382024c968825d016a08ac58093490d921f04160880d25b5023e3c5808e82af1acc352843d1f11023e54e815700da0cb40f4830f03261de40e08093011e143c16d887310ea438441c917311f223f40358aa308de1c6416689e503820b0437186c3224a2a540388e272a96172c4e0925717590b3636487130e72088430d81e7070e09720f4ca9d011e1de40ab81e90a1e0b6c439887521c201ac5428a9113ca11bc8cf91391ad632e43648a971bce45841ae84e9152907a619681930bb5066608182c082af1de40478a9d059a294a047c06d06060ca43cb91ef046a4de49d5808f02c635049a884e10e5e0274a3586730532048605c8567024219242078398817307043a188330b6220fc324938125024f7a04ed3510e5e13f40b184e1046a4eac6708323201e005c0078025026a385c8c7874303ce02e4a7b408faa720674181832900da1de403a811111fa07049bc829b0216053c2d893070e62183a03ad379046a023c80782a30a0a15ac2bb809d0c1e01d412e825b0182479a04ec5710ad608cc0f286812149023e081937880eb51ec0e281c3116101b63c6808f027601b40ab819d00ea048c5aa408f80da055c047819913f9023e036815700ea027403685a30606055c0ce808f07a22bba04ec19302462802047c06d02ae05d40ce85a306060f445aa407594ce01b60ab834d0f1a01b40f4812302ae064c3c58075144230e40358bf500de0a2c5e98e31183a00dc047880f27ba021a03ac32d0f161de409181930a7a4ec49a8823523da13c427e818501b602741a480b909123044510806b00ea2c321a4d0b30f3d027606a809d281d07a60368157033a0f440f487790f162c3c99b834b00d507a60368157033a0f443bc83290f2e1e2c1a48cb91872065c08581e9161e1e7c32993790536055461d897700d60f4c1458351183a309c459835f0cee228c608913b0afa448c2f4914324d507a638481e90fd21c542de879083d308d412e825b252a02fc06083f303d216dc49443d3a6f20a6c11a8b710a110f460a2812b06520d2216dd523287a11bc26c89ee80db1e340368a9c813b23fc939406d8f16055c04e819d065a1de45518aa100d622ec4f2846f20ca01bc26c84b110e221f443b80cb22461ecc45480fb016a0b6c036865304d643fc34e406d80d62794832887321c212c406584d900de11bc38c850f11760f4454c865b00da3f6c71d820b0af63d8a1e8c2d100d611149968503152e064431184cd026e1ce4671914685b741e4237850f11fa23e413d8283046e194c1e8806d24d62a542e586fd040224a401c9233096502763c581570326294c3bc809d153a0b3655185c30a1e2a8204ecaa1153a0ca411a82f523de1e5c3bc8aa30e320b6c1668115053623f403588bb197211bc268906910e221d443e88771936213c89188390f6622a44ec8a990bfa2a5404e83d30ca622cc54b42db84f609f4329876300d622ec54c846f086a548c7cd8fd510ee07fc8e142cd846a0bd467082db07d20b34a394349822a0b6a121c1270fa245cc12141578f1a055c5aa855f14ce055e3c581570ef20d2454e806b0516193477843498abe1e2c4f28aa11546143c45d953915224c24529832d061e3bbc1638a8482af1e341a485d3060612d47ce87d3006e23c447981568ba70d241a79539065a168a1a4c78d0691157ea9c814486930d242af8303028a1de4326455f8f16157c0354349954254e43bc85d70f162a741a4850f0ba6176e3e99373272200dc06d8d7b0a25175e3bc9539069e175c54e449b893619e22ebc32d0a1e174e5298aa30b874c2454845a3a5be05144b0455f85163bc2286c72d21de0bea279c4cb02a102de23280b689c71de40a28196896f051461c44518efa114225ac14516a91206014819688a314fc0cb44298a0613cc20d825708310fce11a879f214a4a5431881e887d35394140827b0b86336c0308017187d0d0620391c48647059c00e845085b7) (q (ReplayFast.packedGroup 6 0xc940364427884e01b21a0c34100d9139e273806c893b127403647798ef201b21a2c34500d9200ea45806c8b7716ec036479f8f3e01b2339c67300d91fd6a19806c8897112c0364143828601b2325c64b00d90fb61f6806c8e471c8c036471f8e3e01b23f9d35100d91fb6711806c8fcb2f9403647e3970201b2318c63100d91f8668a806c82af055c03647d5a57601b236bc6d700d91f4eac5806c8fa3429403647cfa8d601b23e1d3a300d91ef63f0806c89d713ac03647bba6d201b23dbd08b00d91ed6846806c8bb7176c03646358c6a01b2319c63300d9095e12b806c8387070c036425984b201b2129c25300d90c26184806c849b0934036425184a201b2060c0c100d9093e127806c8497092c0364247848e01b211cc23900d908f611e806c846f08dc036423f847e01b205fc0bf00d907060e0806c8c5f18bc036463f8c7e01b212fc25f00d91916322806c8c87190c03641c5838a01b231cc63900d9073e0e7806c839b0734036425b84b601b211dc23b00d91ebe7eb806c8c8f191c03647adab2201b23d5c1310222023c08585130f3b4004013479b8d3a1e6638d8714896b12d47a88f55055a3d4a3cbd10512910036006800916d200a40d042418c024f8a009c013048102e600980b88693004c1a44121802604823c8c01320d9027e009809e8f1b004cac1432580260c923c2c013278d04fe009813e8efb004c58a449d802612723bcc01313851d96009882c8ebf004c4b5475b802625a23a1c01312c916ee00985ba850b004c14241d580260752225c01308951ce60098c3087db004c1f6472380262dc238fc013106517ee00985fa8b1f004c2c7471b802645c2186c01306191c2e00992be8e07004c3f646078026181a379c01322811b9600986e48dcf004c91945cf8026173a302c0130c091b5e00995948c1f004c30746cf8026465a35cc01329d51a8e009918e8cd7004c33545b1802616c234ec0130e851a6600993f08d17004c87745ed802617b2332c01325f9197e0098b988cbb004c89d465980261b9a320c013235518f6009919c8c5b004c8b34621802642ba30ec013114117f600990b08bb7004c839457d802615f2013c013004d175e09781508ba73c9c7d191788a1b004c28645c3825e439a2d9c599061d167608c811d008a4b92293c0230ea21e3a005c00b0ea20952005c2a9121e41742ce80450b46002c098811d099a4b948ac85250b66479a005c59d0016149c9b3426584ca01b22d1c2a903d2167401e812b046b08d4036459d8552243c0818527023116464bc8f828aef01aca368c088ae7397c16182c7142d159e590800914b515161cb85f68a4f05248bc44f78026133c4b4818521450d4e01083178f36299a12ac02100460954383878e84ab004c0498353210a149c010831704aa093c18983f7004613dc3bd87150d921674a76951b23ce1b741f185670ee23cec87780370452336c494854514e23964539456786620c4a2a2c023001215145b443538a4e008418983f700461e3c38387150b3a0d4a293c02100461e3c00985270b6e024c1fb85950c1215f4385940307c6008418990af0d46157418b8255049e0964389916505da1ffc6f3950b0ace102c1fd95c48acf040c049811f006e3b8408e90850b6e159c2fb8395043e133c13b81490a69159e18982e70126008c1cb912519b60fa406e8567001200a44be8b691e8231ea2b3c55f0ace15cc2bb828d15b24e3c57145779eb23ecc7e98fdd1cfe16444b9457386de25f47b48ace8acf2aec32a938f157d157e54982c314cd149e389852700420c4c011878f0e5e1c2c8b282e70ee1149e0098021062e0c4c1fb80230a4e2dc4386878e8a8b00240e3932315d5149e2ca80210046149c3c787071bd1149e0108313066213da284c5091a9a36dc1578da68a1314246a48d5c8a130aac1588daa89ef008c274c0210f1d138e2718e8d055e3a1a271c2ab05623a2225bc093150912d625a8fbf05563ef225ac2b1055e3eea259c4a10a5512c66aa8d570a0d12b67b68f8f055a3de2234c4a508d2113c22c8caa894b116c233846f194d11a665984651951114601b94a8889318f403643f787ee10f6010895687ef002447c43f387ee01b212ec25d00d90f4e2f8822087a33fe403643838c261242187c4f1272d0ace00981b1265d098e86582a10d8a1d5a130ce2b1f4e08247a641bb873a3952012c78f0e1e542a009c01300430034036401b84c201b2009c013004a008400d895b0012363a0bbcac90a8d056619b83211de504ae131806c81870acc8ec406d87062e4453d802915ea29ec0048b87025601b49058b8b06ce1cec5c4406d80da29ec0048779170d01b60368a7b00122e1c09580c280db030c9ff8a7b00122e1c0ac806c81870e0c5c8406d94f60f4401480c3061e01b49058af6818729ec9ff83d100522e542928de70d92030a036ca7b27fe2e541e8920b037601b45c540c394f638b44399523088e05dc29c83d710b2106c30d80b51f9a030a0bbce2d10e6548c0bb845915f105de28e8e2d10e6151425687cf02aa2e840bb87cb2a922eca1e8c19714f50e1e38c88c084830904252432986520caa1bfc1ff1a850d7e638800915950d3e0048ac6869b149c379434b926a0024478434983624d2a196caeb0012293a064c0c91fe63fec3438ffc81930324348868b1ffd) (ReplayFast.packedGroup 6 0x2b4049802300421dfc18982350fea1f0c0e183f7011e009c2e690e7023e3d1436f848305d3339c10d40f5811e024c1fb802700421dfc189868b057202b40118253017e2e94241811f04361b7c07a42b980421dfc189823b004614e433883df01a61ed46c680b324820ba425e84b320bd009638984e5015a0084012824703860ddc0478971004214ac15c454386121e3a295c3f70ee60c4c3b6868b1e750ae63a782b886ef024c1fb802306ee0472012c3f700460084012854306ef1ba42958312804b06dc272871301260fdc0118021011e173418a8f0909161224012853907ae0ddc3c6840d0202141c3bd874b0f1d1736ae18085025e439c67d4025815a008c01082dd0fc2107418980250911150e049811c8a571e3c293c7070a8513960108023034101d60118074811b0e5c04644bb9cf20ab473e44519ee20ab47c9444d829e068a205c62d0ee10d3e783833985563c42031c01500c61d6a071c0e901c637c2073c0e710450c8e73480f113b50c56011953301860ce416742f9949e030c53542a5854a1422177cf1906463c0212cc539287502b605686470c7e0bda12ac40b2151093e04982ed02120a7a0abc68b062502b604980ad02ae1afc82e4157815a024c82e80ad02ae1b0c38a41578d5e0c52056c3150d6602b205bc62105fd02b60568023004206842d080b71e1206da08cc86f221102b6049802300421d44056824f0232479c189832f22d2055a08cc75100420c4c08c86b10d4e093c056875101260fdc0118021065e361c8b4916b23321f4441e877d019e4e7c2419535113e24bc3d141198d4a1abc341824f015a1d4405b85a104b2024c1fb802300420464224832f1b0e1f4441e877d2a6a501c7998f371cea3b3c0f68cff05f104660108118849f02b405b824f0b4206dc010844d065e058c79d85270d663c2208cd169062502b63a8824f004202b408c82ef06260cbc12a42ef82c60c4a12acf3b0a4d046612a818704aa06040c280ad0ea214f412783f700420c4c17f84fd0e5e046212ac751049e0084189832f08a24962056c75100420c4c04994e50ea214f412783f7036e008c010832f02c60bbc12a862f08a203dc92c935701aa033c1f085070a5602b41a7811888a306dc12a81850d4a0a02226c7510893008418943879dee39d40708e9e869f15ac397839522620bfa17cc02100460cbc0b19581016e16840db80db030a120c0aecf391d9e0ac47894157907a0a8a056c02106260fdc36c80ac823318e425d8156815b18e431780210626058c197824f0126008cac0883d09961334056815d0232114424f80370d620f1a0aec163065e14f41fb86a30bbe19b41408513006e20aa056d1f1065e00841f080ad11d1054e27e94e505fd02de0118021089a02dc1af80b705f2030c0ae84470046008431f806b08da116c1a7815329622cba1a7c0090046218c56740b7889a0be405b800908de11641a7863f15a10d3e22c834e816f0574223824f0046008405b908901b60a04a63832f005e112418940b785f2030c0ae8387067252c405b4387870e1136232844d05f2030c004802308ce113c0358acf23e22982226c2f90012008c232846115850be627280210046057422686390c5e112423283f700462aec18982f90c991396010802302ba113431f8c710c9e116463791f1070d1136272844d2a651396233806a889b113427294b108de31ca272c31b0c7511360358c7129620c6a1ccc4e5156e030c52e43878c7e00842b380c317fd0be631e94fe82bb0be40ae846f089905760ae867105ed0ce6237846b16610be617c8021067205742238093070e065c011831306be2aec1eb80c307320b3a1c3c0230042191c1af42f986720be40ae86712525057619c838702ba163e352806a88af002454c444d889201aa0aec021089a1a0c2318457069e0572226c02306be19342268ace870f0ce431f80230c8e13a219cc66f06290c7e0118aef01862da218dc46f08b631ea18ac75105ef09540db415388b6054a144d323038d090e36f916082bb3bfc22b8c6e82a7008c59c8c7b0187054c3bf806b0ca2030c0ae831b1329054e06182d5106d030e2e68009063e2a8406187750b9a002418f8aa101861c1c396802306720a4c0db806b04860c643b8950b1532115ca91887d2336497c5338153271e2a6a0a9c02306720a4c1fb86f302a5090e004806b00460ce4149831f1542143c4a0415380d61c1c0048afb152a090c26b89bb10ea20e4a7f950b0ca62a6414482f68187008c19c8293001206dc1fb8aa31516030c1c391071aa20c5438c8f350abe2a6c36481530b1e1f5c035458f8be21c5426286fd0e0a1c24918858f11aa2a5c8ab88ac863f0c242e643158a1e0c7c18a483786720c4a419c10d004d20c600489f2905b1c1c96c44b78ac20b320dbc021096e06da415c71509460f1a3ebd15f0d121f5a25bc009096d06de0498bc0805700ac0db48239da239a406f8e8490431c8c21042c5858a2a4a40fcae10cb62b3a195c6e703110ca6249879a8193032419486930655206e38d90b8902f09bc3a1481580520a4a2e4c5c90af9204e00480291919203e0fe8f9680db1c14384865f0bb61d5a006c00d00d90c0e181806c869b0d340364349869201b200fc01f00d90486090806c885310a40364807a6f201b204fc09f00d91e363c6806c864b))) (q (ReplayFast.packedGroup 6 0x9248e681ad092a1e3420490c90126008402385a709fe13f424984bd09821e241b78a1f056a0bf46e58d9119be0dc40328d6703f225fc6bb8695051a06ac13c82951ba50dc62de8ceb0eee01ac13a86950642374a1b7c48f092a046a15fc4b50b7a34240c84297805a00c40c9848f239a06b424a878d08124324049802119aa347c03d829703461e24628806a852f13fc27e84fb09da34e468080e91a49064e0168031097e358404bc7e90e2900c60188735005a123c2d38493097e070437d9124806300b4023848f092a00c4049811e812b16bc49b403180621c4c018802d091e47340d684fb092a025404b86471b8a1e340c986eb2735025e018802d0b4e124c2478096812b00c4247802d0b4e124c04a8097857e1bea04ac2bf091e00b48e683bd081206b486487e306ed00c601885530496001c247802d239a06b424987230c6a33a49fb855d0bda16f404b90c8806300b425f8031091e00b48e6840909fa1ebc0108d91097e372c6e1869523fe0dc2018cd610e2900b664b80931b22325c0498daf0e121d2c2e684e3192e070401082bf005a12fc0188b650c4647fc5b54031872e00b464b80930b9a138c6d7861b00120cec6df8dbb0b160a5c3e9836f19ee00c404a826d1a1d0a5e14b90ad0c511d2e64b8093038217346d780210e122db40048a768e13083c14bccdf052e34ba2e6c4fd192e024c15f84ed0eae06b424985db0bc2154a271cc970126173400384e304ae372a2e6cc970126092c6e544e3835a00b464b82bf03821734049822b0fa612f42718709078e0f0c3ef86b325291c2686f880919be18a60728d0e8b9b12fc38a822b0fa6157404b83c105e7024c6c88d2119ed025e0498d9119ee359c66f8dcf012e07e417944e3992e024c6c8436f9aea33da1b0c237004d00b664b836109f613b401684210496138c23d847d0c62123c24a84bf0982046c15f81510b9a1c521b0c4fb09da00b421081ad09261c8c01084e308f612f422685e1078d00b6271847b08fa0f8c1cb81ad092a1e34384807b2b0e00840d08249000e094c12b848f092a05cc0e08dcb1b7e162c1b78897105e0d840168cde86df17fc01086291b220a341b78029051629aa384c2530042138c23d81a31a5d138e27d84ed0832095c20d415782ae138c73d46fd8332040c487866e8d8707747b346bf842e09fa1c8c46f08b62b3a017c44708d242d401740d98722036421f46bb94be2a22358c6b104c91ae652f8bc08cdf297c3c58bc08adb15b4310457987ee1ae21a7c579069d07a60cc81e88ca307ec467432987ee0ca2327c3f70f31004e0d880128adf0aa40f4456d8ade15b2326c0210f7912d60d784b4868b18bc1a2430386120c0a31dc1b30d7e15f2315c1fb0f5117ee32187788b9b08744c945bba8f616ea2bfc4c50bf510e627f84388adb15ac2b087a48a57008c487811d02064eca241c05305650e1e1c384831cc203bc74d448381d255d2073cdf91dee3a7c0728e0a81c7039c0e4848301c50d3e32e869a81c7038c6fd432381ce077c071834f1bf5039e073832289cb191c20e44bb805229aa25ac0a100ba009a259c68b05f9120e1a78ed103910f7e6ce8d9f0a0d0dde0918658869f3b444ef4231980a00a454941dd81ea243c01180ad1ede3aa40ee82311c2a083c3448f711d8a0d3c13b80e51d450d3e010821f051a00360068a6a846300841ef41dd921e0ddc0ab8ea901ea008401181dd041e0d3a0eec90f049a12d47548f73015a3dbc2c481dd1e8602b47b7848311261e8440087fd0afe0a3c751833b04e63daa0eec0ad1ede17fc2418893220a2004118800503b9120e0568f6f0bfe0084011862907c642b475180e5069d0f7e2268ec4837b16640de439b8c2615f21bbc0f5121e00840118ea901d60d3e762844d1c2903d607a8157121e0aac1588fcf0042008c0758f0b089a390207ac90f00420aac1588023055200f475480f5215a4164add834f1d5a236c09880e50312053c72041cba0be031207ac90f015a1e9c12684b50bfe3aa4101858d00420f8c0e583130e6a03d431541cb921e008c15882ab00420d3c1f180ad0f4e093425a85ff1d52080c2c682d506121b743c786830c52072c44b8003218a257a1a7c1a11e150b3e16782b1055636b2167cd5f055a352a0abc4e3097504b66dc82af1a9d03d644988971002431482d80030461009607a8fa3004903d6364802101ea1d3c3ba8157025a1934166856d170651e419f42cd8042285a096c02313ce2aec560812d157d055e011800901860b3c4f18347025a298a07ac71309ca03d40ab870f07a6125409781b702060ae418895c305ba054400e87750d0607b436480ad0126008c0108425099e1d3c18982d5059a09349c083e308ea1adc78490f906ee0d3c1b289911cb20e6c0cb8ae113f62b7a1bbced31d9a162c76081cb01363a62166c0ad0fe90ae668d8d2d055634a20abc0f509ca04bc08681512b86007404787130126094c2d2821702ae03743bf9363059a1aec21287f919dd055e3bf8539048e04bc24a80ad01264d8c35d84cf0ce21adc219827e81eb1394047871307ee008407a837707be070c013877f02ae0ae21efc08f015a0fdc01083de86ef0fdc04782530f1a08a403f93812b760ae207ac4e50e260ddc129822900fe03d21efc22904be01fc013877f04760c4a1bbc4e50e26) (q (ReplayFast.packedGroup 6 0x1dcc4fb800906122a4418e81f30efe01ac004828d12820d0c26f881d104a448c8ab94cd09561d7455141f38f060b7a09ec093032e1204190813c83bb1adc035416984e2205a0aec15d02b62c5a0aec41714ad055e0898832826f07cc724412d8b321e4a059c317219102c60808172812306dc01182ee809702cc010804b01260fdc0db87130e22024435486af0bde17743bf83130c4202c409692cb0afa0d24179803d04bd02c601080910efe17742f886a906260b9c3cf409182ae02c4048830908d102460ab80b1012217d438980b30042012c18982f70af20bac1768137098e130412f815d036e008c0d0824482bb06dc011913f03420c540ae4137820e04dc173842f0fe902c60ab80910bea1c4438980b30042012c1fb802302d20c4c67a878f05ce02c40ee925921f2133c249817883bb0c4c05885f503ba0c4c276824f06260bac17b809304be0c9c88d85250499093ea858626849b06dc011821f029e091618a848b02b9077617382ed05d617d404994e52b8a133c21b90f90c4e09ea0b4c1570612024c8aa415781221c4438980b30042012c12681570ea21d4c3a4877301260fdc0ab86190d3a06dc284812d099e17d42f18309048a120447081dd02d208e412f803d07060bcc1cd86770306023c1ca41dd836e17140ee82ab1f2206dc0ee82ab00d6008c54e8ea908de1a24256843108a1091619b824482af06dc09685090bea178c1fb802306261e3c17b8579084a459436e869d02ae067c0a7821f0c4e19941ee424d8e2602442f180210096024c011824d07d213c43a992cb06261e3c1a486dc849b1c4c05980210046055c0a4819e82af03d40db40918e2602cc01081b70126024422487530ee6055c07f83e917a2124414f82458bda0c842e281dd05563e320abc0b30e260244152844900421c4402581b70126008c0ab8245025a13e424d81a102a109160ab80b30e26024415284490e921d4c01080ad0096024c12281b70046068469f8d1b056234b2122c2a10ad617dc2b887110936150481393611dc2117c193825882af02cc3898091054a012c010871108921d4c3a48773049e01ac05681b70126008c29e848109f2144c2fb85411dc2126cab791f3204e4d841c8824502ae0a84193857109ca09640c089cd103e07445648177236e21c4161912314d229bc36d8a7882af02b41fb92cb0afa055c126951f20b1055e0db815701d63aa2152c1b701260a92289c1b7012615ac2dc82a10a1113e62ce811d092a150433c446981262712127cb7f0b6e1124049839b09fe13e40808bd1049e11a424885412ade060c22f449182620cda234c1b708d2052407a4469820213e427f8449036e024c0118541204e4d848f9845f02e61394240846911c2157c80f439b812645541fb81b70a124b2c096839a8123008401180910a850fa609a813117a1024638894ff0ee6008438887130166012c3b683e916fe058c04985b7084a054c04882f70dba097c081842f87ee008c3c690ad11d110961a482eb22c90fa63b6804b0ee60bdc38887130166024c29d83f7046a06aca8588e507d2124c055805a8167024c05992ec84b310741e284c307124daa059c4910166008401185f10f1e0c24ae540b3838608642488253048e024c98b802100960fdc21286a90b6e1dac3b687730bea0c4c176851329ca182414e861304b210d421780b3004e04cc3a18023033e14d2309c02309111826a72853b07ee19941518017020e4bca289c53b0c12041c1fb86130a2609ea309c023062a06846f146098126539426790f901c5109624880b10ee61122179c2f3084a0e0a248c0210126010caa984910626012c01187130e2217c43c783f70af21b1c0bc44918126010caa982192aa202b4123931700420fdc3a787530e921c4496587730bc617d434e86090a7a0e0c9548131099e109430990f9030609ea212c49107ba109408f4383aaa254441c1811c8c13024c98b825306120c8419b802303422d3218bc5f521a50b3e0048316825b0b3c09642ef833e03d617785c501ea3b5a18bc0c314a5012e01085e7036e165c2cd80930aca417475485950ac21c442f585e90c12012c30a8316825b04b46d446158a123aa40f78f9f10120906574957c809706dc75486090a12024c6a78f7d00c23e7c18b804b280226c412083ef00d60e5434486951efe09647a446098a12171416781dd0abe0184155800919e63d3a2f6c337064205a22e6c66f00d507d60498163065e07d400982fa87230e44004831a8b8b0ac415686c281630b9c41640ab8156028412f40af815e02c22c5c5cf139104f609e8b048abb2da40048a7287270fdc36f86ed10360e4c2be40d181a2427c07944e39fa20ab47e54263a106098a25dc1ad03620972232c79121c6009a1bbc46b08ca11645598ab521362ada1b8c7910de90dbe3a2873285fb19c406d844285e713bc7af42bf858219ba14bc4bb16d10a5631b957883f32cb42e28b24834f40f40d39032832738c44078fd080cb1854304825c8063014c013402d806200b4032848f239a101c67482f3219101960168021091e473427f84fd09f613b40c98409052e4fdc0fc8065034634e466680f11a4901960fc802d091e0a5c9fb8193049247340d684950f1a008402385a709fe13040a881a1057e125425e84c10a2601920fcc02d091e0a5c9fb80310326) (ReplayFast.packedGroup 6 0xcec80c40918046012407e865302563f1400d809b014206947d785b503de087481e80910df240cc2c2879721d107be01181a51f5e026c0298fe702563f14301801b009200e43298939125a0e5c1de903d012240cc2c2862a834b008c02481ad0256006c04d803100a6372c6e68217128a15ea04dc02302563f1402480391fce03f475a809b295a3ebc10b8e1112a60e5c1de903d206616146f2888b10020d8a095c023034a04ac7d741a5804601241248e931fce03841348eb48257008c02482491d263f9c09580e11d6904ae0118049025644143fb8fe7203200e407e865300a609b4816833b051e024410e8ce48257008c7f385b5025503f60118fe701fa393c80c821103ee40f44048fae81fb008c7f3820f203102260248039245606b4018810b220501260118f870092022407e81a51c9e014c132802303da24b481e820b2031069601182051fcd03f6011808900923e1c7f3826501fa3ebc2da95cd206606943ec91050257403480c40fd80460124134825c814b111c368408980463e1c80c808904063f9a044c023203207bc3ec825d00460224727803700920294029826905663ebc07e8103201244543f3812b0846155a0f7c023009240647c39105037209a43aa8fae8373008c12e412b804606e47c340a58046014c1ab83f7006e040c1598031025502260118fe70046014607890368093008c75a8fe700920394727404980463e1c7f3805100ae3ebc0f7804916e61f9c3ed81f902a60974052824280a3008c0fc805102a600d47f38f870d6a40f41228089029e3c8a122c023040e161c1cb83bd1bca175481941f980463f9c0fc8eb480a3008c7f38eb500a207e6074903680a3008c0a9803504ba029425d844700a2015c01380210046099c83c8f230da20682028c02303f207b40a98eb51f0e3ebc0288b730fce1f6c0118447034a40cc20483bd0da2122a0fcc02302a609740528fe71d6a3e1c0fc8faf00a207bc5b987e70fb6090e0d286f9206507e60118153006a097405284bb1b96373402b91f5128a009a0f9c39705b907562cb863a838f008c79141bb835e4514494834a80eb12fc03a41b78046370a0c8c0231e410566011890f057d054e0118264827b008c00d41238ffe5282089c5810bfe08442d787eb10de0dfa018c035014200c207bc1311ae2064206cc47307ae148486488bf26b2106a061c56b0aca197c3d740b79fc646b47f440ad8bd616a204ec321102a238204cc0991ca641241d0904c8133026472883a3209502661cf81ba8127024c34a829a812740d43498fe281233f9c81e868d208501868e68bbd21a5017e53b802916f1012e34886971fcd0096047815680470084011805f00c2067c048805f004a040c4d440258096026403080248097024412380990122012c2d081c50126026403083f7036e079c04e80b7015a0c84472862d167d02de03088eb066d024e04882530132071402582170086017c0499511016e09cc29a40b7813215e417f40ad9e0a3cb41568f0e8097026404881c50b420274035825300c20fdc3ba804b0d5a339c965872f06420cdc0ac8e7301de3ca2025c091048e09fc2d08099038a0274035827d00be024c030804b066e180446d864f068a037204ec13d07ee012c0118683124a23943c740918132018402f8025036e024c048915501e90266049809d2192026204ec05f00c20274011819f00964ac204cc13d089208d402f8061013a008c0cf804b015a026412992b08133008c05b805f00c2067c0258098816f017c2b981b6813302dc7774091815a024c048911b013102de78a8f171cde3b9444d8f10813b0c7c17c832d01860d544ff4075897a124c2e4406180be04f402580610892058c0498481004603dc11a832f099a04d438a86c9280e0bfc38b80750a6613643dc8aa080c3017c01181a300c10266175825e80c302643128060813304f42244061804604f43c780930096018409a84490e0e1c54a0382350db90186011813d00be03dc224405f827a024c1fb804b036e008c05b80090892018429e813110261204014919106664a4406580d900d620b44d1865306be017c6418d27013212a4269885118d202740a793a6813b31ec18d842a80bf1c1c24790b9022602741c5805f0486075206cc061012602dc3ba8480813b1daca184061827a02dc056844901260fdc025802300c21e3c0cb8123073214e406c809d2416123c0a9856681b3024c0cb844907ee05549918fa901b20b2a0a9c52502262c443358475297a181c282868b0c0a4d4a06cc00917fe044c335847507ae036434541238126065c056800907ee054c582920b17fe0a1409141538126065c04e8eb7051102760498197001206dc19f824503f1018605b80230012301402580b7027a1c1c0f9800901261dd4035877b004611240db851100c24a74a858c0080c311bc383853b03420fdc19f832d13464e3c2b381c70a4a123c04e950d0e1a149c03095bd1dbd048e004873b17f902de54982cf0a6604f422483f70db204f42248163026214f402581b70126008c8b4956d065e08d406a8153089a02dc9b2820114ee4e3c53840b7846a0fdc1148123293e071405b41f9836e2c7c0fc846b100a4ee2122cb2503f21b54463915710c22d8424c845906ba11e459141f3804a1c5209ec1f3048a0c243c18773027909163c18a9303e7))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c140832f02ea012a0d0c63b0695012e1fb90130096105ca03887f069505d601081a0825300841fb809b046a06e41f686a50c721abc0c2805f0f121dfc3378d95215a09fc14082d1065e012c0cf87152a1e05247d18357099d026e04d87750cde03de0108337053d026e0ba805f0252026c0a9803d084d026e01087750f12120435986af040e0614245826d04d2060407b892914d629e404d82ed063a0b7a176c02112661572103c6b3040e42b40f1420780421e24226412980be05d412c82f702520bb412886af0d4a08640c882fd040e000a176c13125e241640a9417580be1e240ba81a38042068a0bac12911b64162094c2f704b2054c13d86af0d4a064417e8587040e4fd49cc910880bf00843c4866f07c618fc0a981b9046a15bc02f81a30322096417b8207023a446c24b80f505da0d94251833880bf19bc31f8153018206e411a856f025204bc24a80170efe1e243ba866f072612040af858b00be0f4c13380f680bf14f49b2802111c205d425f89290d92017c53c90f30e550e4e010877f0f1206840c8825905ee081c7ce80210eea19bc1e98267053f0c8421541298cde18fc0a981b9046a08e41fb878d053e04a40f283d2853f00840999421053e0fa41c981728adf1c4c25f436380422a4a001c5872212222c44688010fb60d8c001921c8adb08dc0c24565844209ac0dc455f865e08d42b6850c8aaf008455a802906bd150e0108bfe8a83379c2124293826642f2061c0210525008e01180c2816f008c05b40938046024a271c02309c512ee01184ba8a67008c37e41938046064a131c02304c5019601180648a27008c35841e38046078a0f4c02303d112ce01184b28a1b008c3f9450980461eea036c02300d9007e011801e89f3008c3ea44e180461eba26fc0230a19136601185a2898f008c2c843f380460fca1a6c0230699130601191b4897f008c2b7412180460482256c023100d12ae0119576884f008c213434180460d0224cc02309c11246011896e8917008c4df42138046084a106c023041911e6011881888d3008c4a3445f804647e2228c0230b7511260118736886f008c3f6443580461f92218c02321d910be01187e28857008c7d2442580463aea211c023201d105e01191788253008c09443e98046243a1eec02319a10e6e01190ea8733008c3074395804627721c8c0232afd0e3e011947a83c3008c0f0438380462e8a1abc0230c990d5601193aa8697008c2fe434980463a421a2c0231b8d0d0e0118fac867f008c8154333804640c2196c0231fc10c7e0118f1c8637008c7d5431780461d5a18ac02320710c4e0118fe88613008c82342ff804640fa17ec0231e490bee011900a85f3008c7c042f780463b2217ac0231c310bce0118f7485df008c80342ed80463c0a175c0231b210b9e0118fde85bf008c81442dd8046401216bc0231a610b3e01182fa8597008c72642bf80463f92158c02320810aae0119016854b008c7f5429b8046407214bc0231f2d0a560118f5a851f008c7f1428980463a3a142c0231be509ee0118e7084cb008c76e425d80463e8212dc0231c4909660118ef084a7008c703424f80464052126c0231d01091e0118e30848b008c759424380460bd210cc0231dcd07e60118fc283df008c75741dd80463a720edc0231fa1071e0118e8a834f008c72141a5819207720c2c02304b504d601190348257008c0b1832f05f503f6097802681f3008c78f40e98046096c207825c81af0e3c07c40a5914a2a4204dcb5d001229a2048c0231e1902260118d2e80a300a46b48654809b035c33294dc8097008c2e940498046191c12e401b804625d2000c0231fce000475a80e51c9e3c8c026800d80421132000c0230092410c138802300960124821804d0d5a4e0c00d8409206609dc7d780a11fce09e421a8489072e0f8c01084bb00a240f40d3858503f6393c0008031283e0a3409a815f27225604042800c80a3008c025804920860134356938307fa103421a84890042372c6e685b7076a3c8c0d08181030a4244859404d814a012e011804d0092410c7f3903701de3a4c0748eb501e2393c7918279006a50141f1914f0516012c236903d00a20604714927711fe0efc10e903313223e1a028c0230f120284a0f8271117e09741df891a809b008c02490431fce40dc0748eb501e2393c7918279205a00840d181a120320cec026806b0d5240f41088297010a43e417e8294809b036c1c840498046013481b80491d2603bc7f340498046013481b8fe7009203a475a4049804601247f382491f8a180c02690370d1e03f432980511c9e022481e86b70b5a024410b8faf0f2e1fac44588810cc611542ec4091804225fa044c049043a0222028c0231fce0144026c02300923f9c0488e4f01d603947498eb5009a026c7d7821904e6406481e902d067607041248c991f8a1fec3fb8603111e20042c1822f208a0b54aa782d68137008c0488e4f1fce039475a81c70136008422386cb1af1026e0118fe70122393c0ed8653009203ac0958e92809b008c0488e4f1fce03ac74980490ca6026c026812b849209f2026c12b004602447278fe701ca3ad41368fc5038e061c04d8faf29021f9c86e802101fa0a3467e804d05aa1d6419b409b813604ae0e38021088e03f4365800c8137008c0488e4f1fce039475a8273205a) (ReplayFast.packedGroup 6 0xa8c18b806d0bc217ea151d0d5073a169c0d682a2873b06b42d391cd008e3884374806d0e290ace09e82b30a690df611a954e86670df4199803b084d0df63df90230c860df2199d0230b4e4734199837d8c661ba432743338076169c71091cd20461ba418b87250c9d0a5614a82f709fe13f46cb8d9b073a0f7a17cc74713110b7e27d802d08310a9e1e582f7054e0b7c1d08e3685bf0e741d18e34854f0f2c15382f685bb56cc19b42af8efe1744035418384d2160a0bfc17f03050a9e7f98e39073e3fc2151c5e10cbd0a5e1798582830706040c1861c84bb06b40d88048845f11ac230835e845b2a8400482de844b421c17b41ff88ee0bda0f5c3352ada0e6c138882c82db0ccc17c82af05b9000e11c8002828b14fc27440ab897600d410e83c124ee054c0dc80ab006214b468f8239046a09b40a2877d283e10ccab2810b215a44fc1f786c10d39051601a83c1029e49da090c25d03fe0a5c15f408588ae1712019d3550e2900be0e68639037100ae0d6859b0bba1b3a003c38f0241000e0dc860b030a00bc258901300061b0c01e86b90236480c0ca95b4800706142588225202606e40178065000609f414080a10d764f1406e84b5282a1ddc17b81b90c5e01ac23681b909ce182c2b88449064205b2001c185096200bc0dc8007000600ac0a7819a800712c40328007030a15a411281b90d7609fc0f58809270200bc317860b0006066c04282f700d611b42a785370a9a417c6ed8d9b0d1a3782001c2a90962019400381850ad208940dc86bb04fe07ac40480670632404c017862f0ae2182c2b1861b045e0a9c16a833100d61b0c674800306fa4c741518009006617242ec81450ba500ce1a3865b1dd63cf47988ea11daa161c019822c868f00241a385af10ae17f2151ca9915462044216828d0b41000e0c281ed2702021415b81b9030a18bc03582f708da182c29b80650aa6417c2a58ef71e6e3ccc77480031d9d001e00381b9030a00bc258802b030a06e4305802f09621b0c809857509ce1ae408d81510c0a152c073422f8372061401784b1044a182c2ba8777066e00f4259402ba02615d42b885690eca182c151802b0a6e404c07a817309421372015c62b0b9a297c2d689a30bd9001e01780070eee0cda003c1850372182c01784b10d86404c31785370c1a01942fc82d502e600f482c920305521b2c82f84bd000e363411787f1218a153c01546cb8a9a00ba363c46708b63062361c5370a3e1372258c635037100be0dc8635030a42b40dc81850c5e15d42b885690eca13a43058065167e0cd40ba82250c1a09fc660802f03d6039c7678ef71e6e3ba40f6880900063cca015cd9305ee324c0ef84b100e600aa35dc63528091ae62b885750ad2028439190588d6308e40dc46a5845208341a9469594a600242ce46938e26066220bc221082d026604c85728a17142c91c424d849a000209fc267027d1a462be862d0dbe4b2a1d0cfef07423fca0e3c1db038e03ac0d346238c46159a344d12f09d10f1e1e382f68b7716ec0048ace8d0f1ad4035447d80120b32196c46d051d0c7e32f8529062d0c6e223854f02820c4e075827a851311f417b42858e420c5a126c31b06261a4c17f422784a606441d0831e81e3091c19682be81df089c1a940ed81de03c414780ed049903c607880eb051103be12381df01de0a1206fce331d06037c75346798d6613a2248c26d03090bd659f84e885e709a429a4295897a123c67483c2841f1c1c2744209851e0724107824e840b081434a86870625081614786890629080e1028203048e082414a4203841e080c17a4205834e0bcc10281da8687083c048429789220d0a0ffc21103fe0a5a12ec2ab03b607ec12e4345868a1a4c175432d87420cb218dc6890d0a0afa12dc25b06360e841a1466f93921e72332c55b00c10d9638b83648cc7054c94d818480fb01f417b438987120bda32ac0b50ce5193613881848b9317240048a5c8bab2b5400485d48c7706542a841bb84e204f2010c02103750276010809c8c6f008435c415d804205721bbc02106ed18ae01086ba8acf00842b342c580420b122bbc0210aed18a6010890c86bf00841af434780420d1a0e8c02103a10c8601083208c4f008445b462580422382311c02111ad18660108d7887bb00841ee461580424fe2309c02119f1183e0108cf4833f00840cf419b8042066a304c0211815180e01089588bff00844aa45fd804231da2fbc02118dd17b60108bd68bb3008463c45d5804232022e9c021146517260108b228b8b008460045bb804231ea2dac021146116be0108a368b5b00845ee45a380422f022d0c02114ad16760108b048b2300844fc433780420cda2c2c0211809160e43d822306a515ee086852502ae1e348664579897610541f9402d891e00b4869457387960bda2b7c08505ed15765de82f6897f05542889062892f1bdc685448188da11361eb92d705ed105e494835287db17440c843d38a9e077a1c9c83b104d0d9630d83168463008411840a5804202921abc28d051d0ce6311800085ef29b417b431d8e46260a17bc02117f90bb60e0822885bf0084604429f8a9e094a103c247059607ec12d4035806a00e40a941298e0a1c3c15381588137008455b845b1579012e02f87890cde0fdc04d8235030a06e435786390d4a04a46699405006a)) (q (ReplayFast.packedGroup 6 0x158c116815d03ee11f406985cb0ba20d4c0e086a5006e154a069c14508da0e0426d8071075620d406992970f2a02921f2c777005107de004843d03ed0b4e03d802683ef00a40ca87ab086d05eea3885a7084d05e611a80a482bb453c014404380e60f4a014c02902f608b4021800902b900a600480290b0905762d1938f0b0904660fe87148053010c22c835d09a205ec11687b1014a39643648029023207dc0ba815d0ade10da0aec3f709e64ab41e3869b08660f040bc84e8823317dc014804309a605ec1168d2702ba0024235817501f20d0c1a983e50be2064412c80910d661ab4169800105fa202c2c0811887cb17dc0fb802902ea0d0c1a983f7011e11ac07c89b708be042c0e083e50f1a15b222fc0090086134c0bd822d1a4e168a1f2c1f702160f92222c08f004d0f960fb8111004d08c6098924682f71dcc0bd4197801210f20bdc5f7032e1bac0bd831107a20f920bdc0430bee065c1fb86eb094e21040bd86330c86176c32792c5079505ee0cb85f7008641a443891230a2e1dfc035846304620554375884f1936002422f833d0f6e0c6497a817b27da12e406586090ec216843298085088a4b141c444a78bee0f9605281450086145c984823081731bac01184e10dc61c940e680b90c9d0cf62778501062d09be13781b8832f065c02190691cb221cc36487dd067a02941e8831107ca055411843e59762010a183c74d027907de0ae82e483e304cc25a4043808617da02ec1f706a5010e004805d008505ae004928a80bb002494583070eea1dfc116816b17721dfc116871d02b60b5428880290a5e00243e087dd0f9621cc464943d0a8e5344253845307ca07c4311805c860f01ac183833c82df00242bb4043814a010c945416b808602943d884d706ce44dc6f3415d827617dc014819f086e17dc5c188730fba00a4288800902d605740b7416b8bee04ec5c188730fba010c0b58655023917de004858489ef0cbc0b1870b0efa132c27b45f58b82248a2f9c46b0b7517be1c582f6836f11b40db439980820e622f6c40706f117a6134813c8627096418982528bbf009c9c880dc81eb040c07a45d9837210540c244ab871a26c417b443786a60d0e12c834304b222ec0fbc25303da07dc2ec85af0d5e1aa409e843711fe09fa21bc5af03ee07b43578437027a12ec35485d904fe042c01841f78bbe07dc2ec84aa83ef17642f48d1d1a4a07dc69545e98b5e07b401c93170b36184c2f485ed0bde15140a585b88bdf16bc1248039262e184c2f485ed0216120c35a83868bdb16bc0f690e5011917a62d793170c26092401c859b07460e1c24180ff0b5e07b4219849a8bcb26c404645df8bbe09622f0c6b3070d16be2d782588bb309642ec85df8686094a2ecc8090b5f064410880908b5b1acc03545a18cb64a922c5c6df094620822c3c43300d512c61e584b08aeb0a2431f86b68ad318fc4c4456787860ccc17b4563873a1542104c3d70411155e1eb83892492066a2a9c593187a070402b84168a97147c0338071073a0d9c8ac87130ae5033631e80cc8a5b0e2c267452b80ae022a293c07308da0f4a285c36727fd137e4d884cf01160eca26ec65308991366338806a897f18fc03544b5871a133a259c1cd06d216a2258c38b078512861c4844289131b9c013838d256911fe1c482f688f70bdc48583c484130e2421f418b8986062a101c209040511de700857282d306c40b4447187ee1e6a026c01900991186154852a8017002c26c445989a2142a18fc647063d0dbe35e836e869f1c141a7412b871e137a009c01302550e563238394808700a402142df89da0b7a010c1ad0041003e007858a872f191c6e2408b872e022a1e4c39709110dd61cb837486f70e5c1bd42f787920bda1e1c3c305ed0f161e282f688af11c417b43bb87760bda1dec3bd05ed0d9e1b382f686d70dac17b43b7876e0bda1d9c3b305ed0ec61d882f6875f0ebc17b44498be60bda219c5ef05ed020e04182f6885b179417b43df8bbe0bda1b6c36d05ed0da61b482f68797178417b43b987720bda1e0c5e905ed0ed61da82f6877f0efc17b43a387820bda03dc07b05ed020604082f6871b0e3417b438b87160bda1acc3f70af90c46515854285cb278416642d98ba600244f5418d906216ba0a2c9f70c1104fe2ff800911ed041e301800911f5034e22d818c819b06bc09f409f8012150a021c0cd028a0e8c4758155045a144400480430632017616c8608808714fc0ba80cd074601ac28880090796194c02182e508b2151c43883590a8618fc11a87d1027a2dd414040438796194c1c7806b046a12b43e8828101a6017429c848f0c82012c0218791020e0a74188809f26c90f2e035876305ca19c417e42e5801217120a2c2e1019b00241d180cd27fe1ba41e882a30a86118cab080b5100503361d180cd0d060512066c72d06621dcc383838f167e08b4a8585270ca60b9406691610e760bda066c53f001212942fb80cd097d0e8e29f82308743042c0134261897a4dba0fec5f505ed07c600485570acd04de13081371c3e07f47bf413783e204da1cfc47f05ed08c600482310d290a16294864705090e7623d82f681bf037c1ce80e501d6399a1cecdf501c237fa15ac65f0bb60c5a049c09300010a8e8e686e9073a011c151927921910a8e02385a71c420e7486a81ad056a) (q (ReplayFast.packedGroup 6 0x10841eb877f0f020f22087c3f900da092408780d70a52128c0f990e7023a0e741de80ff02021d14283853d02ea0542079c923099d035e03680d701e6092486484f881e7002402183e90c55035e00483f70046010c31583e901e61382069c1a3062501b629483f70092034c0a6802309c21c940b781c50f021dfc1fb82b5079201b434e80d682df14a43238049029a0cf44ae80d32aa60d4c15782bf05160b820a6c647086a01242d2814d01a6070c1bd85290c8e0fdc3a287810efe0f241eb8421210a1e3424a80b1234905ae00481a3058a02420aac1a30121053632386e925ca102409e40d38a16034a0a1c38b085a0f1a069c289073a012402185290c8e0fdc069872707a20c0c218850302ca257401390f1071a01f409e8409078e00a41ee40d38ee6034a09dc0ff023d034e024839d08ae0a2406987e9027614a432383f707ba050c32c951f060e10240b9811d192e04042b7818b078d050e024839d08ae0a2406987e9027614a432383dd071604f420483c70ade047209dc7250e420dba069c0490c8e0fdc011828509c20cf439280d301e71c941fb81c50f35034e29486470092257403581d72aa61584340824c8087034c021864701e5049e0ba8534821f14a432384fb005a1082069c0430e8a1e0408780d3227e1254a03410f8212501a079c37d0279034e29e817505ad010e1fb8042809f01cc15782ca8087008c1e882a080530cc4256400980122d04014402181020b4a004c043009e00a400485210ac6066c3c4806b073a14dc1f2802103fa1c4c38883cb07820d4c1fb828b01a608d434d86cf0c4218c439183d9085e000c20c860505be027e1d884ce8043010c0278029001214842b1819b07ca0e7429b8021013e0d4c07982350c62045c08784bd078600b42ec41178996053417b410f8216027c08789290402073403d868b0f1a009c2bf83db09be106a087d36505a201ec17b40f3805200243c4806b009e010c29085630336027c1a9828b01a5002601487890011027e2b782ec8013027c1a9806b06860024014844706a60a2c0924009813e0d4c1a18009029e027c004804f022a043c1c480f3008a0f12087c06b06a61b1c101409f8012013c2b781c103fa1a92004c04f013e010c0148009033616442da816b1d6e174a069c321066e0b9a05dc71b03e1013e014804f01761bc468540d1818e30f205dc029009e010c08a819b0ab6045c05d81c10682043a05dc35300e6013c0218115033605ba027c0d3005203440148009009e4a2c3c480290eee002404f81970c120b940aa806b06a2171c04280a50466042c339878d261e0c42027c127009e02ec188404f80521e2402740bb86a601cc0aa80290f121484035846d06a2021423992eb0175049e28c80288177077c04580c10285027e069813b013e02ec28d8155024e4274713413b813e02ec28d83e3008604ec0cd8029001205ac2e287770f02113c1e7822d01f20e7c035834714161c641ad884682d71e240ff806b08ce03e204fc0430276066c014800902d6027ca2185c50ab2034a0b7c59304a505ae02180290276066c2ae831082bb0814000415b866202920a1c3d723f6191420d803b06f503ce1c4847a81b70ce418840d380861a52068c7810459010e021831102ba034401480d301b608b45e980a502d61434398832f05c60e3c15b8d0b06da193c1e5862081b7057406984670052036c1ae849701a205aa06dc0bb0a3600a400487ad014a056c3e687c710920fac1f881430b890346021831108b202ec0ae84670a2e123401480d3008600240b780a502b62f4c07980d1045a1f043e386c90a462124454817b0b8a036c0ff83890ace110c21f85cb0ca652e419e417b879e0f9c1b283f482df05743d689a30459050e1e680db0449034e069804302d606a418840d381a61b2402180291a16045c087c0290a3e05ec1bc40d38086057406980a500521e040ad822d0c4e1c740878741118e1f243e68310821f1a0c0b740d38086057434180290a6e058c087851f028624ec3e780d282871c9c37b834d1a16045c1bc410f83ee0b8c14c81e101a70574236804303ee1a0c01483530b2601cc0ef84850a9e4662021c1f702ba034c0a1846d008607dc213822d0456340c052810f03ea3e8c171c32f095908ae0ae80290eee050c2368427045a147406981f700121b241a780a50c2a056c5dc80430f821f2c0e0880d11920b0439f82910c360b8c11581b8869f05740fb80d302861b24236810f008607d60e0819903c351bc339404380520d4c2c98042821f00a42908537091e045c22e810f02c60cbc0fa8235071e1c7c280857f09ed050e014846308fa0e740fb853702d607841ae8369069e058c197850d09320e3c39786210e360f2c0a1434f80120d3c3e2885d0cae0b321a7c82901490786213822d00521ddc231847d02d6123400481e1014a18540ad91b9005214841ce851d00121f043e588c90e7e186c45f84190b8a0f34298845283c3058c014839d096214840f086350c8a0d3c197845083c30c3c20c81e107b21b3c1e084b288fb0d9c68544638d9200a41ce8427045a07dc29b86ef0dc21c3c3898d03014a050e0b1832f0a1a114427e84b1071612ac1b5814308bf021c17b445983ee11f2213c78100510eae37390790c3a01f424440d380521e04014902f08e602141f280290a42) (ReplayFast.packedGroup 6 0x1e2429b81ad0af601ac0168093025b1c44093d12903c503e601985a7008e0dec01190c9080e102425181ad021a153c012808f0566087409e823f0c9d02f614681d08067008c864804724f200cc01190c90b4e011c1bc856f03a61c5405e84c90a9e0bda019c0232192169c023837900c207f401981d30d1100ce01190c90b4e011c1bc81fd0ade0184116863703da1a0c0e980330c9e1c542fc862f09920bdc35681d10002074c07c86d309c61b3409381a7038e039485681ee824f0ab409f810705f605f417740f981f20a94158830906760c1487980c281f3074c14d40bd8ade07f495681d30e29018602182a2800b008c2d38047219207b41ae8067043a085c2b7837907c603e42238407081200149f784d710ea20e403083a7070a0964000865104c900162c282590002024413d826503220a34328858106fe001405e40f98ade087407c846d00da01ac31f94108047008c8e68115024e070404b4127804607043c4806b024e199c1a9822b03a1049e23383108177067c1a14023804602ec3c4806b03a207041a9828b26ea0b9205dc1c1086e008c0d1409f813e1c5204bc29f06a5008e0e08613008e169c01681ad030e008c09d83bd00f6053c085814b01761e3426f83db083e18d438d4061875212a41d640238382008c030813b073a0bdc264809680c31e24309802d022a01840a485b90e2204b202ec769066d008e0e087e9024e1414280813b0046061c02e81ad02c21334099812f0f1a169c0d6816705f20eec38a416789d21c541e5862c82c300b40b0819707621a220b0c1ad0171049e01181c1035a049c204810b04761e32093c13b0046061c02381c10c2600b409381f10fd2138410741278c2606b4085802707b6141c0548161024d04ee2d38047055d008e2d38047055e008c023863f0c2600b40d6828902ce1aa409d82f7027a132c1c6897b02a205fc0ba4023808e169c08a837b02ce18fc1448989049201740d687670d5218440de85ef06de008c19241bd808e18fc2d3805d0c2600b40d686110ece1ccc08581150d820dec14481f10f1a262209dc2490275061e20284130822149409e80ed27ee0694138848a82cf10cc2ba40bb82160ad202ec05d035a011c085802d0c2608940b380270382169c0c382b7037a08f4162825301750b160d68047004e169c309802d05410ade08582b5035a011c0138409029e08ee309802d04a607c41c6871105ed06f60c381c106a601740d68047021600b4309822502ce009c2d3813d0c6a101c0de80e30e3644a20dec06b0516184c01081bd08da17447f9416782ce02fc11d87ff0279061e02e810b0c7e061c15a80bf047604f215ac5a7008e06b4013813302a20084157c11506f5061e3c480470c7e017408585a7044a184c01681ad02ea058c4bd813d047a08ec0138187080a511a0c3c613035a061c150c71b1361061e150818701c50a860b18554853f068c1a1425380d60d4c0cec28b00e6091a02ec225038201741a9850d0336094c03782e480bb07042c98067044a0174035850d033a0a660cd855c833b06741a9828b04b101763c4850d033a0172131c71b099d08ae16482e4844b169c0d68621044a0e2c0e08613008e00b411582630c7e0f7c2b481a50b7e12ac17b808702161e32131c22b0b4e06b431082250716141427881c10c26011c01682630aba15fc1e584ab099e045c22f428588de116c2dd42638e4e1cb4274422b844a1c9c3968289073a13a2112c5050382011c2d381ad06f60d4c112822b0f1219ac039806d0392102408a80d28457169c023837b044a0704393872d0de213a41a9806b00e611b414f8660844b07042d3804706f604542c9421384da481204dc6c10c2d0026004809a840b00241bb420380120b12100c0090c4902f600480bc83ef00246c741f580122a6a0f0c00915ad075e00489ec83a300241b14135816e04d434683148353121c021820e832f4244274416f81da084c0bd8487008605bc274876704e2095409e416f81da121c021806b02de0934383867882f71acc2f480ee82df0fdc24383c9008613a459f92ff0e520ebc1c5831c829b07140a941438b36144a09dc27101c5043e0ae806a81af05d407c406d88aa17ca021c77f008501260d180f880870024024862b0a52191c1fb804300461384131872508e207141f4404380da0304aa8804900861dcc29486470dd21d143878713023a02c409d91a501ae106427a84cf0316069206bc40103e6141c2b784c305ed01b6021864707ee0e5427283971dc20474842804509f613d41ec833d004e196438781f3025e14b2024c0090c56010c3c087730a52191c1fb835300da0e5427282f923f63b8484290c9008a0f7401380490206050c000406d801218ac02185290c8e01b42708263061e43241f4406d80120304aa883530c561dcc29486470dd21d14389939b064e02c40008049234a050a021c0d7021e1dfc3f48009021e0d4c31580d700da010c3b9806b0516191c38980010286115c15782be8287050c1c1826b1251050e004806b03a21a1416182aa821f1dfc06b86e9021e14a43a287130f0204740a180c10162554411491a527a9050e3238152821f01b412485290c8e043c21083d702861dfc3c083c90ade05aa0a1c64700da0924294810f08420f6406b83f7029a050c32c414d8c8e01b41248529021e)))) (q (q (ReplayFast.packedGroup 6 0x9b40538379066615bc331819b0bc1029e0028071030a08d411b83f302a6005c01680032aca0cdc247853b0c7a26c43ff86410ef501c600b802d000a000c02e85d9082a100411a826d034a11041b385790076123c19b853b0c7a26c43c68c3d025e16e4079405d807650149e0827e803b005c0168005000606bc06680db019e099c09681850bb2123c1bc805d19a60ecc1a9856f0336031400e871b027201c202ec005002e036c06780cd06a609cc00b800501b6099c00181e703ca005c01680050bb20de4250812d091e06140d780df0146029c07385370a3e5144351805c81cf05d407340df805a06bc2be85d906f2128409681850372009c1f080df12ce130c07c829d01dd03e619b80f902121a4207cc62d21561dd432440df8bb249e206dc041007603460c282690645033e06680d1035e005c016800500060d4c0f381e50afa124c07c80cf01b608dc11a802701fe040406f897b0a6e131426181171a65037e85f842b0c8218da06dc5d927860a02067c005000606bc0f3857d092607940a98185046e08d4ab280cf085618da067c6130c82048a066c0d1035e005c016800500060d4c0f3857d019e099c0dc85d9019a1af406d40cd84e6099c0c28041005a17641bc84a1025a06bc0f3857d092614f424f80cc81b706bc0f3857d0cbe1b140ac8648819f001406780db024a010401d80de824b0794002813503e6049a06dc0cf03ce005c0168005000606bc2be80f90a1a036c092803b110d04960028017005a000c0d781e70afa03e406d80cf03ca049409381350082037e0c2826901bd04d60d7877d02fe04d2067c0cf046e0a0209ac1af0e8609a40628184824f06bc00285d906d608dc13483aa824b143400b802d000a01144438379046e176207cc0050d8a1af406dc16d058218da068c1af002e00b40028003063203441a981e7015e0804310850c81a303440f3835281a30c640d78017005a0014001857d015e0d4c0f28321046a090c310829d07320612057c63d081500b62cf85990349005e01680af0f02005c057839f073a00142cf85370cc6010467480c50146147c49d40cd808203140519450815f005c1dd83bd000a03440c1800501a208e400b83bb077a02bc11180db019a167c01640cd8362033206dc0d1002e0ef41dd8005015e088c1338235005a027412880de81a3005c1dd83bd000a034407c8127090e14e433e80af277a06e40c2812d0b3e036c020848f1c420492057c0af06a504b60dc8ce90309049e35381b881f300140688017075e06e40c2804101f2031484986b3090d03e600280f8824b197c0e540f9ab9a061206dc59f1a2d0346203840904bd02be0028017077a0eec106407185ae133a023c2f30309005e0028341008e005c4db83750c7200b2023c017008e05d4002807100820dcc4db891103b2054c2848678808f0014057804700820612023c047037102be0028071008200ec0578513052d02be00b8005068226da038c047005b00141a0802c80c300140a940478b3e17b200bc781002e453a016c153037201049e0402384d6160a00bc22d002e1a0c06d80050b3e0de40208662802f0d04002c35d035a169c0238005015e005c223802306f20dec20384090f1211cc035802d051a10bc18d871b01a2091a016c1ad059a171426d807107020e9c41a8c9b109e23342ce842f027a00b461e871b018d00b623c83d30b9d008e00b8447015e008c030839d073e07fc8e6877700d608b4016828d028100b63048543113a171200bc5a7015e14dc002802300c2432401686650a9a066c093812d2766057c3c4806b002e0d9c0fe80f8802f02bc3c4806b000a008c093812d2766005c33280470b4e0de461e846d0392152c092412d824e02bc3328005008e1e24389870f00d604b4236812500e203440e44125859a0a34092412d80d6049c0578665000a066c2a685a7008e14dc0118061005a06b41b384ab02fe03e687b80f8824f0014011811c81f3080c6b740ef8d160d2a05bc135016e1a5c34782fe8193095c04940af80460014101800502a9026e2a780ef04ee11a2019c4cf0a0e0bc43b7809a800b008c01980c901f202bc093812d015e008c06480050b860542096c3f9080a01840168175026207cc87383af0202065a093c0af006603e40f98288816705d429e817f0a0d02be01190c9006603e420485a7015e17c4217864e815f008c864803301f20fe42028409080e0324030802d035a1a240599317027a13a4307877b015e141c012811982ea060423c40f981f2008c86481270ade07f408c84c905ed049e01190c9006604ec07c80c90b4e011c030802d035a0dec2bd8079011e045c093857105d204b434441278b4e00b40d6871b024d04ee07c80c90066008c2d3804700c2432401681ad04ae18fc31a841107fe1c6c34493170c1e13a407191290ef61a6428340f98b4e011c0118061219200b40d680f904ae128c1bd80b3210a4d8c2b782f70d7a038c26186990245045e29e817481f307cc01190c90066011c030802d06ce15bc0fe936305ee1af426184f3023e04044bd94cf034a09dc07140c98066011c0118061219200b429b87890a4201ac3bb80f906ce15bc2ae839d03fa11fc17b81170992047c04f810126c6062c35e87ff019103e601980f9205e053c09d825701d904ee01980f9205e169c023837b029e) (q (ReplayFast.packedGroup 6 0x191400880350512050c0a6835300e6054c09e81cf04d2010410340358022003c322806b037619140a9859b04990046007864502a6004400781c506a6073c2cd8035051211e42958120806b153c00b800f0c8a0aec0d18175046200d2023c54f0791004600781c506a6166c2d7400f802e0044031807f001e005c040804708ea00d2023c083008d020602380810107018c007831306860e8c1a983c90c7e02aa040c42f07e6018c33f831306860d4c10e84910bc602ba023c063001e011c189834306a6020402982d70112020c04680dd08ea19fc053806a811b08dc054864b027a1dec12a408389d219e423a813d046e0372040c06300ff077412c80e104f5011e1f98063001e023402381530c7e020c1e4808100fd020e0ec84e8810302040418096811b0fcc031800f002e023431f82bb027a08dc063803901a6084c23c40c78b9e0caa046c3f306860d4c0e1807f831e13a2031c0630c7e054c00b898300fe130402181c10fd101fe00781a300fe18640a7847880ff005c007806308ea0a2435a822d00fe18fc09e81750576068c4c08269029e05ec07881fb04b501fe22380cd057e0d2403380e101760aac122833b0c320cfa031c00f034605d4098853d002e00d419a81d90792018c1fb877b03522cfc0d58493099e0edc1da81750a7a068c09881d9066a04640b7847880c7003c0d18175002e00d40ec83c9066a04c429e87730e0e018c1fb868902ce0ed459f87ef099d018e00781a3002e00d4383817503b20f2419a81310dc20fcc21781ab0afa0e2c21d403589d200460638042801f153c18985370f1200d4323863500c60064008808d07e601fc239854f0e36033c06d86370eee0fec30d806b0a42003c074821d042e1c5408f858b07de170413e8319010a0744257814481b704bc08684cf096e56aa007c237049608d4013800f01ed033e1f9810b06c2192a046c5370c6a00641ce80370115006600c82a080c7153c04440118c6a191c1ce85930022018c249872303ce1b5c04640638c6a0e74008871b00c6164c2a78537008a00e4074822104ce0e440e84063873a164c008821d01d208dc03140358a6e1e241ce8521002e108427d8035019e039c2a780da81cf052c24d40df9362022a06dc06b07da0d4a067c035019e148400b842107b21e2403584730a6e0fcc0a981c10e3609342a483ee806b0e740088521002e10841ec84fb0a6e1c6c01a8044819f08740a940118032004461e405b81ba016c00c871a819b03c416580eb0691031e37584f8817717142c283932771011e0238582814f064412c868d05f90236a87832880c318fc0304087847a0292038c4ed09f6106a031c71308c200dc31b8425018e1902030c0610839017e38d85e301e607f202ec49307960d62022c9b118790106029808a80770d7c22685ba806701540988086805b11b414c86c6803b116c042401b802e001400e801b005a00ec06d887a805b005c00d81a5000a0174019802d0a6e14ec309804b09d100b600e801b000a24a400b801b034a0174019802d003a07b40028003035e1c6c02f80630ad6010409685d90c92012c3788714808307b4022805726ca001400181af0e3600cc11b823504a213ac3ad812f020a02ec3c4877716960102031c01d03da1f7c02e405f899612f426f405d80360074002820c808b001424a848f09d604b2019c6470665006e0198005003a005c016804500ba018c00d8017005a0074019804500ba018c00280030af21c6c2ec823703da0efc9fb848f00be15f45a885e5136203f42dc405f891e15ac2a2805f0c2604542f24063800a000c2bc871b0bb208dc0f680170b7a099c134857d0926018c02b83bf27ee009c086808c80c70a7c073877d00c605fc4c0405d808a005c016801d000a000c81190bf091e01740d7871b03da0014120405d808a005c0168379086601ac85f848f204600cc00e8005036a1c4438983f71e92027c07f8371094900ce00e8017000a00cc01d80db003500ce00b8005000600b400e81ed07ee1c6c3bb853700ba0de41bd85d90f1240bc24782370a8a16e4abe86e700660524894936680bb005c3c08005000600b400e81ed07ee1c6c3bb853707620f2c3c4857d092601748f38663037208dc3ad957d215a00ca02ec3b1000a000c00b802d003a07b41fb871b0a6e0f2c2be84930f1201ac1df87770bb208dc11a875b2afa04dc7a4833706421a3c7ae4033850609fc11a8336803b001400e803304fa0a0c3e8835300ba087c01d84830e2606640f4863680bb0074002841680830ccc331403380e2007400b800506a600cc0678033014e010400292790b0500ce00b802d000a000c01d8033091e033402e837907e606141d982370e361d6a066c48f007614f400b802d000a000c2ec857910c608dc37380cd0b7234ec40d40cd802e01d60d2863f016e01aa019c03b0a7a005c0168005000604b49fb837b217e06c411b81a500ea0ecc03e841107fe191c373802702be00ca038c017005a0014038812d04da0d4c066803b27ee0dec85f81a50ade10540cd8386819b0014096826d002e078a053c017000a054c053818480e3007400b800506a601c406680cf8bb209b40f140cd800a01c42c18017005a033413680a7064601041bc8449021d03360c293c504fd029e128826d064501c600b802d000a00ec0388153030a) (ReplayFast.packedGroup 6 0x400280610bb21004209808700fe031a009c00b0002166c2cb85950b3203e4187841d007a004a013c00b012d00762c3800b8082009c0bc8029001e011c02085b7003a19dc000802708da0e241eb935f01d6075405c853907821c440fe811f00ba133c06c800b0c6d00a623680010a760334053802902b619fc0d980ad009e0a1427f8503015200b43b581f101e21e341b5841a8083009c2368001089a007600e802680630004002824b083900460008010804f02f4012c001051d004638984c7049d003e32382e10002024c021800f0b6e1bac323852904ba000418b85b3063d003e000864702ba0b82000c00100220d4a000c027001e103c0008025073a030400b81c105b61ac42a093dd0dc230f42d84027801e103c0128001229e0e740f680c100620934013809a8063003c0008025073a030402080278c0230f2000c025229e0e742398537001e00c4207840d018202fc02683f7000217ac0208079043a009c0018495025e017a000c3f70a6e07b40008345049a153c04d8565011e071401380db02020c32026c0250a9e003c20780c1017e042c04784bb004d0096033801700a20b6c1fb8de70dbe2c4402b800f006202fc0868157004a3b6c0ba80ab024e01340234067801e005c02882db091e015c01880c10346544400782d70169014602b800f01820144033828d012204749ee811b05520704096800f02ea030400b8c3d0d26089a048c00f00a205d402b8031081a030405f808f03ee1254097810b020205442b7812701224692033c00f00a205d4018822d018202fc00b8447087a16149458d692a4e1b2431b81c10a820664222405180ae003c018822d018202fc00b844700ce10f42c2928b00a2549c3648637038215040cc812b004e02cc0fe40678a7a015c00780310182019caa880b1016b44fc048c77b008d019e1fb8057051a003c018822d016a030405f8017088e1b9c048850f0a8e4dec43e80cb0f6603ec03380f5004e19bc08581a281eb03d49ee4091801e030405f86e70382015c1468031045a02d400b844703c214540488027023601e407ac0ab016708cc09340ab83fa0e341e340918216057c0cc81a303ae062436484d5019650a202bc00f081e02fc25d80570266024405580250bae05ca055c00f0182103c25d80910266015c31b8123006208b41fe840d2aa20224055908501661c5c4a181f48157003c20784bb017e48440ab40918266053c099800f017e103c0608057015600c425d8079004e18dc07a821d0492085c12c8001043209940c88113012103d624a80f502060ae438780da826705ac02bc123002e04cc02b86870346089a02bc00f026603040e08123187a015c343822082670704099800f017e030420784bb00f20e82099c687045104b6007840f002e0f8c0d18ec31df63bd42c681be806300c4007840f00860704358825d002e21fc37285a9089500c6018800e80d71a0c0b8406180c201aa095c6830d1104a634189b6824f1a0c1e441258d06121a052c68305e900a601480a482470a24035402b80d600ac052411f8d9e029208cc1eb0149045e16a82dc821f5044035402f805e01aa084c1a10149041616a812900d5002634180088097012c03540ff814a157c035409d85aa027207ec15900d503e6299806a81ef1a0c0c540f3843601aa078c12b014903be341814680171a0c005401380260292003c007014903ae25680a481d30c2c03540e785aa0802070d23b00d5037621180a481a71c0c05240cf8c0e01aa066c39b0149031e35180a481730e3c05240af8d0635ea056c355014902ae23a806a8153059405240a78e5a029204bc6a900d50236334806a811317c4035408382c60292040c66d00d501fe2ee806a80c71a0c34040558bce01aa029c6af00d5013e16780a4808f1a0c27440418082003c0088353081e12ec06080bf002e153c3898de7008e10940e0811c808f054404780fc8083004435a800f06a6103c25d80c107fa02fc1e48539008217ac2f184e90c5a19fc2328495020244fa020c00f00220d4c018c40f0976010c0e080030bc6010c0e0800f081e005c37280ad063d00460088031008e1ad40088031008e010c309800f00820a7c20784bb018201ac145804f00e60f2466c871102161e343c8813305264ed2027c0110062011c007840f0976010c37583cb07820c7a023c043002e011c035804f0ba20f1c26486eb0e29013e0078041053e103c25d80c1017e005ca5a83c7071a0e82023c04f051100c60088041045a00c423a828900e6011c1238211034d011e039844701760a1c35a8e38806307b401880470fd21a92023c03100821a22018c00f00820a7c035828b081e12ec060840d048e01cc1e083b5079613a4316860505d600c2020c789073a0674035401180221e241ce8473008e0d0a008c00f002208b420784bb018202fc01a86e70f5a02e4021403582ea0d0a008c00f081e12ec05f8735006a0044007873503da0304295808b00aa016449486b500d60a2c02085370e220bac2674041879254a433f84e8802307b439a8011001e030412480410a5609fc35586ad00d60a2c2e882be8083003c39a840f097602fc01ac289073a0edc14f8021092a04bc27480318a76344a008c00f081e12ec06083fd081a02fc01888ff1a3e014c097808b05120e7422b83b701ba057c0cb400f801e))) (q (ReplayFast.packedGroup 6 0xe0008002801f07f42b7800305ee15cc26484bd001e027a001c019002e0e241e34001800204a40014019800600040924015800211ea009c00102ed00466a98002801f00040e9400b851a000a004c46f0005001e34f8002800b000c2338006800707440028001062222b443990e105c208b447581450e32002c00181ad29a2186c0bc813d001200fc0628015014602840078319074a037424e81cd01fd003e000800b11d60b84116814502f20c4438c88ad10e64384a68861f0a1e1cf42c48871224604fc0838f350eba0a1c37f870106a62224925808903f1002e00082e1045a23ac073871d0622051445690f31e6a21c4364828722460d4c3ae80892285000e00082e1045a000c38e88eb01ce0c440a288ad21e60c0443886c929a2203407e861b052201a40dc4003800214fc00f800f0b9a05e400181b9005e047c2d6858f003612c411780d700160122007c2a90095002e0008179030a002400f813109ce034a004c0012025001e0008310800b453c0614001800200240078013205e002c0038005029e15ca003c009000200740038011030a09ac05b40118026002c008856f06a6002449440118016001c00480010ae6006c32683228017003c000902f003a001c004800b0022149c1a980d10445004600780010026053c817400b801e000481785210a6e002c00381ad000a00c4214841d124201c420d842f234a19141ed871b00b6038c01c801900221afc04540138016004c0074019801e14dc00c400f8016007400780010046009c06b84810041008e007801d008e1c1c01180070002006c4908770804719fc010c00b003a000414280d68017001c005801b000a1934000848a803b001c00080608017003c0008007083a12fc005804712420cd4052867b03b21c1c038853d050a012409884cf003a248c06a80590645007600380010016107425f800f008e07641428049001215cc2b7835305160a3a005c001000e107425f800b000e000424580070012000432680b680171ddc0008007083a18d432283f30e3640bc0ca80710a7a002c07680390089002e0038001083a12fc290841b07ae140c0388009001603dc05b40118bea25b4022400780120004008914f000e1054049400780221ddc012802906a600840118011017e030400480010c8a00ac00e86a101324a1407380068057453c0048001097a06dc1e1401d8c8a007401080650022148400085510a6e030400c802b005a13241c4814f008900b60108011003a002485b8277082d00ae008914f04a219140118537003a02fc057806301de1c6c3c685c124d2016a014c01d0042019400885210002453c29b80c1001207b414582a7004a191420182950032022c1e184b1071201aa012c011229e002400080928047007413a8009082e0086008914f001200040644011803a00240008025097e12ec014802309b20204046806d00220a7c0d1835300fa1e3401089c90aca00ac0028249042e0714214864f022e0422015c011053e0d4c0d18029004a007400484bf0aca0e4400282050b0900860118029004a007426c806d00220a7c1a9807d034612fc25d80bf0182002400080e90bbd00460148025003a13640368001001212fc0468081004615bc0108271037200143af80108043009425f84bb017e00a400e84d900da008c010856f06a600d4097807b0012030430e82750241008e004801d0056001401185d8805700a401284bf001200042b9810f00d900a60008025097e012400e8029017e030425d80d70dce09e41378005085206240a7800900020a9c0ef80e508ed00a600080d70a7a002401284bf009212ec060877d087200ac014899702be05fc00281050526105a014c025097e000406b8009009200a4015801d017e03041f1898102d209dc04e8fed209a3f1c8278fb10b0207ec04a402b810605e4000804f0372001418740298b560072012c01d001e08b40048001008e1c1c01480d700920094146843d0b0a046433a867b0e2a1bcc32e928b11a218da014c00f008e007433f8284804f1db4023401d8012000403a40138a4200043c34011a2fe0f0a005c00900020f0a004c1d100220004146828f001e004400083e308de116c2368009008e0a1433f803a8013148400480010c760044236845b00160a34009801d06a61ddc0138209089a09dc0c940278baa2eac2e4401d802211b40fe400980260044000801d06a6009c166806f034e0b1c31b87130cc211bc23680090b0a155c2ae4027802200741a9828b0026002c000828f06a600a4145800108b611b4013818d05b2137415e4029859201bc0d3402786a611bc3bb81a300ee075a00ec013002200040fe846d003a0d5c1664013802202f4008802703fa00441a9828b001e004c014829f0b2614842b183b903361c4417584cf006e00ca014c011001e004c1a9828b00520ee4175871112da0d0a014c01106a60a2c013c0010659007600083d4802714dc29d80468023453c2e58001002214f404480550b0e0d4c0398013051e11ac0368629019e091c175805324ce037a009c073001e08b48a7828701c201b405d4011a29e004a005c00b229e0044009c175068602241a94011801603841fb800b004e004c0148001097e018418780110492547c079802b2205004600e800b229e004c03684bf0372004404385cd00fe047a014c0830a7a) (q (ReplayFast.packedGroup 2 0x68c0a780170346003c1a982c30c6e0fdc0ba81310a7a030c004800b0216044408a801310e221dc45480070ca6004400c800100060e243c282610782559c131401186a6077c039801507120e3439c8335063205140088084801f030c007800900160a3a007c001002e05d40d181310a7a003a00bc00b04b1) (ReplayFast.packedGroup 1 0x7440058001000a0502000c00b03b6003c1a980c3001200042e582150416001c0018e1a800f003400b4001802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38403 : (runProg 6 (evenMask 217) (s38403,get4 s38403 0) p38403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h74 h78 h87 h88 h91 h92 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u10 := (R u74 Z459 74)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R (R Z7688 u30 30) u92 92),(R u1 Z3 1)⟩,⟨Z999,Z4947,Z999,Z999⟩,⟨Z1976,(R (R Z5665 u27 27) u91 91),Z1976,Z1976⟩,⟨(R u49 Z2693 49),Z6742,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z182,Z3767,Z182,Z182⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5098 u22 22) u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2096,Z5773,Z2096,Z2096⟩,⟨Z2834,(R (R Z6973 u30 30) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4150 u78 78),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1546,Z5236,Z1546,Z1546⟩,⟨(R u109 Z2325 109),(R Z6106 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3016 43),(R (R Z7343 u16 16) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z752,(R (R Z4505 u27 27) u91 91),Z752,Z752⟩,⟨(R u43 Z1789 43),(R Z5439 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),Z6428,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7453 u30 30),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R Z7746 u92 92),(R u65 Z30 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4997 u27 27) u91 91),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1994,(R (R Z5685 u27 27) u91 91),Z1994,Z1994⟩,⟨Z2745,(R Z6794 u88 88),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1302 u91 91),(R (R (R Z5136 u27 27) u78 78) u91 91),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u74 Z2200 74),Z5810,(R u74 Z2200 74),(R u74 Z2200 74)⟩,⟨(R Z2866 u64 64),(R Z7065 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z4212,(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨Z1588,Z5269,Z1588,Z1588⟩,⟨(R u109 Z2357 109),(R Z6242 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3134 109),(R (R Z7365 u16 16) u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4566,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1853,(R Z5460 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z6480 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3328,(R (R Z7522 u30 30) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R Z7789 u30 30),(R u65 Z68 65)⟩,⟨(R u87 Z1082 87),Z5038,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2046,(R (R Z5707 u27 27) u91 91),Z2046,Z2046⟩,⟨Z2777,Z6837,Z2777,Z2777⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R Z1355 u92 92),(R Z5156 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2234 107),Z5862,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2930 113),(R Z7294 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R Z4346 u22 22),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5306,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),Z6296,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3183 u30 30),(R Z7399 u88 88),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z920,Z4644,Z920,Z920⟩,⟨Z1882,(R (R Z5588 u27 27) u91 91),Z1882,Z1882⟩,⟨(R u113 Z2613 113),(R Z6576 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3451,(R Z7599 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R Z5068 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u8 Z2062 8),Z5749,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2809 u23 23),(R Z6885 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4075 u27 27) u91 91),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1490 u30 30),(R Z5186 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2301 45),(R Z5996 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2976 124),(R Z7315 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4482 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1754,Z5371,Z1754,Z1754⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3236 u64 64),(R Z7429 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4732,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1939,Z5624,Z1939,Z1939⟩,⟨(R u124 Z2662 124),Z6662,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3495,(R (R Z7653 u30 30) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R Z7701 u30 30),(R u1 Z18 1)⟩,⟨Z1003,(R Z4959 u22 22),Z1003,Z1003⟩,⟨Z1982,(R (R Z5670 u27 27) u91 91),Z1982,Z1982⟩,⟨(R u113 Z2708 113),(R Z6771 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3774,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1219,(R Z5117 u78 78),Z1219,Z1219⟩,⟨(R Z2100 u72 72),Z5778,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2844,Z6990,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z449 65),(R Z4166 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1554,(R (R Z5250 u27 27) u91 91),Z1554,Z1554⟩,⟨Z2329,Z6118,Z2329,Z2329⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7347 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z772,(R (R Z4510 u27 27) u91 91),Z772,Z772⟩,⟨(R u107 Z1815 107),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z6442,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7458 u30 30),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7770 u30 30),Z35⟩,⟨(R (R Z1041 u88 88) u92 92),Z5002,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2020,(R (R Z5689 u27 27) u91 91),Z2020,Z2020⟩,⟨(R Z2757 u22 22),Z6801,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z231 65),Z3829,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1307,(R Z5140 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2212 43),Z5819,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z2871 128),(R Z7112 u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u43 Z521 43),Z4232,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1600 87),Z5273,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2363 109),(R Z6252 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3143 109),(R Z7371 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4576,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1860,(R Z5487 u22 22),Z1860,Z1860⟩,⟨Z2574,(R Z6496 u92 92),Z2574,Z2574⟩,⟨Z3375,(R Z7529 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z7797,Z88⟩,⟨Z1127,Z5052,Z1127,Z1127⟩,⟨Z2050,Z5713,Z2050,Z2050⟩,⟨Z2781,(R Z6845 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3879,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1430,(R Z5166 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2238 107),Z5871,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R (R Z7298 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4423 u27 27) u91 91),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u128 Z1655 128),(R (R Z5352 u27 27) u91 91),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6306,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 Z3188 128),Z7405,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z924,Z4679,Z924,Z924⟩,⟨(R Z1888 u108 108),(R (R Z5593 u27 27) u91 91),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2626,(R Z6584 u30 30),Z2626,Z2626⟩,⟨Z3456,(R (R Z7633 u88 88) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3735,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1186 87),(R Z5077 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2066,Z5756,Z2066,Z2066⟩,⟨(R u87 Z2817 87),Z6895,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z363 8),Z4104,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1496,Z5197,Z1496,Z1496⟩,⟨(R u45 Z2312 45),Z6016,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2984 124),(R Z7326 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4489 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1769,Z5377,Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R Z6368 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3241 128),(R Z7435 u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4913 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1953,Z5652,Z1953,Z1953⟩,⟨(R u124 Z2668 124),Z6692,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3501,(R (R Z7657 u30 30) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z7733 u30 30) u92 92),(R u65 Z22 65)⟩,⟨Z1007,(R Z4965 u22 22),Z1007,Z1007⟩,⟨Z1986,(R (R Z5675 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u113 Z2718 113),Z6779,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3800,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1254,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5788,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R Z7004 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z499 74),(R Z4176 u78 78),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1566 u78 78),(R (R Z5254 u27 27) u91 91),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2333 45),(R Z6136 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7355 u16 16) u92 92),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z776,Z4524,Z776,Z776⟩,⟨(R u107 Z1828 107),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),(R (R Z6458 u30 30) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,Z7484,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z7774 u30 30),(R u1 Z42 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5013,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2028,(R (R Z5694 u27 27) u91 91),Z2028,Z2028⟩,⟨Z2768,(R (R Z6820 u30 30) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3845,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,(R Z5147 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2218 43),Z5839,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2878,(R Z7139 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z545 107),Z4252,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1613 87),Z5281,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6260 u16 16) u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3151 109),(R Z7380 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4584,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,(R Z5492 u22 22),Z1866,Z1866⟩,⟨(R u49 Z2586 49),(R (R Z6536 u30 30) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3395,Z7540,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,Z7833,(R u1 Z100 1)⟩,⟨Z1131,(R Z5060 u78 78),Z1131,Z1131⟩,⟨Z2054,Z5720,Z2054,Z2054⟩,⟨Z2786,Z6856,Z2786,Z2786⟩⟩,⟨⟨Z341,Z3883,Z341,Z341⟩,⟨(R (R Z1438 u27 27) u60 60),(R Z5174 u78 78),(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,⟨(R u43 Z2243 43),Z5972,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2963,(R Z7302 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z4471 u27 27) u91 91),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1678,(R (R Z5356 u27 27) u91 91),Z1678,Z1678⟩,⟨(R Z2483 u108 108),(R Z6316 u30 30),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u128 Z3199 128),Z7412,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z930,Z4701,Z930,Z930⟩,⟨(R u45 Z1904 45),Z5601,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2647,(R Z6592 u30 30),Z2647,Z2647⟩,⟨Z3463,(R (R (R Z7643 u30 30) u88 88) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3758,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1190 87),(R Z5082 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2076,Z5763,Z2076,Z2076⟩,⟨(R u87 Z2823 87),(R (R Z6923 u16 16) u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4126 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1506,Z5206,Z1506,Z1506⟩,⟨(R u109 Z2316 109),Z6048,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2988 124),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4493 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1774,Z5392,Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z6402 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3263,Z7441,Z3263,Z3263⟩⟩,⟨⟨Z991,(R Z4919 u78 78),Z991,Z991⟩,⟨Z1965,(R (R Z5656 u27 27) u91 91),Z1965,Z1965⟩,⟨(R u124 Z2672 124),(R Z6719 u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3521,(R Z7668 u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3611,(R (R Z7737 u30 30) u92 92),(R u65 Z26 65)⟩,⟨Z1019,(R (R Z4993 u27 27) u91 91),Z1019,Z1019⟩,⟨Z1990,(R (R Z5680 u27 27) u91 91),Z1990,Z1990⟩,⟨Z2731,(R Z6784 u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z201 1),Z3816,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1286,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1286,Z1286⟩,⟨Z2176,Z5797,Z2176,Z2176⟩,⟨(R Z2861 u64 64),(R Z7053 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R (R Z4205 u27 27) u91 91),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1572,Z5260,Z1572,Z1572⟩,⟨(R u45 Z2337 45),Z6160,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3108 45),(R (R Z7360 u16 16) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z822,Z4556,Z822,Z822⟩,⟨Z1841,(R Z5455 u22 22),Z1841,Z1841⟩,⟨(R u113 Z2551 113),(R Z6469 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3321,(R Z7504 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,(R Z7784 u30 30),(R u65 Z64 65)⟩,⟨(R u87 Z1072 87),Z5025,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2038,(R (R Z5700 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2773,(R Z6824 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z258 8),Z3866,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u74 Z1350 74),(R Z5151 u78 78),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u43 Z2224 43),Z5853,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),Z7158,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R Z4322 u22 22) u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1625,Z5293,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6272 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3179 u64 64),(R Z7386 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z905 u22 22),Z4596,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1873,(R Z5499 u22 22),Z1873,Z1873⟩,⟨(R u113 Z2603 113),(R Z6564 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3434,(R Z7573 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R Z5064 u78 78),Z1141,Z1141⟩,⟨(R u8 Z2058 8),Z5734,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2793,Z6869,Z2793,Z2793⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z3926 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1481,(R Z5179 u78 78),Z1481,Z1481⟩,⟨(R u43 Z2249 43),(R Z5982 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2968 u60 60),(R (R Z7308 u16 16) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4475 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5361 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2493 49),Z6332,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3211,(R (R Z7424 u88 88) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z934,Z4716,Z934,Z934⟩,⟨(R u109 Z1924 109),Z5610,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2653 u60 60),Z6640,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3488,(R (R Z7648 u88 88) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z175,Z3762,Z175,Z175⟩,⟨(R u87 Z1194 87),(R Z5087 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2081,Z5768,Z2081,Z2081⟩,⟨Z2830,Z6935,Z2830,Z2830⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (R Z4142 u27 27) u78 78) u91 91),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1515,(R Z5215 u22 22),Z1515,Z1515⟩,⟨(R u109 Z2321 109),(R Z6068 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2992,(R (R Z7338 u16 16) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4497 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,Z5410,Z1780,Z1780⟩,⟨(R u113 Z2519 113),(R Z6414 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7447 u92 92),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z995,Z4927,Z995,Z995⟩,⟨Z1970,(R (R Z5661 u27 27) u91 91),Z1970,Z1970⟩,⟨Z2681,(R Z6732 u16 16),Z2681,Z2681⟩,⟨Z3546,(R Z7676 u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R Z7689 u92 92),(R u1 Z4 1)⟩,⟨Z1000,(R (R (R Z4954 u22 22) u27 27) u91 91),Z1000,Z1000⟩,⟨Z1979,(R (R Z5666 u27 27) u91 91),Z1979,Z1979⟩,⟨(R u49 Z2694 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z183,Z3769,Z183,Z183⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5101 u22 22) u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2097 u72 72),Z5774,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2840,(R Z6974 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4152 u78 78),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1547,(R (R Z5247 u27 27) u91 91),Z1547,Z1547⟩,⟨(R u109 Z2326 109),(R Z6108 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3021 u27 27) u60 60),(R (R Z7344 u16 16) u30 30),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨Z753,(R (R Z4506 u27 27) u91 91),Z753,Z753⟩,⟨(R u43 Z1792 43),(R Z5442 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2524 49),Z6430,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7455 u30 30),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R Z7754 u92 92),(R u65 Z31 65)⟩,⟨(R Z1038 u88 88),(R (R Z4998 u27 27) u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1995,(R (R Z5686 u27 27) u91 91),Z1995,Z1995⟩,⟨Z2748,(R Z6796 u92 92),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z225 65),Z3826,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1304 u91 91),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u74 Z2201 74),Z5813,(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨Z2867,Z7071,Z2867,Z2867⟩⟩,⟨⟨Z512,Z4216,Z512,Z512⟩,⟨(R (R Z1593 u23 23) u27 27),Z5270,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2358 109),(R Z6244 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3137 109),(R (R Z7366 u16 16) u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4568,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1856,(R Z5474 u22 22),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z6484 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3339,(R Z7525 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3668,(R Z7791 u30 30),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u87 Z1083 87),Z5041,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2047,Z5709,Z2047,Z2047⟩,⟨Z2778,(R (R Z6839 u30 30) u92 92),Z2778,Z2778⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3876,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1424,(R Z5160 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2235 107),Z5864,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z4356 u22 22),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5309,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),Z6298,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7400,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z921,Z4648,Z921,Z921⟩,⟨(R Z1884 u108 108),(R (R Z5590 u27 27) u91 91),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2614 113),(R Z6578 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3452,(R Z7600 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,(R Z5071 u78 78),Z1146,Z1146⟩,⟨Z2063,Z5753,Z2063,Z2063⟩,⟨(R Z2810 u23 23),(R Z6889 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4076 u27 27) u91 91),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1491 u30 30),(R Z5188 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2309 45),Z6000,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2978,(R (R Z7320 u16 16) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4484 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1755,Z5373,Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z6356 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,(R Z7431 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z960 u27 27),(R Z4904 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1943,Z5634,Z1943,Z1943⟩,⟨(R u124 Z2663 124),Z6676,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3496,(R (R Z7654 u30 30) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3587,(R Z7702 u30 30),(R u65 Z19 65)⟩,⟨Z1004,(R Z4960 u22 22),Z1004,Z1004⟩,⟨Z1983,(R (R Z5671 u27 27) u91 91),Z1983,Z1983⟩,⟨(R u113 Z2712 113),(R Z6773 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3793,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1220 8),(R Z5119 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2101 u72 72),Z5779,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2846,(R (R Z6992 u30 30) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u74 Z488 74),(R Z4168 u78 78),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1556,(R (R Z5251 u27 27) u91 91),Z1556,Z1556⟩,⟨(R u45 Z2330 45),(R Z6124 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3037 107),(R Z7351 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z773,(R (R Z4511 u27 27) u91 91),Z773,Z773⟩,⟨(R u107 Z1818 107),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6444,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z7459 u30 30),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7771 u30 30),(R u1 Z38 1)⟩,⟨Z1042,Z5008,Z1042,Z1042⟩,⟨Z2021,(R (R Z5691 u27 27) u91 91),Z2021,Z2021⟩,⟨(R Z2759 u22 22),Z6803,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,(R Z5141 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2213 43),Z5828,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,(R Z7119 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z525 43),Z4240,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1601,Z5275,Z1601,Z1601⟩,⟨(R Z2381 u78 78),(R (R Z6254 u16 16) u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u109 Z3145 109),(R Z7372 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4581,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,(R Z5488 u22 22),Z1862,Z1862⟩,⟨Z2575,Z6526,Z2575,Z2575⟩,⟨Z3392,(R Z7532 u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,Z7798,(R u1 Z89 1)⟩,⟨Z1128,Z5053,Z1128,Z1128⟩,⟨Z2051,Z5715,Z2051,Z2051⟩,⟨Z2782,(R Z6850 u30 30),Z2782,Z2782⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨(R Z1434 u27 27),(R Z5167 u78 78),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u107 Z2239 107),Z5960,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2952,(R Z7299 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u74 Z593 74),Z4430,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u128 Z1661 128),(R (R Z5353 u27 27) u91 91),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u128 Z2475 128),Z6308,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3191,Z7406,Z3191,Z3191⟩⟩,⟨⟨Z926,Z4680,Z926,Z926⟩,⟨(R Z1889 u108 108),(R (R Z5594 u27 27) u91 91),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2628,(R Z6586 u30 30),Z2628,Z2628⟩,⟨Z3458,(R (R Z7634 u30 30) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3739,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1187 87),(R Z5078 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u8 Z2067 8),Z5757,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2819,Z6898,Z2819,Z2819⟩⟩,⟨⟨(R u8 Z365 8),Z4108,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1497,Z5198,Z1497,Z1497⟩,⟨(R u109 Z2313 109),Z6024,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2985 124),(R Z7329 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R (R Z4490 u27 27) u91 91),(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨Z1770,Z5378,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6372,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3242 128),Z7436,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z986 u91 91),(R Z4914 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1955,(R (R Z5653 u27 27) u91 91),Z1955,Z1955⟩,⟨(R u124 Z2669 124),Z6696,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3506,(R (R Z7658 u30 30) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,(R (R Z7734 u30 30) u92 92),(R u65 Z23 65)⟩,⟨Z1008,(R (R Z4979 u27 27) u91 91),Z1008,Z1008⟩,⟨Z1987,(R (R Z5676 u27 27) u91 91),Z1987,Z1987⟩,⟨(R u113 Z2719 113),(R Z6781 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z3810,Z194,Z194⟩,⟨Z1260,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1260,Z1260⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5789,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R Z7005 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z500 74),(R Z4182 u78 78),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1568 u78 78),(R (R Z5256 u27 27) u91 91),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2334 45),Z6148,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7356 u16 16) u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z809,Z4532,Z809,Z809⟩,⟨(R u107 Z1830 107),(R (R (R Z5450 u22 22) u27 27) u91 91),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),(R (R Z6460 u30 30) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,Z7486,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R Z7778 u30 30),(R u1 Z45 1)⟩,⟨(R Z1067 u22 22),Z5014,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2029,(R (R Z5696 u27 27) u91 91),Z2029,Z2029⟩,⟨Z2769,(R Z6821 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨(R u74 Z1339 74),(R Z5148 u78 78),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u43 Z2221 43),Z5843,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z2880 128),(R Z7140 u30 30),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4268 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1614,Z5284,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6262 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3153,(R Z7383 u16 16),Z3153,Z3153⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4586,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1867,(R Z5493 u22 22),Z1867,Z1867⟩,⟨(R u49 Z2587 49),(R Z6552 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3399,(R (R Z7568 u88 88) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,Z7834,(R u65 Z115 65)⟩,⟨Z1138,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1138,Z1138⟩,⟨Z2055,Z5721,Z2055,Z2055⟩,⟨Z2787,Z6857,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z342 87),Z3884,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1439 u60 60),(R Z5176 u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2244 43),Z5976,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2964,(R Z7303 u16 16),Z2964,Z2964⟩⟩,⟨⟨Z618,(R (R Z4472 u27 27) u91 91),Z618,Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5357 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),Z6320,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3200 128),(R Z7413 u92 92),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z931,Z4703,Z931,Z931⟩,⟨(R u45 Z1905 45),Z5603,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2650 u60 60),Z6606,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3464,(R (R Z7645 u88 88) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3759,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1191 87),(R Z5083 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2077,Z5764,Z2077,Z2077⟩,⟨Z2827,(R Z6924 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4128 u78 78),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1507,Z5207,Z1507,Z1507⟩,⟨(R u109 Z2317 109),Z6050,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,(R (R Z7335 u16 16) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R (R Z4494 u27 27) u91 91),(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,⟨Z1775,Z5398,Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R Z6404 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7442,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z992,(R Z4920 u78 78),Z992,Z992⟩,⟨Z1966,(R (R Z5657 u27 27) u91 91),Z1966,Z1966⟩,⟨Z2673,(R Z6722 u30 30),Z2673,Z2673⟩,⟨Z3524,(R Z7673 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R (R Z7738 u30 30) u92 92),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z4994 u27 27) u91 91),Z1025,Z1025⟩,⟨Z1991,(R (R Z5681 u27 27) u91 91),Z1991,Z1991⟩,⟨Z2734,Z6787,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),Z3817,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1287,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1287,Z1287⟩,⟨(R Z2177 u10 10),Z5798,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R Z2862 u64 64),(R (R Z7056 u16 16) u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R (R Z4206 u27 27) u91 91),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨Z1575,Z5266,Z1575,Z1575⟩,⟨(R u45 Z2338 45),(R Z6236 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 Z3113 45),(R (R Z7362 u16 16) u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4558,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1848,(R Z5456 u22 22),Z1848,Z1848⟩,⟨(R u113 Z2552 113),(R Z6470 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3322,(R Z7506 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R Z7785 u30 30),(R u65 Z65 65)⟩,⟨Z1076,Z5028,Z1076,Z1076⟩,⟨Z2041,(R (R Z5701 u27 27) u91 91),Z2041,Z2041⟩,⟨Z2774,(R Z6826 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z262 8),Z3868,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1351,(R Z5152 u78 78),Z1351,Z1351⟩,⟨(R u43 Z2225 43),Z5856,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),Z7159,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R (R (R Z4323 u22 22) u27 27) u91 91),Z565,Z565⟩,⟨Z1630,Z5297,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7388 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z906 u22 22),Z4616,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1875,(R Z5502 u22 22),Z1875,Z1875⟩,⟨(R u113 Z2604 113),(R Z6570 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3436,(R Z7578 u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),(R Z5065 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u8 Z2059 8),Z5742,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2795,Z6870,Z2795,Z2795⟩⟩,⟨⟨(R u87 Z346 87),(R Z4052 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1487 u30 30),(R Z5182 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2251 43),(R Z5984 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2970 u60 60),(R (R Z7310 u16 16) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4476 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5362 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),Z6340,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3232 u64 64),(R (R Z7425 u30 30) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z936,Z4718,Z936,Z936⟩,⟨(R u109 Z1925 109),Z5613,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2654 u60 60),Z6654,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3489,(R (R Z7649 u88 88) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z176,Z3763,Z176,Z176⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2086,Z5769,Z2086,Z2086⟩,⟨(R u87 Z2831 87),(R Z6936 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (R Z4143 u27 27) u78 78) u91 91),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1516,(R Z5217 u22 22),Z1516,Z1516⟩,⟨(R u109 Z2322 109),Z6072,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2997,(R (R Z7339 u16 16) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4498 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1781,Z5417,Z1781,Z1781⟩,⟨(R u113 Z2520 113),(R Z6416 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u128 Z3298 128),(R Z7448 u92 92),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z996,Z4930,Z996,Z996⟩,⟨Z1972,(R (R Z5662 u27 27) u91 91),Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R Z6736 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3547,(R Z7678 u88 88),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3582,(R Z7697 u30 30),(R u1 Z8 1)⟩,⟨Z1001,(R Z4955 u22 22),Z1001,Z1001⟩,⟨Z1980,(R (R Z5667 u27 27) u91 91),Z1980,Z1980⟩,⟨(R u49 Z2699 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z187,Z3771,Z187,Z187⟩,⟨(R u87 Z1200 87),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2098 u72 72),Z5775,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2841,(R Z6976 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z443 65),(R Z4158 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1550,(R (R Z5248 u27 27) u91 91),Z1550,Z1550⟩,⟨(R u109 Z2327 109),Z6112,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7345 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z755,(R (R Z4508 u27 27) u91 91),Z755,Z755⟩,⟨(R u43 Z1793 43),(R (R (R Z5443 u22 22) u27 27) u91 91),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2525 49),Z6432,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 Z3305 128),(R Z7456 u30 30),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R Z7755 u92 92),(R u65 Z32 65)⟩,⟨(R Z1039 u92 92),(R (R Z5000 u27 27) u91 91),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2017,(R (R Z5687 u27 27) u91 91),Z2017,Z2017⟩,⟨Z2751,(R Z6797 u30 30),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z226 65),Z3827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1305,(R Z5138 u78 78),Z1305,Z1305⟩,⟨(R Z2202 u108 108),Z5816,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u128 Z2868 128),(R (R Z7109 u30 30) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u43 Z516 43),Z4220,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1594 u23 23) u27 27),Z5271,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2360 109),(R (R Z6246 u16 16) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3139 109),(R (R Z7367 u16 16) u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4570,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R Z5476 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6488 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3351,(R Z7526 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3670,(R Z7792 u30 30),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1093,Z5049,Z1093,Z1093⟩,⟨Z2048,Z5710,Z2048,Z2048⟩,⟨Z2779,(R Z6842 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3877,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1425,(R Z5164 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2236 107),Z5865,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),(R Z7296 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4421 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5315 u22 22) u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6300,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3185 128),(R Z7401 u92 92),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z922,Z4676,Z922,Z922⟩,⟨(R Z1885 u108 108),(R (R Z5591 u27 27) u91 91),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2616 113),(R Z6580 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3454,(R Z7601 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,⟨(R Z1147 u88 88),(R Z5072 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u8 Z2064 8),Z5754,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2811 u23 23),(R Z6892 u30 30),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u8 Z359 8),Z4092,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1492,(R Z5192 u78 78),Z1492,Z1492⟩,⟨(R u45 Z2310 45),Z6006,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2979,(R (R Z7322 u16 16) u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4486 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1756,Z5374,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z6364 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3238 128),(R Z7432 u88 88),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R u87 Z968 87),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1946,Z5639,Z1946,Z1946⟩,⟨Z2664,Z6684,Z2664,Z2664⟩,⟨Z3498,(R (R Z7655 u30 30) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7703 u30 30),(R u65 Z20 65)⟩,⟨Z1005,(R Z4961 u22 22),Z1005,Z1005⟩,⟨Z1984,(R (R Z5672 u27 27) u91 91),Z1984,Z1984⟩,⟨(R u113 Z2713 113),(R Z6774 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z191,Z3794,Z191,Z191⟩,⟨(R u8 Z1221 8),(R Z5125 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5781,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R Z6999 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u74 Z489 74),(R Z4170 u78 78),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1558,(R (R Z5252 u27 27) u91 91),Z1558,Z1558⟩,⟨(R u45 Z2331 45),(R Z6132 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z774,(R (R Z4512 u27 27) u91 91),Z774,Z774⟩,⟨(R u107 Z1819 107),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),(R Z6452 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7466,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R Z7772 u30 30),(R u1 Z39 1)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5010,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2022,(R (R Z5692 u27 27) u91 91),Z2022,Z2022⟩,⟨Z2763,Z6812,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1311,(R Z5142 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2214 43),Z5833,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z2874 128),Z7126,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4246,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u87 Z1606 87),Z5276,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2382,(R (R Z6256 u16 16) u92 92),Z2382,Z2382⟩,⟨(R u109 Z3147 109),(R Z7375 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4582,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1863,(R Z5489 u22 22),Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z6528,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3393,(R Z7534 u30 30),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,Z7803,(R u1 Z91 1)⟩,⟨Z1129,Z5056,Z1129,Z1129⟩,⟨Z2052,Z5716,Z2052,Z2052⟩,⟨Z2784,(R Z6851 u30 30),Z2784,Z2784⟩⟩,⟨⟨(R u8 Z309 8),Z3881,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z5171 u78 78),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u107 Z2240 107),(R Z5966 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2953,(R Z7300 u16 16),Z2953,Z2953⟩⟩,⟨⟨Z596,(R (R Z4469 u27 27) u91 91),Z596,Z596⟩,⟨(R u128 Z1667 128),(R (R Z5354 u27 27) u91 91),(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u128 Z2477 128),(R Z6310 u92 92),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨(R u128 Z3195 128),Z7408,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z927,Z4693,Z927,Z927⟩,⟨Z1890,(R (R Z5596 u27 27) u91 91),Z1890,Z1890⟩,⟨Z2634,(R Z6588 u30 30),Z2634,Z2634⟩,⟨Z3460,(R Z7637 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3741,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R u87 Z1188 87),(R Z5080 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u8 Z2068 8),Z5760,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2820 87),(R (R Z6920 u16 16) u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u8 Z366 8),Z4116,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1498,Z5200,Z1498,Z1498⟩,⟨(R u109 Z2314 109),Z6032,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2986 124),(R (R Z7332 u16 16) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),(R (R Z4491 u27 27) u91 91),(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨Z1771,Z5380,Z1771,Z1771⟩,⟨(R u113 Z2513 113),Z6380,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3246 128),Z7438,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z989,(R Z4916 u78 78),Z989,Z989⟩,⟨Z1962,(R (R Z5654 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2670,Z6713,Z2670,Z2670⟩,⟨Z3517,(R Z7661 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3608,(R (R Z7735 u30 30) u92 92),(R u65 Z24 65)⟩,⟨Z1009,(R (R Z4991 u27 27) u91 91),Z1009,Z1009⟩,⟨Z1988,(R (R Z5678 u27 27) u91 91),Z1988,Z1988⟩,⟨(R u113 Z2720 113),Z6782,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1276 u27 27),(R (R (R Z5129 u27 27) u78 78) u91 91),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5791,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z7023,Z2856,Z2856⟩⟩,⟨⟨(R u74 Z501 74),(R Z4184 u78 78),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1569 u78 78),(R (R Z5257 u27 27) u91 91),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2335 45),Z6152,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7357 u16 16) u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z810,Z4540,Z810,Z810⟩,⟨Z1833,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R Z6464 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3319,(R (R Z7502 u88 88) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,(R Z7782 u30 30),(R u65 Z62 65)⟩,⟨(R u87 Z1070 87),Z5019,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2032,(R (R Z5697 u27 27) u91 91),Z2032,Z2032⟩,⟨Z2770,(R Z6822 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨(R u74 Z1341 74),(R Z5149 u78 78),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u43 Z2222 43),Z5845,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z2883 128),(R Z7141 u30 30),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4274,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1618 87),Z5288,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6264 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3158,(R Z7384 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4588,Z883,Z883⟩,⟨Z1869,(R Z5494 u22 22),Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R Z6556 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3432,(R (R Z7569 u30 30) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,Z7837,(R u65 Z116 65)⟩,⟨Z1139,(R Z5062 u78 78),Z1139,Z1139⟩,⟨(R u8 Z2056 8),Z5731,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2789,Z6858,Z2789,Z2789⟩⟩,⟨⟨(R u87 Z343 87),Z3885,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1466,(R Z5177 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2246 43),Z5978,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2965,(R Z7304 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4473 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5358 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),Z6326,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3202,Z7421,Z3202,Z3202⟩⟩,⟨⟨Z932,Z4704,Z932,Z932⟩,⟨Z1913,Z5607,Z1913,Z1913⟩,⟨Z2651,Z6612,Z2651,Z2651⟩,⟨Z3465,(R (R Z7646 u88 88) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨(R u87 Z1192 87),(R Z5084 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2078,Z5766,Z2078,Z2078⟩,⟨(R u87 Z2828 87),(R Z6926 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4132 u22 22) u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1513,(R (R (R Z5210 u22 22) u27 27) u91 91),Z1513,Z1513⟩,⟨(R u109 Z2319 109),(R Z6056 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2990,(R (R Z7336 u16 16) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z724,(R (R Z4495 u27 27) u91 91),Z724,Z724⟩,⟨Z1778,Z5402,Z1778,Z1778⟩,⟨(R u113 Z2517 113),Z6406,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7444 u30 30) u92 92),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z993,Z4921,Z993,Z993⟩,⟨Z1967,(R (R Z5658 u27 27) u91 91),Z1967,Z1967⟩,⟨(R u124 Z2674 124),Z6723,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3525,(R Z7674 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7739 u30 30) u92 92),(R u65 Z28 65)⟩,⟨Z1031,(R (R Z4995 u27 27) u91 91),Z1031,Z1031⟩,⟨Z1992,(R (R Z5682 u27 27) u91 91),Z1992,Z1992⟩,⟨Z2736,Z6788,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z211 1),Z3818,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1299,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1299,Z1299⟩,⟨(R Z2178 u10 10),Z5801,(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R Z2864 u64 64),(R (R Z7059 u16 16) u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R (R Z4207 u27 27) u91 91),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨Z1576,Z5267,Z1576,Z1576⟩,⟨(R u45 Z2339 45),(R Z6238 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3115 45),(R (R Z7363 u16 16) u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4560,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1849,(R Z5458 u22 22),Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R Z6474 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3325,(R Z7507 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3658,(R Z7787 u30 30),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1077,Z5032,Z1077,Z1077⟩,⟨Z2043,(R (R Z5703 u27 27) u91 91),Z2043,Z2043⟩,⟨Z2775,(R Z6830 u30 30),Z2775,Z2775⟩⟩,⟨⟨(R Z272 u22 22),Z3873,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u74 Z1352 74),(R Z5153 u78 78),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u107 Z2232 107),Z5858,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),Z7160,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z573,(R (R (R Z4324 u22 22) u27 27) u91 91),Z573,Z573⟩,⟨(R (R Z1646 u16 16) u30 30),Z5299,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7389 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z907,Z4624,Z907,Z907⟩,⟨Z1876,(R Z5505 u22 22),Z1876,Z1876⟩,⟨(R u113 Z2605 113),(R Z6572 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3437,Z7586,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R Z5066 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2060,Z5743,Z2060,Z2060⟩,⟨Z2801,Z6871,Z2801,Z2801⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4073 u27 27) u91 91),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1488 u30 30),(R Z5183 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2299 45),(R Z5992 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2973 124),(R (R Z7311 u16 16) u30 30),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4478 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,Z5363,Z1731,Z1731⟩,⟨(R u49 Z2496 49),Z6342,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3234 u64 64),(R Z7426 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4720,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1930 109),Z5615,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2659 124),Z6658,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3491,(R (R Z7650 u88 88) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z177,Z3764,Z177,Z177⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5094 u22 22) u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2087,Z5770,Z2087,Z2087⟩,⟨(R u87 Z2832 87),Z6944,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z406,(R (R (R Z4144 u27 27) u78 78) u91 91),Z406,Z406⟩,⟨Z1517,(R Z5221 u22 22),Z1517,Z1517⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R (R Z7340 u16 16) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4499 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1782,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6422,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 Z3300 128),(R Z7449 u92 92),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z997,(R (R Z4940 u27 27) u91 91),Z997,Z997⟩,⟨Z1973,(R (R Z5663 u27 27) u91 91),Z1973,Z1973⟩,⟨(R u49 Z2687 49),(R Z6739 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3551,(R Z7679 u88 88),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3583,(R Z7700 u30 30),(R u1 Z9 1)⟩,⟨Z1002,(R Z4958 u22 22),Z1002,Z1002⟩,⟨Z1981,(R (R Z5668 u27 27) u91 91),Z1981,Z1981⟩,⟨(R u49 Z2700 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3773,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u8 Z1218 8),(R Z5116 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2099 u72 72),Z5777,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2843,(R Z6982 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),(R Z4160 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1552,(R (R Z5249 u27 27) u91 91),Z1552,Z1552⟩,⟨(R u109 Z2328 109),Z6116,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7346 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z758,(R (R Z4509 u27 27) u91 91),Z758,Z758⟩,⟨(R u43 Z1802 43),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2526 49),Z6436,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 Z3306 128),(R Z7457 u30 30),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7759 u92 92),(R u65 Z34 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5001 u27 27) u91 91),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2018,(R (R Z5688 u27 27) u91 91),Z2018,Z2018⟩,⟨(R Z2756 u22 22),Z6800,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3828,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1306 u91 91),(R Z5139 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2210 43),Z5818,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2869,(R Z7110 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u43 Z519 43),Z4224,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5272,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2361 109),(R (R Z6248 u16 16) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3141 109),(R (R Z7368 u16 16) u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4574,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R Z5480 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z6494 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3373,(R Z7528 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R Z7794 u30 30),(R u65 Z71 65)⟩,⟨Z1126,Z5050,Z1126,Z1126⟩,⟨Z2049,Z5711,Z2049,Z2049⟩,⟨Z2780,(R Z6843 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3878,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1427,(R Z5165 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2237 107),Z5868,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,(R (R Z7297 u16 16) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z4422 u27 27) u91 91),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5340 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6304 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3186 128),(R Z7402 u30 30),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z923,Z4677,Z923,Z923⟩,⟨(R Z1887 u108 108),(R (R Z5592 u27 27) u91 91),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2617 113),(R Z6582 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3455,Z7606,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨(R u87 Z1185 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u8 Z2065 8),Z5755,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2816,Z6893,Z2816,Z2816⟩⟩,⟨⟨(R u8 Z360 8),Z4100,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1493,(R (R Z5196 u27 27) u91 91),Z1493,Z1493⟩,⟨(R u45 Z2311 45),Z6008,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z2983 124),(R (R Z7323 u16 16) u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4488 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1768,Z5375,Z1768,Z1768⟩,⟨(R u113 Z2509 113),(R Z6366 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3239 128),(R Z7434 u92 92),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4911 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1949,Z5645,Z1949,Z1949⟩,⟨(R u124 Z2665 124),Z6690,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3500,(R (R Z7656 u30 30) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7728,(R u65 Z21 65)⟩,⟨Z1006,(R Z4962 u22 22),Z1006,Z1006⟩,⟨Z1985,(R (R Z5674 u27 27) u91 91),Z1985,Z1985⟩,⟨(R u113 Z2714 113),(R Z6776 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3795,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5126 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5784,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R Z7003 u30 30),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z495 74),(R Z4172 u78 78),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1563,(R (R Z5253 u27 27) u91 91),Z1563,Z1563⟩,⟨(R u45 Z2332 45),(R Z6134 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7354 u16 16) u92 92),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z775,Z4514,Z775,Z775⟩,⟨(R u107 Z1827 107),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),(R (R Z6456 u88 88) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 Z3314 128),Z7477,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R Z7773 u30 30),(R u1 Z41 1)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5011,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2025,(R (R Z5693 u27 27) u91 91),Z2025,Z2025⟩,⟨Z2764,(R (R Z6819 u88 88) u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1316,(R Z5146 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2217 43),Z5837,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 Z2877 128),(R (R Z7128 u30 30) u92 92),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4248,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1612 87),Z5280,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6258 u16 16) u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3150 109),(R Z7377 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4583,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1864,(R Z5490 u22 22),Z1864,Z1864⟩,⟨(R u49 Z2579 49),(R (R Z6534 u30 30) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3394,(R Z7535 u30 30),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,Z7804,(R u1 Z92 1)⟩,⟨Z1130,(R Z5057 u78 78),Z1130,Z1130⟩,⟨(R u8 Z2053 8),Z5718,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2785,(R Z6852 u30 30),Z2785,Z2785⟩⟩,⟨⟨(R u87 Z340 87),Z3882,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z5173 u78 78),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z5968 u16 16),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨Z2956,(R Z7301 u16 16),Z2956,Z2956⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4470 u27 27) u91 91),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z5355 u27 27) u91 91),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u128 Z2481 128),(R Z6312 u92 92),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨(R u128 Z3197 128),Z7409,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z928,Z4695,Z928,Z928⟩,⟨(R u45 Z1892 45),(R (R Z5597 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2635,(R Z6590 u30 30),Z2635,Z2635⟩,⟨Z3462,(R Z7641 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3756,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1189 87),(R Z5081 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u8 Z2069 8),Z5761,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2822 87),(R (R Z6922 u16 16) u92 92),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u8 Z369 8),Z4120,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1499,Z5203,Z1499,Z1499⟩,⟨(R u109 Z2315 109),(R Z6040 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2987 124),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R (R Z4492 u27 27) u91 91),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨Z1772,Z5381,Z1772,Z1772⟩,⟨(R u113 Z2514 113),Z6388,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3250,Z7440,Z3250,Z3250⟩⟩,⟨⟨Z990,(R Z4917 u78 78),Z990,Z990⟩,⟨Z1964,(R (R Z5655 u27 27) u91 91),Z1964,Z1964⟩,⟨(R u124 Z2671 124),(R Z6715 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3519,(R Z7667 u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3609,(R (R Z7736 u30 30) u92 92),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z4992 u27 27) u91 91),Z1018,Z1018⟩,⟨Z1989,(R (R Z5679 u27 27) u91 91),Z1989,Z1989⟩,⟨(R u113 Z2725 113),(R Z6783 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1278 u27 27),(R (R (R Z5130 u27 27) u78 78) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2155,Z5792,Z2155,Z2155⟩,⟨Z2859,Z7024,Z2859,Z2859⟩⟩,⟨⟨(R u74 Z505 74),(R Z4188 u78 78),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R Z1571 u78 78),Z5258,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2336 45),Z6156,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,(R (R Z7358 u16 16) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z813,Z4548,Z813,Z813⟩,⟨Z1837,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z6466 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3320,(R (R Z7503 u30 30) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3653,(R Z7783 u30 30),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u87 Z1071 87),Z5020,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2034,(R (R Z5698 u27 27) u91 91),Z2034,Z2034⟩,⟨Z2772,(R Z6823 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z249 8),Z3861,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u74 Z1343 74),(R Z5150 u78 78),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u43 Z2223 43),Z5852,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2889 u88 88),Z7152,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4321 u22 22) u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1621 u91 91),Z5291,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6270 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3163,(R Z7385 u16 16),Z3163,Z3163⟩⟩,⟨⟨(R Z904 u22 22),Z4592,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1870,(R Z5495 u22 22),Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R Z6562 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,(R Z7572 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,Z7843,(R u65 Z117 65)⟩,⟨Z1140,(R Z5063 u78 78),Z1140,Z1140⟩,⟨Z2057,Z5733,Z2057,Z2057⟩,⟨Z2792,Z6863,Z2792,Z2792⟩⟩,⟨⟨Z344,Z3886,Z344,Z344⟩,⟨Z1477,(R Z5178 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z5980,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2966,(R Z7305 u16 16),Z2966,Z2966⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4474 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5359 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),Z6328,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3209,(R Z7423 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z933,Z4706,Z933,Z933⟩,⟨(R u109 Z1918 109),Z5609,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2652 u60 60),Z6616,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3467,(R (R Z7647 u88 88) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z165,Z3761,Z165,Z165⟩,⟨(R u87 Z1193 87),(R Z5086 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2080,Z5767,Z2080,Z2080⟩,⟨(R u87 Z2829 87),(R Z6928 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R Z4141 u27 27) u78 78) u91 91),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1514,(R Z5214 u22 22),Z1514,Z1514⟩,⟨(R u109 Z2320 109),(R Z6066 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2991,(R (R Z7337 u16 16) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4496 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,Z5408,Z1779,Z1779⟩,⟨(R u113 Z2518 113),(R Z6410 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7445 u92 92),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z994,(R (R Z4925 u27 27) u91 91),Z994,Z994⟩,⟨Z1969,(R (R Z5659 u27 27) u91 91),Z1969,Z1969⟩,⟨Z2677,Z6725,Z2677,Z2677⟩,⟨Z3545,(R Z7675 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7742 u92 92),(R u65 Z29 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4996 u27 27) u91 91),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1993,(R (R Z5683 u27 27) u91 91),Z1993,Z1993⟩,⟨Z2742,Z6790,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1301 u91 91),(R (R (R Z5134 u27 27) u78 78) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u74 Z2199 74),Z5807,(R u74 Z2199 74),(R u74 Z2199 74)⟩,⟨(R Z2865 u64 64),(R Z7062 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R (R Z4208 u27 27) u91 91),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1582,Z5268,Z1582,Z1582⟩,⟨(R u109 Z2356 109),(R Z6240 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3121 45),(R (R Z7364 u16 16) u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z826 u78 78),Z4562,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1850,(R Z5459 u22 22),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z6476 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3327,(R Z7512 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3660,(R Z7788 u30 30),(R u65 Z67 65)⟩,⟨Z1078,Z5035,Z1078,Z1078⟩,⟨Z2044,(R (R Z5704 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2776,Z6833,Z2776,Z2776⟩⟩,⟨⟨Z283,Z3874,Z283,Z283⟩,⟨(R u74 Z1353 74),(R Z5155 u78 78),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u107 Z2233 107),Z5859,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R Z7293 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R Z4340 u22 22),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5302,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2435,(R Z6288 u16 16),Z2435,Z2435⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7392 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z908 u22 22),Z4636,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1879,(R (R Z5587 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R Z6574 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3439,(R Z7595 u92 92),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),(R Z5067 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2061,Z5745,Z2061,Z2061⟩,⟨Z2804,Z6872,Z2804,Z2804⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4074 u27 27) u91 91),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1489 u30 30),(R Z5185 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2300 45),(R Z5994 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2975 124),(R Z7314 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4480 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,Z5366,Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z6344,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3235 u64 64),(R Z7428 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4730,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1931 109),Z5616,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,Z6660,Z2660,Z2660⟩,⟨Z3493,(R (R Z7652 u30 30) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z181,Z3765,Z181,Z181⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5095 u22 22) u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2092,Z5772,Z2092,Z2092⟩,⟨(R u87 Z2833 87),(R (R Z6972 u88 88) u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4148 u78 78),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1518,(R (R Z5235 u27 27) u91 91),Z1518,Z1518⟩,⟨(R u109 Z2324 109),Z6092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3011 43),(R (R Z7341 u16 16) u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z751,(R (R Z4500 u27 27) u91 91),Z751,Z751⟩,⟨Z1784,(R Z5435 u22 22),Z1784,Z1784⟩,⟨Z2522,Z6424,Z2522,Z2522⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7450 u92 92),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨Z998,Z4942,Z998,Z998⟩,⟨Z1975,(R (R Z5664 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u49 Z2688 49),Z6740,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3553,(R Z7682 u88 88),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38403 ok38403)
