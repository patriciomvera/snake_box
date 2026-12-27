import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s41139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105067245805) (lf 1099008062188847212) (lf 57349)) (node (lf 1008911880453079192) (lf 113262785298510) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592287) (lf 9372026940224896368670) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 950357389721616432) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740061028098481635332) (lf 3211559) (lf 12617859114) (lf 9740061028098481635332)) (node (lf 128104984289445) (lf 1135039060579942512) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259986953) (lf 1144037462198173792) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 6493884492663606050824) (lf 16577798375) (lf 16577798375))) (node (node (lf 14026924169) (lf 3408225) (lf 15570796648) (lf 14026924169)) (node (lf 16040386703) (lf 8265096191712208519192) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192783) (lf 9372026969911710318676) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856897103) (lf 882793497290637324) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10330573028832560988180) (lf 107212987154460) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 134702591025301) (lf 1135020364117164060) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 950367283447365652) (lf 5973385241) (lf 5973385241)) (node (lf 13724904574675183108148) (lf 96766955749396) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1597579) (lf 1148555359906676926) (lf 8707655926492527198244) (lf 1597579)) (node (lf 95119098552453) (lf 1135006070465789987) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047669808) (lf 9371756729744811786280) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942187) (lf 1062965522482430002) (lf 942187) (lf 942187))) (node (node (lf 13490135177) (lf 3227955) (lf 1071960077219250224) (lf 13490135177)) (node (lf 1417387) (lf 1143997876691763224) (lf 1417387) (lf 1417387)) (node (lf 128106595131529) (lf 8265069185507607035956) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 10738532360) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 936845490254889096) (lf 3178861) (lf 129756331606096) (lf 936845490254889096)) (node (lf 12953460909) (lf 954849988058529820) (lf 12953460909) (lf 12953460909)) (node (lf 696403) (lf 1004396184519131144) (lf 696403) (lf 696403)) (node (lf 140203773452495) (lf 8707655913298387664908) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119309428072601) (lf 116559171977244) (lf 119309428072601) (lf 119309428072601)) (node (lf 11437512781245633052694) (lf 7600815249972386922526) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1007709) (lf 122608298491966) (lf 1007709) (lf 1007709)) (node (lf 139104664330421) (lf 134150351650836) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 8560226089090658467876) (lf 10000343173)) (node (lf 1035920284480454790) (lf 1080971125838446656) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 565315) (lf 8855446054063609479208) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 116011631607876) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3342661) (lf 846777896961245234) (lf 13624500363)) (node (lf 103915728511141) (lf 8264898033328603856920) (lf 103915728511141) (lf 103915728511141)) (node (lf 5033730061) (lf 8855337980866691924032) (lf 5033730061) (lf 5033730061)) (node (lf 7449960491) (lf 6789194527430081380360) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 105564659515420) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1004392886252634124) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992464) (lf 134149814779916) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269907) (lf 864780749256523806) (lf 1269907) (lf 1269907)) (node (lf 101716973658265) (lf 7379508364282998194206) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 950363985986175012) (lf 1728715) (lf 1728715)) (node (lf 16577798329) (lf 828759099197292592) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 101166210285606) (lf 9597689991)) (node (lf 57728185999397) (lf 1144027568137027662) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276495052932) (lf 1008911881190768704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 14161674320) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480967) (lf 3375445) (lf 104465953177656) (lf 10671480967)) (node (lf 12819243179) (lf 9297969744653746339864) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929432590) (lf 9372026958916594040896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 8560226073697495678984) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087250813060) (lf 734173610880778264) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325255864341) (lf 900825483422728220) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827033) (lf 950360685974847502) (lf 1827033) (lf 1827033)) (node (lf 1990771) (lf 12617629710) (lf 1990771) (lf 1990771))) (node (node (lf 88521357582479) (lf 94569275613224) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126004373065187482) (lf 8855337962174994251806) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 761885) (lf 116011094556710) (lf 761885) (lf 761885)) (node (lf 16980599027) (lf 104466222415934) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054572732) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 417827) (lf 123158389948512) (lf 417827) (lf 417827)) (node (lf 1581247) (lf 900814494748966952) (lf 1581247) (lf 1581247)) (node (lf 123709890896033) (lf 950367285326413872) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9740205152083657170948) (lf 3162411) (lf 9003056036550084984874) (lf 9740205152083657170948)) (node (lf 128105521225897) (lf 1144052856904466556) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874249) (lf 7600923348458071916596) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 6051171642093026263048) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879424137) (lf 3514795) (lf 134153170223166) (lf 11879424137)) (node (lf 1071953479747289230) (lf 8855446045267516456984) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192777) (lf 9372081019704308629600) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995278) (lf 7231862344203410636812) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 84122774184073) (lf 13087637532) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702322458773) (lf 1135023662652096540) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272277) (lf 1098994317488193556) (lf 15101272277) (lf 15101272277)) (node (lf 16443662517) (lf 7010591491709087449108) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1089541) (lf 3195139) (lf 97867541135396) (lf 1089541)) (node (lf 99517413499013) (lf 900827140743299136) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926222979120) (lf 8265006128515753967656) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925349) (lf 14966734898) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3424567) (lf 107763951239216) (lf 1006739467)) (node (lf 15772000427) (lf 7084261376612771282968) (lf 15772000427) (lf 15772000427)) (node (lf 7969930299079227113608) (lf 8855392017465150701620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145189) (lf 846766899026231304) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 3408241) (lf 129757942218856) (lf 10134659219)) (node (lf 1450153) (lf 1144001175226662940) (lf 1450153) (lf 1450153)) (node (lf 1990867) (lf 1004403881100640264) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017742) (lf 101164465455116) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7969822186296669536392) (lf 131952334995484) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543157) (lf 9297915704756752678942) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 1728672) (lf 1007691) (lf 1007691)) (node (lf 8523800691) (lf 828752502127525924) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11074117765) (lf 3293453) (lf 130852890460196) (lf 11074117765)) (node (lf 22542605918217) (lf 1144021520621748288) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 9372026945722454507560) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 130856045215854) (lf 7315726437) (lf 7315726437))) (node (node (lf 1946263557) (lf 3424585) (lf 12617924658) (lf 1946263557)) (node (lf 130304007577741) (lf 810742501127651352) (lf 130304007577741) (lf 130304007577741)) (node (lf 7315529741) (lf 8265069192104676802624) (lf 7315529741) (lf 7315529741)) (node (lf 15906726059) (lf 8560081958509419560968) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190675) (lf 3539325) (lf 99516071190675) (lf 99516071190675)) (node (lf 133602810945683) (lf 123156845821980) (lf 133602810945683) (lf 133602810945683)) (node (lf 9003002017000365523092) (lf 1004410478438940684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 6125057700878335901710) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1279072873654468628) (lf 954852741804097566) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953526425) (lf 8855247890182446678046) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 1044957720103157796) (lf 1663131) (lf 1663131)) (node (lf 15638143161) (lf 1062946279820984368) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 10134610055) (lf 3359007) (lf 8560226090190170095654) (lf 10134610055)) (node (lf 57727649128457) (lf 1080980471888609364) (lf 57727649128457) (lf 57727649128457)) (node (lf 4899528711) (lf 1080973873275338824) (lf 4899528711) (lf 4899528711)) (node (lf 15906676901) (lf 1099005866588143720) (lf 15906676901) (lf 15906676901))) (node (node (lf 1695887) (lf 3490133) (lf 127555697705016) (lf 1695887)) (node (lf 11879637135) (lf 7822284261949826400280) (lf 11879637135) (lf 11879637135)) (node (lf 131405532684431) (lf 8855392028460266979400) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091565) (lf 129751499767816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 253975) (lf 864780748853870616) (lf 253975) (lf 253975)) (node (lf 101716973740181) (lf 1080969471201902620) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728711) (lf 950363984509779982) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 747685509006147604) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191210140627843072142) (lf 878307491728326696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953559221) (lf 8265069173412979130398) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 1044957720237375526) (lf 16980353237) (lf 16980353237)) (node (lf 17114816747) (lf 129754989854828) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 8560036937906308562980) (lf 1335429)) (node (lf 1466531) (lf 139651064365182) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 1080958479844114472) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 14161412144) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 92919001325703) (lf 3309867) (lf 97868346441776) (lf 92919001325703)) (node (lf 8560081976655523119240) (lf 810731499300290584) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 9298023803242437673012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 81372987424776) (lf 1908841) (lf 1908841))) (node (node (lf 14027202701) (lf 3228003) (lf 127556503011396) (lf 14027202701)) (node (lf 62126769446953) (lf 9372026936926361485336) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353743) (lf 1004380791356112904) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 8781388846397831544844) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101715094462601) (lf 107214463729692) (lf 101715094462601) (lf 101715094462601)) (node (lf 9002839869819446395028) (lf 1144037459110920220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 122606553661476) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 1098981673104474132) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 101166076067876) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 954870336271843392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288670369) (lf 8265042157312772997160) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925351) (lf 1044951124375568440) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3408193) (lf 114361021104176) (lf 5033517067)) (node (lf 97318390292621) (lf 8264852997332330070040) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443753096) (lf 9298167918430513791028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145161) (lf 90169080578056) (lf 16175145161) (lf 16175145161))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 134156257230956) (lf 7748434236364146507923)) (node (lf 1974449) (lf 900812289282998300) (lf 1974449) (lf 1974449)) (node (lf 102762974726248130400632900) (lf 1044957718224109576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 1071960074803331084) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080612379) (lf 138546787147804) (lf 2080612379) (lf 2080612379)) (node (lf 4362543129) (lf 900814494077878302) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 1004396186398179364) (lf 1827037) (lf 1827037)) (node (lf 974951) (lf 1071946882005975076) (lf 974951) (lf 974951)))) (node (node (node (lf 13221798021) (lf 3391763) (lf 6789194543922755797030) (lf 13221798021)) (node (lf 57727649128487) (lf 1080973874818842696) (lf 57727649128487) (lf 57727649128487)) (node (lf 55531042054213) (lf 954862088592457780) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852630117) (lf 1540191) (lf 7852630117) (lf 7852630117))) (node (node (lf 94567463469188) (lf 3375437) (lf 127555295051826) (lf 94567463469188)) (node (lf 130304812884109) (lf 1080958478770372632) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688330010636) (lf 8265096213702441074752) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 9224444023324234301610) (lf 846777894142672904) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 3441023) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638579237) (lf 864790088797028380) (lf 31339638579237) (lf 31339638579237)) (node (lf 680007) (lf 14966423564) (lf 680007) (lf 680007)) (node (lf 132507057856721) (lf 846767998940528654) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302559) (lf 1080950779503992862) (lf 1302559) (lf 1302559)) (node (lf 12819341483) (lf 7600923336363444011038) (lf 12819341483) (lf 12819341483)) (node (lf 6510321749) (lf 1098994318561935396) (lf 6510321749) (lf 6510321749)) (node (lf 1108019664322756792) (lf 936846589766008882) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 134151559610406) (lf 13356032135)) (node (lf 92919941079177) (lf 1144030866671910996) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 1080977171810222158) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1099008065611399276) (lf 1892455) (lf 1892455))) (node (node (lf 13892706439) (lf 3424599) (lf 936856487249707076) (lf 13892706439)) (node (lf 12819194023) (lf 9371810764144247308312) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125265038) (lf 9371954905720602493000) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152620) (lf 6493893502061884063756) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671546515) (lf 1008895936929988632) (lf 10671546515) (lf 10671546515)) (node (lf 99517816152213) (lf 954873077803057180) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826967) (lf 122606285127700) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 10738630676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123705863954585) (lf 1135014319756378152) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980091061) (lf 8265096195010743402526) (lf 16980091061) (lf 16980091061)) (node (lf 1040479) (lf 14966636582) (lf 1040479) (lf 1040479)) (node (lf 2072701) (lf 13154648132) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335431) (lf 14093884494345342271550) (lf 6789194542823244169252) (lf 1335431)) (node (lf 10773348921001831055364) (lf 927848737702264884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17114325151) (lf 7822230227550390878248) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 950363986925699122) (lf 942181) (lf 942181))) (node (node (lf 13490004101) (lf 3244337) (lf 101166881374256) (lf 13490004101)) (node (lf 163830118498314) (lf 954846689523630104) (lf 163830118498314) (lf 163830118498314)) (node (lf 114912455614601) (lf 8855337974269622157364) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 828750301493657608) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14027202721) (lf 3211625) (lf 8707908152260916215888) (lf 14027202721)) (node (lf 167133284139057) (lf 810734797835190300) (lf 167133284139057) (lf 167133284139057)) (node (lf 15101206729) (lf 950349690455752712) (lf 15101206729) (lf 15101206729)) (node (lf 16175194319) (lf 8707610877302113878028) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715094446217) (lf 107215269134364) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228325415) (lf 774711505487986718) (lf 4228325415) (lf 4228325415)) (node (lf 14564270233) (lf 116010423418930) (lf 14564270233) (lf 14564270233)) (node (lf 16443547829) (lf 114359142055956) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 104464611000356) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 1008913531800387648) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 869299194305052832) (lf 8855364989270316662824) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990891) (lf 14161477688) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3547567) (lf 8781713125362212110384) (lf 13624254603)) (node (lf 130303739125925) (lf 774711505085333528) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772278987) (lf 9372080995515052818484) (lf 15772278987) (lf 15772278987)) (node (lf 8855486620552901755048) (lf 8560036922513145774088) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46731190509587) (lf 3449251) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686381) (lf 1080956277062172700) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206597) (lf 14966390792) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722695761) (lf 114358605185036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080595979) (lf 94568940027934) (lf 2080595979) (lf 2080595979)) (node (lf 31339638497305) (lf 1080958479173025822) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810587) (lf 950360687451242532) (lf 1810587) (lf 1810587)) (node (lf 17114783987) (lf 11141382182) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 8707655927592038826022) (lf 2617319431)) (node (lf 31339370061861) (lf 954876383787122766) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276696404162) (lf 1144013272942362676) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564517) (lf 1099000917779185732) (lf 7852564517) (lf 7852564517))) (node (node (lf 1216014781350232070) (lf 3408207) (lf 882808893406216248) (lf 1216014781350232070)) (node (lf 8707709976289488486540) (lf 7379508360984463310872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028331806735) (lf 8855446067257749012544) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389533805) (lf 936852085713534984) (lf 8389533805) (lf 8389533805))) (node (node (lf 954846693886673028) (lf 13086515228) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987412517) (lf 1008905279020367900) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 1004392886386851854) (lf 581655) (lf 581655)) (node (lf 8892402629997261095088) (lf 7674638246268285353998) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10551960982613777367054) (lf 1134996726899245086) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16845873331) (lf 9298023791147809767454) (lf 16845873331) (lf 16845873331)) (node (lf 761941) (lf 1004399485067329574) (lf 761941) (lf 761941)) (node (lf 8523849851) (lf 936849888300892216) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 40133852209159) (lf 3227941) (lf 96768432144426) (lf 40133852209159)) (node (lf 128105521160359) (lf 1135030264486920288) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486430125394151096454) (lf 1135023665873649748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 15973736558) (lf 7449927719) (lf 7449927719))) (node (node (lf 11879440525) (lf 3391835) (lf 1071971073140834384) (lf 11879440525)) (node (lf 16040583339) (lf 9371846792941266337816) (lf 16040583339) (lf 16040583339)) (node (lf 6510223439) (lf 8855446078252865290324) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 1135014318682636312) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916265447573) (lf 1144024264971190300) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002143725928598) (lf 950357387842568212) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329300565) (lf 90169885884436) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12953329817) (lf 105564659515427) (lf 12953329817) (lf 12953329817)) (node (lf 139101174472877) (lf 8855446048566051340318) (lf 139101174472877) (lf 139101174472877)) (node (lf 2089183) (lf 1062972119015325738) (lf 2089183) (lf 2089183)) (node (lf 1711436586065756252) (lf 1062977066146562152) (lf 1711436586065756252) (lf 1711436586065756252)))))) (node (node (node (node (node (lf 90117) (lf 139104664527037) (lf 15839002732) (lf 90117)) (node (lf 303139) (lf 116559776604244) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 9372080983420424912926) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 1004403883784994864) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9740205143286557491204) (lf 3227943) (lf 7674728333653995716650) (lf 9740205143286557491204)) (node (lf 101716168319113) (lf 1144046257687216240) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 1135039059036438640) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 7231754255613330292744) (lf 15638257863) (lf 15638257863))) (node (node (lf 11879587983) (lf 3440993) (lf 15839232108) (lf 11879587983)) (node (lf 16040583311) (lf 8855392002071987912728) (lf 16040583311) (lf 16040583311)) (node (lf 6510223433) (lf 9372081013107238862932) (lf 6510223433) (lf 6510223433)) (node (lf 69826572574799) (lf 936836692819181580) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573028832560988168) (lf 92369915805724) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103915996881045) (lf 1144027563506122780) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288969) (lf 1044951121959649300) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101521842143284) (lf 846774596413046804) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1335443) (lf 1148553160883421374) (lf 8781442902787499622436) (lf 1335443)) (node (lf 125905692598437) (lf 1135006070465912884) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028280) (lf 7379562412976084877352) (lf 175926223028280) (lf 175926223028280)) (node (lf 942147) (lf 1071972721737187378) (lf 942147) (lf 942147))) (node (node (lf 13490266249) (lf 3277107) (lf 12617908272) (lf 13490266249)) (node (lf 11611234443) (lf 6198817661073102192664) (lf 11611234443) (lf 11611234443)) (node (lf 128107668971721) (lf 9298086853637220974644) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404841) (lf 6125057697579801018376) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 936845490254872712) (lf 3162479) (lf 130855843250256) (lf 936845490254872712)) (node (lf 1450157) (lf 1008893184392282140) (lf 1450157) (lf 1450157)) (node (lf 679955) (lf 1004399483054063624) (lf 679955) (lf 679955)) (node (lf 17114718439) (lf 8781442889593360089100) (lf 17114718439) (lf 17114718439))) (node (node (lf 6789122479188201341064) (lf 116561319460892) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437512784544570589206) (lf 7822176178857304195102) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 761883) (lf 127558315409512) (lf 761883) (lf 761883)) (node (lf 134705544077493) (lf 747687708834709540) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 8781587017975575740452) (lf 11074084997)) (node (lf 1384489) (lf 1135012670153392192) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 9298167911833444024360) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 116012436914256) (lf 1597603) (lf 1597603))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 101167015591986) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 8855193843688383250456) (lf 97318390243469) (lf 97318390243469)) (node (lf 7315480589) (lf 9298059838636526469184) (lf 7315480589) (lf 7315480589)) (node (lf 16040960235) (lf 846773496096096264) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 3416479) (lf 46731190509573) (lf 46731190509573)) (node (lf 11289920812058490978322) (lf 109962706092060) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8117540287063797563540) (lf 1004396184787566604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510795824) (lf 738678309348737038) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269899) (lf 878307491057238046) (lf 1269899) (lf 1269899)) (node (lf 12416622761) (lf 7600869293167915466782) (lf 12416622761) (lf 12416622761)) (node (lf 2056403) (lf 950367284521107492) (lf 2056403) (lf 2056403)) (node (lf 16443580633) (lf 103365905481776) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 936852087726800934) (lf 10134560903)) (node (lf 57727112224777) (lf 1008922875703066708) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 1080969475228827712) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 14966980688) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171591) (lf 3391829) (lf 107764488110136) (lf 1171591)) (node (lf 11879669903) (lf 9371756720948718764056) (lf 11879669903) (lf 11879669903)) (node (lf 131405666967755) (lf 9372081002112122585152) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639725) (lf 114358336749576) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 878288798956634136) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 927847081589604380) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 1004403881503293454) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 8781532962685419290638) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191075032088930599054) (lf 107213927809064) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126004373065121946) (lf 9298059819944828796958) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389369885) (lf 122608164323366) (lf 8389369885) (lf 8389369885)) (node (lf 16980599019) (lf 107764757299268) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1106053) (lf 1139548160517701820) (lf 6789149506826970382372) (lf 1106053)) (node (lf 1351843) (lf 131954482970736) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 927836092513239080) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 1004410480854859824) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10268778631) (lf 3195179) (lf 134151828045866) (lf 10268778631)) (node (lf 128105521160329) (lf 711652306021744664) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 7822284277342989189172) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 6124958618387998687240) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026907785) (lf 3539297) (lf 8560226106682844512324) (lf 14026907785)) (node (lf 1071961176731369614) (lf 9298167903037351002136) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573321) (lf 9372081028500401651824) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 7674584201973245181964) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 101715094462613) (lf 98959536447516) (lf 101715094462613) (lf 101715094462613)) (node (lf 6936804533563976614036) (lf 1144030862041055260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564368585) (lf 14161182740) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576213) (lf 101165002326036) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 872488965) (lf 3227907) (lf 846777896021721124) (lf 872488965)) (node (lf 125906229502117) (lf 927847087293972544) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421857) (lf 8855301938875533361192) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990885) (lf 116011094704184) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3506487) (lf 8560226095687728234544) (lf 2885787659)) (node (lf 1400971) (lf 7379409281792660979736) (lf 1400971) (lf 1400971)) (node (lf 8560226109437932765320) (lf 9298113875234985246772) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 7231862342004387381256) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403094675) (lf 3457393) (lf 130857453863016) (lf 10403094675)) (node (lf 16174686377) (lf 94569274605596) (lf 16174686377) (lf 16174686377)) (node (lf 1728659) (lf 116011094310920) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 882808890453426188) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576584) (lf 131954482479132) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825639465) (lf 9371702681051725103134) (lf 3825639465) (lf 3825639465)) (node (lf 614427) (lf 1826976) (lf 614427) (lf 614427)) (node (lf 974963) (lf 882795697656070180) (lf 974963) (lf 974963)))) (node (node (node (lf 13221601413) (lf 3162383) (lf 134151425392676) (lf 13221601413)) (node (lf 57727112241189) (lf 927851487487967304) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 9372080988917983051816) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 134154580099188) (lf 7852597349) (lf 7852597349))) (node (node (lf 1206980094170578948) (lf 3457353) (lf 104465550524466) (lf 1206980094170578948)) (node (lf 103915460010125) (lf 864785696656195608) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315431437) (lf 8855365002464456196160) (lf 7315431437) (lf 7315431437)) (node (lf 16846282987) (lf 8781442887394336833544) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308920467) (lf 131952938975260) (lf 16308920467) (lf 16308920467)) (node (lf 729159) (lf 1044957718492545036) (lf 729159) (lf 729159)) (node (lf 132507192107217) (lf 7231862345302922264590) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1279072873654468620) (lf 954870333990141982) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12416524441) (lf 9297969747952281223198) (lf 12416524441) (lf 12416524441)) (node (lf 2056347) (lf 1062965521542905892) (lf 2056347) (lf 2056347)) (node (lf 135256306680024) (lf 1071953479075741744) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 127554489745446) (lf 11208351879)) (node (lf 57728185999369) (lf 1135023665269669972) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302181895) (lf 1135017068803883080) (lf 5302181895) (lf 5302181895)) (node (lf 16443547845) (lf 15570985064) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 3539285) (lf 129754720993336) (lf 10671480971)) (node (lf 16040468647) (lf 8265006119719660945432) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297862) (lf 9298113886230101524552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 134149546344456) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893331) (lf 878307490654584856) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025331) (lf 1135012667535654940) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023635) (lf 1004407180038225934) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 801728704534691860) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140077751713934) (lf 927848736896958504) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 8855364983772758523934) (lf 12953559213) (lf 12953559213)) (node (lf 138553499295956) (lf 1062965521677123622) (lf 138553499295956) (lf 138553499295956)) (node (lf 2089211) (lf 1540256) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1597573) (lf 14093884496544902529118) (lf 91270471270436) (lf 1597573)) (node (lf 1351717) (lf 864790095440904244) (lf 1351717) (lf 1351717)) (node (lf 1564831) (lf 1135001675372658728) (lf 1564831) (lf 1564831)) (node (lf 1013431976446263456) (lf 14966718512) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 110511187370119) (lf 3326251) (lf 846777896827027504) (lf 110511187370119)) (node (lf 8560118009301034123400) (lf 864774695634042904) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 9371810779537410097204) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454227529) (lf 738678308946083848) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879587977) (lf 3309923) (lf 129755526299716) (lf 11879587977)) (node (lf 167130062790696) (lf 9372080980121890029592) (lf 167130062790696) (lf 167130062790696)) (node (lf 15101206735) (lf 950340894362599432) (lf 15101206735) (lf 15101206735)) (node (lf 16175194343) (lf 6494001588452941152268) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520954912905) (lf 105557411520540) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857885867424645268) (lf 1135039055815114780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843417) (lf 122606687879206) (lf 1843417) (lf 1843417)) (node (lf 16980549845) (lf 12617678868) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1044938478649671716) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 1008911876090232867) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7121298999747529801888) (lf 8855337967672552390696) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1990887) (lf 1062965522885083192) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3440961) (lf 8707908134668730171440) (lf 9597722763)) (node (lf 130304007577771) (lf 8855148807692109463576) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 9371954894725486215220) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 6272640657369000624136) (lf 16175145129) (lf 16175145129))) (node (node (lf 1220629) (lf 3228021) (lf 134156391448686) (lf 1220629)) (node (lf 11879686313) (lf 927833887449874460) (lf 11879686313) (lf 11879686313)) (node (lf 102762089264516544363790356) (lf 1062965519663857672) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 12617613324) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946378259) (lf 138551552344092) (lf 1946378259) (lf 1946378259)) (node (lf 3825541145) (lf 927836091842150430) (lf 3825541145) (lf 3825541145)) (node (lf 1810643) (lf 950356289404665892) (lf 1810643) (lf 1810643)) (node (lf 2023667) (lf 11007164452) (lf 2023667) (lf 2023667)))) (node (node (node (lf 7231862348606289805445) (lf 3227925) (lf 846773498109362214) (lf 7231862348606289805445)) (node (lf 31338833174537) (lf 1135017070347386952) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 1008905284121002036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1827004) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3391821) (lf 129754318340146) (lf 1171471)) (node (lf 6936768500368374268044) (lf 1135001674298916888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285802479628) (lf 8855392024062220468288) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1941613) (lf 8560117987306438590472) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3473791) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579221) (lf 900818886352863260) (lf 31339638579221) (lf 31339638579221)) (node (lf 974931) (lf 950340894765252622) (lf 974931) (lf 974931)) (node (lf 132507057856689) (lf 7231871352502177021966) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960965571011592206) (lf 1080953531370700830) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819341467) (lf 7822284265248361283614) (lf 12819341467) (lf 12819341467)) (node (lf 794717) (lf 14161313828) (lf 794717) (lf 794717)) (node (lf 135255501242552) (lf 11946688562) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 7231916403891613597738) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 1080987066810892384) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 1135020367338766414) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 15839420524) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892837519) (lf 3473751) (lf 1044942878306795588) (lf 13892837519)) (node (lf 11476983951) (lf 7822320290746845429784) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 8265096221399022469198) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399415980) (lf 846754804666581004) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10671546503) (lf 1008913529116033048) (lf 10671546503) (lf 10671546503)) (node (lf 134702322573477) (lf 1008916274136809500) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023623) (lf 950349691261059092) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 846766899831537684) (lf 2007157) (lf 2007157))) (node (node (lf 12953329823) (lf 1144021519011135528) (lf 12953329823) (lf 12953329823)) (node (lf 16980091053) (lf 8855392005370522796062) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 1004399485335765034) (lf 778271) (lf 778271)) (node (lf 68727732084845) (lf 1044949473497514064) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 1597575) (lf 115457101795695841518534718) (lf 846773497975144484) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1008905283517022260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 8264952085320225423400) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 950367285460631602) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3309873) (lf 882808892869345328) (lf 92919001325701)) (node (lf 163834346430498) (lf 1008889885857382424) (lf 163834346430498) (lf 163834346430498)) (node (lf 128107132035269) (lf 9298059832039456702516) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960348811304) (lf 103364831543304) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 792721504878035080) (lf 3228009) (lf 8781695128555888640080) (lf 792721504878035080)) (node (lf 1369155863667154984) (lf 864777994168942620) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16174948553) (lf 1004392885984198664) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485263) (lf 7231916387398939181068) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119307280490633) (lf 109962102112284) (lf 119307280490633) (lf 119307280490633)) (node (lf 7986470969) (lf 6641584558137745408030) (lf 7986470969) (lf 7986470969)) (node (lf 1777817) (lf 122607493185586) (lf 1777817) (lf 1777817)) (node (lf 16443416757) (lf 127553281785876) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 7674728330355460833316) (lf 4630683653)) (node (lf 11342766215) (lf 1080969471201902627) (lf 11342766215) (lf 11342766215)) (node (lf 869299194036617376) (lf 9298086847040151207976) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925315) (lf 14966784056) (lf 1925315) (lf 1925315))) (node (node (lf 10403045515) (lf 3195205) (lf 129754184122416) (lf 10403045515)) (node (lf 103915460059277) (lf 6641584554839210524696) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 7600959383852160712768) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 91268592222216) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460905) (lf 1134999473395925020) (lf 12953460905) (lf 12953460905)) (node (lf 121510330671253) (lf 1004380791624548364) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695729) (lf 127552744914956) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671579283) (lf 107213927727134) (lf 10671579283) (lf 10671579283)) (node (lf 35737953443865) (lf 1135001674701570078) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 1004403882979688484) (lf 1827019) (lf 1827019)) (node (lf 17114783975) (lf 882798996190953514) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4764803079) (lf 3473689) (lf 96768163708966) (lf 4764803079)) (node (lf 26940786647049) (lf 1008919579315667022) (lf 26940786647049) (lf 26940786647049)) (node (lf 954873085387358340) (lf 900825490133680192) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6778560549) (lf 14161576004) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480971) (lf 3440975) (lf 1044938479991849016) (lf 10671480971)) (node (lf 8707709974640019669132) (lf 7822230218754297856024) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 9298167925027583557696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 1044938476770623496) (lf 8389501029) (lf 8389501029))) (node (node (lf 954862087250813074) (lf 107212987195422) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987412501) (lf 1080962874132037660) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 1004393985898496014) (lf 974871) (lf 974871)) (node (lf 1085498367919390896) (lf 8560081961807954444302) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88521357615255) (lf 1135014319085289502) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819259563) (lf 9371810767442782191646) (lf 12819259563) (lf 12819259563)) (node (lf 8389369941) (lf 950357389050527782) (lf 8389369941) (lf 8389369941)) (node (lf 8523833459) (lf 1044936279357980728) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 40134925950983) (lf 3309861) (lf 97867943788586) (lf 40134925950983)) (node (lf 128104447402121) (lf 1144037461594194016) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 1144030865128407124) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 5239505895649074839560) (lf 7986798631) (lf 7986798631))) (node (node (lf 14026924173) (lf 3440987) (lf 13960183888) (lf 14026924173)) (node (lf 16040419471) (lf 7822347312344609701912) (lf 16040419471) (lf 16040419471)) (node (lf 7583965263) (lf 9298167936022699835476) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574827) (lf 81373255860236) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 48932092846089) (lf 1144003925751349272) (lf 48932092846089) (lf 48932092846089)) (node (lf 134702859493557) (lf 954876376337989660) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777753) (lf 950360686377500692) (lf 1777753) (lf 1777753)) (node (lf 68727329300533) (lf 93468420816916) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15100813465) (lf 105564660326464) (lf 15100813465) (lf 15100813465)) (node (lf 139100905971885) (lf 9298167906335885885470) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826975) (lf 1071979318270083114) (lf 1826975) (lf 1826975)) (node (lf 1711436586065690716) (lf 1071984265401319528) (lf 1711436586065690716) (lf 1711436586065690716)))))) (node (node (node (node (node (lf 90119) (lf 1139548161054703836) (lf 15973220462) (lf 90119)) (node (lf 319523) (lf 116561320181844) (lf 319523) (lf 319523)) (node (lf 69823350956063) (lf 810742502201393192) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348688) (lf 116011094638640) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9740205152082650513412) (lf 3309863) (lf 8560172049193664806954) (lf 9740205152082650513412)) (node (lf 128105521160357) (lf 1144046259834699888) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 1144046258291196016) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 8559919828922833928200) (lf 15638257831) (lf 15638257831))) (node (node (lf 14027071631) (lf 3473761) (lf 15973449838) (lf 14027071631)) (node (lf 855780697633505422) (lf 9298113859841822457880) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 7583965257) (lf 9298240000213807661152) (lf 7583965257) (lf 7583965257)) (node (lf 69826438324303) (lf 10738565132) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10330573028832560971784) (lf 107213658325020) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 134702859460773) (lf 1008922871206674460) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288921) (lf 1062965520469164052) (lf 6510288921) (lf 6510288921)) (node (lf 16980549875) (lf 97866467393556) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 96768029491236) (lf 1597587)) (node (lf 99517145063557) (lf 1144021519816441908) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028272) (lf 7600923341861002149928) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 1098994319501459506) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261243017) (lf 3309875) (lf 7674728336952530599984) (lf 110512261243017)) (node (lf 15772000427) (lf 774706007527112728) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 9371873829932193398836) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 6493992579054663139336) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422724115) (lf 3342703) (lf 134154378182736) (lf 3422724115)) (node (lf 16174686381) (lf 1080950779503951900) (lf 16174686381) (lf 16174686381)) (node (lf 1745107) (lf 950357387037261832) (lf 1745107) (lf 1745107)) (node (lf 16040911055) (lf 96766418878476) (lf 16040911055) (lf 16040911055))) (node (node (lf 7969714099905612644488) (lf 123156241842204) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437512784544167936022) (lf 8264898036627138740254) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1007699) (lf 130856850292846) (lf 1007699) (lf 1007699)) (node (lf 9298262528114529304756) (lf 792723705108496420) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 114360215797796) (lf 13221568645)) (node (lf 26940786663461) (lf 1135014321366990912) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 9371954888128416448552) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 127557510332520) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3375433) (lf 1044938479589195826) (lf 1155085)) (node (lf 130304007577765) (lf 9297915701458217795608) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315529797) (lf 9371846814931498893376) (lf 7315529797) (lf 7315529797)) (node (lf 16846266603) (lf 7231916385199915925512) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 113261241024540) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 1004399483322499084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488242360368) (lf 1071944681774759950) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1279038238836817932) (lf 900827138461597726) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416622745) (lf 7822230222052832739358) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 950373881590972452) (lf 1728667) (lf 1728667)) (node (lf 16443580601) (lf 936845490254381104) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 1044938478783889446) (lf 11208302727)) (node (lf 31339370061833) (lf 1008922877850550356) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 1135012670757371968) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 1062977070374420584) (lf 16443613413) (lf 16443613413))) (node (node (lf 1302671) (lf 3424597) (lf 8707800052675719594040) (lf 1302671)) (node (lf 16040468651) (lf 7379562404179991855128) (lf 16040468651) (lf 16040468651)) (node (lf 131405666967695) (lf 8265069196502723313736) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091621) (lf 9003056017858387312648) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080579607) (lf 107213927677976) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447603) (lf 954868679756480540) (lf 103916265447603) (lf 103916265447603)) (node (lf 2023641) (lf 116011094360078) (lf 2023641) (lf 2023641)) (node (lf 8255365235) (lf 8781695092272004923406) (lf 8255365235) (lf 8255365235))) (node (node (lf 8191210140627843104918) (lf 878300894658461736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126003272882405530) (lf 9371846796239801221150) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 15101305045) (lf 1004407181648838694) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 114361827065936) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138821) (lf 9335178535360133824700) (lf 846768000416923684) (lf 1138821)) (node (lf 1368227) (lf 138550009159804) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 954857690277511208) (lf 17114341567) (lf 17114341567)) (node (lf 8302034753247350751392) (lf 1044957720908464176) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11342520455) (lf 3244331) (lf 846774598292095024) (lf 11342520455)) (node (lf 6789194545579406164104) (lf 756688302966538264) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135164195684672269221896) (lf 8265006135112823734324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 846754804398145544) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879587981) (lf 3162467) (lf 8707800059272789360708) (lf 11879587981)) (node (lf 1071961176731336846) (lf 9371954879332323426328) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132505178595529) (lf 1004379691844468744) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 8560027917512914272268) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520954929289) (lf 98966985670684) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857885867424759972) (lf 1080987063388209180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777877) (lf 14966489108) (lf 1777877) (lf 1777877)) (node (lf 139104664576181) (lf 936852086518841364) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 7674674287159932289060) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 927848738507571264) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691389089) (lf 9298023796645367906344) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876163) (lf 950363987328352312) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3350935) (lf 8707800048277673082928) (lf 2885804043)) (node (lf 1925291) (lf 7600770210677578252312) (lf 1925291) (lf 1925291)) (node (lf 8560262138234951729288) (lf 9371900851529957670964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 8560027915313891016712) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 3482023) (lf 134155988795496) (lf 12013707411)) (node (lf 1581233) (lf 810740295393411100) (lf 1581233) (lf 1581233)) (node (lf 1744981) (lf 950367282642059272) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 936852085981970444) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7969822190145161560200) (lf 138546786885660) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825639449) (lf 810742501530304542) (lf 3825639449) (lf 3825639449)) (node (lf 1007643) (lf 950350791846445092) (lf 1007643) (lf 1007643)) (node (lf 8523800679) (lf 936838893184614436) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 6494019617145101828134) (lf 11074183301)) (node (lf 31339370061863) (lf 954873085252239432) (lf 31339370061863) (lf 31339370061863)) (node (lf 5704851525) (lf 864790096044884020) (lf 5704851525) (lf 5704851525)) (node (lf 7047258181) (lf 1540179) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988683) (lf 3490121) (lf 107764085456946) (lf 11610988683)) (node (lf 130304812884133) (lf 954857689203769368) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285802479684) (lf 9298086860234290741312) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040943819) (lf 96766150443016) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 1089970077883973778) (lf 138550008840220) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974937) (lf 1071979316256817164) (lf 974937) (lf 974937)) (node (lf 132507192107185) (lf 7674584203072756809742) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10478164980977407000588) (lf 1008895937332641822) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845361676440) (lf 9371756724247253647390) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9224371956932425629850) (lf 1071972720797663268) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135256306679992) (lf 11812470832) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 129753513033766) (lf 13355835527)) (node (lf 97318121824421) (lf 1135023667417153620) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 1144024268058640456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 15571083368) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892706443) (lf 3359063) (lf 134152767569976) (lf 13892706443)) (node (lf 12819243151) (lf 8855301930079440338968) (lf 12819243151) (lf 12819243151)) (node (lf 8191291231262545068174) (lf 9371900862525073948744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399416036) (lf 6051171644292049518604) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10671562903) (lf 900827138058944536) (lf 10671562903) (lf 10671562903)) (node (lf 103915996995749) (lf 1144019866924613660) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728663) (lf 1044957718626762766) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 828750302298963988) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805829785) (lf 1008913530189774888) (lf 10805829785) (lf 10805829785)) (node (lf 16980123837) (lf 9298086841542593069086) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 1098994318696153126) (lf 794719) (lf 794719)) (node (lf 2056435) (lf 12751994942) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138823) (lf 14093884496544902398014) (lf 7674611236765148987428) (lf 1138823)) (node (lf 10773132748219717271556) (lf 878307492533633076) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 2089151) (lf 1144008874627416104) (lf 2089151) (lf 2089151)) (node (lf 843877) (lf 950360688390766642) (lf 843877) (lf 843877))) (node (node (lf 10268778629) (lf 3178801) (lf 7674674293757002055728) (lf 10268778629)) (node (lf 8560118009301034107016) (lf 900803493189877784) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147973) (lf 7822320306140008218676) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 747685508200841224) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14027071625) (lf 3342691) (lf 130855037943876) (lf 14027071625)) (node (lf 1369155863667154984) (lf 756691601501437980) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16174948559) (lf 116009215262728) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735759) (lf 846767998806310924) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 101715631349909) (lf 105564055535644) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228325427) (lf 1144046255204073500) (lf 4228325427) (lf 4228325427)) (node (lf 15101272217) (lf 122606956314666) (lf 15101272217) (lf 15101272217)) (node (lf 16980549813) (lf 104463537258516) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1098981674178215972) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1008911880586788928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 9371846801737359360040) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 1071972722139840568) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3506497) (lf 8781695110963702595632) (lf 10403029131)) (node (lf 103915460059301) (lf 9297870665461944008728) (lf 103915460059301) (lf 103915460059301)) (node (lf 647243) (lf 9298239976024551850036) (lf 647243) (lf 647243)) (node (lf 132506789159081) (lf 6494001586253917896712) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 15944596496403) (lf 3277173) (lf 15944596496403) (lf 15944596496403)) (node (lf 132503030833321) (lf 954855485616750620) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400632852) (lf 1071972718918615048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 7674728317161321299980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1946378251) (lf 139648916504604) (lf 1946378251) (lf 1946378251)) (node (lf 35737953542185) (lf 954857689606422558) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 1004399484933111844) (lf 1810635) (lf 1810635)) (node (lf 2089207) (lf 936839992696242214) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1105927) (lf 3375385) (lf 7674638259462424887334) (lf 1105927)) (node (lf 57728185999399) (lf 1144024267454660680) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 1080962878159061044) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 14966833214) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789794823) (lf 3457357) (lf 130853829984306) (lf 43432789794823)) (node (lf 8707709976289488486564) (lf 1144008873553674264) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285802430476) (lf 9298113881832055013440) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8389501035) (lf 101164197019656) (lf 8389501035) (lf 8389501035))) (node (node (lf 117110136283269) (lf 3506559) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864371) (lf 927840484519739420) (lf 64325255864371) (lf 64325255864371)) (node (lf 778263) (lf 122606285078542) (lf 778263) (lf 778263)) (node (lf 132506789224625) (lf 846773496498749454) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777399830) (lf 1080950779504255006) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685041835) (lf 8265006123018195828766) (lf 12685041835) (lf 12685041835)) (node (lf 8389402717) (lf 14966620196) (lf 8389402717) (lf 8389402717)) (node (lf 134155989614776) (lf 103366442352696) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1122313) (lf 3178789) (lf 7674638261661448142890) (lf 1122313)) (node (lf 128104984289447) (lf 1080987068958376032) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503843527) (lf 1008922876307046484) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 1099009165123027054) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722761) (lf 3490135) (lf 13154877508) (lf 9597722761)) (node (lf 16040419495) (lf 8855337958876459368472) (lf 16040419495) (lf 16040419495)) (node (lf 1712209) (lf 8855392031758801862734) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 8781289767206029213708) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 711652314142883974) (lf 1080971123154092056) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 134702322573461) (lf 1080973869248479260) (lf 134702322573461) (lf 134702322573461)) (node (lf 1630359) (lf 950350790772703252) (lf 1630359) (lf 1630359)) (node (lf 68727329415253) (lf 7231862348601457147924) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15100813471) (lf 98967590559796) (lf 15100813471) (lf 15100813471)) (node (lf 106115557138605) (lf 9298113863140357341214) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843423) (lf 1004410480452206634) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347548) (lf 1098992669026058320) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204363) (lf 1148555360443678942) (lf 7674638258362913259556) (lf 1204363)) (node (lf 10773348927598900822020) (lf 1008913530995081268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356228145) (lf 8855247895680004816936) (lf 35738356228145) (lf 35738356228145)) (node (lf 942183) (lf 936846584598626354) (lf 942183) (lf 942183))) (node (node (lf 110511187370117) (lf 3162419) (lf 936852088397889584) (lf 110511187370117)) (node (lf 1342130965958639626) (lf 1080947480969052184) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912455598217) (lf 9371846808334429126708) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960214593576) (lf 1044923083607834632) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 936845489046913160) (lf 3309929) (lf 127557308317776) (lf 936845489046913160)) (node (lf 1369155863667154984) (lf 900806791724777500) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16175079633) (lf 950350789967396872) (lf 16175079633) (lf 16175079633)) (node (lf 17114718443) (lf 7674638245168773726220) (lf 17114718443) (lf 17114718443))) (node (node (lf 101715631349897) (lf 109964249595932) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228276263) (lf 7084306415907579953182) (lf 4228276263) (lf 4228276263)) (node (lf 761939) (lf 122607895838776) (lf 761939) (lf 761939)) (node (lf 139104664461525) (lf 129752305074196) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630814725) (lf 3227913) (lf 8781532974780047196196) (lf 4630814725)) (node (lf 15503532199) (lf 1080969474624847936) (lf 15503532199) (lf 15503532199)) (node (lf 869298094524989600) (lf 8265096200508301541416) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1925283) (lf 116011228954686) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3227973) (lf 130853695766576) (lf 11476787339)) (node (lf 130304812884139) (lf 7084306412609045069848) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772246155) (lf 7822320312737077985344) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 6494019600652427411464) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686377) (lf 1144006672784883740) (lf 16174686377) (lf 16174686377)) (node (lf 134705007206549) (lf 1004384090159480844) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722499121) (lf 8781713105571002810380) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671579275) (lf 810737553727979550) (lf 10671579275) (lf 10671579275)) (node (lf 106115288703145) (lf 1144008873956327454) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 116011094540324) (lf 2056415) (lf 2056415)) (node (lf 16577896681) (lf 936842191719497770) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 846777896155938854) (lf 2617368583)) (node (lf 57727649128485) (lf 1080977173353726030) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026930679425286276) (lf 927847087897952320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 1062965524495695952) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171595) (lf 3457359) (lf 1098981675520393272) (lf 1171595)) (node (lf 8707709976289488437388) (lf 8264952076524132401176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100948774286038799349235726) (lf 9371954901322555981888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788193594314408036) (lf 12617580552) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7822230218758660702340) (lf 89620398440472) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 1135006070465789980) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038938879508502) (lf 1004399483456716814) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367650955440) (lf 936852086116188174) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88521357615247) (lf 1144003926154002462) (lf 88521357615247) (lf 88521357615247)) (node (lf 855787295240175770) (lf 7822320294045380313118) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820701) (lf 950360687585460262) (lf 6241820701) (lf 6241820701)) (node (lf 8523833451) (lf 1062950677867495480) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 40133852209157) (lf 3326245) (lf 101166478721066) (lf 40133852209157)) (node (lf 101716705222821) (lf 1144037463741677664) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259987013) (lf 1080987067414872160) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 6051162634893771505672) (lf 6912794663) (lf 6912794663))) (node (node (lf 10805698697) (lf 3318163) (lf 1071984267280367720) (lf 10805698697)) (node (lf 12819161231) (lf 9298086838244058185752) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412361) (lf 9371954912317672259668) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929871) (lf 738678309214519308) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10330428896601853558792) (lf 1144021517937393688) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973625493) (lf 1008919572671741980) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 116011094409236) (lf 6510288981) (lf 6510288981)) (node (lf 68727329169461) (lf 846773496901402644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 123708011454617) (lf 105564659540032) (lf 123708011454617) (lf 123708011454617)) (node (lf 1135012671898681516) (lf 9371954882630858309662) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1843297) (lf 14161362986) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 15570567272) (lf 14020088513050675347548) (lf 14020088513050675347548)))))) (node (node (node (node (node (lf 548883) (lf 1139548161054703804) (lf 16375873652) (lf 548883)) (node (lf 352291) (lf 123156846370912) (lf 352291) (lf 352291)) (node (lf 8523341855) (lf 864785697729937448) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 122608164405296) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9740205152083657170950) (lf 3326247) (lf 107763548586026) (lf 9740205152083657170950)) (node (lf 128104447385737) (lf 1144052854756982908) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 1144052855360962684) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 8781280757807751200776) (lf 16040911047) (lf 16040911047))) (node (node (lf 10805682313) (lf 3490145) (lf 16376103028) (lf 10805682313)) (node (lf 1071961176731369638) (lf 9371900836136794882072) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 7584096337) (lf 9372026976508780085344) (lf 7584096337) (lf 7584096337)) (node (lf 69826438291535) (lf 6125057699778824273932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 88520954929301) (lf 11544059932) (lf 88520954929301) (lf 88520954929301)) (node (lf 134702859460757) (lf 1080980466318344220) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973286937) (lf 1071972719723921428) (lf 5973286937) (lf 5973286937)) (node (lf 16443662549) (lf 846777894947979284) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 846774597486788644) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 900825489529700416) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047669808) (lf 7822284270745919422504) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 14161428530) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793297612932) (lf 3359031) (lf 8560172052492199690288) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 6641539518842936737816) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 8265096207105371308084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257833) (lf 6789140484234552836104) (lf 15638257833) (lf 15638257833))) (node (node (lf 82814444134824463330082835) (lf 3375473) (lf 8781713156148537688168) (lf 82814444134824463330082835)) (node (lf 12953460905) (lf 1134993975837704220) (lf 12953460905) (lf 12953460905)) (node (lf 1728707) (lf 950360685572194312) (lf 1728707) (lf 1728707)) (node (lf 17114718415) (lf 97865930522636) (lf 17114718415) (lf 17114718415))) (node (node (lf 7969822190145161576596) (lf 123158389325852) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 8855193846986918133790) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 134155385176180) (lf 679963) (lf 679963)) (node (lf 2023543) (lf 801730904363253796) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 127554355527716) (lf 10000375941)) (node (lf 31338833174565) (lf 1144019869408149568) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 9298239969427482083368) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 129756533588076) (lf 1876069) (lf 1876069))) (node (node (lf 1946263563) (lf 3408201) (lf 1098981675117740082) (lf 1946263563)) (node (lf 130304812916909) (lf 9371702677753190219800) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436383245) (lf 7822347334334842257472) (lf 5436383245) (lf 5436383245)) (node (lf 15906726091) (lf 7674638242969750470664) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840616371454885892) (lf 3506557) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16308936883) (lf 116559775957020) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 116011094343692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312604388730732592) (lf 10738581518) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10478164980977407000588) (lf 927848736225869854) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526441) (lf 8264952079822667284510) (lf 12953526441) (lf 12953526441)) (node (lf 2056395) (lf 1044951123033391140) (lf 2056395) (lf 2056395)) (node (lf 16443449529) (lf 1044931881311469616) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 12617826342) (lf 13355786375)) (node (lf 57728186064937) (lf 1080980469741125716) (lf 57728186064937) (lf 57728186064937)) (node (lf 6912811079) (lf 1144019870012129344) (lf 6912811079) (lf 6912811079)) (node (lf 15906676933) (lf 1071984268823871592) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892837519) (lf 3473749) (lf 114361557975096) (lf 13892837519)) (node (lf 12819243175) (lf 7600923333064909127704) (lf 12819243175) (lf 12819243175)) (node (lf 131405532717199) (lf 8855365006862502707272) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 127552476479496) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 204823) (lf 810731500307120152) (lf 204823) (lf 204823)) (node (lf 101716973740197) (lf 1008911876090232860) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777815) (lf 122608164126734) (lf 1777815) (lf 1777815)) (node (lf 16577896691) (lf 738678309751390228) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140627843104910) (lf 864783498371137576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004372394033306) (lf 7822347315643144585246) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980386013) (lf 950367284655325222) (lf 16980386013) (lf 16980386013)) (node (lf 17114816755) (lf 127555966599272) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1204357) (lf 1139544861982818492) (lf 7674593222366639472676) (lf 1204357)) (node (lf 1400995) (lf 138551552737404) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 1008900885806055464) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764448) (lf 1071979318672736304) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13490004103) (lf 3260715) (lf 7674647272159237783600) (lf 13490004103)) (node (lf 8560118009301034123428) (lf 94568200765464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 8855301945472603127860) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 8781289765007005958152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14027071629) (lf 3195235) (lf 114362363281476) (lf 14027071629)) (node (lf 1450033) (lf 9298239960631389061144) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 950337595827666952) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735783) (lf 8707601870102859120652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715631349911) (lf 98960543219740) (lf 101715631349911) (lf 101715631349911)) (node (lf 9002857885867424759956) (lf 1135030259721961500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368537) (lf 116009483894820) (lf 14564368537) (lf 14564368537)) (node (lf 134706483601589) (lf 1044938477575929876) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 8560118002699601379364) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 954868685058244672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171361) (lf 9371810772940340330536) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876131) (lf 950367285863284792) (lf 1876131) (lf 1876131))) (node (node (lf 2885902347) (lf 3375425) (lf 8781587024572645507120) (lf 2885902347)) (node (lf 97318390292645) (lf 7822131139562495524888) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769480) (lf 8855446060660679245876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241449) (lf 8781388844198808289288) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013723795) (lf 3506545) (lf 130857722298476) (lf 12013723795)) (node (lf 16174817457) (lf 864783491727163420) (lf 16174817457) (lf 16174817457)) (node (lf 64327135043605) (lf 1044951121154342920) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 1044938477039058956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269787) (lf 138549404860444) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 864785697058848798) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608356753915930) (lf 1004393987374891044) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040503) (lf 1044925284241702948) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13221666949) (lf 3293455) (lf 8560054953404329705510) (lf 13221666949)) (node (lf 26940786663433) (lf 1008916280780783688) (lf 26940786663433) (lf 26940786663433)) (node (lf 6778593349) (lf 900818893063913524) (lf 6778593349) (lf 6778593349)) (node (lf 7047258149) (lf 1728700) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988677) (lf 3539273) (lf 114361155321906) (lf 11610988677)) (node (lf 130303739076749) (lf 1008900884732313624) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249052440094292082700) (lf 9371873836529263165504) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040943787) (lf 97865662087176) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 3408255) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 139649520484380) (lf 1482805) (lf 1482805)) (node (lf 729111) (lf 1099000914021089292) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 8781388847497343172622) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1279072873654419468) (lf 1008913529518686238) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12819341491) (lf 7379562407478526738462) (lf 12819341491) (lf 12819341491)) (node (lf 1810525) (lf 1071979317867429924) (lf 1810525) (lf 1810525)) (node (lf 135256306548920) (lf 828760198708920370) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 11208417415) (lf 3473695) (lf 130853024677926) (lf 11208417415)) (node (lf 101716168335525) (lf 1144030864524427348) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893181639) (lf 1008919577772163150) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 1071986467847127148) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480967) (lf 3408215) (lf 12752224318) (lf 10671480967)) (node (lf 16040468623) (lf 9298023787849274884120) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297806) (lf 8855446071655795523656) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167084) (lf 6124958620587021942796) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893319) (lf 927848735823216664) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460787) (lf 927851479636181020) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023647) (lf 14966439950) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 936836693356052500) (lf 16846315699) (lf 16846315699))) (node (node (lf 106113677910169) (lf 1134999476013858856) (lf 106113677910169) (lf 106113677910169)) (node (lf 12685058221) (lf 9371873817837565493278) (lf 12685058221) (lf 12685058221)) (node (lf 778319) (lf 14161330214) (lf 778319) (lf 778319)) (node (lf 2056427) (lf 1062957274937262148) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204359) (lf 14093884496544365527102) (lf 93469494558756) (lf 1204359)) (node (lf 10773348927599102173218) (lf 900827139937992756) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 17114325151) (lf 7084360464600666636328) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 116011094655026) (lf 876645) (lf 876645))) (node (node (lf 11342520453) (lf 3211569) (lf 8560118009296671146032) (lf 11342520453)) (node (lf 1400875) (lf 927825091356753944) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 8265042163909842763828) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040680) (lf 792721504474628104) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14027202697) (lf 3178857) (lf 134153572876356) (lf 14027202697)) (node (lf 167133284016168) (lf 94568603435036) (lf 167133284016168) (lf 167133284016168)) (node (lf 132506252353737) (lf 122606285029384) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 8560036924712169029644) (lf 17114734831) (lf 17114734831))) (node (node (lf 119307817394325) (lf 105557613084700) (lf 119307817394325) (lf 119307817394325)) (node (lf 3825623079) (lf 1144052852273938460) (lf 3825623079) (lf 3825623079)) (node (lf 1777865) (lf 122607358967856) (lf 1777865) (lf 1777865)) (node (lf 16443547861) (lf 107762072190996) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 12617809956) (lf 4630618117)) (node (lf 1368103) (lf 1008911876090257472) (lf 1368103) (lf 1368103)) (node (lf 869299194305118368) (lf 8265069178910537269288) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892515) (lf 1098994319904112696) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3522881) (lf 127555160834096) (lf 11476770955)) (node (lf 95119232770189) (lf 9371657641756916432920) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181295691) (lf 9372026952319524274228) (lf 7181295691) (lf 7181295691)) (node (lf 15638012073) (lf 6789149491433807593480) (lf 15638012073) (lf 15638012073))) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953460909) (lf 1008898681950502940) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726246480931749908) (lf 14161084424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856716849) (lf 107761535320076) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080595987) (lf 139651063988252) (lf 2080595987) (lf 2080595987)) (node (lf 35737953542169) (lf 1008900885134966814) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 950357388916310052) (lf 2056413) (lf 2056413)) (node (lf 2023655) (lf 1044926383753330726) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 8560081975002093977638) (lf 1006706695)) (node (lf 57727112241161) (lf 1144024269602144328) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 1135006073687605300) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 1062965523690389572) (lf 7852564549) (lf 7852564549))) (node (node (lf 1215988393071165446) (lf 3359055) (lf 134152364916786) (lf 1215988393071165446)) (node (lf 8707655931444491223180) (lf 7084360455804573614104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 9371900858127027437632) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 882808890184990728) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 3539327) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 29140480991253) (lf 954862082686615580) (lf 29140480991253) (lf 29140480991253)) (node (lf 974919) (lf 950349690858405902) (lf 974919) (lf 974919)) (node (lf 1085498367919587504) (lf 7231916388498450808846) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551960982613777399822) (lf 1080971123556745246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685041819) (lf 8855301933377975222302) (lf 12685041819) (lf 12685041819)) (node (lf 6510321693) (lf 1004396186532397094) (lf 6510321693) (lf 6510321693)) (node (lf 2056315) (lf 882806692772347960) (lf 2056315) (lf 2056315)))) (node (node (node (lf 22541666164743) (lf 3195173) (lf 8560081977201117233194) (lf 22541666164743)) (node (lf 101716168335497) (lf 1135030262339436640) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893165191) (lf 1080980470345105492) (lf 13893165191) (lf 13893165191)) (node (lf 7449927751) (lf 15973638254) (lf 7449927751) (lf 7449927751))) (node (node (lf 10805698701) (lf 3359067) (lf 1044949475376562256) (lf 10805698701)) (node (lf 12819193999) (lf 9298059816646293913624) (lf 12819193999) (lf 12819193999)) (node (lf 5436465225) (lf 8855446074954330406990) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399366828) (lf 6051198665889813790732) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 1135017065582231580) (lf 103916265447589) (lf 103916265447589)) (node (lf 2023575) (lf 950356288330924052) (lf 2023575) (lf 2023575)) (node (lf 68727329415221) (lf 7674584206371291693076) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 123708011454623) (lf 107214464712756) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472885) (lf 9371900839435329765406) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827023) (lf 1044957720505810986) (lf 1827023) (lf 1827023)) (node (lf 1711436586065756268) (lf 13959954512) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1335435) (lf 1148555360443547838) (lf 8560081973902582349860) (lf 1335435)) (node (lf 99517413531813) (lf 1080971125033140276) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047669808) (lf 9297969753449839362088) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843843) (lf 1044951123972915250) (lf 843843) (lf 843843))) (node (node (lf 11342651529) (lf 3195187) (lf 1044938479454978096) (lf 11342651529)) (node (lf 1342130965958639626) (lf 1134990677302804504) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 128107668906181) (lf 7822347327737772490804) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145191) (lf 1062937482117349384) (lf 16175145191) (lf 16175145191))) (node (node (lf 936845490254889100) (lf 3342697) (lf 8781713142954398154832) (lf 936845490254889100)) (node (lf 11879686313) (lf 927828389891653660) (lf 11879686313) (lf 11879686313)) (node (lf 1080987069898670280) (lf 1004393985495842824) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040943823) (lf 8560081960708442816524) (lf 16040943823) (lf 16040943823))) (node (node (lf 119307817394313) (lf 113262784528412) (lf 119307817394313) (lf 119307817394313)) (node (lf 11437512784544570687510) (lf 7379454321087469649950) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 761931) (lf 14966816928) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 130851816718356) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 107763145932836) (lf 9463472261)) (node (lf 15503515783) (lf 1080969471201927232) (lf 15503515783) (lf 15503515783)) (node (lf 1597507) (lf 9371900844932887904296) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 122608298721342) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3260741) (lf 134152230699056) (lf 13624270987)) (node (lf 130303739125901) (lf 7822176175558769311768) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053955576127045770) (lf 8265042170506912530496) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 8560054936911655288840) (lf 7315742763) (lf 7315742763))) (node (node (lf 46730922074117) (lf 3375485) (lf 46730922074117) (lf 46730922074117)) (node (lf 16174817457) (lf 98967589650460) (lf 16174817457) (lf 16174817457)) (node (lf 134704470204565) (lf 122606285062156) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 129751768203276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302683) (lf 878300893987373086) (lf 1302683) (lf 1302683)) (node (lf 12953526453) (lf 7084360459103108497438) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 122608164306980) (lf 1826971) (lf 1826971)) (node (lf 16577896633) (lf 11409817642) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 8560118003799113007142) (lf 4765048839)) (node (lf 31338833158153) (lf 1135020368882270286) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 954868685662224448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 13959323728) (lf 16443580645) (lf 16443580645))) (node (node (lf 13892706443) (lf 3490127) (lf 12617973816) (lf 13892706443)) (node (lf 11879669927) (lf 8855247886883911794712) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465358) (lf 9298239982621621616704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 8560172030501967134728) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954862087049461892) (lf 107212584484888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325255864357) (lf 1144013269854748700) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777875) (lf 950357387439915022) (lf 1777875) (lf 1777875)) (node (lf 1085497268139327664) (lf 1044938477173276686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 105014166282395) (lf 1144021518340046878) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126004373065187498) (lf 8265042151815214858270) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1024093) (lf 1004403883113906214) (lf 1024093) (lf 1024093)) (node (lf 17114833147) (lf 12349341752) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 936852087995236394) (lf 40134926082057)) (node (lf 97318121808009) (lf 1135039058432458864) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 1135030262943416416) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 6124949611188743929864) (lf 16040927463) (lf 16040927463))) (node (node (lf 11879440521) (lf 3375457) (lf 1099005865044639848) (lf 11879440521)) (node (lf 16040583335) (lf 9371873814539030609944) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434569) (lf 9298239993616737894484) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574823) (lf 792721504743063564) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10330573011789929414664) (lf 89620801110044) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702591025317) (lf 1080977167783411740) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385289) (lf 950363984912433172) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781798452) (lf 7674638249566820237332) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15101075617) (lf 107215270019136) (lf 15101075617) (lf 15101075617)) (node (lf 1564735) (lf 9298239963929923944478) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 14966669354) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436585663037532) (lf 1071986464424575084) (lf 1711436585663037532) (lf 1711436585663037532)))))))
set_option maxRecDepth 524288 in
private def p41139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183a93ac81524e7252c4a69271915e108a937c4050be649b62ea920f249a25042a689431202180a935c7af08064932934c5db0ba2304c60792638bea48ea92fc4172405496e23784aea4b3250c4a04945928a239429a52498a421dcc59585dd242e3054924925b24b2303c2c9925f246e2e640fb923b0c1e304c2dc87d924c62ae42c0853524cf23a4932c909128e1fe2931c16d0816079291bcb2b24be164c2ee8521036248dc29a85810afe2ae460481fd24c31464309525f8b2617742908133027a2ae41e481fd034e068c309857700ea13d43e98691094a30242bf844d0a62497624888c791c6250c4635259a4922cac2ee85210ee615f492e92590a6949762be9217182a2cac2ee88e3128624042f88602a4b72cac2ee85210ee617ec2fa8b99181e06c42be925b2471239649c88e4a4b749245959259828a0fa46025249a42e30545958c0724862e642fd8c07242e305459584032491495692a8c04a487101492152578bba494a92ac1450bba494c0fa8c0ea4a714849285249a4862e642ee85210ee61ebc9268c130f2a30149248145181e49462be924f8a6a45b489e524d8be21f649078815249725044a1894ea493164c2ee85210ee61e549128c0503e205141d48ab90b02059c923c53503024916471894310ad490e2f885dd0a421dcc0d8924318261e546028145039221844318943127221ac47281d50a9e14d2921c5f10fb2483c4a0894310d6253c920c1d50ab6205291fc869129a23fc301523d8fd61ed42fc840d103d48ee2c99224a47314d491bc8e51272218c0e452358cfe2072919c7f90c0645868b08940a4631ed42fc869f0c8a1fa4385881ca45f14943cb86cb0c8948b61d3921f165548ae3b987f8a4531e143c8864490e32424438522792862182912c5e70c1d4886603921f228e0e9c1d883a910d22ae4602894d2442489409981532416177460652258b36069c911c5770f9d488649f87730f361e546068c130bba485c9078c14a43f10048a3921d8846486e4349219929a22ba90bc7eb242b1054909c5f924231ed440f520f8fb21fe2906c59b07e2304c2f181a70266482c2098b98a41706c48a392098392481e4349205929a217a901c16d2285480625e85cc8def17d437b51ff8f6a47f63cd91fb8b1a1f3a10cc03d043121fe042887f127620e28fcc68d0d1615e28fbd1db0ed6009432251c1841a1a348e051f5854a19128f9c65d0de147c618991efa36221da8f6c8030cca1bd28f5cc4d075e30128f4c5770351479e2cd87b50fa14796360829ca3c7017410191e30472185430d821723ba0a728f1c20310fe220449d893d10ea222c10b8617053b02b414e51e18bca15128efc5970d6e1f4205ac0b501a147764448874a3b708441b5876b0699476648a8874a3af11c425751d5825a474e02381568dbb1cb436e51d188e6009a8e7c4410a5e114a43cc203015a0a64446893710f2087289bc211226d473605480caa3971cac37651c98b1615e28e3c04f0a7e057a8e2ce0b0d71470e3a486b8a38301c41205173809e45ca3e6c7cd0aca1f5248dc9371235070e0e181c1004d46fe20483dc908b24f442251bd911a20b48c64827904e00228ddc87f127646e644a8312905320a400451b78ce646d639a86969243082c02683830469214e4298937108d22762c5854490bb24ec44e48378306203e41b885c8dbb1af433986dd0c4a248449d890c900f201c2db880e88c31114230493580e215e245fc67f0d7120be45f882f126a1e028d9c20b00920b2c11651b1927a225a48ac93b10fd220e10580510cde08ca416c82d110520ce3128833122913a6223806d09d21a1c23c51af8dda46b636286c70b9946ae18a91a990fe24ec44a51a781560a628d2c20b0ed619b411a800f0699468e44091a1927a222a451c82f1145467e195832f180d46764448842a3371114028866f08b946662c68546911324ec44451978d921bc244fc93d113d465602a8240909323f442448bd926e22f28c9c20b00a219bc1185191926e21e28c7c65500720872488c82d1222189237bc5e50b121832379c6f30c521bda8c6c20700ba08e28c5c94d10d146263338804a30f40cc1b18f8ea30b016433a8238817715842af80bb230702fc2e648cb925a232a8c0c5f50b221464306517f84a20914756517d8bea164c30751558bee4552705c49f092a15e2704ce0b1c1215e28bdc6cb0e5145e61f291778fde1fb43225175a29207ac258c1bd004d12ae2588563095545ce222853f0cd61182365c6cd0d9617328b8c599035145be2cc81aaa2db240434ec94311c51a6e34e86150d3545ae0de80c2a2d3177429981c722cf239449c8862a2cb175c0e3860122c721848b0c9431201457e25a84ce91bf12ec2794835906a237a8aec3c102a606a22aac55b0aaa20528adc2a1063e0c2a8acc7e505420fcc1f151578bea142c8aac46f09e1454e23785f50a1613b28a8c7eb1041453e75a8ec104aa3b228a6c869129a21521efc815035b21c44848954834706b42b381a287bb0f7c2e583dca29719cc3608708a29305c40dd81eaa28f17cc0d8913ea28b1b8c3758644a28706fc0f251418ae6159405284aca27f100489d513d8bda15f42e88602a27705a40ea51398b0a17fa05ac0b50172173289bc12d069944d610182189d0744d401a802f1d0544d6784802b1d55) (q (ReplayFast.packedGroup 6 0x4be60dd8026a5ef2cac4f08c150be24bdc5cc840703624be460992a78fb24a9c89d52f9980e07e44f08c150be22cac97b8b9903622194916859b0f9e101c2b7913b10d2253442f8577034e48ec0998c0f0bae072297bc865245a166c3e78c0703de4bd62b7857725e7102c8a152f18bd2151294fc0f303d548862eb9278a41b22bc45a894d121221a4483929f03a9478629291e0981349e40b2890b03aa21ce45c8872980f301c5958c0915720ec490f92f1173130266048c0f03f64832604d20d180e48b44f08c150bfa302455c820108060ec49104c0990ca48b459585d7180e1f344f08c150be24bcc5cc914710d2253447f8c090c094bce0f6920ca5e3278460a8c07080648b4910c41321c148365958c07245a3f7c9788feb07fa4bcc6038feb1b5648b4432859b24421f3c5cc8577241a450a979c3b115714bc6603922d1fbe0ea460292ef87e23faa967c0a10d7148b69168b2aa57f172c404522da45a4b3c1e48ab902ce278460a83a70be24afc217842d25d6303c0fb8b99080e43ba976c39f115324e445452bfa45a4b3c1e48ab902ce0efc60283a713c230542f88865200e36ac9758c0f24ee48ec95f8c0ca5d7175c2c2927903024ba648192e792722162971c7b70f661912953c1ad250548b69168b9916564a9c60352df928625043fd522da45a4b7c60781f1180e0e9c97183cca5cb1f6493952e393c2305443292730fae1f6460985e707e22022970c7e510114b7e5958c0713c230541d3840325be278c55c52df83da48b296dc8af116a25344848869120e07542d18602a45b301c96d922ca43b48740ea52db93c230542fd92db181e48ec60987d9180e0e9c939c40324e649a290cd21912954b764578420a5b7301c96d8b2a926724dc49952dba5ae2ae41d389e1182a4b6620189e38be2175c4f152d78bf6304620992029813141c2818c110d623022936d26d10d14b563f487e70c8927864f0923d180d4b4e00e80d0a5a314a43f38770a59f0efc1e48c0502762ae28ccc52523314b364a68869228d4a8e2fc92a2a597039c27652c98a4a1512963c5d50bda22bc47f893f084a181439e87faa58b1b643ff52c38a4a1502916d22d17314ad6484890693c321943da92b50f9e2cac4f08b99254f0e9c90f525f8d861d248f949e18bf2278455c81ed24bd278659592a713c230324f1c5852516180a4f0c9e313c221943da92b50f96106429285f9103e208c2db87e90fce19fc2a086610c894a9e43287b5256a1f3c1d38581027a4a9c430894310ae4b060b38180a57f1df460952a78bba4a9a95ac7b50b3616342c98ab9181a4ad460752bd83024aee0e492b9a44e215a95bc1b102ca48240ea514da29a060295ac5d1227a24044a1886116564a9e2fc813d039206c45cc87eb254d4ace3309112a56317e420c92af8e2e208a956c17308e615e2955c7eb255317e4953c419103d4a962f38808a547106441152a18762108a918c6a924614a6e434894d115e10928e1c67f0cba470a432c865182a1fac94d529f8a9e180a94ec72710494a6e4328c150f6a17e440f8865082a305294cc7870f2e4a5e38e87230c894a563c487990c891c3e3da85f90f0a1e443ef870ea52704f491cc52124711c3e40e870b8e161c3c32252918bda44f447f894d10d244ea947c59b034d49062f89240a4db253447f52418c0623fc4a6886912964902923c5f124d9490e2fa9276a46f06f406d81e298171604290924690cb302c5cc9237180e2194606924316554a3689e928b88464a264838909116948de91b8b2aa4cb174493252878b2e1ac43e95249881210da91bcc0b173221946068773249248da260c4c10b5d49266058b9910ca30349248145180a1e549288c12a50b23fc92ac94d129549264329249181949463ec913d11fe493e4a6894b250548de60785f5246d49262ee85210ee64942605c865181a14843b98c0b2492301c0fb81ef181e2ae459585d10afa04f492752499816219460685210ee6492460781f115722cac2c085dd027a14d44748909128e483c609879524a949264328c0d0ee644f447f894d129649246028795182649fe3ec92698be21ebc2018814981717ec4328c0d0ee649a46058c130f2a48ec6028c0f24a6051459552658282494a924cb2b028a495a605c865181a49a43b98c0b0bf6450c9328c0702e206fc0f39249086e10e48ed82e307b949ee47f913ca4cb100c7f64c0b88164992432d27b0f26304c4328c0f0baa1f64924877316561fe44a0894310d624044a78d9f181549ee93d87931826219460787d90be21dcc93f52838be21ebc2038814a5030ab4322527f8baa49fa93dc7931826219460785d50ee64992432c79318261e6c60287731656178c4329265a4d6301a432c5e30bea1f6493b81f703fa2e6455c81b102762192924c773249230343cd879324f64a046078c13180a2cac1fe85e303ee07f491e8b99157230540d8813b0fb221960e4926510c94a0693d9249181a1e4c609879b0ee617b42ea83fd247a30543ec927f8ff225044a1890124f207e455c527d8d621d7293dcdab249230343c98c130f361dcc59583fd0bc648f460a87d924ee303c3fc8941128621ac480894f181717c493c8ab90c0a180c27a854f0a9a160c40a881318120ffc37c9203173206c40e980d309b2455460552798b0a180a93bc58d0bca) (ReplayFast.packedGroup 6 0x1004188921a93ef48fc2be84c11f124ddc2c1937d26f6175c2cd81b1140627dc62783c518264e0463d4c4f8be6100490691ea93ef4dec2cd872b13ee313c60987b518f5280e91f857d09823e249bb854f0a9a160c9be937b0bae166c0d885f3080a48348d8894d10be280c8f58c1318ee28161d78a04a3d713048f58c55140b0c442134a03a6f6166c627856b0a8a31445028a0307e20f149954c4f8b361f3c3e583c50d62313a9bdc7950f26314291fcf89247e4dda9a2c7d30d0615e291fc5d7036248fa4fbc7e513ea27dc62a8c590bf21ed4909881d268a4dec3e553818f6a1f3a9bfc44d091548fe2f9923f227d4df61da921ea6f71d241e78806a6ef3e240d885f30fca31842eb9377159649e49bd88fea6ef3e2463081b10fca166c9bb937b929a21a49ba5379828a07229bbc5d710be23fc89e8c5f0a4a1e4c2a253758be64d8489d8c6707fe484a9b9c145247120c600488fd10614dc63f29332a6df175c0d88c098be630229b6c7a118254dae32e8644a6d305940c052f78a4a17a497b5367880a108a9b2d2cd11fd4cce20a9332a6c71d2440345458bd215129b0c5f3080e44ea2a2c1c9026615129afc645068e1dc29aec521026614d29adc901128621840e553578aea06927c4c4c11f1217d42f38185175e48ec2c992f10c162eb41da9356a6b33e040ca9098a6af13d40fd851d0a2614645528bb917662ec409d846500fe161c34a817d091e4d56465885aa65324e499448e9921223a29a9c3bb076a2b229a5c85511af253446b52f18fca0fc43ca8808830b17d40fa923a82fb06142a7817c982317d40f88c109f13130497883f11f122ebc5db8bad0bda175c1da934b154a08042c2813b24f2240448389031286242449c8861116a21640e78429030a0314187831100ea01fc5dc81230a362ec29a5c7e525e23e245db83f1175a13045d783b50b364d4c9098bbd08064d2a9a9d2f11f122edc1f88bad0b3613045d783b507fe10545de934ba4e6108c45888b512862424430890726a244f4099933717694d163da870f26871f2c9689230a66717e49a54f89a5e20fc43f284c1268a3e246298413242631649978ac907764b627c4d34507e213041da9343265e2b3c09d87e50826484c64083cd080638b47c493330ace05c40ad81570f2617a40278540a6a316b42d081c8a6874d1426083b507e21f9499783cd0826484c9a1840321c14d0e2f6934315a94d3e0c092e711654cde2929336a69b153c2a683a2a6971c5c410492b925a24aa9a2cc610bda0fc462684c10756104c9939344a447159c91153498f6e1a7c3e553478af21f2c3588478a68b2b2c9a1c13b2683059c97552f1a5e24cfe3f29214a67b1f9420b9212a67311542a05329916610a244ec181030604cc09d813d00fe313462f8c5b0a4a17a43d0889ca5e34ca45de8c67098232049978ad50776175c2f681672672104c99985670ada4bac099813d25e231ea99cc7730f2a1e4c62c8c7b0276302a997c5fb03da3042994d329265e13045db85f1075e100c99c89e315494ce62eb933917720c4421388b51212241c2838604a673166c4dd89b91fd64ce45d6933b878a1e54995c80726561f3a99cc59b21be393c0ca8f93028a2ed499bc79325e14cbe209932ea66b0ebc2115333837e4cc62fd80e503d54cbe20190eea65b160493b4c138a4a17a4609532582da17ec0f681e30356069c06d9324a65313045d7932908264cb41d98acaa65b1f940df83e30bf605b40f580bd0b360f841d389fb13fe13041d58c4d0f2a0d140778027029e06a40218392a29f415c135914ea6571b9436f92e2a653104c0df8c61264e2b2c0b385fb0be203940f585670ada4bac099813b027a313462f879525e14c9e2fd81ed24054c960a4930ca43b17cc90e53238a4a304a990c5e302762ae495c818087bf17c41ef52758be249d298fc155029a009a98ec5e910194c6e3c58644a28717b42ea87d9228546c6434894b03aa16b440a43df87be0752445c88b23620c4a953c5f9254d4c662db85b907c14c5e0ea921ba436109a98ad21908494c4e09981c8a623250c43081c8a61f02848b7530d812a022c013530b867e10f2984c521089a14c2453c94d114d4c1e38e9302a60b1194476c94d11da1572981c7b90f761912980d289084d4bfe2d69282a5ef163c2a252f58bea145c2c8860a916f22e445b52e192a6237649688dca54f1f7c40f52858f4217a44045277827a0602916c5f3080e4a9a8a1c815250a180a60ac5fb082e450a609c1530a8917fe2c185090bfd303e22684cc981b14a42e64c078d0a1ae2602c51509e127863ec92828983130460389e103fe303a5ccc6a925fa1912595c3ed25c12ae609d81c893c32cac2eb92f71572278460a85f1181a2e6491092f71572059459581b1180e48b44f08c150be223fc480894d128621a443081d507fe30141968434981b13040f98c0690cb15640bf44c1a5ee2ae459589e1182a17c44328b9903624bd460785f50b2649dc307923b181a173c6098521027a16043ec8407227621a4435894d1286217c47088f9038e130429952f5a5ee2ae44328b9902ca2cac0d889e1182a17c42eb927911fe2534434840703a930160d883e9039204ec6024865980e4bd491688650f9e159c97952fd8dbe1f8c40252fb8cc608ba902c1c9240a252a979c5fb25e5))) (q (ReplayFast.packedGroup 6 0x3ba29d3c50727471b6489052b3a72a3174256844b25654e56237850f095d4d7e37993418db2400a99ccc5d25671b6425a84cca53f0104053801702b94a760b391398b0a17b40c192e9227149862c2913d106e242a91cc597246f1ac43e552358a4a1e7499c52118f7648d2901c5330c0630562f285f50b1a07ec30746038982151429986031296305289dc5f708de15e260ac58d0a4a3054626879b02a61f3c3e685470aee12848b850018fa21a44248848b00ea11940d48c5d02da2ebc4f0929d18cd23260d381a30aee01d43e886910921180e6308c5b1296160c2f685330b1a14942a28c650bc6180c481893911924004626879b02a61f3c3e685470aee1a4422581a90a0601d424850018a8a130460ac34f07fa0eac86f494b9296151463281ed175e06c491693a2929715141e2894187fa3faa483c1a70356052c98647d58bf648da299cc5f182a2b2c09e85810a8a14cc3ea85f50b2e319448381f50a322ebc30581b10b6e21a44a087730f9e1ed44a549418b0206c409e85e3247121a60b281b1074e060442a894d10d2250260ac7d503f6241a4a5d22d18cd25163be8944928317cc9b0913b18ce0ffc90849078a661f54471c5f50b2e4982430c5f50b2e145c30947d598be130463087d5159604f442cc5ed07664d023eac54518ca317c2998c610afa17b42cb85e313f627fc30188ff129a21a43ea88590266051462683c510c217e43da894111c61dcc3e886a50d5a4b540f68baf036202848b881630ada07541ff88250e3a4d7a471c53318c217b42a28c6518be15f42f185970c0623fc4a688690faa21640998145189a0f144a08c63120e242449789011286238c29089fb0a62112c0f68baf036202848b881630aea05bc0ea81d3095a12a41ff80d30d221a9427a811904820c3436c93aa928302840d1486198c215f463285e30bda180c4808943128223fc4a6894b18ce1f6494f87f890b331842be8c650bc617b430189011286238c43088ff129a252c2908535253e21645d781ed182921662f193ac8fab31842a28c6518be14cc3ea8145189a0f14358857d0bc617b42cb86031202250c4a089fb13fe1f349d08773274d1f56358857d0bc617b42cb86031202250c47185210a6a1dcc3be8c4d078a1f52299cc5f0a8a31942f184c118b614cc2cd85931596318409e807f0bda2162299cc5f18b6151463285e309824004565813d089a01fc2bf85210a66238c4a18857275d400662f920303f6400293cc77d2729400662f84c10a8a480c93c92b318b649e4631869520014e760d8922ca56731943be8c4d078a1dcc6318c5b273a1f343db86f30d721b6422692b2928b14842f18944a76323a44a3500198c6316c62f8c6513fe1bcc36c844d1ff240047f7865f08b149e60fd85f50a3a184a901cc5b18c2480c260807f027a17b42a28c650bc6216693c8903127221649d7c3b302f94eb60d881c8a7571be43a0529f98ca318463185ed18ce1f649ce85770ade1e9c40a881307fe101c3818baf18ba06fc94f53a98cc61ae29d3d20f18cd480e90193a3a42e319a901cc610a8a316c565857f18ca178c2f6860311fe25344a593a30fb217b492887af175e20542fd9202a74b1f642f187f8a74707b49288baea4070ffc90152338bda48ca4a2c7f9028a25129d0c7b5078a4e7e3e787d30f1248c29cec7730efa1f3c9cdc3c518994e66463848aa44317b491053978db2440a06dc0db01c2009a9cac5e326e530560b68c14a72717b43015391928625043fc538f8be605940ea538d84023f329c5c4fd24ed4bee10592faa7131e543e75219826605f2210d21908414e1e3f187e10c894e1649c88c8a6c74d8c3e65383a5d205f29bdc64524521ecc3e548b98dca4dea433c8b910cd4df62f392f4a6f71b7c322537783624d829b6c94d0be2252c40a52258bea4892450c93711410ee61dc8c4ca6a71b0c37852cba38215e2920d2410a9e15341ef52bd8f2a0f143e6523f83da05b42fd833101ca04840f1808b012a06ec258523b8bf21c5440e857301d2301290ac5fb08de143c9654f898b1e4db2609c0c509a5280e2908532913b17ec2f3859503e2183a2a2c4c10fca3e240d885450bea179c44e923f2476164c978860b26aa146408c935326ee4854501816518260ffc9098c5918da04ec2f085872579304e0b281b1262d280e7c4889d247e15142f392f10b264d542fa923b0c1604649bb8ad51592304c2f087931406482a90ac7e506224854642537789824d4c202937706220f3484c53778be62b4462a85e102764ada2a0c54108aa1bc2994d32910b14d562fa851d0c154cde09e8c0aa59b100496692dca62f17cc98b532b8df2455244ec5450bce17d47c484c1247e2b2c0b2859325e2182c62685190a3a0ee462d8c630b0e1a54995935511394cae56585f50c1613d428c851318b6317403f927788ca123a91fc54523d717d40fd923a93ef253443493608a8b3e240d884c126ee27dc8f58acf077605948a38869129a215442f923f0af6160463a85250f2617842a2523fa4ee060463a81332437163499b51eb93ee3e249bb84c126fa48fc2be8585159a2b248d8c5e925e1313e200936e98271f943da85f9103a1f3c3e583cd07e2497c4034a03828a2b324fbcf8926ee06c42f984c10b3627dc5038a0926fa314c1f88795078a4cac63e83af227e) (q (ReplayFast.packedGroup 6 0x316c0b2844d02fe1d969228a028dfb1a4c5a08acb18be04f42ee8581077248640518c5b089a280c47388eb1196203c432848c8d272d045658c5f027a17742c0852113fa27e403a921902321c043008c6103ea146428e8513175e316c6318c5d0be606c40b2807900fa113423284b51272280c06388e111ce23ac8c588d711e223b4465880f09b61d94245932d0d261bf2380cacb18be04f42ee858107722404481869d25ce280c29a8701089a1dcc62d85970d6e12b42b987d102ce0e9c996521996822b2c09e85dd0b020ee49e48a0311c223ac34e918b10ce24043008c6103ea2ebc0d8816503a6071c06980c524314f26225844d278a316a9e3c70309b54f1635b84aa8e03317c1dc8acb0896280c0a08c4d07861c0414a86b72757198422c4701844e089423046fd8e021bf447a839b106206dc9c753738b1a46529a3d19b05294866194811c905300b409b8085105220ea7c6c58d245d0ee61dc8b410a6616347c68c610bca183a7c6cb410a8a2b2c2608c650bc63e3462d807f243213d494e521987723e3462d8b410a661bdc630850307722d0429986f718c213045658f8d18b601fc2a28c650bc64a721dccacb1f1a316c260807f1682151463285e3077213d490c851d18c24a761d9929ca4330ee408a8acb1f1a316c260807f168215149d543b99f1a316c5a085330b1a0ee4917850318c10ee69a38acb1f1a316c2c384c100fe2d042a28c650bc614cc2c6937301fa044c9178c61277e240c9c292e724321a44247849108c611942258c5d077216d4276521998b601fc2c6875f0eba1b0c9e186f50cca1f342a383a724310ee62c692c30772150a9e1c0452747199c22e53a18f3631329b9c07f1dc54d1e7c68c5b18c614145a08f8d09822b2c62d807f18c61a542c3854518ca178c299858d245e31849df8903270a4b9c247849121f6156422583fd02fe1e6c9495339808201142a152b780ce15e27c6cb410a8a31947c692b70a364bae9af8c62a5b716dc96152b79f1a2d04299858d09821bdc63092b70d623ff47fb84f918ba11bc25391931f6609741988fcc877304cc3cd83b902f94ade2998c630dee31842838ff69f1b2d042a28c650bc614cc2c68acb1f1a13d428d850f0a32318c62e8c61096a1b649df8901244e234c92c84cd08961fec3ff93510ee64a4e09985469f1b2d04299858d0a8a2b2c91782010bf64a4c3588f8d02261d743af86c30dea4ab633286670f9615cc2534f8d8d6216349178c610a4a27fc25784ab272a15d42b9847108e631749a384f922e61e6c62683fd02763e32949cb410a6616349178c610a8a3194631850724a71bcc9d1522f8bca182a906c04d0a8d47de3d78812a34f1dcc36987f4a32b12bc255939508c6112c62e84b509f2133426d86d30df20cc43ac518f89f61b648c2c4cd09b6235c468517f89564e5422593389193166c46451758f0e48ba483c58f120d15062928540a2d3166c9d051658bba4dca8aec5ed25d530162f692da957317cc95b494d8bba4a4a4a1c5ed241924f61069194927717ec8ba49398a4245a249bc5ed22c924b62e89252924b178c55c4923842247da48fc5f71809086632d8218922717ec956429d840a0a72487c24f22fd243612b91849213081c8d348fd8406463a47dc58f22b9075e2f981d68c0f17b4303434384120d0a11cc20504710a6610382988537081c14d429f840e0a7a229c44108a5085e1018216843b080c10e44dd8bde137229ac5210a6914c629085308a6f148429b46058bda181240ac5f11029074e2f981d283b317cc0ec48178be2205a409c5f11025206e2f8881a89c317bc27044db8bde136a26fc5ef09bd086e101821a842b080c10a485192122142466c9091199002649b8008907b24dc41e48f3927a23ca414c93d105122ee49e88ba90ef24f443b48d5925a2352461c939118523be4a188ee824f250c09348d39286234a478c94d11e122b6456892491f322b448f48c1915a2302427c8fd109d20fe47e883e8c4b24ec312446d927611b2413c93b104d23de49d8922909724ec4254625921a189247ac9130c4923ce48786248b5f23ec2d748f191ee16ba477c8f90b5d1576479855c918723c42ae485191ea1572415c8ef0ab911b6461846c824f21440934009905600222ffc5ed0bfd4f060b481d58be607529dfc5850c0317b430053bd86d61dac097834ca77705b40f248198be2206289fc5f3227d48d62f49234a42317e490851e5840e47928d2c373234945462fc915091bf17dc46f4235841608d2119c20b04651166222845888bf111422f47718a521dc2098c52b026108be105822e8463082c118422d841608b2120c20d048118462fa86108c1f17d4307460d8bea1832305c5f50c15152629285488a8714942a145478a4a151a25fc449097d116e222845a88bb111422e44ed8bee13b2309c5f50c2511e6223847889df17dc27744eb8bee13aa278c5f709e113ce2fb84f2904b17e4412481d8bf22072410c5f910410d36108834c83d317ec0f441e38bf6078a0f2c5fb03c9079e2fd81e6903f17e440f48238bf2208a968c7df24251ee63dc92d0a29317ec8a453b982d606929dbc50718c52e663e787cd26921ecc5cc53b58b2e1ac43e841eb8bf607aa9d9c4fd1fed4abe2fc83ff255d3f7637986d91fb94ebe2388578a757318c63286f30db2) (ReplayFast.packedGroup 6 0x13ec62d8c5d0b22028c92953cb92aa21c40ec53b7818e13d490a93998b26182a962c0e909dd485606384f507723184962833d0a0613e462d8c5d01464854090c0e9024148560638c610a06316c27a83b901464b1435a84ab09f2317419e8201242a039c25d811d009603429a0c1650362074a8b6d16d0a614be62eb939303624bae47f918b03a54b1663093b7018d4ace051859724a71adc9ca510b9406239e34e8901272523562268a03099a235447350e58e064cf46334fe394061a744808600906b176422693991405089e26d8741106a24ba063d3d5018e147411392630de6318c931934118c924de0b880268dfb1f6440a40c7959631842c293d5044e0ee44fd89ff0dfa3a7c48192e7018e01d40468097020205fc0b18165175e1f5497c81e2818f2b2c0b38c610dfa439462f8b410bae2b2c2c293d51d3e240c973910b12024964469922711fe235c11383b902fe060449b8baf018e494c62d92b30f361e4c29f921907fa318c3598fe3090e3f9a959c58d256631942f492c4a567316c0df92b30d6614543e88c5d0aee119425a93cb03c54ace3f892eaa4a7318428d8c63243248ba063c58d27aa089c1dc8243159627f44fc83ad189a1e6c2a3925318b6466c03e80791ece085443a81cf0392031c0d98826a4a7486c63286b725653f769a887f8926f2d045658e9f11fe462c2c28227077206c40e9893701a603147ee50e587722b2c2c28e9f12064b9c88589010d3a2d042eb85350ee6280c2258865089a316a7eec32902353a7e2c2860690cb165c35b90e509591bf663093d507722b2c4fd89ff02663f741d38b41027a04ec62f8c4d0b1a1bf43cd85b50b72151c432808d012e028c080810b23360e4c1c883d5068a030c0134865959604f462f8133243631844328903270a3f740bc83a70b0a089c1dc9253067a319463186f30db23a7a7eec133159616149ea822707722d04432813d0276240c62f8c4d270a163490d83c30f36151c7ee844b0d66146c28a833d18b6466c62e829508ca01d42464fd7890e3f5a7eecc631fba31929edc6910fa14f6647c8696a7af19ac22e53d5844e3fda9e9c5930c2547be89a91ef06394f463279134a79f18048b68534a79b05c409853cb81a613729e4c54923360e4a9d0c5e1027a4cb4226876491eb20c447a52b38b16146c2a38c6309264aca9cbc66108b94dd639684daa6e71b643a0519591360c4a49cc0510cde08d2349c7df1039120625a84da844f0ee45658b410d26089c2408939232a31842f281f50a321bf45d78c5b258a06c40b285870f361e4c0bf8c4d18ca215c9a3d2271249465649c848102320454113869316822b2c2c2886512064e14973919524a716341dc8acb026604ec626879b0a8e112c9178c5b233612443488294927312041138b4107722b2c1d383c3189a04ec0be92e71206219463081f50a322ebc62d858724a521962eb93be89031a4c2c6886516821a4c49c8227159616149df890325ce12048cad19502fd12065658b410d2624e49df8903270a161424082270b1a0ee4099813b0dfa31342da879b0a8e112c9a38c5b091a118c2328ee318ba03f4276534781461adc25790e58ae61f42240cb410d2624e4113858d15960e9c0b3913910c9089e3498b4107722b2c240811921ca089c63085e503ea146428e8baf18b6318c2c39253258a1e6c3c98c650de60ff49cb52c58b1a1f3496192c90d5e45fa929cacb02ca06c41dc83a70786442c62688552642462c6328701a6ea4d843ef8c66844f2d0434984810232439408280750b1a0ee456585fd0bae16149df820112064b9c885919503021c04359851b052a0eb4626879b044e494c3e885b90bd215dc3d387b518ca07ac63383ff22851c0656585850bae4efc48192e71202442c8ca818124b217f42c683b918c64864917851f0f9a1a4435792c5243617a438052c58bae4efc480925918c64864482892b0b1a319436c87410df20eb462692530b6a13cc2b987cea4a74b0c964815508b948be35b87cca433175c3b98793258a31928cac1671595442e56583a72581439603a858d07722b2c099813b0dfa486c62685cf0bca1e6c1e18c610a8e4efc225890111a6496487286b30a364d1a872cc6518c61b6470ec4cd0b521fea240cacb1c3a31842c284809c3b3e343494701a2fe4b0a240cacb02ce0ee4872833d0d662d043498acb12724efc47f88d71202234c70e890325ce01d40c083a7052a4dcc62d919b0e0211fc240910a8e030e9c49c93bf11fe17b42c683ad189a1e6c96187d10a8e17a43d387b506e21c02872cacb02ce43928bfc04f08b943965a08693159624e49df88ff11ae24044698e1d12064b9c1dc818106520ee43498075168224e456593bf1202234c63183a721ca316c2fe820122fe118c23f846518ba039c276811d09660314267517f87721a4c5a0893915964efc48088d318c60e9c8728c5b12064e142c683ad189a1e6c3e686910916112c96185e924a63192872c58d0d6e12bc8bf857318ca1e4c3e84e1d927201d42c683b9159604cc09d8179243631343cd83c30a8e3874359833d052a46548cd4e1d98ca318c37986d921c924e62c685d710cb48bc630470198ce31944769143072a387237ec58d026604ec9d092c88d272d045658c5f0b02177409e86930dfa045408c87010c0231840fa8519175e)))) (q (q (ReplayFast.packedGroup 6 0x2d049128c5f18c231341fe916f828a3e4a630c0c7168214cc1e0870098bb1df40a28f90975f05a44f087af118625425ccc3b903f6031a4ffd18b11ae505c0e949fb8bce4bc24a0c0c70796480a301c66b08b10ee630180c7077227ec4ff894117324e7a4a0cc5d0c06031c1dc858f18c231942ea939f22de316c2c18b41233e4e4c47f918b24aa2ebc0d38153128145be9cf8c5d0c06031c1dc858f0d6a02948cf81a322de15d42bb84ad0a7e1f428cfc3cb018d319e95a939298bb48645a08c610bae319c62d858327262404913813318b92e662f487931731319e0639219032a064c1dc815118ce2d042a282431f12180c2c792350d6a08d48cf8294a433319c90d83b898cf48646324baf818e058c2bb816d283e2ebc63381b1255e075290ccc610baa486462d85832726240492c939f0c06031c1dc858f07961acca008c670fb248ac3e6541f818e05b4a165219a73e031c05286030d6a31842ea83b90b1e0f2c5a0941f284a04cc62e92271202181494384f50ae612ba62ecc5d018d3f7623784ea8c07318406383b91fba2d042eb86030a8a054409985e918c6163c4fd89ff07961e4c961921918b617fc480922727fa1f442bb93ad175e07b4917c7d5120d486606383b90b1e180c3c98fdd168215141e581511f1248d435b80a5046a1f4414a85770ae645bc08c84ae9fbb0ee490d860398c6031c1dc8c6118ca175490c813302a605445a08c4d07fa180c1e5922f18b617fc480922724b251043b98fdca883437c3e691070d5e0d7c11a9036a87f2404a1ed22724b23f72917c58f07961adc91787d30a7e450290cc0c71682180c6308c6318ca17541dc858f287a0f2c62d85ff1202496437986d9243244c47ce90eb0f9e0d842bb809f11f63132a1ec0c70c060f2c6308c6318ca17541dc922f0a0e48644a3943ba56a1812a1cc09102de5092a1bc7b30ee150d62b28577034950ce025845aa86315dc0d34b998b360f2c5cc48c988ca1202228c59b0d660f2c3e943b988a20ee4630943111913f8e2e8857d0a0611347f154318266316c62f85d10afa50c43b985350d3a24042818600a863031c5a08533285f1acc1e587cc91cf239c29a539b8d661f32800c0db03d5232662f83b918b6113463085d10afa140c30089010d3a14c43b98903270a400406388c907964e6aa16c9e1175d50ae3f283f110194006630900108a150063da87d2a73f4e6c063500198be44f447f918b018e07b45a08baf0a664e7c8008c64a7ab1c6448f539f836215f493c8c4d018e0f042be89fb13fe166c9ea939f280150a611d8072a737180c5a050e5a4da18024fcc3cb0e03027c0d14451818e166c872845118c20ee462d8c6318be17444fd89ff0bfe2404913870102662d0429983cb275a2ebc0b681ab012201044fc80f303c606f40958026a3ef1f7c4a5c7b510391c066318c5f0ba217fc47f918b018e166c3808baf02da069c1e5894b16811c0638081b11681439663083b918b6318c284845118ca317c2e885ff12021a742be8903270a11340638a030a6204cc3b9877d27362322228cc5f0772316c630857d18c614242e886011202114409980c71682489c62ed3ad03da2eba4fccc610772316c631850918be15f42e8860111fe235c4fd89ff18ba119487284e101a627e2228c451168231841dc8c5b18c6317c284857d0ba2180447f918b018e07b45d7900183621c024fec5630aea06a2228cb410a66031c04f845093f3104c49d48f38f5e1bf225bc70323ed11465a08533018e319462f8c610afa07b45d781b124f231341e08c6304860ee462d85090ba21804482892b12064e1447f925511ae462c29085ed13fa27ec4fc89ff0b364f54a1281630ae207541ff925118ce1fac41286f90e461c9c38e8c5d252a119426d87cd200223b425b869108a21eac3d888f30e8a225c18954278d5e1912886c44d221950962cd83cb0351508e35a851b067a12ac14a804f284319bc230541f8b3215d428d84ae9f6b3fcc7da824b1f594f563da93d5080e319aa0ec5770355506e46e8904a83305b40d554178ab21372a0ac4f909010ee66308c5f168214cc06380a50ba215f41e586b72726240434e83b9026614d4501877308962192a09c44b14050ee61dc9170a8231c8c38e9228a81f19749a9540d8ae613caa05c8dd12a6206292ec44d0bb24974501540980961172a03c71909d54b8626d92e1102550164078948a8071acc1e187cca8034944633448fa70a123a1dcc5970aea15dc25683b90fa14ffe3c992c2a5531f7c95453fd8d6e1abc22e53fb802e055a9fcc79b07861f3a9fbc7eb103d4fd64a8816711854fce296844d242a444a437c8dd10dd4d763b9935ca7e31f6440953ef8ae61f4a267c5e1244e234c0e385ab099d4fb62d48812a7d716b440a53e985560f8a9f3c45709514f968c5925525ff4bfc9b053e3837e07aa9f0c01d02ad231e4638530a797101c9e5928289cf1b2c27384bea7bf11bc27653dda6924e1c40453d58f4e1ed48a18c6687731dcc1dc53b788ca1372929c69711e6246290ac04508b50ee62258530818f031c27a83b927a64852565c0b301a10ee690a80c709ea0ee4434c5e727310ee690a8b41159607d45d79253276e179462f813d0b0216dc1dc833d0bea031c27a86b310d21d743af87cd0cca1b0c37a5253a42a031c1dc8c630a0a) (q (ReplayFast.packedGroup 6 0x2412a89c5e908c153e62b9856529f15446333866b100d53e62568115094d3ad675a825d04a209a47514eb5a9f2098c1258eb4a9f353e47524fb79d3a3edc1248faeaa1f0104053550d8496094480d5197877a465aa85c02100260342a84c0432a0f19a41184ef9807200f401a8ef8a79f15f49e7550583de07920b0c57d02c1540e0fe9224aa0319b411751898bd21e748c492c2a9ff215c91381c4a6b74d6c30054fd86b23e82a7dc3511f6553e612b9008a9ef19a411741cf808e057a0e2c1c50b46073aa7ac5e90dca1e7440254f38ba6141c30054f1854208d2a77c04d00a2150aa76c7150a2a1d72a75d441272553a61ff936ea9cf222414d5477a8ee2402a72c5d50c01538e1ff93c0a9bf4b0ca6f92c8a9c34b24961812d29bf013c0ab54dd8b6e16e41f154db85420b520d6c407035a4ddaa6cc51b0d6a12baa6bc23d0d1d53564389376a9a715d40b984ed29a312ec01354cf89e213bc2ba85c903d553362c584aea997011c0258542a99352dc25854c7a70e202a258c0db296e07a40f38173096153169818822a98703740718026a983025c0468026a8df0124a375307a5aa208640f9307104152fe34c94bd91f221f2953c1690362101c95381d4a97706fc0f351d98c9e44d48ec8238a90f028ca43442d885a3faaa5cc7af228552de0dd817103c952d63be892c91cf174447354b38f5e0e7aa58c51b02454f360dd93cca95f0a8416c54ad8d320214a55c83f123952a60b3945ca94f13e4a52c4b509bd302e0a08c0aa9470a841ee54a18b8e2082a4fc70310314f1e0e0834c926f05cc49b53758a0a12d423293c691ab141425a937511a9527607281e6a93704f42c081b1229952662048438a92f164428c84aea92b04ec7b853058bde4c12a49c13d1ee14cde2ee8167266d51961f59464a9231ba4403544982825122a47c6390de1302e2ed8c0aa4cf499c29a548d8fd22092a45d125219e0d648225489a322211aa43c6b50a3612aaa42c12902e9520e02694818cda08d2a27d44f030151fe37482d4a29b05948a6938ea8fb013c23044a38b424e4a24bc4a3092e15e2a3dc6830d0215e2a3cc5d10a6951de46984d2a413197c9045475840e0862a39d10721920d6481b54718f5e4db69b68600a8df19a41678234a8d751ac5fa546d880e32b2a35c4071a0551a62268a02a893176ca245467815a0a62a32c40928c70a841f1546185420b4a9d6c2a107c94bb62438ff0a3431ebc9768950989b468444b450d88de143425748c18bae4eb2206c40102d23014211439b818e31341cd840d03fe2302a2fc3ad2641517609d915ca8b71e7c40348c198ee2b340b38c750bae23049c9890325ce5114a098c50a5631ed49585459880e4dbaa22c13b2889103606381ff0819515e37c8756a6db4db447f54558d3e1f320b0d26d255d056e0b0800f02b5514e09e915ca8a3462c9bb544fa5ce240c89e544d8b2e1ac4253544982ce1df4a24519f82ce4572636c5dd18da44f21cdc0c703fe0e6a62fc57f11a90e6e62680c70736103463a85d7159a2304395939311fe462c92a923d02ce467c62f8c5102760eb48ae4c5f8f2a0efc62f87cc817b02f401352ff8f2a1f3262fc3ed18be482632e8806881b031c1cd8c4d118210328cbc33b086910360f9840c98bf1f941f681bf08160f8c8cb8806881b17742068acf176e04f40d8920926c248f4640440d8bba44f448089030d3a4b9c2068aa5027a059c42c853522ba05fc2608773074e317c7f18bb0881b44f447f944d24aa462c97f840d0f6a2b522f9c0f309e50e6e1cd80c70be607cc5da45f38736031c2f981f3154948663ec89448be70e6c4608c4d018e17cc0f98bb68be7031c2ee813d2442240434e85350ee6280c48192e711fe17b429081f302ce45740bf8859074e130491e8c5f177a2ec43d7847f11d90e6e62680c707362b3463a922111fe462c92a81d1247a467a1cdcc4d1182031c1cd8acf24322b4a1cdc0c7247a17cc0b2813d190245741d3839aa89b04f42ee922118db240491393ac8be706c4916840726de31fa1cdc165027a177429085f303a232049b7922122ba21641cd88ff1202240c26088ed0d3a4b9c29a8a0302fe1dcc23f8c5f18d91446288944b8e321d72a24c3ad1815504e1df83e92825511e2da860aa88b0eb40c05443a27a51069f288fea85b0114230541f88921732a0bc71722a1504e197939f881210d2957c5d10c014a9e936913c835b06b440c4c4d818e07fc62652358d5e1f32626cc4d16914866928923d15a931b65d88c6b24a231b2626cb47227a23fc063923d1899103697f8ad5081a4a9a4fbc16502820eb40c08c0b10aa168c4fb48ab915622a4438920392a24bfa8cfcc7b25fe2ed28a0c23b0519313692a918b189a4bfc5a74c658cca318e361864498c31adc3e94c5f80ea05e4a09886498b7240c97388ff114e059c0c08183026601d41c78293068208dc1d04c4d83e62c5a5ccc25b213123064608acd0b0a31d2460c5810afa2b3a299c8c110f90ee6854852f1f01031e0638533182a0ee25a0c1b103a9250623c85788a672e6406383b90b2a317c9128c65168214cc6308c63189a0ff43be910722e6250487a844d18b61adc8a087d298c731841dc8b99018e16549128c650c26317c0a7851d0a32318c3798c5b08b61b64226911298c30ee45cc80c70b2a) (ReplayFast.packedGroup 6 0x39642b0c04b08c10b9e33182e1809208c20d3c5710ac256e40d34217842e0b9c68d82e11aaa34fc6d082ed1b3e345c17e959c9a2f36741a782f706060bf46ca8da51b261b04aa4888d2322557c6c8839706da366a688d1dd2abd0b861708d171a36085c1738d6f01fa106cad985f50ae217ec2b08e55040206a41c18d109a2f346c10b82e708360b846b380fd2ada38fc2df85bd1a3e0dc468b4d1f81fa56cc688cd2909820bf414642e18836346c10b82e72b66040c0898d6b1ac6344417095d11ab1346e17382171b56575c0818d6e842f0b9c20d85f50bf6085cab78d54842f354410b8d711a7d085e68d82170b7e16f41f182f31b3e106cad980fd2b22040c7038d1f0981346e10b85bf0b7a0ddc1b383e0842f0b9c10b83771ace085c1b383770b7e16f468bc2f707c9085e173841b042e345c1768d589a2f106c173821707fe56cc68b8d550226344419484c10492379268bc41b05ce0bb410bc34f1a2e34fc69d8d451a8236bc10b82f7060621d46a18d4d11121b0414d4d179a3600d468b8d971aba03f46918d2104920bf46ec4d21869e085443a891511120bdc7078df29a2f56cc2fa85fb1a2e3554690958f0981356e3b183429a43097412d82451ada3444ad38d5a9a2f348412d8daf1b46345a6d7c0fd05fa347a690c035069e085443a891511120bdc18182fd121236546eb8dfb01fa55f46904d1b9b2235646da82f706060bf46d88dcf1b5e2424446882d01fa346c68f957c85cf0b9cab8cdab1aa3106cae042e79b5656cc17384c11aa2394c1739571083617d42fd83d10402577c6ff81771a7224240158057010237c641e888c85c316fc2de95db022655b41b882e085cf394cab8841b2bc6576c1738e3b1baa091c6f855db8bea15c42fd85610706576aaf1c41b0bea17ecae282012bc2377e6ef95a71a515786ad985710ac20e0caee81a8ab8b571470955df8bea17ecac155dd8cc65772ab6c5f50ae217ec2b0956cabbb0a1c0218230ab4f09ecad342e185c20f92aedc201022606a2ab8cd512ae2576672a95d79c26107471d5583813e0802ab8c1131ca655c471d803508360d3c69c825f00ae560c040883b10ee557aac1c5f50bf6560aab8cdd5083617d42b885fb0ac255c2aeac0852ba720fc43d55d184be0ca426055cf8d7218c43784da7909603626b8c34f06ee0de41b2837b1b2235c46cd8da7006a196410e81250ec6573643a885d068556861b383e4ab3f1964acf4dc98b7e16f4a314d31ab4234c412d8dc8ab430974ad055cb860a1a2439455c98546009aae3c6890481368e1218d91048a09746c995a71b45380e25a87d92a5536eea9f830a9a5334a46dd8db504be348a6ddc26504b2346a694ce031b76096c69455c59c76099c73655c38b7a16ec38686d0ab830f146f155bf832a0802adec035015256eea44821cab73041c0d4559dab3a365a11fc635047e009aadbcdb51a46098c70655b58d0a0902030c06500c20c22ad9c3ef1ca556c66d595af9baa067412d8d38ab5b17d42fd82011b5556ae43a888923c956a68ee821c9bbf377c7018db5048e37626efd5a91b5e09646ef55a9849a09146dd55a78d0a56960328240ab471afc14f55a184d2346aacfc035043956766c9824d1b39347e68f8245049e346a68fcd1f04b636ba8a5c4d92295378e2fa85fb040136fe6df8e07048a378aacdcc4d063137a6acd959d1b5e09746f4559d84a209146e4559b9b6a38341258dd8ab3304543ae559780ae0202acac7350629564e23d851eab2317d42fd958f87820802ac6c23d051d562e2c18cbca913522406555898bae160ca7555879092032aac1c177040155f602c957ca8fb02b414f4d4f8d820a7a6a5c7350ce61a6269ec53f28f9085e10a82170cb2353c3278d4b0cb6352401780391a1a560c69e4de59bca0bb41738d5a9bcb35ac1748de49c1f561c70782ff060637648f18d5cab0f1b048f2829f1aba001417e957d1bb1561602e957cab0714fca9b558180ba08e2a73d4e710e955fe33f85f70bf21b0c3a48728aafb19e411c557b87de0f8aabcc6c12ac155de395953eaaeb017433a8238aae706c42eb81c6aae30e0cab6556f878a0802ab6c1a9040155ae3e987cf0d3e4a52957c57d255d55a63d7857d2285559e61484f91849559641e8898aac723e44435561815a5536aa68312aabf00d410a555d8b2a183a1d2c169080e22ac1d2555b8b361f4aaacc25d04c63b02a42c5970b36029a0c4c1892909555e0179134a97f19cca5f55558156553aa5fc64f297e554e01a9134aaa312748cd554f8d820c5caa6cc4d053d552e02e867523530c5c8d48238aa9302ac14f549d881e5272aa3c46509fa1372aa2c59503fa069aa4ec1f32939550e19681f9086555063b5834c99cf13e42818ce6aa7f1b0c376553d89d60404279553b9ee23ecc1ae8fdeaa733e64822835d21cd4ffe2c685e927fd54de2508661008a117aa9ac58309fa1802a99c58329c954c62c186068dbb192436e552f8a2a0ce43ac552d8a961564300926d03a954ae28087032a53549c409854d0aae1804a0d84daaa4f254c4aa88dd256a136c2a58600aa4b1c0c9ba87af2815548e2c7809502a20692a90d28b2725547e35787d0aa3b1f440d4951b808a1984250845c9ff71b2433482b90de13f2e7ff8fcb0e763feaa8cc2b72a2f012406855159256))) (q (ReplayFast.packedGroup 6 0x1054b34c3ef2cd15a2e327821cacb359644805689970e0c4459a567da00659f47f55687882a59fab42c3430c320872b41cb7109ee2deab40c401113d59fe1f794a2ac931334b2487f4a5374a6c0ea48c989ee2322b3ec3ef0de559ee28c86f6acf3165430656778baa4e4ab3ad6490fed074e0b281d29c3b177c70e56738a361d7ab38cfcd1d42096c7d9566f85420b5ab36c311085159ae36c8b8cacd30a84a6e5667843e0b72b32c21f0529598e0b7961aacc333f47c48cb28f3f199c22c478d8f3e1e34322565f889a438ab2ec82d108d596e2c8850b0c15304e16a82d30da6304ab2bd19b2cae1172a0bc415282d47862c491e0a3a3111c8e85659a4b21fdab2bc66705a9595636987f6ac734e1cb1c56538cce19742535651908a20eab27c6d511e9578e23795e2ac9b0c7c063564b8e162072b24c44b0ee63762b23c5130ded59160a08ddeac8705a490e5641896a1b5ab1fc90d00b221fa44fc423243a22c42d692de9103220444f8342ac7b20c4442563b8a1e4552b1cc80b10121e2c8a25637814612ba2a8c4b511ae23c42a88480ac6b412c7d0835721ad58ce03f8182ac630124af64f87a05643041ab8f86ac5f47e4120560b8c4e582a64bc44d192d52c605094b09b1b37546c683571c5158b692a8818a8430144a10562baa221162b14c37d2c4f013411956259156101c1cf56238a1e0482b10c21f0725587e2fb872880e703c4039561d8b1247849eb8d6ea673127499c845cac3711cc88d548f8c56523a26ac20b041e0b4a268c4d10b3e1352b0cc0e304760c22b0bc21f05a54f263d093c8ac2b584433385cd0fde1bb29cbc49b272d584e09683690699584633386c70dd9583e3348232ac1b1b24376560b8c621bb2b04c23b0521581e583844d15f1581616786f2ac0740147e687351ff9580616486f2abff18ac31c86ecabfb549c40c55fb81d24722afcc4f90c0d508e0519422846b19a411a524f880e493aafbc0e922a957d6074811eabe70cfc21d55f1854e0f8aaf7c883095557b63368232a40721b490155eb88ee13caaf4c2a10615579e28a8719258957961508306abc7237c27895e181e2009aaefc6e10c8936462378d90abb71134887516d8a0611348b68600a91b54fca4686ecabb30c8421a53c9a592162c9e455d784160e2a2a0c58b0a81574618884c0ab8b101490e85ad24e9493e0b38181229a21542d6924eab831b643fb55b9888e149c2bc55b7ab3a13e45b755b38ba617faad6c0cd019e009a9dcc58f02964ee2acec4f70a062df2ac8c3452b1f05ac09854318aca50c2a14c0e308e650a2ab8c3310a2a04829abc56326ad268e25784a9118f198423046d78a42176447740899342268c0134087918e122a000c08700020222227c5050dae113c26648df81da237aab7c9d913b6009aab6c16f01260692a5dc4132975556607493df8a1e4f7aaa5c7df103e20842b29188aa8f1644285860caa3303a439384f0aa0f144c30685630ace13b42e481e2a8d31764a3455058c6e0834107863d2a071ca418354d184a2552aa41c5d729d5302e3be8c0aa88b059ca2253cb82d24f2a92ec57f24b920d62bf8834a55b197495649ed8d9227b211fc20d047d339e2838ce6a89b0984aac53cf8ba24f3a9fcc25b2aad148e2c693f8824f148c093446d888611b26ffc5f91bfd0fde1fb8df2a84f05b4a82418980c60622979c0b72a3108662c993808407080c10c518582da46126b7c5891add49b62ca9502a4cf0e24a4147b9868e1ee2636c14518d949063ec84052481472627884ef08ee53428d4c5ff0a1224144958746a31f07f4921518583de4bca88dc5252391446627e846509b5139e2e680bf09cd396625a91849cab12d42ef918e9c7f49e42d689449c1f07b40b681ab0faa4c32703c4b52a8d37fe29384470b361ed42bc441188224b426fdc0e90a3d37ce3ca88069bcb16142c08a649417282c5074de3813e1ae26efc77d24cd282e36c8a0a9bb316242f292c29baf1124223851301d213b26e7d11921561cc488d427f84fe08c26d2c5cb1015243e75a8da5121e404412d8eb89b6b20546d8c55b03a936be1fc83370879292e27c85031495369675a8ec9203e092482b4da3888a111ca264da185020b9a6cfc58d0a8505860b081d493db0acc3784865949e21944f64d9d828a17749054d9b8f2a166c1e293809b2f11345184d9594ae11345384d9387de087c1c64d9181be12ec27647fda44e49649a887fc91ab11942f08587089a04f4501883511c2235c46a4d7187de0a8416a837307b935be2f285429ad70fbc150822b05a5253635394268fff16044a647f78fee16843ff4d67814a1adc14a4d638c0a49b40eb4d598baa3556a208604981316842d68c089a8730bc2038b9c9a63012c68bc66708c123ee046914090f31c4c3868644834f069c72943a585fe0a4a1c3c211041e0f9210bc7af0749069e10b8d311aaa55c420d81a72bc256b20d3cd552ae2085c20d95b3069e15c46a184c11ab20f446d58dd51bfe378c08380f7034e23ec69c8d6f070e00bc68b88789ab355c4aec4d55aae2085c20d95b31b5657146f18107034e0e0c14a84c09aa31b443224d43aae2377a6a0c98912ca26ec9b78a089a7f01748d4490d840a2432698c10d1b5534a669895b69a431b0c1844d1f8092541a68dc57d29d5345e323865b0cb2) (q (ReplayFast.packedGroup 6 0xd8c47e50358e6240127c8cf911ee640d41ad90269f23431c7c183591f21431e1b18357218d574e01895d301095f1605691e52f8703644278890910f221c44997c18472001414f4ab9880a2ae2960c3b125815efe0fa88e2af7b14642c8860aaabb07ecaae40938b324744013809309515eee2039524a8f304cca3c57b98376078abdbc6d90bc61f649ba92df11b15ed60fe955caa0f144ca8357b3846e0c32070c16f03da03840f156258f5e5892bd8d7b106ba0d5c86157b19f160d447c257af8492096c82d57ad9ee20d5c7e957aba06e3e4c1ab90c8af533b7424390f486eb0dd489b57a7897213caa05c4fb281510ce2048432a5d706c49758604af4b4704120868509595e8e0d89290aba7574c10157a189f22e02ab9c5d72ae65e7e91389010c0951de2ef9476af07220c11986630959358e0d88d62a8ef12d427c86d928ee18128c0c1f523015e06bc09782af3b583c16c822caf37010cbccc66304655e5e295852502bd53d6a7a90b70e6642c2a7ac7370e6a447298dc5e929ea4c6c40256278712589abcac0572f2700ac04257698c9219d424487390d3122ee32d887711765da410d5791a63e4782991c58f26455e3e0fe839aaf1b431c81a835121b9137e46b925509bd5e2e2ed975698170edc60557098f6e1ecc32292292e115e2685890e704b24112bc3c59b0f9d367e6cf87a49eeb0dfcaf64f0984ba554a77cc06504e2029a77bcef91eea3bdc01d8f089eeb00cc01b8f74af0b4064817825120155e0e7d28fa904ce3ebabc0d78104ba09647ed57819f8e09847e0577fa3f22502bbec7af07455dee192977990f21d5abbbc13b15715dd61f9971888670c841f58432aee70fec6f9459f924e24bc46b92b50c0a181c2cf854b09b55dc62f487df10095dbe7d090ed06ba412abb6c12b02ad138629285290f49137e27084df0aae4fb2a83c0e72a0e07d42da85b909da15d40f1576b801e002c1a6863304815da60a08452aecf0f24aad4b2b8bd21e4c595531588064c5493f5765880205a4bb1c1b125355d8628e93d2aebf0f14992d3250376383abaec57f12895d6e1ff9290aeb3175c9c95757827a2ae22aac4050aa95d563ef872712955d4e1d4841e8aab49548c58554aea317543025429814650a2a83c1f52a0d4ab62cb92aca8f315f4a3c51718afa45c2b1bc51b2c6d51a62bf9468aadb1664ab653f388f64fca3fec5e30ff949062ea9240a9a705c4a69545f82ce517a5d7c5f1175d4e862c093a093ef16044fb48d589f62352a06d40d10455d3e35287caae9b0dccba5c76b0f4945862ea9160a7df158c9f75749880a1c0cb98570b82d25c2aba3c3b521255d163da97438e4e5cd2ba0c3a908455cfe35487d08aab075c0ec85ad0aa910362c1840cae7b0ea4ae2573b8b2e1ac43e587cd2c6e0f32b9cc5a711d95cde1d4840cae6b10544115391a43a108c2d6939111615cce35987d2ae63462c92a8817103216b46d8572fa4aa4b1a602c66d0f49128e20288af116a301492a92b509461552b96c3a70fa15cae3ec83a924e55ca634a91a8ae4f0b64b0782d2ae4b102487757238f6e1f4a6efc5d50afa377ab90c8ff0c095c7e4a68294ae3b08f4149571b8cca1e92b8cc2a106460b62b8bc7ed0fde25348bb87b70fa15c563ec87faae2714ac294834c8eff18943bf57118f961acc1e6570f8b0a0ec4206570d8556030a47dc32911f530262c28165080e1ebca758c090b460f7ab85c7af07bd5c2635487ccae0f05940ec57058b0a59dab81c3bf0869546628795188d1f0f043474d918a1e3642a0fc527283d58b6b1688feabc34644aa955d78422575a8b0d1610ff545c62e885308d1f02948b8447588ea1a3a076c0ed2bc15c0620a8820981b19148bb8c0cadff1ad48c956fd821e04343af56fb88ea247ab7cc46f27a93b867709041049241a2b4bc3292d2d4c5e1e09316adef03a418554db8646536aa05c70328161202b7ad48316c150762b2941ca7d3070c9f48026ade705ac0a481a4ade31c0c5b156ef827a14d2b76c0c509b95bae008802302ad58861fd9620a657143c99552e18a0a4dd438184b508ca236c97085a511855ba696485490b16466a91dc7df24755b9e7d982451f715b9693a96c7ad8e108ab71c12d009a057ab70c2fd02355b7e1998fccadbb0fcca5156dbab5a046ab6cc56309d922b64568886adaf100494556d58a864f5c96456d388ca54c447f88d728295b4663388b4ad9f3a847d982491f7156460a49590ad9b0c8cb65c2a106095b261f9946186465182989d3132591137608d812301a613d426e56c79162489c9a84745aa2a1d12b62d36522795b0e9458606ad8306c490e56bf8f424782b5ec24f2af95aee20e8fc2ad730c443a2551988de5462b5bcb5f02822e2ab5ac211041e0f72b59d51108c14c763d0931ca79317a49e453d581d24f5240fc5b7103d5ac6480922711815a66b4c930ead5f119427b848cad5b10548a856ab86165aa60358240ad4f4ee4013470b903a1ee438556a58cce199496156a38646031ab50c2a3263d5a7e10f82a107de0b52b1bc5730aca1ad4b1b569dab5a0b4ab4dc7730a8d5a662ba89a2acb31b4cb2c9534ad2f530c08d56458bb65912b4ac02f04355a4e5c4844d16ed56460e09590ad230fbc26053178136053c0d1493182d24c5a312c62512615a3eae88c82ad1b) (ReplayFast.packedGroup 6 0x4a5c464845518d563862ba985a903f105440f58df89f61b643ec971531bb1c0cbfd893eb1b705b407281e2a6bf238c9af58d9ae2a635ebf5893ea5a7011c9698158b1ab056c7b858d3a48631e29afd2632ec231ac9af8c68a2bf5abc03a915eb1a307d4bb058cf95a6320c63c8c6b11aa31cac66c51d10d162dec5b87ccb1970edc0a09368b17f164c97a85170d624a1c2f287cd0ae662fac4ed89d16996326c5192150345631e28991ceb18b15341cf58c3a9de5202c60c20d04160a3ac55c5e70c161e84c5596bf02aa4b0c28c93a2b17f129cc19977f8cd650b249ac9352efd021e2bf844d09ee119404358bd8f9a05549cb533787624cda3ffc1b10ffd62ee00896eb2c3962e6012801302ae5872c5bcf8d23c237640279396a40f06c4460920703a962d622886b306565c2436f870d0ead0dd63b58374b1671edc34f87d2b1630e14a8058af8f6e1ecc632c75f18ca1d72c4cc5e90a4a4ffc3c9921b0f9a47ec2228661009e5bac2b787b70f665db4322938731314c2e0fc930ab13714b409e989ab15b4ae499658ab8f425dc2c54c01b004a05d4adc58a78b1a1f4ac52d05f04ba4142a07c5e70b2620143e587490bce164c402940f0f95628e027845ab14307ecbb0589bb1362cfa286c6b10a194f769ff87930bd254449ee5499865e5262a7bd4f72a02201a8e7c1fb239d5d5e2ee9756b13f06c40b29320b13b2b4c5dd987118f1489628e8f8c831f16540c7816d248648945dd8c7918ae36745a6589b828204ec5a352e9a5d24b02c4cd1ad10092b46568987116951bbe32e87490ddd625e02b8487010a52ac34d474d8d861d3437840b5809602d2c4ac66128115f0e05684d92f860a7aab1c67504ae1a64ab1918c8f071fc43c158938b1e4b0a7b4c3971ed160b6a18955a980f19d402e982c84eb09d46034d5b824a356ac48c7e51009623e3a991f2b11b19d4c16427f808609fac45c5730f9562263e598878f660d32c42c6390f49620e41c8915121909f613e87ccb103246c446587f870a5202c3ec09f2dd961ee21188b325ce4b02c3cc3b728b961de18f82d2ae631014b9858758b22142ca238fdc8a67196c2298533040561ce202973125b96186c309468b0e310041d8949ab0db24dc2bc56ed8b3661b28afc465096a5bb48af586f8676027c08d572fae5e4abac36c3cb03554d0e3da9342a7db1cc439d8e66a2334fb488c586b827a280ac34c5e924361e4c9ff8805009e4e8ac33c40526dd61960f99838b0c758b4910586191c2235c46453f78f6a4fdac2fc1ff22f961763308546addf06fc2e654a18bba5bbaa06d4a12819071e2ee813d038d616e35b9832b0b31ed48ef585783ee4892c26c163309949060d89240b0ab16542f3860b0f264ffc90d8151304a4e5c3e6481590be489c92a8901102a15349c958538b360f140d458518f4e5e1ac27c16d309b104c9f1575f8b365d7ac25c1b1080a072c42f918b24aa2d042ad86fca4bb1f34bc3869124b96126196843ab08f026c0d458458f364c8ac21c3dd07c661060e09540b07f027c0d4583d876e05048a6583b8d9a12fac1cc0e5297560de1968438b06b05ac94758338b2e12bab13c66d2c4e0f74a6e83730ed6220c6cf58318cda589a40fc7b5103e45f2c17c1bf0fd6105c1f157c18cf21b04be0429d922a22248c6861b05393b86c17900f04ae3b82c17c21304c63b82c16c2392ac61a5a7b2cf651ec6121c7474e8380623a0ac15c6e92fad60a632e86ecb04f106407988250b8e172c279857503d56096921819523c1608eb8991370ede1732c10c16b02925f6a92ed431283a04cc03a925ca7074e0c9c9581f87da1f9420d839b0bd260763c98808b0371e54a01528ba5164882c0cc5852442240cc0bd2e7288960565dd92cd1699604e108820f07cd60465e0844d1789603e266872d091560360b792b6ab771954add56958cb25a52c05c40503621f6493a855b243960262c392c08b3b059ca22813b10aa215c47692270b4e16740e458078b1a117a860c58d0bd21a020dec1bd03c540ae815835506be409a815d02b06b2430297dc28125f557c601381c32be1516e372945ab00b0ea490f55ef8a361ac4af7890ea6f317749bc4c618b360f2c63058038bae482ac00c64522ee1e241a39436afff09e4ada41a18342063c2bc57fd8caa554abfdc8d724aa1204bfcc55710255fde2c29142afeb1e943e857f38bc65dda99dc59b26755fc62838604afdf0ec44f157e7837e5f9abb9c6e92ee5319eb6884248f0315346334625876e18943c057ed91fe5fae92a927ea74b1dcc9d257e98fb25f62bf3c41322b155ee150957aafcb0b641c182d6afc70edc09d97e18f5e100cb7257df8f6a4aaa918d2310fce252aa08c3b52cd91a4e3da94110d255f761e591deafb70f14947572f89be23fa9f5d72f11e5128e45784a3128649542a693ea8d0320243e687cf0d024e1abecc3b124e55b0e1db85852d855f5e3f283f3101520c64188890afab1614a224931875224c2b5dc65d0f993f867f096bb1fa95f4e18a8899105a56128ded1bd0539573630b86212b9a0872be8c4bd0da2172c0614d518a4e14a42e085c31aa151f635f947caf9f126c22c51cf8b2a184a417c52f105e473abe6c5672f915a16446919111425a122b0c6610ac15f2e05595a2af934704120806f0af15f1e204967ea18f))))) (q (q (q (ReplayFast.packedGroup 6 0x7b463f49c78bae17444e34a5f888a29a49ff8a8094b7145c6d14a598a36368a516d2ed1ff928662228a7127fe2a224f5c44514f24ffc53249c7888a004c0128021003602249ff89b2933f0eecb3645c3888a004c0128d6f1bb21e6c0ab450d8a1a296c2fa85c314c2164c3da89ea92df06c495d93688b8755144e38a5b2556297c2f3850d12de170c516844527fe2964978899f143205142ee8ab8aa8b296c9558a5f0bce53a63f2941ea55714344b785c32fd228b2635c5812c89296e286896f0b8628b452d858518d62984955924d14bd4aae6358a610a1a25bc2e18a2d14b616144cf922130ce240c4e392e70fca507c2f48a591bff04f49604c6b94b614344b797df138e31ac52f92d129d2267a635c9c7133e14344b785852cee24049138445036223044928133027a286452c8a5d8b1a31aa4f5d2ab315114362868a5b03f6267c52e89c713d629842868a5b0b8628b49bb887312ae49fc9318a5e94bb14346088a5a93d727ac0b68dfe93d7143452d899f0b8628b422289c713d629646b78a018266178490549eb8b8628b44cf89c7228e462c457886b24b205a42008d9d14321ed46cd83c514be5e1c3b9954514ba5d8c3fb8a05061e1b4c500969f13d5551628698a114b5493620194b88a1b166c2e18a2d133e175caa289c70bf605b46ff95b914c21e9c201850d14b215f4a5c8a5f2fce2802286c5c3145a100c22293ff14be4934b9587730a1a2862aa2c5c3145a267c22281b1300a100450c929114b2513e3cd850ca83f17ec0df941e8a1b163c2865249850e5e6a2e1d2492d36004c31f80250c5a513c52d815f0b8625bc1e4926d2a8a1e9491145c3ad362964a278a5b133e17742c992491432512452f9857138e48f42e19776a89f513c91e8a60a89f5a6c9248a19289e25bc52c85d10afa53acb97544f94b215f40a08167075a513ab99c3bf081e07ccc24524987d2267c1df9733230a271c91e8a612d3629649538a5b03fa4922b99c3e9133e5a6c52c8013004a25bc0ac9701827a3e4ab4dc4450b1a5a6c3cd92c30b6e16e4a328a00ad3711149ff8a5f247a2984b4d97012e5f46144e3569bae5e296c22293ff14be1634b4d572f888a004c0128d6f231e055ab80c7d925062554a6a899ead3725bc2ea8a19088a004c012899f02ae5a6ca0752798afe49e22e1c40714c116f62e185bd0af14e2e2c1938aad833f341288fb89b4b16e46d25695858262c2aefc6e72bbd578e2f3860aaa970d7cb4a543f8b261f2a72ac465089a3952a07d221027650fa9eec66d2e994b6617b8434a4f70a0c7ba51e3848a478a8c4c3852bd9457e95a975091bb462422293fe918b59dc2a686fc8abb17bc27b84650a421764226882b11da157446988c511ba457a8c4c58d27b9458e012815e990f081433c88329907096482d4c7f82da61f263bc5010e065cba639c33d0d661d7a5d8c18f030a2ec262ac1f530712eee3f298689763063c5dd8ad124da607a568cbb1018e2eec0c78ad118aa07ecc0289fb159131560fd8a8e95a3063c5d880c715a231546398b470802179cbde8b4310d2144c5a29525169e1f7c8fb87b50df2503cc308795313531ce62a80c70bce6014c3892f118a1315606383b118aa487c1d88165169e1ebcae24c558b1205dc06385e70fbe62acbde9189317231cc4c38c5498e760144fa970098ab1054aa54ad1976205dc0c780c718e62b445a58c77300a46c462a4c73b19a063a349c69327012ec60c785e718e65ef45d84c73977607ec55281ff018e0ec40b38b17031e11ec6398bbd0fbe61a49d08bb498e7031c2f38c73177231e62c9935498e7100c43485132a4a2eca5ddd263031d2d3612390968eff5284c3586570efd2b4e0b295c488af04ec460418f831e31fc5a68bbb08ae2b4c6049217190d2d3622b8ad3169a60e40fa81f318fe031c63c8b4d08ae2b4cc1c81f3018e0ec40fa8c7f18e6321c20b98e298f30ec49454c7388ae2b4c1d892d898d71e6c2a34c57a2c60712286c1530a8d115e5a68c571776063c63f85d708ae031c28688ff27ca48f46434c5788ae46140634a0fae6249ea506c13313f2130222bc18f08ae31fa286c59b031e31fc9c986050b0631ac050850709f2320c2868c7288af115c9978bba88af166c5a685d7141e28340d88401242e321c9f29147252253acc0287af11fe21cc63c858318ae18144ab81530f3631acac884f51032151c37c845709f2578c63952dd8a0248569b28604915705a4455977ca29b100c9f283b125b9063e0c78b4d242a031c0fd914cad1f164cb99521583fe063e5a6935f2ec2164c23d818f018e634c9218613089a144cc6783c931923fc20c7c5932ec24d7c23d92430c2631e4289844d319e3fc4c519215319206941e2818ea29b2b4c1d898e92d1e3f7c0fa8bbb03626394a4d914d18f2161c2f297bd18d55a3eb60817707866054c0492e71166639421398d12d1d6056c4e9815244a5a3ab60d8eb17760594c7296c0b1d7106c1fe81f51fd560260fa98e930124d7ac74c133027604f462b8c7931cf1e6c8f058e587fe4fdc64398e53072101c5dd58e583ea07fc5dd8401018d638ec718bbb0bfa05dcc728c09190d639691e8200b1c7283c50681f3037e031c5a693312442159c0b18577080623fca2e945322ba321c46b8c5718f204ccb9a879b0df21c9c3dc854718e6) (q (ReplayFast.packedGroup 6 0x179c9788d9d144910fe8a3887312ae100422287af087e4ffc2f392f1293e29a46ce8a1e887f527c54041d988362b440ec98a10b8625e4c388a6c83b3179cc1540d583aa03540ec91eb136507664d984010bea111400984490a4e0094010801b27fe179c3f2808925e217344af8581132206bcc1e40d5936e03543f881d50a1a18ec31a862d314207ec37689ab0e521c0c4b640d5a4fe255c45b895510e22544973840102d20754286843f00260094010801b12be25642e183b1271e02240ec88ab084e169c0dc858101aa2ebc960818308ca093c41443f78bb62ae20eac45703aa29f420a845703aa4fdc53e41d588ae11ac4e789a7036248b422b84d3147211ac4f58a7907ee0752432d37710d6489c9bc43f787920fb498583f683ab273c4d381b1138e14b4222897302ca379409e8a1503aa5ddca4d886b10da28741d3869d25ce1e54c35817f00ea59141d98864942b101c4e744d388ae11ac4e7850d134e4ddc439895724fe29e43f889eb080a4ddc3d78d9d10e628744ab8a092ee6134a4f4c58107624ca4960496d8db23ffa235c45708d63154c328a38909b177cc6f446bb072143422b846b03ea07b44b989a70f5e100c1d88167109a5fa44f5484da65a4e8442a8a4f24aa2964269d49f14e911ae90b845718aa29f222bc50d08ae174c27c896d13d211ac52c92b114ae160c997897d136e4efcba692e888d706fc28684f90ba612d40e885fd142a1ed499e92a30fd65cbc37c941f14165b4c2cf85eb0c0a14b447f890111ae234c92c94a5282a1334269846b015200dc06b884d117a114c32686570e821fdc52f4a1593d24cbc4be89b70762059cba6915c93d306fc4f481bf247a5cbc06349e9a93a29224b6c4570a1a13e42e984b5142a1ebcafe87af142a13e42e9870312da285c0df9839082627a24b6ca1512da160c23284f90ba617bc300936d11fe240c2d288d71c0e230c069984c92db4cbc4ba8a5912d9285e3d785ef0b0a059c1d8860126da44e447f89031216169445392e7116e23b41d192c1084e119423596bd005a093c43f4a1589f206fcc1c83ff080627a62e9844503da07cc302899912d62404481858526621a7497394450ace15dc50a8a171462148c3cd89e90a8e04cc42c4a1782ce161409e94a1265a3f8c42c8773074e28a48ef89e892b713e42e9854d0aae1804a0d848088af115c90b895a9423181447f93e51491256e4ad8a17136e14342e9863b0c6a1ca45084a178a1a27c627c86dc92b7143422280130c76009431a89d712b648f439489df1c061c0c4ed916327fe0fdc4b1898113cb056409e8f9e92b714344ad986913ae13e470192ec92b718ec31a89d70a1a1be439485f90f6a4cfcc2484f9088a111cb69859f138a1d042cb86913152122e05084ac88af143452c8a4b142e293422b89c5096a11942c195f911fe2404481925511a64e1497396ad13be29644e285830ba6256c21f89e5138649a493f87db0916458a4f2c33108125e34c0a8963137e5f544c044578a1a29645258a170bde115cb5689e514522924232858302d2101c3d795f911fe462c47685a72781279652c8a4b13ca295c2e985830c0223fc8c59147136d279652c8a4b0dbb174c6aa448b889a133436e848a930b099c1308ea488af0cfc52c84570b0657e447f89011206235c91393851c0e034c4c2833f08125e3418582a112c9261619f863b0c5a1024c0a830d06160a84bcd83ed0dea1d5c34886b3271601fc4f8898513ca06c4492579b881218d400d979b0869293652c96ad31362934b69833f14b2115e2e98456949b5b4c52b8a290ba62934302589b94b2626a50bca591496143437c8a1731375b4c4e24a53aa622936b9888fe942f1be452c8a4b0a1a174cb698a4d067e115e204978d302a25b450b93bf1202489c22b899c949b1be4b698a59149a14b4c4d8a531452490438b8a56b1375b4c4ce4a4d8df22964395989b313a235c47f95f9255e160c526589d8df2296439588c9149a1c5c5078a56b13728a451888c928364aba967c5831192235c9675869ad5a277aa94c5d3096a54a2c30c409078e10d2a57c3f3295d612636c89dab03f1f649e5581587d25c0ac07c4cb1e7160262cb84acaf370f1c1204e038ba6380a88cc7af223158b62bb8450a2331c0c88c52778d2a49da976c7af1386275c8b184030e0658b49574a1183624bb4302816911fe4bac8c580d3227e4f0452483ff065a0c2c1508a10ae5f0a8420a87eb0bf2112431f8527004a1734b34972eaf1b07e41e4843aaecf0ec4a2957638b0a4ba2ba6c13b14ba28929a3d34712013f3e7e783571f515cbe1a683e6a497492c3fd55458bd2111400980252a8a150ab4dc2852c514c3e0b6930eaa8b55149615645889a2992adcc501255e240c9c2890111a617442c18465096a1134c0796d2aadf111400980251ade3764aa2c7a102ad509e9259714a2db15f48b64a5d888a04cc09e8a5d14e14bb627e850114ae29645424a4d94d2296452652cf91fe57e2815d02b2f1943968728b40a5770d747e75163888a004c01280210036272c9ff956e938f271c4d385e30bba27aa529c445149a4ffc52949c78baa271a1fbc1f907921114009863b0c6a18b49ff8daf0de20fdc8b189f92862068c96797668b97172c40252ab881e509a6d1c44d027a3e5a63fc7031ca92ae63be926a94c3) (ReplayFast.packedGroup 6 0x1d8c6ad83431b06001c13387350ce6192c929421b9b1602ac6a7888d123622848c88207069e00cc0928d5b06860e5c1d786190c46187410d800900aa46d46e986711c8a0e1473446718ce209cc10f82251bc261fc6f64671898256d41148de1231237b21c1c5250a5e2b340bc889280ef19c403b83830f06031418785250ada157c49997e50352224c13284cb1b0a14bc0bc8abe926713041328892870701dc1c18893899638ca1c1c67100ee087c3c185250ada157c1c181330a5e05e40d48acc870737f43318273043e1e0c1218657006e110410585290a4e0e0c33f86450d76224c6ba89211bc1224e05580592a925534446883d076202023c1c4cb1a6501de6fe86710cae1104055820b0a4a15b42af8c6300ee090c139821f0f060e0c099852f03522b340bc8d1507620e6a1c1c273048637f405588930706361c68990511ae9224e13982431bfa02ac72486c11a9e224c4998d131a3a0dc464387631a4924ce05590511bc11e0e6938e3520a2377203bc20b18c637f433880770f0638ac338820b18c637f403b8783126634ac01b80ab1c92353c82884c7111a3784721883d0d0a24f48ef847b010924ce1328d2a8f070e0c1668d7b1a2609942604077806e110405585250ada157c099852f03521e0c1b682cd159a130403b826507760e6c68a4077840e349c70a8e3500ee04944188d4e8f0704cc2af856d035214947158d2b22c2099455f46718cae37f4055834f04160a1c72e92eb18c619c429784c71c92390c6a784a50ea2477c446960b12661e0a338d2eb1cba195c22084c7050e37f4055820726121b046a7888d1afa390c1b884a51c2e477c3b1867112214c261058c631c914bae72e84cb1c8d3976aee836d059a39742658e209cbb131c2658e5d1c66129497592ed872e37aa975c2870cc6082c29485270d0a191435c870d1aa14ba675c87d2a5c30ddc3e852bb8e5658128cac83f23294a8e1429798a4f719b43e84d17808a345a92dc64f049619d434c51ed822e042c16b51df8cba1d4435c4c638cfe318a8d1c41307cd318e29485270cba318a8b6c0570109458e0239796a267200c89951619afa05e4695515d8cf256144568708a29f466cc1892c2a26719942705071a0e244b412b8eeaa22b15fc98450eb826651a2872c599014a496a834c5b509d5417e82f8f37221e1324889505fa0be44842638f3ea0bf1314c075057a1c643ac2658f28a0ab11ec9d150518d8255f48d1829e82b304b40ac5041a2c2181a251c405094540462bb97cca01700d4add48bb807222ea804c5d725d53ffe01595968a1b15f428645338bc65c52043c5d9010d00f601e85329ff307e4c374fef8b0261aa7e5c5d322d93f2612f954a9f3f1ed4a1f4d5b86b6356a377c6c30ddd3a0e03a8e829df31604a504ec180863be26ebcdd701a93ae6021927a9b430b0c6d04d1f859e347a75bc51b2e751c2e3f5870a9d4b17c497045518bde1542703c1692c4937962fe95b698bf176462f4da3814653626cbc383009a055a6b1c7b70d0a556a5a6c6270c661edc35398a70f492b462eb90e4957305b4a9194c89513486c0998a8182d2481a534cae3027a2d7a52dc04d06fa08b252cc04b1a6253349d1488b8d82222c14d4a5786ae0d6c82543b9877242fa528ca5114ae4074128904094af092c12290aa94a341a482a825d201d20be32b882e949f293c528914f04ce099475c4a51949e3adc828826920bd293e5278a51049e09447694a51949e3b0412b9096949f093412a82531d9129365278a4d2f0a093412a901e949f293cc52825904c2415a527d00b2012099c8084a4d848a092c5a64a4b8d9247b2518c629310928a6a7e8f78944b1954aab4a1f9f96287c39887351ff1287e7e4872d1f8d285e2a385ea942b0d5c95d4a0b9096210a4f2d0051fee1cbc80149c58bae358a4c8c31f2d3d25b6393982692bf027ca12495988321c9c079940c928b132c87a49078ae660ca473c57d128923960af802702de241a414c21f07820a3236bc3c1307d18d62eb940e8c1f1024c1b45db8e0606b221fd133087e44522d7cd6f070237621c4d2c30712150a286c13d11cd11ae2f494e8887f14bc7cf41d98aee4cc20eac34d2f55035623580d503aa143431d863503b2485c39489df130207644eb870313ae18ec316843f23d61bb4c24912e887f004c01289630b8627944e541d9888a004c0128a5b138a1474c5089811f1a258c4e581591b45035606a81d9087e485c524443f83aa134c21f855783fe5d82269c1ff24c510fe91e81d903aa617c5448a85088a18ec31685e50dda1b640ff88e31b2a3fba0ecc4d303aa10fc0ec85e50bce16e42db88110a1a18ec31a81ff2ec21ca4802862d0c761bb4222870314d22944a32844d14163fba269c1d5087e115e0ff88e2887f075406a850d087e13ec27b8a4114b628a221fc0d503aa07642f28a310a42173c4cc81b10a1a17bc2f38a450fb212d42d788e50dae253c46c843f1482296c51498a11b2e15fcc35896a887f1c0c240855727e107660ec80d503aa164c286860b0c1e10fc518955d0a3a14644b58a4113322354514443f83aa07ec2e141d9b0be07520ebc1b103ad035690b81d508d6143406a9147231621cc457895703b2178c93f920b02665d344be843f31422a1221fc401140a27cc0fd89f883b3076421f8a891432))) (q (ReplayFast.packedGroup 6 0x542400440779bde090c1b980071bfa0dbc1c1861d00ee0bcc3428527043a096412d95a7069e34d46878d33015223f4398900b10ea21dc4258897127a035c90f8318843b0bcc01985251b9a355c1b2887b114a10bc6e195371a3209946dc821d06f6188c6ad8dd08a4f083c29485270c310d961b28dc3085f131c2658dc51b961d4436482bd23e50d9642780a90a4a54dc3308d1900ae036426c97cf1b8901de1c1861d06de00cc0038dfd069e10bc12c825d1c620d941bd8e1f00ee2174734442f90de371c6c782671b7210bc0ce85c50ada16cc17982f103d6080408a93988c3b0e0c30e86851b7a0974722486f90de097412d8d2e90df34641348dc68c3b0e0c121824100ca18746de4783969e101c58b461d84b634aa1c1c2430c3a56940038dfd0c3a188412183831a560ad48c987831a590e0e43780071bfa1874310836f048615b42af8265111e0ad41bb91931c6e06a41c18e2e911f391c32584cb1c8121be1c2837f1a560994715464b8a4a5082310c20f0a52149c36486690c891876342861d04ca09a471883771c891876342861d1a5e099c004461d8c4e090c0038dfd041e149c295804300ca5724118436f800e37f41b7861d1a2609946bd83771af9187610785270a56010c03282ab004d0dbe10785290a4e14946b9825d04b6360c68986852a6e0dbc30cc6c926d50dce0038dfd0c420dcc6b98619048a187230cc0071bfa188410983731ae618646a986f9069e085443a887b10ee24544258849112e21bc30ec2f51ae9186600382fb1bf90dce0038dfd05f60dca1cac24507290e76128957486e71884109861d000e37f41a783730c32223c6e986f9069e091410a887510f621dc48a884b1092225c4378d6506ca357c1ce864a90df02a402e9581239a0c5c18980d701b219f48a384b509f621bc26d488f9b72358471582450152017415e82151c6621d443b900b1096225c06b921f062518661b986210c3a001c6fe8619057a228c1b2837b05ea36b46f68ddb1bd621748634373800e37f4447837291470bd46ee488f8c4218740038dfd1c72083c292888f048a093c1288dc71a32318c449d5371b96132c6e1488f8786130242ec87510ba356a325c2f91ad118860038dfd05f218841bb8367000e37f417a864a8ce30944b2e95748c97385c71e839d1bc118860038dfd0c3a18847168e2b07aa0bd470a839d1bb9188600382f91bf918760038dfd05f2001c6fe8373072e0e6471e83d51c31186617a8de086e70bd46f7436f9b0a132c6c0436d87de031a10ec36d06ca36e203bd68b043a19647344007800e0d3c727836d06ca01dc6e98e390ce221d444497cb1ce5084e01a80331ae501de0038e4f06ca0dbc10880770ad6157c1094297863a226448d8696800f001c7134077800e02ac30c861d00ee0db41bb8e231bb638543608679049a41448de8d251abe03f46cc4077800e385c30e861906e60d9c05582970a4a37847248e4b1c56093432590511c8a34ac03b95371c81187630c8007069e188430e8dbd0c320d3c00386210c3a223c1228de0911f0d3c05580552abd18860558e231bb636dc6a782451a2118761a783650c3a36e46d68399079e370230ec0350c3a21d43388215048a377230ec0ab111d186600380ab069e18646be8d791b0e18841b68d4f114635ca30cc00701560d3c01988930c320d9c1b583651c9236f47258d4f0cb256a230cc0070066224c055834f0c321874643836f1cea38dc4998dd0990f02ac7248e2b1b7a24ce6a788a3a3ba19c230ec37306da392a30cc0070066224c14b8525114618741b68e4500ee186230ec8a3006602ac1a789331a9e22348c88c870c3a36e2643c34f0ce2374a499c20d015614a42938e351b9a399c338868510ea222414f86bb0d7e191432e8e6e91471dcc2b5855f27b5192e3258e491c56353cc4088a2912702ac14b834f1c46385c6a7888d2322246c3118e150ce236dc1c28e251266387c339864b112524ce1c28e25041a1a14139866300ee354470d82cd2325228e339889384ce46d2311c34f06ee0dec6db861d1c49188600380ab069e35e46c38d7b1a9e0d9c1b5888d1ae636248c8959e8c3b196410e4619a84239021cac2511b8d084e63187d0800f02ac0038213072a18746bd8e2b070a186471b461d86ee0dfc6be86191c950e566dc8dbd1ae60dec14c8dd10687223410dc8a11ab5084e00380ab069e084c01a8343024a086c6bd4343ab9a5a1414f421b81560d3c6be8d7306f600d46c48659043a015644788748013349c1bb8d2a800f02ac14b8207018a0d3c2e285c10a4e14ac003888f10ea19c44498033024a086c6ad83430c4618841cb8395053e223400480550c3a083434483010482030c17f8027044a3702449c007072e0e546ba82ff1afd223e4448298800f001c055834f1b0e3924092888f1b9a19c443a888910ba0a7c3108342911f02ac1c28e750c33356c10dc8a3111e0a62003c3a701560a5c1a785251a9e22344449191112a086c00386191afa19c46b983851b1201dca108d808ce300d412c82148c3322848c880ab040e0d3c01981251ab60d0c1cb86190c46087400480550626090cada861d9bc237b41c28dac800f02ac6a78889112a086c30e888d114246443608207069e001c6c18e451cd200cc09283850686371c30c8259226918761339594800f) (q (ReplayFast.packedGroup 6 0xe6cb7084388d470cfc11794f728b608c402680432326106c2608a4f06fe36dc1cd96c11ff910ae2438d26845f0cfc712842b190607cc105920908361fc45d8839b0bd21e2c52d843507fe3504713822f1bb61a8c45c880a9c4f296c1059209250a4f240aa93870d4608c252dc5e9050a53dc52d919306fe1522641d5dd087a389c091442b867e320c2608e2d0856106c2b4839a9c5f1a14b544569877e15a446e4c83878e10aa5cccde7060d10ae6c4833f0fe22ec420d843d086a07cc1cd83ff1a8217a43c58247098238bc07e95a7083610ac395831d112a22247b0908123ca51f414e906f0e9241b2123ce331732569c1239099048a4182123c247190538ce818902504ca093475895a7202538c65cc9031204a09947584b9997323b5412c8ecc9733097c5cc4e2fa4121a8c146820d1172531a716cdcb2b4e59c2275c447089213ac06a4e27850a0b9a712c751100e0cfc71287c5087938963a8880708361e4c1cd4ddb8416376c1174e23888e112406a8515280d36261f694991b12083c20d88dd07351a8638986a10eb93886971923888fb11f42664e1f8ac6622a70dc3bf25fd38663c58644993f13e464f4e178df22f749678be69c2b30f45d28b3729362b026fec5d92229362619f8d8907f21ba4403820f0f8a1e143c88de70ead36261fc86e9100e083c19f843505f20a943ad87570a2a03546c44ded8eb619fc3af4deb821e5bf433f875a8f1717a43f0878b1011371e36097c293eb111c6e380d48ad308442b489f49bcf1c6406a8878838f06c40b298ad038d37862f796409bbb1e54a2a4ddb8d464e1a6e8cdd104a2093c7424dd19cfe09a478b4dcd9d023c4c12b8f1e9b5b00746d64dcbadce3f326e3c51509d93716008802302bd370e2cd98b324525c24bc34dc1802e002c0af4dbd8df25bda268c505089a13426dcc15b292536de2f485489b63051409d8b0690074e6c4018c5e9b5b003c068488faf62223c7bc4d999182514442f4d8fa3f251ec5264d8b8082055a6c4c69f2451361ebb78d8706be0d847bc4d879f160d8c8184c5f8f0a1e4435997788f7712d462f47238e461eecb9a4d859d26092c74a4d839f5a3f641a88fd09b031f941f893e89aff0d1c3b845538aa6097c132901e8aa7425c12d902e8987614c083928e86e7101437e85530fb217c42f181b106e6612c435925911de130c299437383620dca6bed22d188935ee22e85469af316649ca4d758bae4a726b9c50726e535a69a887fa8e1f1c3c6a94d65880651c26b0c7eb07cd231692a92b51189357e1a883552095122e2b985650915355e1e098469aa7165c3da92368ad715ac36592e2886f102c1f484369aa3178ca1e4d359bb245fc8f04d33a2ce51a2697c59b078a4e221bdd2870b2e0f341bd87ca9a5b193c13191349a57016412480849a4f095c68c4d25815609248284d1d8f0a1dc268cc02b2c7d34563308e0b300e15e2689c58d0af1344633182810d71343e2cb84a8990f0354983872890ff01644868489005a21fa490c669059a2482626d47d127b313418b49338bae5e7c0e248fd81ea3b72452c7a325911fa6a6f815a8fcf1f9c3f49297298910ae7e6842b2145228e106820f060d224e00593fa911f40c41a99028872b60c41ca48638db2336242ec14502762ba240fc00d27c11e062c6865f0f2e1f2a3a3c14116c9123e24789028cbf198432f92c28c9716049bc981710c5188e08384388c4308047f5461d8752437a30cd30d034916ce3cb91e08ad35bacbd5455f82c65172293c30120cd0e56441866d1b3d0d960269798824307ec40f81210ee62ec41ca926b03f660e45de83652eca0dda1b2c1fb3072628464295d113f204cc1b28376885f027c1948294872b177c5d84385a7ca2382090c121098207ec9af8bb1070a62845a586d90a0a574434a8747124e5fac1bb4385824213041d781fb243e4b5c09084c103f64d7c5d898a117721b6428295d10d2a1d1c4939255242e49fc5de4377a42e2d3a1b9c4051b621bf2090c3cb02420dbe0fd8700824307ec0998c1106de4d7c1e582192736027c1948b4b169e1e0ca928b450a2604821b7cc11079608649cd83659762178c9058bbd1772100c479894f24b21b64299421d88264002109c42324ea1e0445a407782b645ba004c3c32a3d001e727800900ee084c10e8373000e37f41b7837706ca0af41f886f286cb39dc1a7821510fa23e41c283651cd50e16351852686ef0dcc1a7800900ee084c10e821510ee225c739837727da0c5a1b7c34f001201dc109821d042a21f447c8373000e37f426082bd06ee0dba1c1c6612f9d0dde2928e730996396c26486612f9e39821b7ce6b1cee0d9632791b6843b374c03bc36f043a01dc1b980071bfa15a42b58365111d0dbe10e8009000e37f426082b9111d0d96a6b8620843b157c03b83850ad64b8203bc009000e37f403b864b1c9e0ad41ea838506ee577410e84c104e6132c70d8e2f072e379a10ec55f0ada06a432585251b0a34cc72b8e211ce238cc2978179157e09cc97640778cc6001c6fe86c90c420ae403b86a30ea2464c37a83f11c82131c7214077800e3fec6fe4009800e37f41218077049a093c0048365057208721b2c077048a374a004c077049e09142928009072a224c68c400980ee0944127824d000e37f4004888f056a0ddcaee8e30843b) (ReplayFast.packedGroup 6 0x12c69228fee83d310640f494b701aa12c20f4c41912da03cc2bb81e8a6d7105c0df83e69b4b36941c351719b5e130229bc5dd22e214dc0a28bc695770b5455d82d89283005c0b58940a67b0b54b1882d8a67710041d7928ca6530ea456e53178a5a056c20d8201262e2a9c0a283a91ed94c5e09e83b11ed92b061d78ac0a61715f42c08ab0a61304f48f952978e4e035494b52d5a5aa252a60ec3a91839306e1d783a918354c1e9c988ff1216462c45b91472e822f2260ec3af18394bfe2dc81e2a53710040b4929aa5db0514a5a5237b0e248da975c3b11fbd4b862cb87caa53b0ebcb365287864656b46b5527b87de599a6b4c13d0b0217749608857244e49646b44e4189fe3902273c5eb09cd49de6368adea4a7601456e524b88024a4291bcbf92413059cbb342198bce47dc3ef879504323e7c40283c323851d0e2838742a3e70ec4c3d51dfa80a1fea8dfc7eb178e2edc20a957aa37b1dccae051b5a4b2465e46986d92b8214bc70e514f8df257a406343c1843e0f040fd836f013e23ec98b8149229d45be2f3860ca29f56b4b4b50e585420ca4ac883c107de459a863c3b1243d3c5e27d94a49d2b5fa467e4e7f9c8201fc41bc837119d39d625c86d09c070f247014ce98a0e140c6744e038812550a117cfd9045d35d60b781aa98a32fc48638cfa8d57141c6aa460f8142588a208c4f909f633e2117c411045e07fc30783eb168d134e37386ab0ebd10ee95686f48823619420884d3045d1046117841103fe0cb42048acd07d610e2208c411247a08bc0ff88e319d62f72208c22f0b0e07fc204832d087210ec1f483eb074e2ec45da989f18a108bec32822f170a2a6478b8b20845f35d41178d7508222c0c70197e71599380e2088b010a0e35d473a85e11aaa2aba208d8651aea08bc7018d7508223c4c73f8e949e270cb420483ed2e0539a6150834522cd380e67c8bf11aea104467e87af035a1be43818cf308120cb4074830b054231d26bad8651aea2c148a78aae9aeb43942c292211202240c91392e7247a35d473b936f036251ac492946c9aeb504c6ba4dbd868239a41d04d75a1ca488478988ff24aa10246ba945917e62ed470187af05420c845f38dbd27e135d61f48e33081243949108f13247a2414495858517ee29c46808c7b02ca4be428386d92f8e0a8419080d3077e0d1418586f90e8635cc8b38c3f04d235d28b3c21f11f65a728b0c5b50b8e202288ac7cd0f661e92676d115160933ae676939d19d5457e2e385c928c9453e91e9115a73a2c1a876c67f0fa543965f88cfb247a431e9ce8cfca18718f40134a6b94d629b4baf4de38142378a7ecc4091fb1091e1238a4ca12f33d435b90e4a0df22bc45a88a7256a4d349c9506b97ee2f14b958bf4a0c350ec45a505b8cc649ea654d8051951412e3588758a05f1be4af2500b89e603527ecc32d2f193f468af894689bf140426f4f8b8aee159c1e186b30fa13c5e604923d17153c4e5fa936f247a51aa773c3ef054260ba76ac0f3061539ce20183b10b0a39ca738c3b11ce12206bf38c7a8fb71f6c12788812af939c62018585084639c4bec4e959cea2e2cc0c8cac9cff161491088ff1206462c97393771cef51145e24e7588222c1a739ce57084e39c62d096d09cdf0a8420494dd07ba1f94404984122b139a611b83049ccf577c4c84e618d6239760508d789cb70fc499d4651879662d21b9c95706e518963ec85d50b0a491cb3b914311fe240448587a90f5a495492c88b7102e5c5421186510d7a189272bd2690762108271ec3891c79392e16e82d32d4a58321c4d19b071139260ff92429c8f177c36c8e458fb2492c9414e438e061f642ef86d9096a5fec468893f2c9139062c3807f24ed38f6a77914f2bda5ba271bc59503e205b40d24e35804600440ca81569c67083c10891be9c5b17ec1a697130ede5bba712c6b3051d1c4638896fa95770124bcc485d9b122aea3a3c85d0e8e2a4a6f5c5032a6136be76e903704c644026afd229100d305e07385151abd2aee6108abb182e2cb4bf78c1a9abf104c6af4d8987520eb455e4d5f8e32533a639c7e523451e362dc83e48d4708bc1f683c9261510f621e90c320520d7c86b433fab8e0c12117c33f045e0fe46c4947f04161ba416c80cf100e1a8c0878deb01ee1d6c6418c732bda1c343c64c73845e0cfc1fc8d890dd20b64351810f18e51a8e19f822f07f23624a3f86e9100e0b640678daf078e3dd2117c3ed045d15a680383631ee110f66af903106b243b21dec6e527fe4b8c0279239274508d68018f0509963fc2117c33f045e15a43518049046a516c11883bd087a043c0838e24846b08d4a4088069c4b0cfc3af875d28de0ef41d291968d4708bc2b486a31c49389e02c86752959389619f84c11c4e38b485b824b04c6416c7128ecc9c5b0cfc12e825b048a3b9c712906a9c4f0cfc823902504d2094475890131c4b041c085843905fe1d726edd1ab2ae91a8e11783c7067e10f471284348ad308bc19f86a31bb615a43c987cc9c4b0a3c14a82ff2b31376e20d839b087a0f1c2608fb31ffa09747e646a38d4646946c491be93eb0f942e489f5038536de3f283e49a8300c4c4b46a38d460f1c11787cc990711244fa4a5b8b6a16e406146a3a9ee516c118804d0086464c19f86a30836296c21e93c90735296e20d837f1b6e)))) (q (q (ReplayFast.packedGroup 6 0x504c5fe40efb09e03cc06a80ef0fca104c0df981302da0fc41e295910f2a36040a783930086614a103c3fb04520e4a09cc373242e04e20a1c6f92f6504e64b1926310d227ec0878115020a14b40ad87f117620fcc1508f931ec23ccc76e9081028a04f40a1813928ce015c054820712ce20c24b1d3a112c6106c4b282011b2627a42ee8e69080a2b3c25184249cd34c2c558840318cd364e1f983231f8525962ee97e713d22b3c201937292c70c444b2830f250e35a42018963154e4a9c56e49638bba0fc43ca89630362487c9059291074e04cc56796211581258e4b0896315462a941e18e691b2525960df97e708265014ae885670aee4a1c4b28d6915924fb63f2981307e21e546bf83c307c61f44156894ca7434e84915d22b17fa482455b53a1afce50146408ad502c65d9a4edc3af13b54d769ae838aa59b0c7cb0b52b987de087c15098768eff17c429081670b021ebc57e885511da100c1d888a72efa19f499b839f0ec6215c34e92550bba35a43bf9268a50f100c77c50eb837e104ca314fc181e6613a685c2e3210129a60a28a68988f100c62581b130e24a445854c3bafd24e74985932c986b0fbc56a4a87875e2ea253fc3af24e525de106820b05190f060d8858125710dce1b98977242e30d45438dd70f5e100c0fd85dd1a1636740d686f913de29fc65a83c52b22048415083230782311c1d792cd115608dc122824f06123ea474c8043298527be3d781ad0df24f9445784030e0628140fd920b243e04cc1d3836f03464a3c4f78c3b012a05ac28995fa9a1731546858dff979635a60a2940e9a1731544ec8bff03f60f14a0f8ba906220ebc7e08323024125de90b8373186a2a1c1b98977161e61c462a8bfe92ef0dcc6eb897695fb16046ff49778f5e100c62a8c4b1b3a4f940d69871115e2384381897715c2281457e8ac5031e4acc19483c3250e43ac57b4c4b88063be455a4a879bae342c6b48b13150e31546018d9d0802451c65c918b115e281409083c1189535a6c388c55180531260b383b1274130d61b9921718aa30d41fb81450efa35444588e3f0afe31246ce81fb18022f9494e80a10a322eacc7096ec989336746b44c3586e630d49ce8dd718921f6462a93ed1792274c93983af174e507e8728120a7db177493f86d9284d31269ce8c5518923fa6bf48aa6989331542ee87d92fd249fc939894f075e496455197150da626445524c3586e6485c2ee941f1fd230d465b83c52416487c09983af06de312261acfe9243e0e9c0fd85dd2eca482c188813306de068c05093ed0a0a30d27f4cc5518022f341e286d91fd20fbc0904fe993ba07ec6eb8fd51fd20ebc37983c11755507e62a92171bae35a4a0f98711621507e90b85dd30e225ecbb2920b243e0c3c1888133074e2b1c56a8ae3250f0a841f7821f22ce0d141c54d6998022adc36c8d6886e7485c1b9477f8fba1dfa2afc323054206fc0728413280a452418283e3061605cc943868922ed0dce2af8372a81f0ea4bf049db8f5e5b922afcd9d0abe05144ed913fa27a23fc4808d05a4aa489c53cd35124d1276e2af89db265e5cac5fd49db828a0d3c296841b02b63dc4100841308063e522afc9db25da300c99794050752157c58949db97fa3424997944916190dce4ed837310e706c43fc8405252248b465847f9a49632ca1b9c9db0ff206c4200913f252221cc68383731a091fe64ed87f90bba503ca1d8d1b14ef06c4bb2922d062229dc53c941f188550ee0d8924b282729ec53e9765062231148728c80a81f177420d82011fd60fbc91584052eae346c567522b8362492c20097571619276e91587f9281e276c5e68bc7236a2f2aa07cbf9180246d45ff49dba81e100ca09857d29724a344ed89d9075e2ea4a0fd0e5031d504e5fd89cf139a1f6493983af174a43945db540f93be27745fe913d121622dc94e8bab21ca2ef2915c7f9083608049158feaa81b14b46dc8aa6a457106c100930b0a5a4cb409e922b31a94cb65588ab7249a2ad2915c13d1ee20de497547f98ff24cbca02816323e723a45718ae115ba46d6201956891d30ec477c9453080632ca3fcd32f11d20394209940502e647cc3fc913d1202489c9159351236a2c4c20190ef26130fbc0c751b58a0e46d2915c7f9227a240492c88ff24aa47cc2ee9269265a48ac58947f9a3e64c2458587f90ee64cb28f9c16307624cdca29877326124cb2474c8e928093be609e858123e523a62ee81631df223a49849453251a100c5885309a80e4c242c08b0aa613501c6848b0b08064c22a03c7d9161a35a43f99336a80b06fc209933091d317740b188e91df30e9c1d8922316222c3c3b9926a91d349cc683945316211fe62ee926b0ff2251c95a88e9227a3be4586532d8aee058c2b387cb24465ffc1d383c324e64fec21488b3116a4b9c95a932d227a2c329fdc30f2d9657429f6c1b10bba44fc90591b510d54f861f99490a7b71ad4b39538f875e487a94dc3ef0fd60a8420a83e3035e451c94d886b061e489c9c753c98aca15dc36b538f8fd6105439183ef2d0e0a84b5a834707c606bc0e580c51ad60b4c94b821f27175aacaf2483588ca13dc41a5389a1de107486f53738afa319a6abc14f1aad4ae6c6592b926f14c4645881af26214db634e946893d304f44f452458cce12aa7f6cfcd083a3fb24b6d1451321) (q (ReplayFast.packedGroup 6 0x63344bd841b319a0804977486d874e63344eb8ab08e0f21b455b841b1b3a1c1c571486db0e263349048bfc8c130a3c0778373242e05f430488b912de164c9aa85b70b720e9cc05840502d236743d7914715c221b4454839f17620d041f793ac92df0dcc51148b9874e4b9455a4609956e48ac2c993550b6e16e40d885dd1b3a451c571886b244e072c0628ad507de0a84ad0946082fb0a3c1b980ef242e4a1c0be43dfafd22fea0bec581027a0e9c2ee896f245618241ef877302f90a3e0778373242e106c14788b9319a0804977852d02b6106c1009317292625ee9538d9d15b922e6510987112f625f46ce8ae30f2a37741f889e91172201a510ca210bfa1dfc98b4609a66e2ada147d21701de0dcc147860914f261c49ce8a7fa71e2b1253ccc4b25ca5fa453ac3af154518263048a2114e706c420082252c8528865fe98bf07bd0a3e147921706e618242fe8a228c1317f4915428f86e603bc90b8a2114e603bc359832b31820dcc2968a230b264e6cb4793550a2262cc3d980d50f4a319433686650c120a3c3ab82ff1fda3f7a539d21701de0dcc51080ef0d660dcc19598c11446164c9cd851131661e2406a851d18c9288e90b8c3b188d288651086b3065663043fc859327365a3c288851d31661ecc06a8c6494431acc19598c127361e643c48de70eba14745fe840117fa3424bc58b0c8be7379c22485f301a9275e201928c86e74cbc1b9469b8d3652ac00049758fb25d72419c1451a660712258c7d914fd0dce07798d106e505f609e85930bba62fc28b86b1074e1f2c2b99833094e01d422584b102f91166187945686e703bc1b99217106625d44eb913d11fe4954480922708b244fc0a297e7159111660df87e50a5a1e541f8945b070e201c36f910714f214bc87a84451c4211624ebd7e7159d25d61b9921701de4a1c419c77f10662c34534841b1fc62be475b8773279e13e460b8afe92cb1ac42cb9239095e1d743c2868718c920ce3bf841b266e1dcca0285670aee5c44911477f88361c1ebb9879528061512382c7050e0e20ca1b9c373242e25946b48975144628843bf8ae092eb25946b484030f5e5fa48f98add0a9e450a4b2c9651626342465c8967876e52a24b2c96525da47cc0b38ae292cb32cc586940718d50dce90b80ef082650142fd80e50662320c0d688e90ee60dcc2ee926b031d23a62bb856d0ace3e2c9a487cb20221aa4182830d041e21e48bb8d7e8abf0e9c911437381ca320c0d6837328090f6e2bb856724d64b943b9972c86e7058c1b98f8b0ee64cdc56a4373844a3204a298ad4844b0ec41d78ac6835b104cb3f83ef0422157a09cc7af035903be1b980ef23d603bc09c921707b631541128d6915be61c45e443db86e627ec07743c188065d4a112cb1118020f0465b40ef82720dcc90b88e912ca03bc99785dd044a15f42019306844b35a465740ef92ca1e543f283f101de27a420185dd044a15f494694eb075e274c4eb8ba721ca2ee2112d591078a069c2cd8bf914ea29cc0d893e5243e482cbb2885f075e04cc0e58c41071e0e4c0628007279250e411287d129864fa401381c3129a0f6c52d920091d304e490b896512ce14b40ad841b11d20804a498b0924ee2aca474d40502c635a44748ade92cf04e490b837312ca259c91b840316125e8c5594967a80a06fc20985670aee100c77c8b0912ea4a349f683af158525966838965227a23fc8c58967196e31b49978c0092cf166c5418a85078a4c948a38c0092cb341c89e890325ce2bf45884963977a5b1464043df956e31245f2413986e604e48f583de8ff332cc6ce8bfc840f053c10341ab82de022c0d545db81d2166c05093df2c764e5435684b90e4a60021efc37302724cbc2ed92170ff2258c0d88405252210140d885dd1b3a05a49f287af2eca487c1ef88d1035a306c2d487030e621cdc65092b3192e13324b1c831227a242c45b890111a623fc92a857d0bba14b43d784031ad249a494e8c67293e20645cd85a917861cc439b92b330221332418cd69178d1fe641881b11b3a1fe2418cbcd17fa0ea489e928d12020ffc9139379035e45645de45db86e604e4997921710621e541e285db12ca258c2be948301d244f448588b71202234c91388ff24aa15f42ee87af080649a494e8c67103216a49a887310e6e1be4099963b2c42303c5cf49638bb603a41f88963080206c42ee816927ca1ebcbb2920b11a20f7c0d683110e621cdc09985a90df25884b1d8c0f1861258e19189cd139e43944b14965878a1e5490b88310bb61f942cd85dd12ce15f489e88ff1202462c92a922712ca10144608c67168204ccae881630dad259607487950fca25924f4c7e50f660d1c68e4965878a166c3d7840324d2319c40c93512ba21be44dd89b9026625924b3c0e9176e0f142cd87af2eca482c0d695d102661be45038a0912cb027c9e489fd1afe1f44bd3894c8bb756441f880d50bb615f489e88ff1216495445b89650542259ca4187af08064a74a4f8ba092cb4954a4187af0806527c5d945db81aa56442ed82a10646259c4b187af2eca06b41888703186d258e5d28311075e424a2edcbb718de1ebc2ed4831906244f448588b71202489c47f918b0f2a56441e283f112c60a844b2962112ce04cc46089de92cf0c8c04f897722cd25968a3929d1755258e8a38bbc9063) (ReplayFast.packedGroup 6 0x20c63f88a19122622042c6921b026620c40a581ed0bae636c99381af07fe072491388b11202108c9c983a70b064c3c4394a2382da07b43ea85fb037e1f947e080e10b9a430c25f4831a4361e4c2f4858d106203063f281bf07e20e1c060497d89f24182489c7f1143233f453d921b27fe1784099804f122605b453081ed2cc2052c62287d515720ed401383ff01c24c442114913a4361e4c2f4858d14f620c4060c5fb0bd206fc29287e50b9a486c9ff804f0f2616341f889e9285605349d191ad2d4a4b8c32289130d4a009c3e880c106d236da474d7df01de25f44748a23265e295253ed41b0c09295652a858d083603942098331280a320c47581630aea15dc0b98a7d15060f348fd87870f2e21e418582a115a92a0e6d18af915aa456c37c8719259e2bfa53ec33130f23164150830b060a571c6d18c59193a456c37c8719259e329252ac5e11a124cbc52a4a798192593a52accb3161a29ec53e858d083603942098331280a15d42bb8a55079a47ec3c3879710f20c2c1508c8094ab0cc409d86b31b4633c42c3945f288a16b442b922724b235440e287fb19021dcc06286d305421f4416b826f0609288e67e8cad265e2c1c6d8886c91d323a45114a21849e419a474c79b0bf603942098331280a320c474497d8bc25f7c0778a5512fa29e42f0858d265e2a0c0b38a2095072c4c58889d78a0e275c3024a21a44216141d8890128ba489c4699259196e288465c4a79990206fc53d8a7d0b1a0394209940505420c8c8a4817306160c1434495c714ba1e5caa0917707cd29762bb922304f21f2a4bec0ef2fbe178452a897d14f1275e480922711a649644eb497d93e61e6c2c694050aee05cc91185230f9656d41d38a5d12fa06b456a4a5d88260394910886d1216297445b81ad08524fec6424a79afbe29f40d68c8094ab34046818cfd0a0e1b6430289011216489c92c88b70ff64d445118cad1b6250445308c3e944731ec53881ac944346f44bd49f382da07b40a997da93af57043b989658db225943fd49bf89da035249cc939241925ee28386d92082259670e935108964a4a4b1d221121622dc260899f077631c48cf92cf026631a422a85468e871b643a149078fc6486c3c9858d0a4a537cb758129270e4b8ca3d87ca91d70834107830490e72954707486daec64882418d4df0252501240dc5d724424e4c2c18af88a8b15e4038828c8a6f159c0f143c1a5fe18321b9c0d5298505f6099920a82434d741c640ef81de05f4c508121242e03bc1b9817d10da0f04b6283c11b3a14dc1e084050362451c435918b244e22bc2ee81c9039604cc06285451836107c629830f0dd252ba2a2c59b079611442bb983e8a6f0f046ce88728783241c4188dff0a6e2f1c4e789cd0806206c3c887730f7e1f141e0857f17be028428d833112c90f06121841b07821ba42a247918486106c4b145378fca090c296841b227a240434e85450dd20fcc9f08da50ee61e443c292570a6e05144df98110d625dea40dc8311bfe090c2ee841b178e273c4e68403028a370c36f89630ee625ecaad8573078215fc5ef84598142146cc1943c18f5e05142ee853522ca238447585ad24aa22dc40d8459078125ee36f8bc704861ac45ef857f0a6a23ac45b83c1176e0c3c1f982a51575258e9f08544920f20c46ff89071ad22e6a483c3cb27361dcc22885770b361acc19e809f31820a540d4813324ce495c37489cf18bd20c68da883090db05f407798a1024203bc1b9817d10da4e7495388b98a22487c1d78c430986063a436c4030a220f144368bfb227a4a344808a870d3a22e2436c3c50bba1c1c2be924722861dccc2844c386720f1435984c28ff3140c9bf47078a22100c5fd88f324d64b941d7894f262a1dcc5d2922724b20c3c7c587072e2a04cc36981c5018a49ec5db4121a42e03bc1b9817d0242144443691eb0ff121b6090851110da17746ce81b1228e21ac91381cb018a3164374977490db04842888bcd028a277c4ee8fe317ca0cc435880a10a36241c4b245118fca1e541e28d2f257a0fc497886a926c6201c2dc86df0ea20e1c27592e2824304841e298a10ff2144460192ed17990a3e099800682430a3c09098a10a2321b428887f890db367465c4511a5da21ca090c28f10da14442cd98b3317e06c42ee852d228e482c4358133244e072c062812107de0a8419295d705a60b646b594210dc2258c1d789f312df4b8cab549638266575c29690d90a5e365494a90dc8a23166cb47939b0f321ecc35998b3065663042888de701aa1d5c94a86e1024121b614781b110da492c68448b988a24e6c2bb877328f21c1a436c28f10da22e42be93652ced22e69c78c4490db06c42ee9147241621ac099922724b2072c06287071f161dcc3fb97650da60c3c93d89628e0f166c36b428f98061c1c1478bcc8e0f4bb4c508bfc851f628414744c3813e5992147cbfd0afa130c1d7828f175518263db87b32bbd130e5fe857d2cee242c45b890124b2069c4ef89dd0b364a3421483ff061e18245de83ef2cfe0a84715834709861c1c3b996551ae1130e1a383ef0aee1edcaef94db2e320dc426147078fa21aa434f97c9173118265fe857d051f59dc480925913be27742cd86b3051e1dcc3e887b70f66399c5de428f8fee1b4c4c8896282fb0a3c0778373242e1824383817d10da))) (q (ReplayFast.packedGroup 6 0x151c1509895305223ea113cbf917f6178c4e789cd0f6a1634b9a872725322fa41138ba5253a22c491388d324b213ec4b242278f6a5cd43938be9139a273c94c86f90b1a0f2cbee87d117be1a4423284ff0db21d0411389290b524b7a26ec1750286106c1009217133e13744bdc9d312f6619c0b298791971274e920970f0ab7601457144dd89ba156655a8e711805137626e8aa72e562ada26ec5d70b0a488447f89011216235c91388b70ab62f2409d83b730f224949c181c5085215642d58075018a0c3c08d84dd01d22faa2add221121622dc4809259244e23fc92a88d70b0a175c4e9813b076e61e4492938326a2071421485590ab616ac03a87fb018a0c3c39881230236137480293f109ca2fba4e9cfe91799267e4b183df95620f7c5fe497bb00a2b824b1d0c724a51b563c38797119505d6261879b13e605d20d3d7dd23360a320bac6d50bae050c20d820102ea069c4b18c4f16262c3c2018139094635545028737031e5b7c5624963a4823facb878c34834f0d3c0d38ab5026b04d460141a7883608047f583ef154a069cbf48c00834f488448588b7133e069c1e192ea834f5fa45d5417582861b5426189630f365c3c0ba9147243e462c1d383af11fe2b0cbac98590b062bd20bac5d7034e05d4bb2929b2ba105d61e1817492c71ed43cd858d2e6a1be43938963156a2fb44ec922110da25f447f813311ae151c464845517c5258e3da97350e4e1be42c6879b14ca0e9c1e1897b1566274c8cf897d02664b24b46896292f7175c4bd8aad15461404830929c94cb1ed4b9a87270df216340d3879b0fa21a440ba8a651566274c436897d02666172532c97b155a2a8c280859f2d7125ee2c685852442240491388d324b225ea0bac58d0f6a1e6c3e897350e4e1c7439198a90f7214940049859129a29ac00c801100464b0c0ba84791a291b56261879b02861b544f98a6494d716e42db8415302625f2532c41b040210040d88feb07de2b3c0b283b12439288e8638b0a92e3431c4b846d589861e6c36a89f3878a2206911888092fb1ee4465d2972e691b5626181431562106c1008bfb0bc62fe43cd858d07be0ec45fe86d507862e9494e88b1244e29941a791be8dab3f541f78bb68987050c07784c30daa14cc465897d300a32aa4bed241242e601465648cb8bae2f1483596ad27ee1c541ff897d17cd216e42d970f300a2b6a42dcbc512ce2aba36ac0ef0986050c36a47b188de343a36ac5330f62178c36a86db8db632a236ac5330f62178c5f98bc520d6141c3da97350c0a1be439389011206242c5f3925925ce22dc96795c12faa50445ee8773155e5f745d1453397e2601465344c3828603bc299921718a20d3c36a83c50b36175c261920b228e04cc8c588ff2eb218142c184f519d60284358880593fa12ba261cbf517ee12c45d184c317691b5636a970f160e490458246d5955e04d45fb45338daa1ec490b853317e633e49208d008a67178c36c88050a0e181447f890123164964299914717ed20165f88a7719f91ec65fa8cfb19fe1eae2eb86db8a0e485236ac41b04021b6c3d586d50db259f23d5cbf5189e33ea36dcaaf16022c0c582850726ca5d4236acbf32e1e33e22ced21b113a55bc4fd96eb100912362018e568193161c7c684f502761794a2f92c10b3a06d40d9885710b61e9c3d887ab244e232c3c081c51a6a03243b987fd0db61b5426588f500f212324f1c13b0bc6517c96085ad23bd06b620181ad084925e627c860491f7466c16b455f837e104c2af48818f36054ca2783c530a6546c3e6485d8b1a1e6c0a9944f078a5472418d51b0fa1157ec09900088d713e453e94a6828731540a143db880654920a1c83101de278c0a141ad915e341445841439102050c0d6921b27fe013c29285e908d6052c51141ad8286486c9ff804f0f2616342f4846b0fca06fc0728413280a4524c0981731b02537a0a1c1ad11f60394209932f280a106c2018143079a0f6c57083a921c10f6e201881108364b94258885c8287100c3d7816306520f6c57083a92e8222bc45392552efa050c40c43db8806175cb9594b907b6160c35b8ad8835b27cc3cd94050abe4b944bc81ac91f723ec9978b0b26524b9247dc9f316164b945608a1928091f6e191814d0786087c8b388fb2d4104d6910890325ce23fc92a88a70b0a1ebc20183b102ce39cc436977d24d2618c1cf8183026a1f6a532c5b9035e4c4a52ac403076229524f1c8311ce2278a060c46b018129860828758943315dc29149e381de20c44f18a1911012956b6388e894331ebc20183b12fd25b94099813b243632c24f1c0ef106222043d7840307625fa4b7289eb0266486c0d6c1ad031d23a693a84230ab615349a7488191d2278c440497d92fa5d024f1d7e7265e2b32474ca190762100c4f188e89433220420183f1082643ba440c881037e286452a891316092956258972b1832298456d4a1988060ec4bf489e319f5220650c888114d62c12440c4030bc220443ec888124fe12c440a94b9129e25542c19259256a1fec30284c909f207140998a5502da07b4bed4a5595f62afc9598af294335fa47388cfa922707b4c6d48e9afc6329a440ca6314ca5d7c74a8b0090e71494b5291ae9063315407797df106223a2402d21b0f2617a429285fb037e1f945dd8809100a0fcc8d683bd0a81) (q (ReplayFast.packedGroup 6 0x462c8a392eb155d08963f889eb044a107c23a8f89097a201490f44bd9f1225c490d90c7159e0fc43ed44759f12486c0998bfd14aa2ac220fc2250fe227ac67c8bf114c6100467e93e5027222bc37c870313d228146798c3d18ea0fee4b687b7047a1a9c23a42258fbe089490d928506f247fa112cd9b19f22fc458091470762462c457841b1b36080496883ff083e0c4470a8c7507860fec7ea42138b4223a20d3d21717ed05d61e2859b0f36054ca2781a3286220c209ac175034e050c09a8225097a084c261840503621b442eb9241128622e2261c57712be04cc2028a810f4e10140d888fb0bc6481437e4213834e12f40ba8143098604d4112841b0426101444085d72482128c45cd74113b1220620d82130da3306cc0588fa897b069c0ba813511021b440a18175282e04d40d38225097a15dc2eb817d12bd1b460a184c302ea04d411281a71102505c20d8213097b175c0d884011286108c1d4938f1841084e198858d0a4a027c1e586b3052a25dc14982130fa208ec11e87871bce22e48bb8645055a24a411095df2b861d64a9786d10a3612f44a0802692530ff48d2878d318522e606a851509d52206a0b881bb00a32ca27fc58d0f2e1aa43e542ab8b064e4a109c58d0f2e5cfa0d3c143026a130c0ba8225282e13fc2eb81a70556084c40d8bcb150e100c93997410b5a22c445a9227256a072c9c98331018a160ca588be290375cac4cf42138b1a027c19e83cb0d6627e410996ed283a0a542b885750fa2416c22c87731102491c40d4881813e50749dc83ff2ae224a2155c143034e175c5e68c030752084c5d58963175627744ef85d707fe0cc415588b917ca160c9c9890124b22ef444087730f0e1e5c3fb86d32ef5220619883ff0556163444048b9814211642a7d1c12bdd0aae34f86b117ca2ef438387190e9e4ecc5f7421382ee1cac2c68243013e0f2c35989f9283a3a647ed87d10d3614fc7eb41a78bae0aac45c896704262f2c5438ba92e82153c45a8237256a4e4c1988583034e2f8a109c5d7133e1f641d4821292cf100c45cc2ab0bae2f345d583a91172258eba088af116a229c95a93930b064d345f2823701420cc4af748b9979a300c15583a913ba175c20d83ff066222e43b987870f2e379c4b18bbd06620a8438395e506161a3408280e908b21d645f7965917c9258e34f87c521be1c1c1fe48b986620ffc2c688b911031f2c19883ff0ae611645f28bbd0f6e220245cc69f0d622f945de88818e0e1be438c92cf17dd1c1e150938a8557175c2c6809f067a0f2c3598293046e0aac201854f0e0e206e1d48bca8e0f1acc92387730fa21e9cb1b91430b0627345e0454fa0de108a155c6b3067a0f2c04f8293046e175c5e683a9055641bcba042ab93be1acc19e83cb013e0a4c14a897708360ffc11e82ab0f0e1e5c6f391770c8a0ab4194830b07fa0b3453042ab8d660cf41e5809f052608ec14a89770b1a1f442bb87b32c6e06a40a58151226e009c0e182ab23364b6c1f34225a82e08921efc4f7276d0896112897b12c508961ef84dd044a148eb958fe889bb2adc4b38bcc826b130c3cd814302ea505c09a8153078a513c99185e10a4613742ac919b0726153c9c796908a9f0f142ac854f18062a1c5f184030b0654822acc0a10d6227f422c454f878a153c93f87af0962100c4aa9143256a160c3028b9f09f202843588d791741153e5d583af177a156421188af116a0fbc45392b5071e4e4c1a0854f318915661ff966889bb505c291855909b91b5e1e2879b1101156645c81b1271e35f2291c1530b1a286436b44dd8bc21c1c5fe41358986050c0ba941709ba04d42ac85231036313c53f481ba48229ca291d6370a4515662ac8c4f1626562457b4559a4824d9440d4135a82e04d42ac42259ce22ad209ac135282e08944e78965876229d2112c135282e259420e931504492596a0b879b0b1a0ffc2018ab7233e04cc9649669177904d61a794170a4658dc4e98135282e148cb1b89d312ca0ec44e749d39556160c99649cfa5164b9455b49658836505c1e1833d04020ffc7f083ef08062ef226ec14302ea505c26e83de900b0ec456044dd944606c490f83b1245a2c32113c6b108b1069e05095ee82eb130c0a18175044e273c0d384dd300a32dc9208cb489bb25944f998051972275c20292b313a5069e0a184c302ea137411389cf0bae16340d398050802451c983918b0b0623fc90f920b193218141d38c1d0266028435b84f51009069e0a184c302ea089c4e781a712ca27cec0289d9a71e307a0d3c4c302ea069c26e49d78bae4b7465149d3993605a42c1850915a1273e90b89cf17923004b958bfe939f175c4b28c0317961ebc2019741115e22d492a92b5293e206430295b317da1be427a95f717c525962c68964939b5cac5f2499f979a12c45cd49658bae275a194c3dd278e0f8a0d3c7b52e6a1c9c06a8723082a17e42c68525013e0f2c194897725325f74a8f89411252151c28f9409034e0c0408e4929813e0ca44bb80d50a4a0544a618929126a0a34a7883049253106c0c3816f02363f84ad683fc844f050c0ba822709fe23ecc02939d196513fe5e38bfb2e562ff2113c143098605d426e822709fe23eec028cb089ff60142f187b52e6a1c9c06a871d0b1a286c94c9765243e482c18783a7183604cc62987d12fba) (ReplayFast.packedGroup 6 0x86649882190a170c8420483eb03fa10e210ccc1101922efc5ec8bdb0f5e1f6410c88130df207ec9218bd3243215fc5e7886117ae12dc5e8954708de142c83442198bc603244a79259241e1dcc3be821917a524c6150893108120fac4a0d4dd30bd24c60648c55155124a69248edc80ef01dc11748fb991e1df466948b9848a40da0ddc17103764cc210ec1bf043922aea9196a691034e8c16e4879866a20a226fc70309bd21b6446829e90b7100ca4f4831847a2e62417c5890bca4b0c69a919b0cc20a42410c4f92a51207620388aa8e1319e4384403b807620ba275c4eb2391206e1b7923e8acf159c52e4805867a4f6a004c79900111f9e399914a8fb715b480847ab84ae5da21b7c44706dd1e463f5936a8eff00bc696470f8fda35fa37ec7b31a391b6e15e8a4a8da317747f746ab8c9e3c22349c22f16c9194602593968c331e4c8604601ad6a4fa22f9c9772e3d17bea4788068bb7474425745c3ae7221522adc3252bc914ce26c915c8a47254493444ff883205f226ec3ef21d512f61a293cc89633b847714475864a59ba1c4d3cd07111046a6594ef05ad0f7e4809750877b12d41ef438982da07b43ea861886df18b431f85f2844b1f942af41a788061f649f5417d8fce20820a1c793077904d63da84ff0f0e069a077c3332db503260778143026a05f406441cb880224c20d3c7b50fd6592a0bed8a10b264d542db9333244a63340be81a7155e5fa45fa417d8b264d542db93330b7248942f08bf714e229bc58384012eee32b4198851d18f605f43cc878910f21d743ad869f2bbd05f60d8914710d6489c0e580c518f610045839777195a29bc538859326920cc46b583ef05425c648bc83472bbd032609a817d182a032210cd825316d06b60fd9646819304d40be85e5019206b410c822506de60148638ae086df4e74863855a844b170c2f287b50fd61e04bde881d31760dba064c13502fa17940648219af7a2eea064c13502fa17940a181ad04322ffc5598bc913a227547c697bd17c2144c5f585ef08ca032210cc1ad02fa04d42e185e502863e34bde98bb044a08643da87eb0f0220741b7d2991a69086655b8219180508962918ab52fc62f2a10ccbcd0a322f942c386d913c506b60be81350f3647840aa8dd90bca164c9218f8d2f7a043c08a8119272e0e249d187cd07860de416e917082fb04d40be91eb01de050c09a817d043227ec0d6421990d2144c2f397bd17e62abc5ee8be702ce161c10c8bf70f5e3a9210ccbdd0b0e47dc10c86f91cee4d2c464417d826a050c077817d044a485c20081b106de33fc5368d032e1616844f7436fa43e0e9c9c785e3273a482c61f813306dd08965fa89cb1392485c5fb906b0962507c5d1417d81de05f490b81a6835b60148638ada834f431c676417d828603bc5fa8aaf2fd2069a09ac143026a06b411284750bae05f490d81330f2610447c4942f083e12f41d484c32fc22772261d3ff0f2611141dec58d269217a497e83bd243512f620f921b02662f345cd840313b511d623a8a01243511d62088793285e1e445d24411a7fe11142c68793269217a497e921b23625bac1dec3bd0fca4c6a112c135035a050c077822487f70d4c7e942258efe089442d83fb26e260142eb8cad290635542c18c9f1cc232521fdc5d7178a0ea41fd8bf70f5e100c21188af116a495495a88190c0a1be45da84f506721ba43ad43fb9392272c8fb923b0e1e385a112c77f194e2fc40d8840112620c3c11283fb18ea1ba49f083f305424cf21fdca630fe227ac328422597e2329c58085e12eed06b60a1813501de08941fd8475083e486c26e84bd035905f60be921a835b486c0998411035a503c5e441ada43604cca0789bd08061ebc3f293ff009e11143c985e90b1a06b4b728311074e2e6c5d683f327fa20343e896a5098510462eb841f179a30045de850708220fcc4ee87e52436052c9ff804f088a0ffcb6e82a106464fa46e4834d2cae05bc23987b322351376099980309ba503c4368aa688eb107c90d813308ea107c40d8401243604cc0d8920b0b425c2a23acbc7281e2ff220fd3ff088a486c3c985e90b1a14942fc87b525a247dc3ef977127021e043e588090d8648441e78d1d0c8a5bac1e5818b1c16470a1fdc22507f614cc2eb86db17ee100c20f43fb844a4b441ff83fb083e175c36d441f8bae2fcc5e2850708234184ba043fb844a4b441ff83fb0b361fc44f58ca719f22fc453181b112620c4461e83cb0d250fee42d8532844b089420f83fb08ea12f490d81331f1210442ed87af12ca5b922edcf89243604cc201841089871b8c971447588ea12f690d8133300511d690d813307864ffc0aa8f890b1a55142f4879510da25844f4942b27fa1f443db9145154910464368ab687f7107c11285d70fe20fec23a8401097a1eac52f8d0114ce35542088ce90bb633d223acbf317ee2e8c283840320c228121fdc225083e175c1fd840126de11d43d58d011aaa13d4208909719d111d658386ab16050fee2eb8bf3139627245fb87af0a0e100c30288ff13d2495440c949f0df22f9c1fd8bb4883f1ed43ef841f243647f41bc9284883f106c6cd820125a20ffc11285d7083e11d425ec1b10bae4dbc4a18b03140a2afa23acbf317462abc2838a0525124efa20fcd9b0bae1e541e19859270233a42bd860111fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x466c87a49739ec20a748334971921a3b724b6c67d00be08e22aec57f0ab9215e26484c710ad259e126826520ce2596ad28edc92c75bc45b64951af5244024a1c4fb0a0a339249cd5e701d21c6448f85b50ac64d52494c251048a093c8808929206d249658e844d1641241e02b97c491df11345bc489d85d6419a431c86319b52196379877b2205215e881879f21e91ff62ef97148f771b645ec477b96961b645d845c38b86063a3bbd66b171d1c067fd8669210254fc0559105019646746a7468785e20be483391050cf209343988d3e8c971cec324988c8b871b6463e45b383f6028428c969889b713ecbfd44b78be223bc46c894f2ff2136a216c53d23590f861279012845b540449c822c867f2a9c90c8ab4842f38d421e41cf825a073a0d9d39d1921021e0d98087042e0f8419f81b118a648b45d843e18192031c6408c5917621a1c25b42178366085c1f08217010e10b465985b310ae32e22d9c5b307d6170a2d9c17707d61fc41908f8d0bca164c20482a1086a1c041ee83c70266538461096270b6635bc3e293391b5d10b610b81b3010e05dc21689631a1206cc04382170362249442f918b2682034c45397f307fe059419083ad28be0fac2a682a11b7a0f72216c1b1085a192c117442d827617942c4817707d60eb421683ff0e030fac1508776842f06cc043821701924e743dd8133027604f4648921b19150cfe09d87ba842f021c0bb81b301923374649813b042e338c2f3877a842f0eb40b281b101921a1c9908cd70b0e1794bde8cc4810f1c04043821718a632040d9939d0f76063c0a28b2b045d0a8e151833f0615085e380808703661ff41f5832108120a841ee83410272218410b47fd87d6380c586442da1be10b48774701810e06cc0648701191a33440a287fc8e031c0490d813301921ff666e87bb836216749f2885f26a11c060648cdb273a33720fec35b06c20e7a043c1b3010e179cc2f81fc8b3b101cb8541fd8fe22ec40fe91eb10d20324c668aed0272144c3818ae683fb03245788595019229245238c930bce17d4931985512a2335a043c1b3010e07f2285c1b110c9021e04383e1273a063a1f0c40707d65c920fec1b3010e07f4571850b18b107f60d9808707c2463c11781fd0362142c0c7927926bd0f860438b1303fe3924471822f02b636c4b03877d1f42180c7cb4087810e03241decc91273a324a043c0c9077a0f84043440b88c6502a043c0c919c62bc41e58c2f314233840fd88e3318e490c6628ccf19ae1a543be8086877b032406383bd07c3102c1f0939d19be07ec47198c719865eec666440b8362032491698a115dd0ef60648af131420ef40fd88e32486331466b98c92cbd0ef60648ce3148e2bc45248ce10bc60eac61781fb0e0261f404f8333026605ac0b786d92b5a03bc09180d309ea144c28c83bd199e33143dd8cd687f31c0c78b43e181924e7457743bd83f606b4b3d86f7199e331427a84b5077a236446992592cea133210cc0a1023506ce10c81b30b3a22741f08bc718a60fe42fd8a1d02ee170c2f493ff0f265444483880887c308640d9859d113a0f843fe8bb687c308640d9859d027605dc3f283ed081606fc1f080771f261e2c89b489d8fe22ec442bc3f91656170e0bb85c28ffb0fe40bb89428b3b06cc10c80c9018e1ff46468bbf019205dc2ce815b191604f41f98f928ffb032406381b30432227406480c70bce04ec0bb877b8fca0fcc4048f9308cf1e4c0ad41b3843206cc233877b30ca2f1a3bdc2190366119c3bd986517f51dee10c813b0366119c0bb9865176e2ff43ec8c6b045e16341f58409054253743bbc3dd29c20dd47c9446988623faa233c17708ce11a40ff8e49281a08ba2e1c22f02b65c02234c46708d207fc724855711c64f4c1178bff17c6144c46a8bec88d3119c23487d918d612de724822e88d305dc5de8e4907d601da233c17703ee490c6dc822e836b495425b41b384320324063896517aa06cc0648c8d19b633743ec8c6b19a2163409d87af280a0c8c0728413054206d40b996cd0616336437c95c70ace1b649f887730ffa253a0dac339280a039420982a10aea05ccb66830b1b46571a0d9c0c9191a032465f8cdb19ba28cc51b858702761f642f1945f288a170c0d981b510ae11a4233922724b235440e287fb0eee1dec53c45c38be2059c3d785c292cb032462a8bbf17b22f6c3ec8c6b17a648945eb87ef17a2144c7c649618252537a3f7c4fb1c85170ea2285c328bd1a1e2c08e3e84330864343896512c21fbc1fc8e6e92cb03245758add159e258e1fc894292c3086434380c9018e2276bf38bd48d0f1fc406485f51762179c2c992630d0e49b444e8bbf13862704c2a8bd312a305143f283f32fae20247278f930dd61b8c0ca818725c64d1491446878b261a1c1fc9857154e250e5958076926307048ed468781925f9c5544219819208640638687159e1fbe8c28bb68d0f08640c780c9018e1a1c8c797b503fa16e49af92ab175a2ef44ba8bb48d0f03240638ad5154a2b240fb924326be25d41174219843224c41f586871c062ac2343c2a108120fac1ee971329ba3724719915f064206fc8c290eb1c5a608c4b98b0b15ba1fbc3f681710d0e08bc62e93dd0f4a199416a46878b1a53843cb8c0d25c647e42bc86872bc924c60648bd5265e2baa430c237205d) (q (ReplayFast.packedGroup 6 0x3e4c5318f61068651f2531c30114c51c2688190a31dba127c9799081143a43ec39e8c4d1ec2298c180906700b21c2418b847b1132225441e8889010a000cad14a63a206428c87d873d00ce1d6c27c80e916fd127e76e90a3220640dc017825b144a21ec41f8a1d093e11ec24a4a6186023d8252fcd4f000644d252ed51529e5295676e90f52f52273a525c74b26a5273e018864d22da52ac6a548ad84b6574c02b87008f5740dc76e80572146096c87a97a92ba5196e81b90a30cba1d4432886f126a643d436491050cb64204ad593f88e13466c4cf4699ad7a22b4384449fa1f6215c24ad16d0e01097e81b8edd1ca613d426290f500961a641218daf0492097cc4a849f092a419c86f89a30d0a1f6c3e0911a8d33195476e802f144a21ec43e883f11f2273c330910109121ce43d5869920ce19cc51b49cf9dba502423d808500ae01644e74a3785d6441248dc3171132225448d8889053e185c30d8698946700ac519489d80564734b28916c85d33b74333847b1e66056481b802b0196211c4219191107a22243bf9101113a3d841748d2b20cd22763a989ed210240dc799979523ca092444e91049467212441f80cb144700140424a2193aa3cca50dc669058a09fa50cc6ab140321ec42491cd13eb04047b049e384d2246c41e8d4b010a45b488280590a4f149c7b049df9e66428c01b903704b6080cae9887b000a561a4eac4c721f5272e17d9104923b0ba47b048bba06e080c35588ba900b04547f546118cfe0a1c9d444b984d25554840802b090e19346a58e27123a419c41f9795068b0bcc7b04159815602a44ea40b5899243ea033c159068a02d4851861100ce12e40518b37100a347c81b825d1177091488095a720cd201628d90fb220659cc2628711aa3643d225cc61100ce146c05a90a3068a05644d289a71dba12e438886b5290e1d74698866700962964361847108e619148bb81c30f161bd415f95ad06960f92388cb371a3e096c81b44b99dba1844033851b21f602d4851834502b2440c40296730eb6131459b90f504b6093c132804b093e125481b906721be5e0c97982ff06ce0f72033c611016a0d140ac89a5134e2dcc25c810b01ea00fc87d959d0e221bf49d190f50906440432e874922ee247c27580671b5a0afcaef834b13e91bf687d91030ebe131437e487f8cce502225ccedd068a05645b984b910af122424291010dfb625487a4611816a428c1a28159134a269c5c68611143a43ec39e873f09f61cdc42b910322022df4882808f0132197433f8d912a7e009c9a99177228a0d2c37e48579dba184423d8159171a02d485183450e7a1cfc39b91032202441432e9353057e0b3c840903704b600bc4f587019ec203dc7f5461182b22e341a28b730a0a12e650e90fa816b056405a8339169102d61a2811121f6042407c81591c9e394c5c6850509f62dcc5be93df0b6a171c25c86110592623c05a84aa8c230564881880b0eed0d160ac8f330c220d14051808f01322cdc38090a310ae2e3428d90fb098e43d4a8d91010eba0944ae3906690af2cdc1888b4916ce0a84a30972708125f1c1b384348e030d140898fea8c233ccc0ac83451692134c87d811713bd134e26484c722064f0c87a434582b23ccc4f18b4882b30564395851d31423e3487d88572f7a238c380810d020e03dc8518edd1ec2015c1a292d31f26134c84094dd1b8e441417f9067049e21fc62691010e92440a269c85711c61c040838edd02b214747c698a1068a4b4c7c9802d01ee3d8408690a308f602dc97980d1206e012c12d90f5290e45b454688bb10750d1642b88e30e0203dc0ac8c83020e3b7408690a32f7a16dc2dc83870b2214747c684d3019e033423089a321ea521c255847123a20a843089179068a2aea380c85702b2147487d8f8d1e662764799885702b24df428e8edd0056272c380811d13ba0bec3ad875d055a197437a49cb93c63cca42bc9cb1dba27bc0ac851d10ae3cca4e5c7012146056428e90fb1f1a272c799943321ea121426291031686184628e90fb090a00c439582bf059e420481b825b13d6574c7b0800500b203dcaa790670c22441417f94dc9397056428e88568e030cc40acc15913961c04bde88e30a32179408390fb13b23cca380c1590e023ccc4f7c1071fd51c060ac8a0113dd056650090a31dba286423d85912f7a238c28c95e30b6e16e42f281fb21f6219438080f7019e3d8402b82a1210253741f294671b8e056444691051f2620f417f802d144245b2380d0fb1dba3ccc01584c92206286c38082a905a5286e37698292489286676e8a191e6628048518a1b143b043c7f54a1b9f1a43eca1990f5090a2dd439f87370e7a440488291030cba1b0c43486ec9433278c4e54a0194025ef42f3832310c928064e58a011e66043408880cf0592490c87d845b133e440a500c85713e704647f549d993a627624f7c85713bf0a8406289df05a600dcaa890f493d745b46f8946693c73b7401589df8542277684080ab0532467406549db818a440c4de82dc93b3440c68b89d7898e43d24eacd0b1ec1274e26484cb21f6127487a49cf9ec20ba483349cd8f8a437a4a2cf33093625124e5c8650fe22ec24e4c7c12f9126f68cd894490af3e3442b90fa933f131487a497b922a2224a33829905363d84002861b0d8208e4293910492eb) (ReplayFast.packedGroup 6 0x220c3d094209393032454e49bd80ce0324b5149739856032459c491f99b203245c648bf80ce0324063463f8cc622fa25cc63f08924a5c25c491da7de616a48dc91b21e6122476b491b8906121476d48f791ee409c1a98f7291ef0d441ae8f829177166c1e648ad8cea193c34b94bd2aa522762928d129137162471e43a584e209bc1d2419f833e06342bc4857841e1b3c6af485384164b8c4b7929506ce1dc2423c78723f520165a687cc8fcf059460547ab8bf661b23a9c93703d50e961d284348e130dfc1ca4007800e351a308c8892f8114ce8d596bc8a4f149c76d826521b5149e13482671da1139634287c91391134e2698ea904d240ca269c25d04b63b6a25cc4472015127e23d845c892b121c4e7445585e210d2174c47b107a5e4a164d5a71db909d607e8fea84bf0bec840423181ea3d8205bc2b705f202da0a3c4a50c21049617c90ee81ff0bfc64340b98732437a05bd0a3271210d406340b587320c0c8774067816a02dc05c8a1b028e09d487d8125017202d405b81091e66019c1a184c708de276428390f508aa2d2c07f874d123d051e13a90fb206e02d405b80b902123ccc01a81590566032c84088471086464447b84c721ea546c880864f2aa6092c83382eb220a1f9c48e4125816e02e408484d31e6502e605b80b5017219a402182e9024a028c118412581720b2413a80b7016a0ba423d8a2121ea50842968f332146097c88090fb0e7e010c33482b9210202ac48d824304ce5c9c86f834f2c520d9c7c990c90066049424a8853028d0ba61648f3304ea43ec26980b6859309d412f80b9016e02d468f80a3059109d640280b684bf02e405b80b52bba546c16790f5144202d405c80b72bba0b3c799951b21ea00dc252825e8173428c05b80b5206e02e487d82751e6600d426390f52a364f0c880847b0e7e1aac12e94bf10f621f4882884911f2473492d85268593428c87d91010e7e02dc05a8067278643d42418b752896379213ac9ef016d02e681b90a3016e042c79980350172129450c9100817340dc05b80b502163ccc01a90a3278643d450088ba816f02d476e80b9016e0b140688f33093e43ec272847b13aa43d48c9828104da4404693906681a319a4162874d220a4bcc68f8da10222420407c824304da440487d86c11ec2419c3998532816f02e476e80b5206e127c87d80b71e6609d488080d105d2275a13acedd016e3ccc05c815903aa40da068c7530cba09d44f6906721023494882925f0666470a05bc49f21f63b7481b802f017202d416480f91ec2015c25c847b0e1244046d784ab010a012c333883901a21d3447b80b7220a1f9c84047099ec243ec05a80670ea6497c882915509b2141c5bf44b9816a02e424f90fb1dba019c42b850716ea1d4c19e8daf1661127e4f980b883ab00bca44877e81733b7485181d501723ccc25c90fb0e124404134873f09ca11ec519849e8e1312e487d90a3016a1c2492f91050e6e075405c8f3309ca27545a596ff21e91c2676e81d501723ccc25c802b016a19a410582b9092a2754840884321ea02ac44484452842353c88287490cfe54fc3c5914489cb466c4eb44b99dba428c05c8f330056075425c847b09ca1c22326d1731f25139679980b50ea23fec4ee44b99dba428c05c8f33005602d40ea8669233643d412f91012f5219344f18847092a292c88287350971125615c80cb0156420212fcf33016a019c2fe87511ff6147c84080ab0196210c4448d4f220a470c272824304e625ca05cc1d521463b7405a92f3059e0124a378d1f2102542c5658f610172287487d825f09562964a108471092a1b0c362875d250a581224ac6690416386437a434389f22d1212fd25f04e6441483387370d82136434c40b983aa02d4167804901a202e476e8067143a43ec42b85071bca579c5ba41d5a1463b7481b825b03aa11ec12f8f3313be28cc87a887b0d56554caaf83432201097e76e81d508f640dc85184952202096c017825f0efd125624a90a28cb713e4599449588f640dc12d802f115a43d412f9557042a0d0e32c910722e63e4c1ae89cc84bf21ec41f849483ab3b740ea90fb04be3ccc851903704b6019c1a18a330a0e127e44d83168687140c033425f83aa43ec76e806710ae141c6f28b752896075487d8edd10ae019c2838b75214640dc12d86b31661075676e90a3206e00bc05a80670bfa097c79981d522020d0c35541d580ce17f405a825f1e663b74851903704b600bc32e83432aa6080c10a865921ea0d3c883879f274645fc3c3800f03a9097e76e887f01f63d8412f87ab2201097e02b887f21ea428c81b825b0ea2196c28f82bf09ae080c8408875015a369a05ad10304be3ccc24f80b48207040c7f5449f93e6127a380c4cb21ea126c8cd449f84be3ccc88180b5093e201476e46118e9e184224fc25f1e66440c851849f0e0211ec26590f509361c268808269058622747b0470184be3ccc4de9102893f3ccc0159103214640dc12d97fd068721ec42491cd1ec20b0e0828fea84bf440c1a1811101f2042487d8f611dba097c97982c31b42420488086490e721224ab1906704da464c4cf434393de428c8818edd093e4bcc8408a1d21f61cf41a1910104d231343804343a206428c76e849f25e642040248a1d0cc61c24121824f04ca5e6483390df06fe0d9cb1491072192))) (q (ReplayFast.packedGroup 6 0x18fc1808edd08f6126c7b0805721ea02b4a3e95610ca600c4446889104ca22f441e884f0996114c04181c701ad049605a80af220600ec51b872b0e5a1cbc88090fb0d0a36844a28d10816b02bc03380c9220600ec81b80b521460b5439d8731018e440488282310982096c16440b5865a019c06480c705b600ec51b9103015e1cbc08890fa815f00ec057812504860814136826f086a02d417e8f60840b049412180af2206420403380c9007640dc32a833b214609fc1029104846309e4118427f862a226444a91911112297a118c2ff0869081612180b514c1049e44c919127f10496092803b2206420409390a3040a0b6403380c90462440437e90a304d227bc76e42318076440c84080af024e0494851820500ce1a1455d8929077e259c86f4205a326130487a897102f70b9c17091010c4e09a44b24125a20602bc093812508d20c8486f919321ea05ec880826b04fe3b720bdcda112e1049e01d9037024e428c16a84c102f3096c12e8178824f0cb4057412586421302057c03b015e090c092826d04e602d47b083012206440432490a30486019c06491050ce60a5a092c0af00ce0324063833305a902be84080670192440c01d89bd214602bc1808f612b3651f2058c895063102be09289bd00ce032406382d90092428c84091031c9a394401d9105024e437c7ba8807220e05ec66c8cdf0bae1fcc18c8899112a20f44448d4f28fa000c00280b1015e3d8447880fb01ea23fc87d8edd2442140c041417b9ca6393c2728756824f019c06490a30076049c615826704ca05e61649100824f28743ad412580ce032406389bd05a902de293909f212609ac761408189a6406c7618263213d01766e09438807700ec12180672206419c06480810942428c11880b700ba440439d8ddb1ec20494174871080bb440c8518f33048601747b08125050a4b62092d10321463ccc03380c9206e5ff417d8877220a225c398831480bb081403380c91c9a3944121805d01520c4c44c8895232220b441e884b2ffa56044b680d7206e187c33d81b102d20a1c1428edd21be00ac7ff8397104e05ec0bc8127105502de85180670192419c8818243016e440439d81251ec203d417d86971db9049603380c91bb502de851910304860494398873d220a43ec1cc8285016d0e66851865121ea019c0648686824b428c12181251ec20e6476e828b25b108c625090a300ce0324881803b0486420435f82311e6602acaa642318942428c03380c920ce440c01d82430462128426282d520ce428c04080670192440c01d8243050e0a1476e8435016a13247b083032209131625090a300ce032483391030076090c3b18231a2021cec2628ddb04623b723b1c4a12146419c881803b10ae1cf487d8763048602d242bc0670192090c18a812511323d848c880f501663b745129517206d128604083270075020603380c920ce440c01d82430102440433a86490942428c39d82968e2353447b0806701923b7429989ca898b440c851873b00ce03244eb427580ce0324b26408180ce032401d86b70942020479989db018d020688184a12146020439e90fb0076090c38892f30ec602d685180670192440c84086bf2ac1020625090a300761abc35386b300ce032483382431482247c51e80b51e66031c16e82d9043e0a1c1428c8f1dba01640158533063a441444c88570d9e20f466f894d25c6020442388fb0c6902d603386b32146419c8818243018a049426282751ec20a1c86f8edd2146019c0648533016a4412388c65121ea428c03380c90076090c343d03723e2080a262d10320ce428c0928f6100ce032412180c705aa23f41ccc067019213244e5412580ce032412184c5206e0a1c1428edd21be3134840831b113220b4b5e910507320492262c0670192195418a88992322555c10187111db9128603380c92c9a00ea174c28325b10a7614e91b884eb03241e583c315da323cbea813b29fd00ee4e790670076440417490a322061ceca6882751ec10ba68518edd04a2016432591028077273c83384c52146440c03380c9007613041748edd094249244ba8c2b077e437c21a897b05b24b643438f6092f7130415b8929210125d639e873121f6051c8824929a146032437ec31512f62252250c2e91dba440c85184c50076130416e84a1021643ea250c73d18821bf4250899e8dfb1cf42818c3285d3131403390a30076440c06486fd05d243ec26491050c7e126c87a892912e3132c799492985d243ec064803b09820adc84086bf2ac21d8e07d8f6085d3016401d80c90e7a3104299831d220a226431f883d05d211ec0428001005a315c91046fda206428c033803b019240dc8f88a248d2f4414264c7310a6500ee122824f049a24a481b8edd21be0d3c3318eb92c520d9c8838f9321921d8c4ef847b094200ec87a44c5a146440c39584c522021d7c3ab86750c92094460386971ec2245c48a888912e20bec08590812f963cca262d0a32206019c06486b113be131476e89dd0e9e43ec37e84c91e65131635889df0e5614cc882874f21f60c7444c9191144a13144ba903693bf394c7278245049e093449490371dba437c1e280430f921f04053806380c64ada4eed0a30e56019c064875b220a5f4c4fa49d9808657b24ebd1ab12192756ac7930c939f0cb44de427f84fe577433687cc939b) (q (ReplayFast.packedGroup 6 0x47948404127824e3b747b082f50d1200ec3618057048602e433482ef09ae03fc3944127816244048518edd1ec2015c12180670192419c092c675047102c67b082431dba00ec32e80b1022209cc05c86c905421bc2088d0a31ec2441476e805700ce03248338679047102c676e8f61048602c4833827305ea02e681b90a300ce032484095610626185c09340b18cfe00ec361865d21463b747b08057048602c40e380f9041e02e432281250ddd03e614e90a28163428c01d8edd00ae090c22980b124be02e603380c900760afc15c823906263ccc81b86152bc22262058c24304920bba00dc32d01723b7403380c90076428c00d872b022203e412d8269206e440468f87490ea23ccc88290fb01623d8417990810d82566caa440b18e56032402b80a909b2036442580b081f3044400d80b901f23d8416483011c5e04143ae40f98222006c39590a31dba019c064803b0462441407c831b113222548c8883d1096094c8808a55068a0ae48c9425380ae00ec32e875121f6136422a80d908f6121405490f528123cca118c0570e56019c064803b0e961d2487d831d2201044605c811100361cac76e8231086a4402088c24300361cac85180b91dba019c064803b1ec204448808253220a1d7452a831b1132464441e82e3206e00bc355916d1e6611ec43f42e38a36466a129cf6105c60446121803b0e920444882401ba14602e476e806700364404134832f04a6034c18082c9220a1cd462081f303f22e9c56181650b0a4be2129d0a31dba006c88082690172019c0648f6104a610c488242e1874a00ea129d0a300ae09a403380c90d120bd417f9081015a094c8518067019200ec17084d705d90cbe05c832f1dba006c88090a30602441439a8435a14609a403380c905fa0c6c21a889904de46441a2432f9dba006c8808f61065e4414851826900ce0324218c735063622648c8803b01f20e967fd83458efe40da197cedd00360b8c05c432781520bb2177d0a300ce032484080ad05db036442591b885c7428c880826900ce03241d28253a06e47c43bf401ba14602e476e8e531c9e006c121815984ca139486f401b81721a1476e801b02b2094cb548231846202e2129d0a3220a43ec39b803b0cba1a147b084d9022230e48aa86b882b31a140ac8f612d5208c613c82fd0869056600d91050076197434290a300ce032408883450d71044613c843505e203e68518067019255e4840401b807608c400d40b981720cbc23440b9a0ce3b74193846901724404088910504a63d84171908102b203e4799415984ae0564828425384ae0164ac289f3110a43ec41f848908a904461778edd04ae01647b0811121f61224c4184548223044479981591dba095c02c890d1a32221423d884f01b2092626b851e817311a4833824905da43bc7f584310171092601d865d08d2419c76e8f6104a644144f990fb0492136402c803b2afa221442780d9015a27b484042538076197423483210e99092601d824904a640dc86f82c5077e4bea234d0671dba11a488286790936428a234d067064e3b748518469220219d424d431d89120c74ab284548937093c02c8067019208e68dd823888d3428c127805900ce032401d91c308f6465422ac03b2f260214799802f1a3e40da19dc1c70b2e1b0c23784ed26a654fc254916106761e4c69884d488a7093c1ccc06701920d168ca8344864f0c9cc3043978e6e14ca1a2c47b093645b401890f4853b019c064829d21010b2617e843881af246c164401bab6a006c342865d0d72165c10686c318c655fc06b433ba4524582057c6c30cba0cec2fb8689041a470c05787db068902be28793df0b2e071c2da80ae868b470c63187c10f9244ea0aec15d0a0613e465d40ff8d12083439380fe849b09344d2433b8d8660a2199cce719de13dc67b43158402047a174d5d725290b9e3da92e085c31b0c1058669190d0b2687b8ed9090e43c215bd3870ee24512152c50712850a5e021823284ff193c01791ee84db16343c387ca849b032451a420582e25ee20e3c447089226fa0bdc0c91991001e0038e0482f3093412890da82bb32fc27b8cc8828f0044011815c824b1e142f740b58cca5aea057d2290d01020e32e963b2b9d00ee01d808305ea02bc01d80b501060b7c1378455015e00ec05a82732202441488186bd01060b7c3ab864921461cec1a28067019228ec51f8a4104e64404882867304e2090c16f90a3041a295418d866f047a22644888761250102d601d808305ea020c01d82f1220600ec04180af05be428c882873100ce032405a8125056e3ccc18c88991142132c87a888300a210d47ba837d06ce441c7c98d5b2191049616f90a305e6464c7b090f509963ccc173817b220229542048622816b0bd445f82b71e66019c064910305be428c8828731016a30ac1528125220209a476e89d313b5049603380c91482394c727820d0d0a198c35c859701af4b8cbe440b5a2060b7c03380c90eae1d6c06382b70e023cca057c08300760bd406b80b5206e440c05790a3010600ec88287310486428c03380c905e20c5421a889904ee46445128edc81af019c06480c70542020a05ac0af010600ec05a82a1098102d681b8179214502be04182df0075020e03380c9220600ec84086bf015e1cac05a812521461cf439d873121f64404882814704e6) (ReplayFast.packedGroup 6 0x1bcc3bd9112866f45f42e79243045e4f4c27a9263164e144c5c0835d0ef61ebc0b483370ab910c627a8b7716ea144c3ec812731ba2dba1d6c51301a22d6c63f8b54874b07fc01643a38aae00b21bdc457005907de01681f722fa16e4a4e425f87d62d3a05cc5fd0172021a129c60327561f3205cc3e9005b00b42fe80b9010d08de9d5879f0ebd06061d99632817300b4057c0c906d900b62c9802d0bce47ac0c2926310d25ef49aa84f50a26046408a80af16da2a845948b79172a2e0c0b2858701722d7c22a83b7068a39fc0c08b8b167a21543c98d35105e229c2008781046e1e9c1d140af805a21a42898593030a47ac2f393552f7a02bc5498b1b16c20c6c5b185871192236446d869d25ce0fc45a8845328d24da434983a7313102be01688690a26164c0c291eb0bce4d54bde80b90472100c057927084730ec41d48a90815f100c9f280ae817327ec01640af964a0b94a928b1e805b00b45b68b970bbe02e45ca86d9015e31545af8253165102be0168b9701722e5436c89b5136e2db4057823903f655748e7982105de0f14050930d0b6a16e427a810b02022e2c5bc80c327e61b6c92e4239805a2e5c05c8b950db2177c5b68aa10762059c62a9681165102e60168b97136a26dc5b698a131a248945508b29171605946058b5f04722cf41dd80b916f223bc03f83a512722e0a016c02d16d60dec5b48e4704bd0dee4ca8999314263449128a9316361a4c0b2944916a202e45b0844d04722cbc1d9807f074a0cf649c8b6284731474359833d28060f0cc57968e8173164cc5092250a3a5d84c5f86b107860dec2b984a7292e345c0899672805b00b40fd98a1318e490c4718c11017210c41d6823916b603445c3443197262c9c5c097bb16ed02e61f7802d03f66284379877b200500b605c849b094210d42898f8d005a10c2250d225094210c62188a9e89435fa45938b5d171227dc1a287731d6e2dda24dc3ef151e5fa41f78bb0886b00b421a8a9e805b5fa401640b9af7e07d4c6892432a0e02e45c08b7707b62e4a05cd507086a08e405c8b8686bb2e045bb8b932d261c0c1ae4469877601fc1d244558266486cb5b44538266486c3a3444f82d25cf21fbc3f7170d10d654b884d153903462ef80d088632a441fb8a98875b2d4c1fb8b70874b161c41b96ae868b161c1a243998f3662da016cb93005a2c9a1cbc9230f950de6bf4818e86bb119472c43458bb20504226876531950cee5c080c919990cbe66f80c917250c9e5ec80c9164d0c762fe8086817316042908b6916fe2dd405c8b948637258c5b4406580ca029a17cd5cb061503463be80d1241d00b60648b5d172e0edc01642a391d60a8c01342ef8bca6112176cbd301922c82172cbcf01922c72171cc91075a2bba170caf1075a324a164c3ad16a10b0e9ce8bd6853b3a5c7e382631f4909fe36c8aee84eb101c5ec425f96362db4a8386d90ffa1f645b1896309b624fa129c40102d20ea444f42498e062a5a057c0af047208c6064817587de2d3a057c59301922e543ec8231153a02bc1e281fb164a05d40d18b870266053c94185b3129e4db45ba4231819208c211cd8d7024d08c6bf48b94836f112c0acc8d324b23872093c6d90ff9049636c894f24b21ff2088c4151ac100b62028165019226c44d695c5243a108c2a687a90f5a168c2d585ad036e06e445788b1116623a48c597492e62234c973970717021be437d818301a6015c016915711ea113c5bb40af83e202ba081c34b07cd03fe9f2893e81f32bc4577939d155103469d88dfc81731194058c5f10f5e4fd493f40af8b2a38dc1bc9418810713c427785630b6a1832033c02f04c61224aea877e807702bc08180af00363b7403380c91ec203e487d803b22021224041910509b21ccc068408385d60b94833908104ae02e201dc0f921f63d8407f910509b200ec05780b10036019c06483230106332c2838cc881ff02bc01d832324bd03e64f980ae81a333048aa8cca8173122433a80570076463468c88851e66034441f9037005e0212058c0af003609d2057c0b12146006c76e8067019202bc05c90670602441407c910104d21cd461540f9815e02c405c8e2f20cd02e600d8067019202c476e90a3049e30a461580af058643ec28080e9184902be05890a300363b7403380c900763d8402b80f9015e44041348c2b0e6a441436182f50d1202e43348d1f01fe3ccc39484d7064d02be07c80b121463b747298e4f02b2044487d80f90162428c00d8067019200ec6158c290e6e140488280af18490446058803b0cba03e434286b91c9e394c7b090a31dba056485183991db903e676e8f6100ae428c03380c920ce093c07c8125220103e676e90a320ce093c00d8067019202c47b089e70076197408886c30cfe470c07c82f908a60cec64340b18162049c87d90a30462440439f82431dba019c064823904de09fc81b42398462049c87d90a322021cfc00d806701923b74244891d198108c612180b104e609e486f903721463b7403380c923e200bc10182151f9243d41ae864d220d02c609390fb0162090c851801b1dba019c0649067072e4414063825f00b2019c064803b062608e444c88950c2a186c8c8888927f2552481b82cf1e65049e16180b1816244048518edd1ec2090c03380c9024e441439a831b113222548c8888905c2)))) (q (q (ReplayFast.packedGroup 6 0x302454f445387920fac20482a107ba0d04190923d074e114c3ec8543151616140b387af2cee23fc453925507422184409454387d610242a1445387d6102415083dd077e5c4ca6e83211b9238cc1e389b715422d7ca24822f0b1a53842368453267a19943c38375277a45dc1698d9f0c3e21fa2a1c2a107ba14d61a0850d82d2101c8d089e089bb13e45c14441967a2a346048b148043008400a800d003a110225cc29d04ba096c74e436b86420daa236c3eb0542519449883dc88a7220cc1895ed0a86003caa09318872b0a84a6e933d072a518407b8dba86d702bc20482a12f8e59a41b5836906ce4b242a482d505a6162c43f4441ad6a57c2219c78f0f71097e06a80e904bd0fb62838d732a2a5d421b7c5070db25d44480922724b223040dbc7f70ee604cc0db854686bb141c1b743539f4e0d4c7d4433f8d861ca2196c1331b3108663ec858506b907369a3922080ef102426e405b815e0e4c8d382d4806308bc018817f1fb244f44809227247a23042be948314d100c60bf822f247a00c43518fd90afa09fc2eb844127260cfc4808903027a4964973944504fe2f2c42c8453173500c601883ed1c0600c41f6817f045e016c0bf803107da01da02dc27f154e059ca2983a700b500c691e817f045e15f413f85d7006207346008bcd180605143be85350d3a2404a7941cd879207e413f85d708662f2c5ff8145065a07342d585ad2a5608620e6c27f039a08665f6860f1fc62f8a0e6c27f0bae31dc28080d3255e23fc48088d724aa489c88c81cd17c6031410c443383f215f413f921908662eb2018c57d04fe175c2209393067e240c9738031288a2f2a018c50d0bae15f49c989010d3a04f450186570fb200c2220c27f14d22f34a5a8c0284bf18b425c40318eea00c2090c211041604820bfc3bf015e016e196939e806315f42eb939312021a74368890325ce04f40b3817f0062216422088ff24aa148413f85ed0f5e097c40988ed0cee016c0428839108211b438189d10e0919e650580d88ce705147f1427fa65e09fa32ac153078a128a329c153078a1e6ca27919b07250e36108820b071919462ff85090d2a1d12326d4fb1fa5103e20794c88c93002c00b83f08c471cb4857461f8f6e4eba26ec3eb2bb1114e1e393a527350dbe7e8812684ff5f7c26e827f182e187cc3280c915e20dbc56b87af04fe2b9ca0281630aee03244b589690286114c57485210afa24b489e877311fe48e49828ae48c3f187cc0c86228c7f0394209830a8c47619413f80c90c46305c5734623b0ca032430f8aef15e21f644738ae904fe16343118ae50a361ac441084130df20394198940506161d642ba82a1055a594c37a46238192619413f85d708ca54d420988ff01ca0cc446b914f2829187e1b7986504fe032456b8c931922161491087d90f5e52e447f83ff01ca0cc492a914f10251766358967284ff09fc26ec58530ca0dbc910890325ce1764a2280e5244223fc92a836f01921ebc209861f09ba324230fc0c927e2031c37c83232bd1176606494451925168628787b084ff61940648af115da09fc26ed7e7018d09fe06485d715de1f6413f43398672146c358826d2bbe1d7a1b7c5d91dce176405785a10672104ca0280e506de06ec26e82a12d6a05cc3f6830b2b5a35ac6f345a1837e176405785fb08265014c1c80e506460a84b3496b50ada05ccb66830b2b8e08f495c917b019e043c2d0461ba336220230ac3c3072509fe577827f0ff6141c7e845ef8b724afa2ecc0c92e66031a26cc7df09b1139612588ac84f309e427245cf8d4e20122d0c1c729a50cce1e58d668473032411c42a5854a0cca2cac5e5113515ae0578086805700ac8e6449584d212522aec0af25990bb611782ec84db1ecc13645338f66211a293c0af263913be2b887da89b702bca2d44d9815e4a121c7c0af071d0e4e0578392871b02bc1c6438b815e0e2a1fec0af07f90dbe321836e89a702bc89944c9815e458a251c0af2bad11fe05791b288d702bc7294435815e316a1f8c8e502ad0486057812087df15bc2b543e98ba611aa1bccdd11b9903ce1288c0681b703cc06a80da815f0fc4057436d9f12334a12fc521027a1b44476847f02fd069e2028434815f02bc9844175934e032451c40af815e0db40649217034e05d2129d70f154108c659480c917b5069e11885d5034e094c1f783e9018e032458b8405094649bc211877324a253ac1d78b470b0613040a98b431f161a3a118c23106da094cac881bf07de03247e0841301aa097c20194b90afa2d1a12fc3c502da1e6c0a9944f30a6097c022900084a70fbc1b680c906f2094a262c2472b4a38c2250c93f118a251a0d3c1a7015f0fa4057449b97aa032459143a5a73a2eda057c0af074910d645784a3231649542d185a11b6910c667180c9172d069e0d3930887eb032459243ad93922bb20d3c36d0462069c3ec926912aa4ad473880c9075a2a72118d21704620db21d6c6d7227a2e1a1b6c3e906d90e9601683ef16910e8e1e1879924690e462be958a801300241bdc7b511961e244be435d8baa48ca19bc6d91c39097e108820b0721094e1f78a8e83ef42c485480b9898e3c92016d217017200b412f80b906f607dc01683a3074a4f4c9219263045e10c419b83ad005a0dec1d183a527a6498c2189243045e11341df83f504a6) (q (ReplayFast.packedGroup 6 0x2209bc4012721037e1bd879920b60e4a063c1a726cd017ebd68fb280630eec2be85d12726242c45b88ff114e100c0b3977d084e093c930401b8fb2160429083b1103a02c4927922d2796017c33e8137027e06e4b1e9580801300240ff80310192031c06f8a07068615ac0bf80870036063c0e681428037386c0e295370035073600480c930ca031a0e2c4452a2218620bfc031068600240648395018d00c600480c9018e05fc1e480090192031c20480090192031c0188b2b031e09fc0e2923d177a05fc0fc95f306ba2ee20e2c0090192031c0bf81f9001206c406480c700622cac0c7922d247a115c1bb817f087617b4506417f88ae002406480c700622cac0c7923d04fe155a06fc0090192031c91e80090192031c06f8031010e07fc00480c9018e037c0188c81038a0e6c0f7817e838b037c00480c9018e00c40ff8c81038a0efc21b41c583fe002406480c702ff2edc9ce8f13031d037e0ff858d27fe07cc06f8c81063a1e6c2a38155031e07fc00483a503fe281c50480090192103c06340df80120324063817f27fe063c0e687d900120324063827f03e6178c1bb8383137226ec27e83c90bde08b40e481c50b560314301815102960fc42f684c130fa3fe42bb80df08a22ecca958bb88c0727e47b683ab098108b62c6822c8bdf002413f80c9018e1ebc3ec85e310be489c433881524aa24044a483ff27e25d44b8a95f30e5e2ee20e6c0090192031c13f81f327fe063c2c68bbd18b206c40e683c9087608b6099928f13f2151c0b584c1045a55042f7443b8012032406383c904fe2ef40c78a8111820ffc91395f312023214283975083e74ffc0c780090192031c0f981f90876115c2abc37709fa2ef40d881cc89fb4e74c0c8aa488af0024064817f018d10ee00480c9018e07cc9ff818f03fe050a1c1c00903624ffc916818e86ef09fc5d6939d18b10c76043800883ff002406480c7063a0ddc1c1923d03fd0e0e7c683bf31ce1e6cc5e437780120c742fe8dd90f36021c1a1c009019248f4063431d801203243c2822f805a3faa0ffc31d0011050e5db939d190100260a180c70012100c1bb41438286619458b41438012074491e87828013002491e800902862d245a781ff162e30247ec8a8e8287050c21d8b4b001239249af926327a608bc22b86f30ef6144c2269113168a180c1c183431f3e2d3a0ffd839028700240fc8a8f03fe2d240f98142887700242ab8b4909fa07e40f9843a8287050c58b44fd80121e3c1e484fc8f1f1024af944fd8012155c5a4986508772c5c5478143981248f45a7400980122d245d887f1005a050c28e886486872ec43f787030685050e0048b49028600b487d43439caa08ba0a1c0091692050c5a2834312722d2a1a1c143168a00245a49217169e031c62a8b1709ea14149af8b4303f64acc54784c12ba20eecc3986f92bed050e0048b49028613ec5a54143976213d43f884f716861ac4198875d0bb21c3421d400980120d0c27e8b4f018e00240a1818f0f1e52e42c28583151e39845a1478f8a0e2d2a27ec0c700121ed427e9743168913f64c4898709fa14045a18b4b0b2e1ac46a99401026a0e9c3d441438a0e2d2c3c78989130e141c5a58143045e0d0c89e88ff169e1e9c60b8b168f4f283c2aa86f901a658ec2818b428f1f48ec1a1400980121614303890b116e4a8406340098f1e2d3c0638009167e1e9c0c7841f07521ea6946822e8f4f031c3c78b4f00122cfcba8890b116e5d02004ca8f1312261c2cd87b51b3645a40c78b4b2ea2242c45b8a05001213023c7c0c71312261c3d3878f162e39c4baf8a8e8f1f1e3c6048a8e8f1f1e9c3c78d59031d1e3e7c4878e8f4f2cfc06396c3151e174c6aa932f162d1e3ea21822e8f0b5e3c063422f845e031c0648b468df70c3c37d86fc82f7141c27d817b16f91e0613f89948ee328f406489a88ecb284c064898c8ec7279c06489828ec3083c8fa474d9baa39b41318d388e8b2e740648b148e5b045c08c93568e2353d485e912b0e7e448a382c19d1b951c0631190ab21661cbc85a46238c461ce439990b88c47188c85646fd9b9e1cdc39e91268df71cd439f911e838f045407e81c729811bd61af90068de31f6441041cd98b2073456a41818b0e0602377c16d245d1b6e2838b388da31be409c44b78e0612da1b9c0e906e5123e34a85ff0a12123a12fc64304bd1af6353971c8d471edc87646978bd258e2347cd371c22099471c468796be09fc659467b82d6550233bc58f110653bcaf698928caf18cc35387b72fe9187e35397228c3744543e9460f812235d2190c773071d01de19080768bdf0eac7e745ed87563f7a2dec6e3228a4b8cba745499fca1cfc7f3446d84fe021a1f5cf791f0209747cd429d853a12e474982691f5d0c86204832107d61f9423643eb88120c841f585ef22b111062208b3688a7013c30d443986fa5ba21f0c45308725ebc1f04321864210241f582a11281150eb89830b060a1a24ae397c9002e621a229c4391d62091475d44399d9a5ebc81243c7972a1b645cb436b8eda584a190d865247a0fac150832106d60e561df808686d72c8c20483dd06822e445c783a70a190c861f5840905420f74a6e83211c660f1c229803106d60f242c694e108da4cf433287870f7e10e49de85bd072a47045cc4453a47a0f242298b97164e) (ReplayFast.packedGroup 6 0x16341f881b907fa0b3415e82c705a202bc01698a70f6644dc21e842922e6044443980b521d240c41e9953f04ba0eda204c0130b1a0fc40dc83fd059a0af416382d1015e007c3e6826d016a1f4c29f856f25c644dc361840908520f4c21683b680ab02ac02a442d84b2099c82343f1abfe0fc2214d02521320d4484843b7876e40c483e8f2921c602ac14c91dd28e90ede2148351219643541db907a8853405c81c83b7209110860168b15165e2cf459d926f166d0fc600980af226e19740dc83fd059a0af4163801f2c1645dc1f883e70b7216fc0df843d2e361ef43e1838302a210840e196630d710e0e0dc802d04020e0a210c0130b7e17140a881c302de60342a2440f8f6a52321f8c0af226e06e41fe82cd07a60fc2204c0af09a610b4b8d43f1815e10f4b8d87c30a7a21cc1dfce3b1baa0d44714435fa08a0d7c89243b7883a222a1d2cfdf0dea3eca1c1c1b907fa0b346d58fdf1f6621cc1a883d71fa50dde2cd87d085b33d0479b852f1df509368458f7b0a5e421a112d4b7079e4f320c8c0133166577a0a3c2f30235044629e85ea81b700b49524023a79a036a00fc24d003e06e40a389690b0a04445218a130bfa082c0118011042226540ab827f027627041008f671ed60d44c4f4147828e06e400f8111148609344ca827f13824e74ba28a46828f06e400f824d0222083c10682111456051c51e85010f0227040b48191132a4024069841507ba5b341fe41918372007c126811114861e041bb89c0828f0cc40dc801f028e082c10682d9048e279a0a3c1910662051a0c8c01f03720f2c4f3819103320654105820d2d9d064612681110372007c51e859b1486284c31e80110c5e06443e282250efa28bc2a386ed272e4e9a0c8c1b9049a007c0888a430b360f2c0a38191070628f44f3820b041a3974515850109621cb425686d9089605641ef4383947a0c3c4f385d5144e1b64b9441918372007c0a38a130322044c1d24191849a06e400f8a3d028e0f2c3e280a113ce289c2848695022e44720a3c01f03720f2c4f3824d0222290c2ea8641041608343178147147a0f8403a819107061efc3e287a51bd2227423183b7144e160c24743b78932141c5284383841a082c1e589e707c217540508a3d0796279c2cd820b0022083431b862f144e1ae42c185090d2a17fc487890300ea06649c28d7b092211345174147803e06e41e589e70b3604445218a13049a082c008820d0c5e08441c187c50d62485c52383e10fb206640a38d7b145d0e0e0dc801f041a082c1e589e70e0a243a1bbca47273a265216cc3cb1c49085e37480088223007c0dc8a13049a265413f89c102d2085c51781450222291c96883ff240d04464ca857d04fe520c4e0401f86ee093400f85d505b2044406483a912fe05a4b9b972b026e160c4da87731aa6266a1bbc211041e1e4400f82d901925cac4da422584160844b1a41478efa377c52b90d6811316141db9520803f0efc16c8225049a05dc064820b0046004400f82110032085c0a3808902823e147bc835912590896064837712fe004c0648023002225740b6822486ef085c12682d9019226842be9736842f0b6410582110f26486c10b83a484bf51fc004411183721d941bb824d0baa03240dc89a9070625742c283b7272623fc485918b116e10a4211830f07fe23ac12f80d301ca04444bf81af03a50e0e0648383265e25fa1c1c0c907520e0c2008169136a48740d78111841e0844088437786ee0efe06489ae874b082c108839b9f663f4c1ac900686ef0ddc90b80c913520b64064824d037226d44bf8383802610140d380c90c8218f410583a918122814213895d0ec60c3c04f83cb0be50dde1078211037e31ca16dc0c912fd093690b81b907060e541bb8343049a0b6c0dc8765061e0e6c0dc8765005a082c10897ab28e61e4c6e2439b819225fc4d787d907521084941431f863e002216dc1b90eca00b410580230022084416d81f102ae5eaa16dd243005a082c01180110422057c16d8f90872b06e41ca437783720ddc1caca47019226d21bbc1b908060e0a150ca571451093615081b9049a00b418e837724c6043c434437786ee38d49218dc486ef00b418e81b90eca1904105862f04223e443d2837724850d0e0dc824c854306e415082d9037209341a181b90707021c4ca4377821e3e321a1c20b042240ac1d48f871b8a5bac29e955c863b135400442d585aa002216dc6410c5e498c3d242d983721d92150c02d0499097e107820d2a0a03a4182422d8372323c0648b5a817b004c10780bc83f3006404581f9034507fe64680c916b107e600980150c9107be2c085d12726242c45b88ff24aa229c290816707621ebc20192692efa49842138819260a1f7434c41c58026201c05a85e70b261a020bacb25153a30245ca40d594ba1d0a012c3230011004e0dc80d51bae05d40f781c52eaa388c06489ab136e141c06480d5002611240128643088e55641b9899d09e61be4529898103e75f9c00441c583de375c0ba89c71c4629044cc850704fe270c0e28a1083df07bc6eb825f02ea29244cc8a4504fe4e744e141ef9bae388c12f862d0c761bb40ba89c701aa03244d589b71366141c9d387d90a1e26742c18d64839b5dcc00441c5aeaa03520dcc0770011063e2cd91e92ab505fe150800882870b64004413f85b6))) (q (ReplayFast.packedGroup 6 0x1edc24c842d101903060dc8089811203045b4808701122da40ba8cdf0ec209fc1614175811203046478b690ec205d413f8bd703624d84203886b244e2a249bc8cd282eb02240d540c181122da43b080c117ae05d40c181b11812101c948836d15d905d60448b6901822f5c3b0817529aa25520bac7610112337c3ec80c125062f5a060c08916d209fc0c140898ec21ebc201808903060324109879505de2a741d8858502ea03045c38031227a07bc59c890b16ea0f0c45b86b7084e0c3c21a42ef81923e245c385d10fed084e3b087af080602240c180c90ee22e4cbfb8a9d0bde1b5c5929251170d022611680c90ec20224b958b9281131d840c182ef045a03249468423170e069c90d8b2502664cbc54e821301111fde064857d29d64cbc59242ef875208b2004c2ef001106460c880088027004c00447058e0a0022229c45300111fcea5180088fc321e4004405b80b60022010c02100110ce619c800888eb11d400442a38546002215bc2b700111f7eb6480088e0f1c1c004455b8ab600223eed6cd00111f6e95c80088f7359bc004441188220022077c0ef001115762ae80088c1318240044207840e00223d8d0eb00111eb655d80088f57588400447a9a3da00223d3d4af00111e7641480088c07180c004478f982600222b6c56d00111e2eaf280088f0b5c640044783a9b600223c0d46100111deeb6e80088e8759a400446ebad1a0022373c99100111b8eb2b800889ab135400446e19ad600222decdc9001116cea9780088a834564004442d885a0022298c6e300110b361668008859f0b3c00442c5858a0022110c221001108a61148008858f0b1c00442c185820022168c2d100110b2e165800887e70fcc00442bb8576002215fc2bf00110af615e800885730ae400442b5856a0022157c2af00110ace159800885630ac400442a98552002210fc21f00110fde3708008866b0cd40044325864a002216ec2dd00110b5e16b800886471bac004422384460022190c6e7001108ae115800885a70b4c00440cd819a0022067c0cf00110a9e153800885df1f84400874283af17942c4802d24361e4c9ff878b03ae036c403804f0fc64e8c2de854083af00b4a88879d1bb10616725800883071d4c0dc818303ae0eb40648b95030a5fa41974185819200b42f381852f7a2c945ba82ef13f608b2177c0c9068a2e1c3f2981c83af06e40d5c75319c22da404381ab13f6337a0d5cb69273a31545eb41838ea6164c0dc91eb03f60cbc3b8818316d2021c17783c5304217bc66981ab17ae06c467087d903f6101c4f0894f12aa37844388ccb03ae002428980d309aa0c8c08f4183a3d60cbc0fd80c9172a060c116924307ed060e8f5832f019207ec2c982ef078a2e1c0c18133029e16cc5ba94692fd623820c1c0c90ee217bc59283c50bbe27e40d18973014249fc1d78b75129e1434226857f0d3a0d041908530803705943ec858107624f9440e848d003621540c1476590a2255440c476199c203245ca47538372247a0c1c24f03051d0e37585bc8e5b100ca59470b923e0cbc1168b6908020ea4b9b84230b0622d45ba92b52ea213e4a8c8b7e837b06f401346978c5a1f421e9d5c707a5184648a86108027004c34b470580261d82377c0130ddd16f600985bc81db004c076438980260e2219cc01306711bd600994c88547004c15142b780260ada174c01305d11bce009937a8dd3004c42946db80261eaa34cc0130ea51a0600992d48cfb004c4b74649802622aa27fc01309fd03be00980ee826b004c09a455f8026157a304c0130c111916009956a8c87004c6af463b8026317a316c01325c51866009880287df004c1f7421d802608720bec01302f9180e00995de8c03004c94c45ff802624da2f9c013268517be009975e8bdb004c72d45e3802648c22e1c0130c0116ae00998008adb004cbbd40938026024a2abc0132f21151600997168a73004cb4b44fd80261c2a26ac0132b59134e009894c8983004c70741c38026070a24cc013270d12460099294891f004c914445780264c7a224c01322e9111e0099302888b004c8bb443b802624ea21bc01322f110b6009914487fb004c32240278026009a1f8c1b126b50a4e04f829287a756d43ab4383802606644ea4225860a03d41f041eb8756362203bc5c30eee01dc0648862822311ec35c4069802615c42b680690386460c013406d87a61634009842d0cca0f4c057801f0f0e01b436186a30c8901b608881b907fa0b341f8915103720f4c21687870cca149408883fd059a0af416382d1015e582c37686c70706367c2d8802d111e0f5c0578437087611b422287bd03c201b4112954080db03f403641e1a2925502036c0af003e00b40298e3103c215d40f580e700da041423c93c52a721b6c59b41e1802615e43d581e122d511163e98577280910de44780af005a10dc3e9818f27de50c424581152a7a0a94a9c443b840254ea21bcde30cf606a21c1d60b037204441fe82cd111e0f5c216866507a6149429c96150bf615c42b783830352378c3e9442d822206e41fe82cd1b0d0d4e2168a1506a510b67b58f6d06a23d9a204c02d019230a4613867318450fc61e7888e87a704440dc83fd059a02bc6c3888f076f1994ba54111815e04440ad859b02220fc405780b50c3504461f8858d022215bc3e941118812) (q (ReplayFast.packedGroup 6 0x1b40e587c5038d072e06a81c98ad23eca0e3c3cf0cca54fc20796030181057601680d50df63ef47e28f031ede24241b1888d1fea00568c887c50d563fca006c3f3057a0b1c0dc800d002a582c07281bf015e007c06a806d08260f9cc2793e3060a11141e686650acd05661ab90ce817f01b406a401588260c8400682bd058e02bc00f81bf07ce1fb46f3863e801b0fcc0578413001a57fc0ac400d858e0af41ec81bf015e5c4c2fd800d02ba1732006c413038e0fdc00f84bf002a003400e80bf2a82087418285670545071e38c8ed4836f411489283631f3105ee1b18f8482bb104c0df933102e606ec15e82d1058e02bc00f85b501ca0c2c18281e701861d2cae381c7023905660dd834c826b0564063817b026a0af416381b9005a18fc24d415982f60b1c01681b90392057465f85050ea602bc00f802d02b206da0e4c17b026a13d401681b903921d4c27d95f71991072609a84f5058e49f20dbc08716cd05ee09a81b902f6141c044417b858e0af409a81b907e618fc27a82d1015e007c01683f7064205ec27c817d01d24f540db81ab238105f619d817d0192333c9ce8bd082fb2d8c0638b1e82f7111cb9a4089ad5a022209ac17b0e3204d427a802d02fa1d4c28283f30ad61c64016953f255a2dca0bec17b0e3204d428380c082f704d40bd817d0df21b4c057802d0372030438981c9010e2e445b38b8f0ffa1f6449f92550806205a0e4c4f903720cec27a80af003e072406480c717062c7c3ec881b2fb22a5a0e4c0af003e035401681b902ba2d8c9768339198d05f610b80c082f7141c016856b09f62df209ac7170e4e00b409a86650cba0b9c15241358e4e1c5c057801f09fe05f418184f505a20b1c01681b9054a04740508314818f04d406480d5075205ec06381c9167a1004b9b84230b0622d41f98b79256a2e5c95984dd2ea1072606a83a902f6031c09a80c904a603541d4817b026a031c0b48401019202bc0e49753039622d42d183f3256a2e5cb3b889f0b062de40508025044e0f1a0e4c0d5075205ec09a80c7019202bc1878311172a07245bc80a1044f090c2a78226839303541d4840d02f704d40e441378d660f2c1494135815e1fac06a83a902d21004064801f005a48742d183f3026a2e3c44f81370ee61df45c2858d0eee1c049094135880203541d4816907e6108c45a92b5115e229c90e85a30c0a0e84057801f01aa5cdc2bd840102d20ea42a6839f068204d420d80c9005a1c2c20d802d2e8a05ea1d0c40102d203541d48423115e229cb9b854d073e0d042bd88b5256a48742d18605251a0fcc064841b015e007c0168b89026e1dcc2f985070e150cb60648aa083ff027c29c41c9839203240168b9083931ebc22780d4836f0c241e8830c83670cc42cb86b10a36176435086e50dbe1bca0d3c7af15a5035606a802d015e07fc06a80af005a2d6491e808681ab02bc06a81b9036e324c0d3827f0dfa06cc9538c8a836f069c13f86fd0362175c0dc80d5015e1ed40e481b7191504d609a85f28393069c13f86fd03625d6c0579417045a09fc37e87b501aa06e49688c91227a2404913925911825d0c6448501232d06ce0d987b5034e09fc37e81b10bae06e406a80af036f107c6489417045a06dc0e4922712025d44ba18501191106de0dc80af083e0354648858d045a141c1ef92590a0e1b640db41b3834e09fc37e81b901aa02bc64981b307420cb490d43a181aa06e40578c8b1926069c2be827f29061bf20d9c0af01aa06e464981a704fe06cc37e41a7815e03540dc8b5082b31c542f194ec81ab0324057802d01aa069c5ae841d045a05641ae868682b302bc06480d50f6a25645aa841710461be40ac984f01a60fa20acc0d50836069c05780c916ba107411687b5082e208c37c895916aa05fc3c8834112b61b6428085d515225014b8282c902c651dc1f688ff120244e4453815908560e8220ec0af005a035495887710d0d069e06a81d1015e007c3b085e924361e4c9ff804f034e05b40a5821c834f02bc06a81d10ec216343f481712809035605780c901aa0fcc5ae40d5815e107411680c901aa2d7c37e81a7080a109418785d50fb212843fd86d30b3e1be4a2096772ea2160c27a904b16a5167e06480af01aa2d7c37e926f0ee6107411680c7074e10144c5898f2e62283c47f86252cee2a442c18b53276a1ac42b98458883b02bc06480d516be1bf40d38405084a0fcc5ae85d50fb212843fd92c70e625cc206ac0af0dfa03243da87f7074e4cfc5ae85d5282e5cd4ba1822d0df22d5428097510b3e23fc48088d724b218045ab857d0db2035424087fb083a16b4a964601a82e08b437c87b5003e163430087d10d2235ca3fbc0af01921fdc5ae92d107fe107c9468b568fef02bc06487b50dfa505cba1822d16aa1404b6b97508ee306fc06480af122639c454847618dfa09fc057802d0ec215f40dc83f316a22d74bef924d0d0d1d8613f80af16ad1c061e785f28dfb02bc0dc8bbf01922c6237dc2011f5917be0178214886b07b4a0c42c984720b2454943adafda5c121b6c62d0f95078e2ff81e285df1c0437d873b0df90b0e064827f19b5040e15a810281a302bc0168cd1191a336c66e80d1197d084e7938efb06b63d020f7cf8121220d6c85f41ab823e560c08e418383062c4491e83ac8307204406041758f66) (ReplayFast.packedGroup 6 0x13543dc822103860dcc01381ab018612ec630851e820706e4016831f040204dcb16810283370bb406380d10dba335a09bc3cb015e007c30c4103815e06e4016820107960c7c04f86b3052a0884a12866d0002007c081815f0f0e15b2081c0af07960c7c04f86b3052a0884a1297970cda0b2c15a81370e56166c1218001002e07040a587a50cae1da43b3810305fe0bf42d99173284611e449a81b7033634ec6a68d491a8a125468641b79cca37dc6b68c4d1c19066e0cd80ab0532222444a83171aba348c6a08e08833737e42658df4832f0f2c1bb419181aa00b45c7972b172106263e688bb0f95061e23d80a682f740f42438eae82bb090c526890f03320f320acc2591d9104d65b68b6b16ce1bc45b1412f82f60352029c0531aed02ee8238f9b06c644b2036d4892269017e9de83d7079e079202ad0251f020d8c85f405386ae3802019c0d5081200ca020ca170b9900ce58a80c7165d00562a981e704c64062006ce790e6a39b2000c135059a02bc00f80d500020c8400a80411bce1d2c3b581b7000201043a58033001a04d40dc8ff7005a56fa020c033002a00040068135058e00b40dc80410c66014c1e7855b0e0e56fc13b8055030e3f1202ac2c7002a00cc020863300a60f3c38380010ab609dc0dc802d001a56fc0368033058e0054020863300a60f3c38380010ab609dc0dc802d001a56fc0ac4053802a010400082bd058e01543a883cf04da0c1c166801500821dac00080550ea21db43e585970f3e0b4401980af0372166c1e6827700a608ec10b82bd058e0c2c3b780af003e00b41a585eb0176009a02ac015008218cc019800d026a0af416682d1058e00b40dc83cf0e0e0f2c100815c808300cc00a80010642085c15e82c7015e007c0dc8603079e089c5cc868d0d1608f4b8983cd226e0d34bb5859b025e47e42d884592daa0edc3e54033802a000409a82cd01aa02bc019875100820d7c87340418642085c00f974b0ed616340c84033802a00040578321042e007c30487d30f9a1634ba5401580be010400080150ea21d2c39582bd059a0b4416380d50a3600cc01493a31ded00ce02a8189032e0c5c44c8895232222240198357226a193c7cd40338066405a0cbc3eb06ae411c1348eb083133c9c83d8ecf21aa4344134955480bf010400a82cd01aa045402f40418002005416682c701aa01040c38189033210a20c4c00d058e00b40dc938c830f1d4415e82cd05a20b1c02ad0b7204a3c9483c8ecd00aa1dfa044c44507cd01b63a587510e560af416682d1058e0a748028fbf2aaa3c12020c0010642005428d917f0a2a01b40dc87510e961cac00682bd059a0b44163802d0082061c10081050111061e14e8317113222548c8888904063eec4848f00811302bc00f82bd059a0b4416380d50612046c0ca8197030e358c3018529087a0efc3b389348083000428d80af0e96003415e82c70082018408081152f2e0c240c48089013e066c6d5962e811302bc00f815b2a1e08f413b85330c0501b6000800d00da04541668fb280db0c8428d917f03721d443a5872b057a0b34168851b202e00cc44488950632031c172903f208e121c758403392120a6c3608f10802b0004395800d026a0af416682d1058e00b40dc806d006645cc044801504a608040c98ee3054a3c2c80a902d1212099449e42a584b60c5c44c889523222224101908312123cd2129c06d006606e416382cd026a003404480151b06035200ac1b9001a04d415e82cd05a200b4adf815903321bec7de8f0312120054446415985a20b1c091408981aa00b480e908f06a24254adf8fc4806704d416682c701aa00cc044901c80670b3409a80010e560af416881591e1640547bb80ab121200cc0e3c8911112212444a80cb01920c620acc13501aa056409a8f988113423c1ab8f7e80db04d41668088800304d416680d5038e000403682530f8a522a129c00107e6071c09a82cd05a20b1c0448f3921624474822866504ba1aac327953f10fa448c47c91b68113522c06a406d87e602fa000c3f301aa01b400081c7001a1f141294001859a000404483cb085d0a860ca839a81130a8400682c7005a06e410081b92c060222000c3f3015e06e400083cd017d000615082c7057a000418483f3038e0034b0595ff059a0b4416380af01aa00b412986652e361bb436382412382569403784f3023601b428f81950f7e3634b0d40018002071c16680d5020a017a000c3f301aa02bc0dc8001079a01b2000c3f3059a035403681951f6603541f9806d033206540dc802d054202246fd82cd05a20b1c15284b900010a9601780351d023a1439a8e86800303541f9806d033206540bb847b057a0a9489a82030c8e185c327865905ce0a6c446883d00023b7c69e8ee485cf421469e9088854b0fcc0e382bd10ea21ec444883f054a1bb435d829b1f7d0a960bb847b01aa19940008ecf06b23baa150c3f32a7e19940e3800d04a50a4e05195a484a70b3406a802d037210f40bd95bf073603520bdc2a1205205ec86b42278cfe1a1418341e784d2154a0e5d10920720d8c7ca41c7801a0af416380d5015e00b40dc83f307ae0f3c1ec95ff00da071c10081952e260d3400b81ca838f0fcc16682c7038d072eb05859b07961c1c12086c32a7e0c1433386650a8e139c2fc961e838f57fc057913701aa))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc7c34339a4924ba2199d17d021e182a195c6cf0d860b5218bc9af0192290a173c05905cd001e057800685ff5a24349424984922a82135c26b130903c623b80f109d90b760418b5085371d543a882dc836706e404180d5003e2d4414d82ff191a09fc5df941711ba06cc649839129050bfec66829b810606e45a8829b0bfa505c043429ba82e020c0dc8b51191a09fc1de8bbe84330a6c2224083a42e020a06dc46309e1020e06482ff16322d7c18b822d0106036c5a994412b65036e18b822d0106036c47f82e881b70bfc18b822d01922d7c58c85552e925cc4069932b16a9020e0648b5f01b62d7493f8957116e1ebc0418b59062e08b417f8b19080a281459686b70a324acc0518b55081660ca041c0c916a62d6418b822d05fe2c645af832b0df21c0c5aa80e90a2613c4041846304320cc62c382a4865703245af80db16ba1f6417f8b19080a205c4a79259062e049c11640db81922d6418b822d16be0bfc58c85e701b62d54bde97bb16a5036e0648b590fca0c5c06482ff1632179c5af801f03ae596c06d8b5716a61dcc1c28dfc862f03245af831700362d6218bc0c916be032418b88ff065644f45ab86f90e322d5419886f116b90cc600f80d511b90cae064831711fe44f45ab801f09862d74b3b97510b0613d45a986b106621d7218bc0c905fe4f9458c42ff819231545ac932f15220bfc7388b5e85ff035417f43158f5e216a17fc7eb0f610bf68fb93810d461c6c24742e98ba65fc215ec2bd0a8908e63208238854b05a415242e784a2192a171c5830ff10b861d881a685a30af434b42cdaf3a0b4a14dc637053506060b38180859307b437741218242007a035c20d00d50b1e32a801e857b0e3400f42b78946007a108c2110ed60ff2129c62b0dd108de12184c484130c8c15b41b7815e0ba20cdc1690afe0a92058c02d0c39006e2c9802d31a21474c5093551f1a21a449c833104a60af40cd80c900362a645bd8b712d06161c2328e5f175d006e0cd82370192006c058419b819206dc58f40b1952e066c54a401b8b0202c41d8850d0886082400d419b889a066a15ec02d0b2614749aa83310d421ac4c5f85d90eba4ab436185b90b6e0e1c0bf862d072e0a72129c331019226bc5c082530d421ac42ec875d255a1b0c6f3862d04721f2c0bf83b70539094e064841b046e094cb49819a854b0a942d385a50b390a962f887af1186480a058d22d0b4e02c214ec5b70f190a6e3198627065620c213bc34f010d094e5bb80c9198508e6248870e843307ec54841ff878a19f2059c27f165d01ae059806b004d079e0e183e483cb136420f41b788360b940648925046e066e27b910e82a3138cc1d40ef884203246168b9d273a30ba034c113020e0b5a02ec0af00ba054403483cb01de04eeaa08375306901a63b980af003e06e403481e50f26066c0c840698ee6035401681b903ce01a424d8aeb0ffe33443c98cdb2fe60ffc9fb856a80d304ec0a88069030504ee0f381b900ba1dcc06a80af027606dc2338f7083cf06e40a88b6900d301a402e80011ffa400c39d831f1f9906de06a863502764884b588326834700b45498b6716da08645b54191805a0324063849b151608c410c8b2682a30cd400080690eae068c33681b902a201743b980af003e035431d94171bce1e1c0ad8f710e8e032406381b70321068e19a872b00d2017412180010ebe1d5c0bf87a905220c048018fbf1f9a31347a3415182a201740b5987c82a30f2c02e833500d2068c1658295013605420d1c05d000202bc23a8221003e07fa0a8c59b0c1e02bc00f80cd004d03be034805d000203bc160866d044205442cd860f305a068c50f96ad0181068e2cd80af003e0fcc0e1955b0c3614f41f7415182a2035413b8f7082a302bc00f815b2eda1e4c29e819b0182173c50f8dab089103be02e815f01a901a618f86b30f8a1a9c3e186af00ba0004057801f037201a40778151034611141e7921301823f7c801823905c20b243dd939d05c5068e3b980d5015e62640f34151800202bc00f815b103e224c1ea812d0a7a104401340ef815e0dd43e2867b251d01a60a887c500ba01a406a80af034649244474069815e007c35386af088a05443e287c300ba0354034853d01de057e3268fde81df0884924815f02525bb2034c60f000202bc00f987d013e05ac07784d500d201343dc415182a21acc35387c30d5e017400080af003e094c0ad87870a7a134c222870508225db414d80c11f9a36ac80186cb20690a6e2fc86cb1295094e3e2805d01aa0d4c139825304ef0fec7ef42539ed63da47b641e783ca1d1c7b841e581aa00b406480c7164606de545926505d9054635780af07e6138209bc1370e6e1cf48974137a242040e398912280bb0fcc0dc802d063e080404f83cb0d7a040c00080af003e05fc02e87870f2e0ff409b815102960dcc0f281b72fa20c2411d8026836f14fc10081510f2e027c1e586bd0f0e0ff438f81b70d6e53e463041e5863e02bc00f82cb2282135209bc1b9005a0804a1c813712bd06de0a583730a3e06aa0cdc7b50da9017690b81b9005a0c7c100859b079602bc02e86b7066619b430d405d820603040dc802d0402027c057805d026e50940998773036e24b4283819a836f02bc043819101a104de0dc817f020600b418f8201000202bc00f857702d6) (q (ReplayFast.packedGroup 6 0xa690b801d0f8a1efc1e48773017e166c057847f11065a544ec9189056a00a407780c706f202ec02a806f1d7a41dc2159072818f462400580af0cda000427089d92d2a220c23f802d048247041e995c72f4a18cc06082ef0e1216c40d08dfb023502ee000801d0f8a0de40558299112221240658137019202ac14c8889112a0c640be81c680df09441278ebe80ab3acc8278269209901061f9801d037600ce90b932f00823f6400e8773017e166c057801f00020fcc012817f01de00cc4ec8069012a1ee40fc81c302d604c406a83bf0252091a019c033015e02fc00e888308fe1dcc9978fd907e603bc00080d50756415a019c01d0ee602fc9978fd907e600ca020cfd9003a1dcc05f859b015e007c005801702de022caf684c1035237048e393ff006703bc0128e30803b06e40208033003a0354150843c808300cc00e812e8067007405f859b015e0f541e793f700661f340c498890f6e0dac00b8241264e000406a81cb0356350c02080690391010606a80bb06b641c41b182631d2100ce1e793f7015e5c4c00080bf0b36007c01980c1008244dc31586330c721ecc35c87cf032a062c89d8c8713ca36ac24b4041803a03546c387c100821a9406a801d079e072c9fb80af2e2602fc99380a10356350c01280d51b0e02fc2cd805507c20904be495af2ad9010606a801d079e00cc0e583d51b0e4fdc0579713000202fc2cd93270356350c012822700de0b5cad2804080df1f04012822707c21ae4b5497c90c5217dc17c4033864a1ac41ea801d00020b5cc4a83d50d62166c1e780af2e2600cc8cc92c3226e16c43d9853304f2062c2bc830709d20c12019c0af07aa007400082d7039e1ac42cd9349079e4fdc1eb80bf018e0904ad2806f2d5203840d4854301aa0154ad88032818f03540e5800105ae4c9c0d582251a85010607a8304803b0fcc06380af2e260f641eb82c1017e220c000859b005a034409a87cd031262243ab875f0ade0dac00e8151008104d61e782c1015e220c23f97992ed6000482f874f0f15034606383cf27ee02fc057888305820ad406080d12492198cbcc800f2ed60d3431986390d721684a8140d1818e0f3c9938001017e11fc0578883058204dc2cd87cd031262240e387b706d6122c00b8547048204d40ce80d103dd04d6000817d1ba200ca063c2c1015e02fc441847f0002031c09a83650f9a06240ca81990f6e1ed4060811b2d5204dc0e3817d03df3cfc39d8f3a838f444c39d911082fb132c8368ee9085644a209bd0bb1e4a132c8544135856a02bc05f888308fe000406a8353042604d409b97cb099622347cb821b219904de1ab80d4826b000489884cb222d031e15a82c1015e02fc23f859b003e03543959349018e198c1b29799088a0d4c10981ef005250dc05583fd0d76071c14f40c7800202bc05f87cd0b364d24441847f01aa0aec10980c7033a3fc4068c4cb2005031e1f982c10b3602fc9a480af003e17cc3e681891c3e0aec441854700021d5c37c83a70ebe6024a1a80af003e00b41c48515018e034409a817d259e04da063c02d018e06ac1db928d05d90aee0ca8199058211fc000811b2d5205720d5c0c7080608c20a5cb6d080e2c6a09bc0c901aa0b9465e850b198904ae2dc85ca817f166c06a83cb017e04ac3e6922303520a1c6c3412b813e02fca12816d00b902fe18f83f305761ecc0579137017e064c09592d700b904ae1e580d50f9a0a1c21e40bf85761ecc05791370f6a04cc1cb83cb0b36007c06a941d029650bc3e680c1017e1abc38282bd087a01341658435059206ac082812b026d06ae0dc802d0796166c3e686af057a1ecc1cb8705015e007c26986b7285e06ac173871f0a3d0b2606a935921220d5485f414b87960aec3d98577072e02bc00f87bd052a0134602866d02960174222855e85770f2c2cd87cf057610d402e42bb85760f2c22883f3017e166c3e780af003e064c04d80910672070c16b83d12776017215dc0470796556c35780af003e0e5c222859b0f9e0b241fe82110f0e37040e1805d0576468a164c3cb015e0fcc2cd87cf14620b2402e43ed849641621f5c3712dc50f9e9ec88868113070c04443df81ee03340678698878f571c3ee42c9837e05b4057801f03da03843ea9327059219241e78382877b3b4ca268ea6876f03240f68b2282831d1c0648140828f0b7c0a34141818e2a2c0a082ec87432a4c13f8aea82bf08040af43818cc247120fcc01f03f21352181c50709350b9e057801f005a1adc2698e750a3d08b60d9822c837706e40ab4129802e14ac094962e82bb3f348018ffd1f720b9c75041578f8a1efc3e38773242e055c0ae831f037606640c5819525ae03bcb67874d1b524b2a0ddc381079905760ab800102ba1ee20abc3810cda58a4026805d0796104c0dd815682bb485c3e287bf07021f1c3b984c905960c0c1e581990316065496b80ef02ba34a496543038702474c1e68129280a0172095c30306e604ac1f3439f9852032459b43978b360e5a004c807001220221cbc3cb0c3d0e4600295d2841f082c10782d484e309c4ad2438d96d213ec5b14183830613ec573438581da57ac013435f81da13aa1a8c351071606ca13ac27519c5095e12b8fa283ff166c0ff40b3816630a21add0472026095c7584357a1a60d6c7ce4353a0f63dec1ad908a86a3) (ReplayFast.packedGroup 6 0x7c39582bb01f20154044860907ee0c8422880f3026a000c09b87131bce09b40ad83d105320844094c3630315000e32791b7122e246444488771a9e000c9e840f38c9e0afc0d086ab09ca21f40c888f905ea46dc09b408980aa0aec327832501f21cac15a875705ea0bec0c880f303110126192872b011208643ab875f07ca050c02480f9018e04d409480fb03110126192808904321d5c39583e502860124119875f1106191c0a180f9018e04d402a83510d7e0f9c0c8810b0602046c0c482691a810f9e33a825107cd0f9617a82fb01f201540c894d10311086604483250d6605fc1f241eb82fe050a044c1eb081e08642c9801f0c12179497a94ef1c7a5b54228808880df06e400d806f0861103e10c85930572007c30482170d661f2c9ee829d26a9086600f8609064208640f5d60f0086220c16783250e5603e40d0835103d605dc2078751098e0172207c11b00aa1024134869a83d707ac0d942198372007c2288219081d10861a8811b090a0172000d2490d6206cc299929f0002361a20fc2bf01ea0c2210cc41302fe0864203441d8e96050a0f5c1b903d60f340be441b8372103a20bc21f0c29037e3da80de835305ac0a481a888230f14aad40338066294211ccb3b167a2c549288b3680d3134c35e862d047100060008068817f000405f440f80021882206c0011be5083e000820e88170004b59400980020022195c00106550a6e000829a853b000414e41e78002079a204c00112a1101e00087b082eb00040ba425f8002097a0e2c00103890c76000831c8027000400943fb8002114a1f9c0010fe50fbe0009842804300040104179800205e205bc001016d020600080808653000419443e580021eb21f1c0011b6d0f7e0008dae87bb0004321418580020612166c00105990f660009746828700040a143d780021e3a1eac001305d0f4e00085c287a30004bd543cf80021e121e4c0010f050f1e0008780870f00041c343bf800258aa1dec0010dc50ede00085bc875700046df43a5800253721c4c00128e50b4e00082d2870700048c34379800210da1bac0011e290dae000900c86cb0004797435b800241921abc00120650d560008f2a86a7000486c4351800243d21a6c00121350ce600090f2866b0004878431980022032173c001100d0b5e000880a85ab00047ae42cb800243e2164c00121410b0600090fc857b000479842bb800240da09fc001027d0ad600082d485430004862429f80023df214cc0011f250a5e00083e28507000484642818002427a13ec00121fd09be00090da848f000482942458002406a11fc001213908d60009062844f0004796422580023e3a111c0011ea1086e000905c8427000474d41f980023b0a0f7c0011ebd07860008ef2839f00041f241cb80020f720e3c00120fd06ee0008e8c8357000484941a580023b420d1c0011ea906860008f3283230004833418b8002441a0c4c0011ec105f600090de82bf000487b415d997e09fc5b04157819209fc6644151800206fc20983e2828300047f2413b8002394a09bc001220904d6000908082630b74041827f191904be064801b167904a61218c4c8237000476e40f98002428a077c0011172428a06bc0012a1a427c122903281ab105c34c40c78002440a057c0010a923f32053c00101ad0226912815a80db0004727405d800243ea02ac001220100ee0008fea8053000401d4015802a0ef200ec3350529000600e81b900521064000401d8372485c00e404185060a5a01ec03500d900b614580a680534fdc000c00101ca0072000c01d000206fc057801f280a104c0bf94bb02e60f7c3ee802505ae0c2cae386890442159c11181e10111007600e80d5015e00b4100802902b605047b84029807a00a4016801d0402035407c80411f66046c7b883630322068a020c001015e220c23f8234805300b400e820101aa00a40208f71000201741608221200e46641b093fd02523f7a014c02d003a080406a802900ba0722014c02d003a08042c680d5015e00a47f8800100ba400c1cd84cb23aa3c1201ec58d0a5a00b400e820101aa02bc077813300aa090c04380411f6600a47f88001007a400c28184cb12650106016801d0402365c0968fd300ba248406a80af200e01041aa8fdf018e04a6137828302b90156077801d015e046c1b2983100a9046e016801d040203e406a811b06ea055c0af411b805a007410080d5015e0f341d240f98b1a007406a80af0f2617a49ff94e111060e6a077c02d003a080406a9495003a486c06480f881c317f4068d217010d031e02692a2817f18bc31e86ed041d02ee5998b3b109a2cf2037c0c900362e2c55087e7046101a63b587c506a1017ec5083cc80ab0f343e640538a321172020c28104f900ce25881131f6900a629f853b29c20e6a00ec3f3003a02fc05780292a82003caf683cf27ee05ac00b83d52e260dd401987730b363f64077800100821f1402981a5004a00043d4805501820b5c17780f5078d0156192875e80a70004034874d2c5e00944874041aa8205ac1ba859b027601a40d440338052007405781ed00be04ea014c01d00661f143df83c90ee602fc2cd80af003e0fcc0208389242e00a4057801f07120354000802501de1ee406780cd00de015443780531b6501be04581c3070501564878d2923825f242bc816b047d))) (q (ReplayFast.packedGroup 6 0xfd690b80c085cb0fd417244419706032420c41b9856a042409f41578372055a098c1b902610c0e0dc830284eb06e413a414b8372052a1d0c1b907410e360dc838c830706e40c1431783720c5a16ec1b905b910c60dc8430887b06e4adf44378372126a118c1b904610cbe0dc832e863706e418d433b83720cea193c1b9064d10d60dc89c0885f06e451a4201837208021e6c1b9079910a60dc8968884b06e45b1441f8372331a20cc1b9199d103e0dc8ae687f706e45e843f1837233221f3c1b919ad0f960dc8ae887a306e466843cf837233321e4c1b919b50f1e0dc8cd4877f06e457743bd83722bc21dac1b916cd0eb60dc8a92875706e45b543a583722db21cfc1b9132d0e260dc899286d706e4646433d8372291a198c1b916350b960dc8bd685af06e45e942c383722f6a14dc1b9177d0a660dc8aa884f306e4649426d8372337212fc04304310966106820b04af243c148808284730d1c0f3421982fe0b4a0f8cfb704c6095a0ecc02703861354b8640a1814200c2053c0a703af12ac01841c58b6a171c16b41a19ffa3fdc2418ff0814b0294018413da44e04f49a88de0830b162c04c93e682fb118c198415d9fba00c209dc723082a1c1a097c21f0529000e38b8002824b050c16980b38cd21bb2044c3c3043e157435e8393055206da02fc6d9018d00c6018805f0192485c5bc40318076022409280b30372017c0648e71152a00c45ba932f05ca04a628386dc824b06e402f80c903ea07ec17282e1152900c602f98cd006102260dc812505ca017c064808901660b840fd8a94824b017c0648b770fb2022405981f10249022602f80c916ee017c06485fd01120d745ba4125afb22a52077c7950786071202fc1b900be485c2fe8b61010e017c4fd80ee81e7073400040ef8372017c0778c55179d03be0dc8cc30372485c662939d16c1017e07781b900be0b945b08a2701e6505c662939d000217b466140f3837203cc6628ae500be0b9405985852de903ce99f81b919862d8402f82e5242e4e7466240ef837203bc8c5805f16c20b949bb9217198903be0dc88ff198202cc5b085d72fe1007635983c3043e0072044c001242e03240188b7701662de40778b710ca60222077c0b3006203245bb91b516f100c606480b31336130c5b880010a221e54c0d840d09b62a5404186df0c5a00c427e8b78816706e465f80c916e502261d68a94810702cc064817f01e62a340778b3b024a0e940dc80b30192485c59e927f12aa4ad4044839f2e5644f404198451669049605980c901de2cec0798a8d242e2cf4044841304722cd4b9586d7010503be0dc80b30192485c59e8089073e1d8c0f9874527ca1b7447f913d01de2cd2079c0b30192485c044817701e607cc22040f3837202241cf85850166032490b8b3d249a2cea059d217037230bc597808901662e740d8839f0ec6350c9ce86dd252230b461380ef8986141c4b940898372022406480ef01e647ac55e40f38372022406480ef0bce03cc63c8c2a81e706e404480c901de179c3b1872b10d2075cbde8513184e308c46a8c2481df06e404480c9185a03bc07993d281df06e4077808901921464289851d18463094bdb897281e706e40778089019230b40fa939d173903be0dc80890192485c61740bb8b1217947c69243066604640c24089837202242f387630176075c59a80ef2f7a2cc2077c47b089a0efc1a840bb837202243b1937d09862cc41df8b35089a0d42044c1b9242e2cbc09781b9242e2cf459780ef011202ec289914d239e2a32077d217162a03bca83808881df06e40978b2e817706e45978b3d0112541c3a2840516761f644b980e9017658ec37c8125102d02ee04480e9061e144c07795f503f602ea077c1b9019e25cc0448b310a0a2cec36c830f0a2617d40bf83bd01de0f240798b350bca1624b0e8dd9035a21cc3cd976c81e71414aed40ef9662165468f910d166902ee0bf811d079e0f1c76086692a7e0c22044c1b9017625ca036c751084101960dc82c316d5017e0dc815c8093035c123825d06d5000e20c81d91049000600186a9003e1a7c192804900021ee416986c907fa0a6c35881b30342017415d84c706a24eac1fd8787005b04a414c40018006086402483250002017c07c82bb04b200b202fc1b901921ac406281b31846017c9128833184d017e0dc85e101920e7c05985030b060fc43a240018372000c34f86b104320124a0b801f000201945988b3d00da0e7c6f588ff00be495493f8b3a80db505c097406580020124001832503660ed4016c06d01de04ec0be8279032100060dc80010b36000c3588b61282e2db410c8b2f0d3e012419281b3003e017c5b5802d00ea628406780cd16ce37ac1f08e3111fe1f143e092550712470447997130db6052a016c00300021ac408d81b916c262840858b670a060172000c1b900061ac45b08219165e1a7c3548049064a007c549807f01120ad4154862d07fa14a408d8001007e01943e4802d0756018a044c1b90d622d845978a9300fe0c943a4875101123b8c28184f7067a2d9a044c41f007e019202fc325042e097c15483dc800706e4044821900920c94395805f01f2015415d825d073e03cc09a8003026e1c643a5805d2ace032432d405f8372022400f86090432164c02f87d28113012404442198d66090c02483250366) (q (ReplayFast.packedGroup 6 0x14433795130cee466c004941d2fb90026022800922e619ac90d846080130024a8d82e70a620c8c68b92f70b1e06640ee4009aa3601140d68009006606e422d81df020e044c3dc41df8146020c012821a837300cc00481ad2a36077c0dc8217020e0ac4041821b879a5e0210bc1ad001200943dc41df8bd2002402280a327ae6242019c045081600243f28526801306b4a8d80450646345c9e19513093a077c10b80a307ea020c4348009041a0d0c283803280131e842c5800883bf4f0c68b951b03be028c1e641df8b160c8c29881dd8f260b420edc9612dd106b60ed82b9059e0b14298919b2842162c022866f2a26546c05189cd035a0b320edd19b008a19bca8994212a361e4c2c583190fc606b402082d0835b0ce416841a1838646b40294167895600c40b381a108de3b1a0d0c48309123b120b3c4ab02ce00c206dc1db01b5059e8558ec9090a429a0a8c6a50931036e0ee81df087501960a880c901b6019419383c9242e10c40b389f10675059e0a880c901b6485c2188065064e03a40b380310da258ea0b3c1510192036c90b843107920194ac4832681b7485c10d832f0342036c0d680e922a616d437c8151242e10c48c08166835b61d406d41a183420cea06dc03102a203240d683bf0b0e08e419d9507064e144c90b843101d204e415286f901b506b60a880c904720ceca83921704ea08e419d851303f659e42da803102a203240d683c70afe1484a838327242e10c42f880e9258a13b437c84630f5e05a43b2423984360cbc90b81a0843724e419d821b006213dc28e805c8437054406485fd242e145cc5f8f8d074e0f1cc68832704360f14043421b81920efc13a949a834f505c1fa41a188621c0c0a881a103ea059a0d0c4310e060544c1c816782720c9a0a8c03b242e10c40a88167064e4f9447f81a1171e1b746f580312df25e820d0c151242e10c400d83aa82cf07b40b34151a42e10c41d5840302ce0cbc0a88083140a22bc92a93e5062a0c9c7e0833a82a3059c0fd81670796485c19784310756100c5c7815105ba0ea4870841302520c9a0a8c167072e485c21883170dae0e8c2d58b89088a0ab42be85d102a253ac1934167953e059c1d583b103420c9c209817f080e0fcc1ea87d7068210c439688a90a4506861d58a9f0762068420a81a70861068654f83ab07620fcc1a092171c0e10c20c8c2a9007105e610d824702f20a020c4c325083a0c220acc6b3064a63040bf86e7043e02bc1fb958d0b5504d67868eed073a3c1a016c02d057502ee2cc803080e711dc03940af84560c8415a405387fa111411c404780720b4c15a804700a60c84000834f017600c443f80af041a03e409a8191057610848f180f5031102be023805300720ad419080bb05a621fc01880af014e041c0d040bb80021ac435085970176083412c80490146020a05dc49106d902be15a869f0cba000401c85aa80a70b4c08582b5008e146c43f87510062043c109404780720ad4169804700a6043c0858519305202ec01894330425014e1fa803905a60ad4c148053020e02ba029c2b5007260a402382d3056a3e3469880a6808f0b4c02381070051011e15a803905a61bb4333982900a6042c023850f042600c2023c2d300720ad4c1486ed0cce582c0238053021603ec3948f471f9a40147508ffd092a3fc2029c0af07e9011e15a803930520fd402387110e4e08da023c2d3021600a201cc32b0c7a0b4c01c80472c321352023c29507ea011c01c82b50d8e0cac31e86310c520b4c041805302b21ae4aac84d508ba018477190b104b64112029c053052a0fd4023815986561c42029c295008e00e4195863d0c6218a416986b90b261354067806108e63e344d1404786560b4c07d83090216043c01c863d09aa08ec0ac4039856a18f41698017001e14ac1fb83f5038600e48d685f50bee1174731810f1b5500e615a8017001e0b4c31883f7008e0cac35d86290666043c08580fb0612090412183510072014c13540398a3e11ec7a38fb31f7e3a847b8803913d50d4626b8f47200a3efc4838ea086670ad4363832b258a0ad400b863107ee0fd419586bb06660c24120824306a2179416982b51a6209aa1a8c45d00b90cce16982b507ee0fd407b93d3046f11747fb4047856a1b1431e82d3008e08dc00b812d03cd08de19582d3008e18f41b98309056a1b1c31c863103b208ec0418351046e164cb09829d06650d4619582d3008e18f41b98309056a1b1c0ec823b0106018436281510c6208dc21e9670852b0fdc15a426b86a204d415d94e728e90566b388082802b0a54041801504d6154c0ac8eac88ff1a0c33f84f08813102423cc0c9151511d62e8910a88df429424390aa88cf01740c8818901f2015439f94d088cb12b4018445d8a0e13ec21cc3f101922df2204c3a105310d6e39d80f8849f093c041413780ba1cdc09b4213945a084a06bc1f901ae0a0219cc37f08710b267c6942084fb1f94194426fb062099e3dc866508a5095633a824b23b1040e081873d0e5e0b22081c103047d089611283390a5e09f20bcc17906b509462ff81bc848f099c12a8246843709bc0d582510435035e243834c8093035c024835a80db01b420444598a3600c20dec2050379114e3dc960d05a511469808e9e889f11bc018444984560ad2223c5910061110e1fd80c9163d) (ReplayFast.packedGroup 6 0x15041ff88190df21c0c1fd80ed070a03340614129811a166c01085dd0a620c8c216812905a20994341867f096612d40ef81568273021c064826d073602341e28795040e03cc1fa859b019210bc01085dd036216749f281390b52234437c87032b2227a41f880ed06be13d409480d109e6118c0cd844e82531b4c2988323085a1334168844d04c903462da85c70631021e01085dd0192021c0a280d0810f021c094803b01e60fd4046859b004244f417e88ff1202112c34e85070ce602840b9815307fe0dcc0f280d30442099410d846484430dcc0bf802504420c24120807100160a5408782cc844300943948629065614c411980cf0f4d079613f80c9138a0b0c26f83fa82a705fc01283b70ef609f42a186330c7203a43948706825300842ee80c901a304c41b5829b1a3609e2046c08d01920342010c08d01920084068c3a108350086064802107a2034409481e50252054c03bc077018e57fc3f5841502fe0ca20a9c1530252163c064842f082a10cc8a892970dd62292094c0c904da04a421b80871f1207a69ce806482531b5c23640d1819200841e8812901a207a421b80c91f1201949ce921704d907a62c780c9085e05b41108d572b220872094c0c900420f44094843703d20886958846c83d30c940a9816d0106513c42e83c530a6546c3db95a502f104a6064802101e6505c032939d04d9031606e8026804309fc064802105ae03141f381e900ca03cc09483f483d3008406480c507ce09fc9ce82d6818b00840649417082a4cfc3da83f522a20194ba1871d083e51dc01280c502fe04920b9c59b0afa175c0a28673125a280c0d687730896065c2b98464811b05dc046827f083503562ba9404811b023401280d5010605cc08d80f904d201520b9c11b005201fc13540d5804a035411080cf043103561b48437074602340f480c901ca10bc0b980d508d907a607280cd075505ce00e802882e3041c01d408d86d210dc046802501ca00ec0838171004a097a0b8c369086e5014209809782e605c4151408d86d210dc064842f01ca025c04681e9020e033412841e981920da421b83a3085e07a406d83ab08261a621d5c0c9063e0a9c8b5855d02861b1c092836b074f505c13b41e9819210bc10281e9004e021c153855c87470da41cdc1f3086d0da60bb81d1083507262fe9217010e072462a83fa8393485c20c939d13f60f3a0bac001064a164c0ba826b0ebe1d74361871309221f2c70f83690c5904b60e4812d07350e5e33f811086ef0c7c04143698cce0ab2031c063030d0666096819906d2362a177c2ef0eb20fd21b9c44f05260a5219dc26506750dc6156800900610dbe100814086db113c14984f081df03bc0414361803a0fd2097c31f025d0d4e1b0835286bb11640eb435193c201921a0c10702810cf619283f48677086c15643338d220ab2197c11d02460394100432d81d20472193c1ad042e113c01843178062231c14a41f1889e13b2023c0f3008d037e15b80de81130c7c04441858c66061203ac07503e103560df80d485fb15f423a402184fe0082173c32505a50b96331969a85b711ec22f42bb88f6116a018c4af00610ab62538030852b12a401842938a1e00c204cc099006109d635a803084d71ac401840a3814600c2132c6a50061096e356803084a71294018408f811e00c204ec09d0061091e2c58030847311cc018421b88e200c210bc5970061082623c829883b7103c0648a9683b30cb41de41cf885203244ae41c185b610d20c2c63904a503060bf81ce8127083c36b83c52842024c02e811b00621214854826521c500862eb80c903b2076c03282090362485c060821b0df21c643898217096a13e41f492cf12b6549c30280d300624fc447f858b0a360cf48c588d70aa24f0424087d702fe0ffc231829700421f740c281c105261ac42ed421b83b6082490b81b100ca175c11c821704360ffc9e0918b11fe25e210dc1db00ca08240ec92170472085c06083250bae13e4b9081b1096a13e44ff80d3043508e60ec8209242e030419281b12df203a401885832eb223fc8c593c107fe086e0bf830a842f03249ce84188413485c0ec82e5064a03242fe81db00ca08c42c6817f041210242c2981929720a6c1ff879b07e61d0c9648371008d08260ec82e50412054c1e285590ca5082600082e483b707640f280f3018107660ec820927fe486c09980330a0e076cab9420980ca07642c6836e83bb48b413c41d9a42e07740ec41df91be0e120eec5fd27fe486c2258133060600cc1748901099e076e06287de83b308c41ae80648373460401841ad8d6e00c20cac519006105d628b803082af10e40ab85832906110a0a8c59b07960bf2019d42100a219bca89815106721e4c441820b2436466cc4882b9006615c42dd85bf07c604b4a14837303b100ce028866f2a2650843c9989102a20ce4951820b02ea486c019919b0b1600240d6849303b6446a0a8d4210f260654028815127fa220a0a8d42100a219bca8996e9032a466c105837102a20c640ba86a5041105468cd81950cde082c0a84195a842466c2c580510cde544c1058194835b162c10591d704120dc4a7041958f2605d43e84033a842486ca108f8900a219bca89867727fa00cc0ca917300a219bca89820b02ea0dda019d4211f12014433795130cee0f2ca1091731f12)))) (q (q (ReplayFast.packedGroup 6 0x135c06481b1245a0f9cbc5813d07fe21ac0e9817f01a6047417c830b059e0caa036c3f50bc2135c064829907ca07640c181b1096a14843ec84b680a70064003800b032a21a401083f500be019200cc03b0226041c0f5803b000e345c08981070016023c04c80fd032a111c19d8011863a05fc370805305a609c4690400b80da01f41fb83210016001c28e869f273216dc2dc8078801701b403e832107ee00940058007007607ec12180110a3a1d743898de709221ecca1f4011803200440c3825880fb001c03e89fb00c901f61fa80070016005c26b803b03f6022472088cf101e0602036c00b002e135c003803b03f61034032806d09ee022403f805d022a046a036c025041e002c01d80070a3a37b43ad870d00fa1ee4083806c80fb08ac1fe8593273216dc0c2406d856a0bd41f0400b810600ec0468083043e0c7c003808b00da16242f296a500160334067807d093e16bc4bb400b800e0c7c10f831d05a60a9c03e800b02aa155cb5f922504cd01b63ed831f043e064401d810f1a62001c43480a700da60a2045c083043e0c7c003803b0f72083c08780cd019e01f415d842080fb01f424f8d6f0b5e450422b407d8bca16243d1865f2c12155a03cc3870b55005e003803b03f6032400b840f0a2621a4003803b03f6032400b921703b201dc0f48298802f005c03c80070a26639c0aa814d10d224e42f2858901d205fc012807d017e13ac38f87250b5501f6b52844880f3001c06481c8802f001c06481c9000e144c49c80e907ea01e400b8025023a033c03e807f0115005e07480070a26005c223844f288e13b200bc03b0226041c18e8243000e03a428981fb0122061c00b80f109d6171c2e486cd0e4a0c7437080c1068e0ff2048c229043101e601d808300f2023608387da80f3020c18f800712720fd40748513023a033c03e807901171414771407d888e113c18b4079800e24e41fa807900fa1414041821f063e03a40038513069e03240458313203a3d642f7887510960364056817f20e9022e44c88952322212c10a8f4d01b202b40bf901481130fd4064840f2f6e485c1de408792720fd203bcc55000d01c60fa860d0b6a039c27685750781016e0f9806480430c94003826b04b205d2003c08d000e0284064808900b609b404582c302d200842be92f901a601dc0d8929107fe02341e28071000e614c0bf816f004a0c2c18295c7035a04ba02dc077011a56440458071078a0adc0438065004217743ec87af0122614c0bf939d02de10dc012857d227a52e447f890107fe495492c93f100b61be411480c50615024604680070141022e038808d00ee0f1415b800702da614c04e84bd01d9022603b808d078a001c05d807101bd01de044807702610226003808700ca023401080c900ee0dac14d857d036205a4bd181dd25f20ffc2fc87b50fd6034c05d83f302fe0fbc04480250a8502260d6819680ef021c032802125da01da038c007010e019404680c900e210bc03b83c5029e05240768437273a09b41bd879904b6479a03bc08701920dac1d3807704ed01c6010813305fa112c003808d014201c4135835c80e3023400380a10051001e003807107ea1424010913d12024964469808700ca113419b4071800e0094010857f010e019471f81b3227a240434e85dd011a0f14090803b00e203f404a8107011611ac2cd809b2b2205fc0e1802714b6050c8d686090c8901c6010857f010e019471f81b300e2020c003913d12021a742ee808d078a0484012859b035201cc044802702de614c0998fe281130f140484073854e0334057814307ee07fa038c08d013e0072003c025011a00ec0398193031a01c40448083019200842bf808700ca38fc1b583c508d610bc2cd8007045208ac07e8107013602dc06181432b22068452d802681870a9c154802709220ff41a4838e816f51ec8fc8178813714ac2e085c52e1a009a003c193031a020c1e2846b0b360e4c1c581910f3208446c7852b000e009c15380cd05a5001e0c9803f000d01ce0448083011a0324010857f010e019471f836b078a01cc048c2291c6101ce046859b019200842bf808700ca38fc1b583c5035201c40448083085e009c15380cd01ba0b4c0a1811d045601cc05b87510d0a0442039ca4f061206241cb407180e2022c0464071811a05bc044808300760324010857f010e019471f836b078a11ac2cd807300e207b421b939d04da1ed4347857880e7023406480210afe021c0328e3f06d605bcc2981330112020c1e28073149e0fc4348883481130324010857f010e019471f836b011a0224061809104761e72044c08d029e026c067808881870324010857f010e019471f836b01860a9c066855c81db05b410e40c3811a0324010857f010e019471f836b085e56440134087a67e021c04683c50f2a081c01081390afa44f4480869d0bba048407983f511a623fc92a827f0a0e03b40b1816f02d61f9406183d303620ffc0b040ed804204e42be913d12021a742ee8087011a0f1409080f307ea1e542cd88d308d627a407686d30a620c8c21682d104ca1a44a3d8fe309a20a3c8d440ed810e04e413f80210afa44f447f92551202234c34e85dd011a0f1409080f307ea141c06181b10f2a462c09594e30a81030e4f4817f011a56441e28795040e03cc1fa80c905861ebc094812b01a2) (q (ReplayFast.packedGroup 6 0x36006800081db03b4000419b8c4600020c1c651000105d6b94800081bf037c000416f836a0002093c127000100a6014800082db0fe4000416b87b600020b0ce4100010566bdd800082ab05540004149ab72000209ec13d0001050eba480008273502c000412d825a000207bc0f7000103d607a800082574aec00040e581ca0002078d5770001038e9ba8000817b1cd400040af8622000204dc7030001025e37f800081271b640004087a3960002039c4fb000101be282800080db1cfc000406b8e72000202dc7330001014e2838000808f1d0400040438d2a000200ec7d900b5006e2e480f08003000401d40038142106a000c001069e010c00185fd067a05fc057801d0106006c1058229008e01ccac88153004e05bcc2998312f0e05ac0b0809b021e024a023c0970401006e0bf833d008d000e035800300da07d490b81fb029201bc116801b013a014c0ec8165010e11041ca804302ea0d8422684690105026e15480e30285000e0018201034e022c036806500d65cac116809b075e020c04f83608137000c10081a7011601b4032806b086e4f94b958153045a22bc202881d084e010c0ac824f0349000e0df809b0fd6000a04dc1f3011601ac0f6812b016d01ae03581f5015901ae03e806b015a07ec048406b800204e403292170002010c0bf8361015a060c9cc808d01060a741d9853480c3023403e86dd0159010e19e8107022a03f4000817f02da050c2ae804300d602f413884668087003c19e831d02c205b418480610086583c13891c1013652142358017033e018a03cc2bf00f1065e8e095a508c9064ec0f8440831f111c156418d847211920c4c72b067d061e3958396827f1cac09f401d803a0fd2088c72b02210616395959282eb05d41fa407380e60fd20c1c51d07e90606395826e808f011c1fa41798e56099a0acc15907e905ce3958452824b1cac09240af815e0fd2037c06f07e9000600083f48007000c1fa40b38e5602ca05fc72b017d05b617383f482371cac08d401b80360fd20b5c1ff07e9058630483f481db1cac07640df8e56037a014c72b0051055639591ae829348941fa413d8e5660a209cc1cd07e904b6395960a81ef1cacb0840f58e5657fa072c72b2c01038e1fb83f4817b1d241fa406b8e260fd2010c3c3004101560ce8200809f044c01d404581f2015439f805c808302ec0508294805b0df40204017842e0cea007c025029e036c00b814f02c2003c12180510322118424f852504ca09ac016820d0c5a0fd4277813d070100b6a8d800f00a20f8200bc00f029e014402280e507c1003e0a78161002e228c035808301ea01440c880f7051a003c3e280bd009e01441e1802d01e502f616d81ac801f01ac04180510322053c0b08017114603d407b828d0f8a01ac04180510322053c0b08017060e228c18680f501ee003c09691e101c6163c05e804b065d04b602780bc81c7053c02891e1259217a405e804b08a600b407987e1065d02f607180bc801f020c07a800f27f903dea9b828b0d4e14cc1fe40f580d6005c183814f05de0afc0288257029e05843ae800908a5036e3ae8138802f01ac0a78161002e50b402882570ac2053c02887b901ea0b4a00bc06b0106014406d8257029e058407b82f701ea0474025849f04ea005a07bc25702c20b4c184804b093e09d407b80e907ea1bdc11b40f5857e0bdc08e40db808a053c0b0849f014501ae028814f01ca01ac041814f00a203941788191047a08ec0a7805105a603340b0820d07fa009c1a5814880d7036c0a780510322020c11e816b01ea05fc0b0820d07fa0554185806b01ee03a437b93b906de072c22e8211069204b411640f5829e09ec17782bf01ea0c2a0b5c051043103ae051811c81b7020c209814f00a203ac06d80e58096011407240db8476036a072c2d305e6047206dc20d0dea036c07240eb81d60a9c18540e5841a039434c41618cce1984177415787be020a09fc13f08a5007600e81b282ab0ad469882d282a70f1407940759f6e01d46c2413f85be04fa0a7c0510076043c08c821882970f0c041412985ea095a028c66f00a2127c0a581950251053604687ef0191052e16481288293070c1bc41398e220fd2094c129110604e418f80510cde127c0518149005209d43af82cf065d052622c8028828b0d6c02a413d9cc6384c39b8e78827304a4441866f00a2127c05281ad07961f348b9818e8253508436b80510252087c04b841a8263009407c412bafd20192094d4210bca0ce41cc409788260094a0280e5012d001e00395bc807b001c01e4121800e052a08dc0070719040e003824881e7001c16e40ed800e0bfa070c00708a9037e003831a81bb001c0ea402b800e00aa06cc0072399032e00380ca8193001c21240c5800e2dea061c007170902de0038a9a815b001c1da409d800e2e2a04ac0070d25024600383ac811b001c1d2408b800e2e42044c007073d01fe003838880fb001c198407985f6047200bc01707e901de34a806d81e60fd2005c9fd08c9001e00580e1000d014e90b823080430c7c10f8191082e1e240db84d32b19005e08180c68017001c00581951f1a005a00cc86900c9005e003800b032a21a403292170032005c03b80c900420fd4029884d0585014e03b8007007607ec00b9217001606544348065003200840368053004a) (ReplayFast.packedGroup 6 0xfc01e812d00ca0034026802301290136024800701661b1c3628051057219a410580f5001a015c026837d2c520f2c449961303cd015e6ec80f10a8e158c1238185005f03a4279402380a2082c296877d005e03cc041962904520d9c01180430449008e0ca821700d6065c01183088093001c33480f1058a00fc06d4007800e00fc01e80f500920d5c1e180f307060d64b0982a080930094041803f025a0124ad28080805f02541e1877d01e5001e01780f3000e1be401f83c3001e020c0218217025a065c021805b000a015c02c81d70226050202cc05b00b2015e02b82d280b3045c08c8074805f00f400380bd01ea00bc0128244805f0d8c1ac802f2c26009414f402f804a0a0a00bc66701e2003a003c025007e00f4032800d002e0afc0b986470cce00bc0798007000a01640368067215501b603781d70146020c0578f1f098e429a02cc05902bd001e0068065007a00fc00b82bf02e6191c33384f5005e03cc15f86d3000a011c493892f11ae4ad4466800700ce01b49578153015a0f0c04881950a26020c0b080c880cf02bc0a540079e3e42d480f82fb000e3d6a017c2bf0da61df403384f5000a011c493892f11ae4ad4036836505020d5c16080af05f600bc0f7406d89ea02546ec80ad2a665394149854b09020322033c0050706029c1ab819906b20a8200bc03f05a6005c036803f00ce05c4053406780ce042c014406d829e199c07880da80cf019401e877d001a485c0338095029a3764025814f20aa03da033c065007a164c3be86d3001a018c6ec85e5029e182a031d2170bbe636404e401785a600fc033801700c601b41a080a680db043c085803f042501ae1e2841a80c7005c16980f3019a033c01f8063021e042c07d8195042e02fc232818d0aea009c0de96f30835019e169803f002e13d4037806382e2075a02cc06f00a6046c0c780ac80af095c0858a50809f485c046403f827a00fc072812b032100fe012812d027a1b2401f86c30c7a197434080830d7600f4032800d02e60b94028919901f202bc076807f011202343bc8775087e093416c8097122202ac436403f850a0a24169403d801a062a01ac1910279005e3338191010d0036006837f07861f140ab8035001a1e643cd878906fe0f0c3e287bf082211ac3e3977f007a00fc0318109021602fc06d801706560ff201ec04f02f100d600687990f360dfc1e187c50f8e374c01a977f010639ac6e9825d0496010c7088def032e0424096813e806b39ac69b82630105003601280350cca021c006946f0321003601a87c50cca03c406d814f01ea5c6c0bc8eb9001a35bc014400d82f200d43e2866501e2003407a971b09c214f40c0804d02aa0f2cbb6400d801a384a01ac7c5028a031a002c06b0c9e015c12e8005005e02f415f8067057a089c0a78355040621d448a839d05ea0dd2017c0a90079001602b80bd00da00bc08081151e8a01b4017810100ae01ac12e864f057e078401a803d000a0bd412a8222805f01b40a7805700d6097405e82bf00f202e40178059090e1dfc43a891505ea24347a9405980da01e40dd402f857e015c05e806b04ba01b40a780790172193c17a802f1cf63a2c01a803d000a0952017c64f0efe00bc43d883f0352021402c8eee81731a447478f631eca3bd41c880dc80f3015c035825d057e0ae41598691017101b603682b30d2201e406d406d80ce035c16a406b8d9201ac0d88057017a0afc15c806700da410c785903b05ea403c08280d91e990416033806d00d6035e07e814080db01ac02b80bd057204547d8806b022a1b240d882b91f560bd4035811500ae0afc15c806d1f46036477e406d857201ac08a81011e8501ae02b80bd05720acc035806d029e04a40bd406d80ae02f415c806700d901ae02b80bd0572019c035806d80f2410a035c057017a0afc15c82b30d22053c035806d05ea3ad406b8e891d5639f475180d9806e19c406c40d78d223a0c06b8eed1e9210ac7a540d7a2da20e441d8915108a036409a406d817a40f47578f4f1e2200dc134916d2ca20362035c2b90566041412b83011f61015e15c82b3048a0afc03582b300ce3c7402b8e81022a3bfa02bc2b300d60afc0338f1d029e3c6c24382632ba6015c77881051dfd01ae159869100d601b40b38079001d01b6035864f05720acc348814f00d902e60828083028e0a42036c08103f2035c1a68391007901ae32782b300d602a4003803d069e090c021826101420f340d5406b8566019c0d18101047d019e03680b900d60acc364806703620d32033c06b057e0ae4159806d00b613d403c8f2320463b2c06e800500cd01e6159807882531a44094406b80d6031a05cc0b900b601ac263819b05620abc79e8f0f05d63c641258376833702e4035806d0906131c79092f3204213d40cd86910896075c051808305ea0fb205cc2bf00da0acc05c418f889e063a0d8c0090cce021a0d4ca230079057692c812681ef199c07b80f102b906264fd80f28003062400041a7ac060002022c0450001061e0c3800080bf017c000413f827e00020a6c14d000105160a28000822304440004185830a00020c0c181000105e60bc8000826f04dc000417382e60002092c1250001069622e8000816702cc00041a18606000205fc0bf0001046e08d80008207040c000419f862a00020cec2e90001))) (q (ReplayFast.packedGroup 6 0x23fc46b823101c6110c001814f27fe0bb47e587731fc604cc45380e90016020c019809f082e50943d780f302c607f2004d32f086e174c0d08009088612d490b82310136549c023400b800237ac48193850ba6004403b818302ea0b8c37c86d308c6071427940098526000a003c0070012005400584390002003c99f808a801f00340ac80170f5e22bc00781388017067448588b711fe235c90b800d0016008c22092cf282a003e00c8463010606b4018400b80020034012859b033a240446985d3034a1be400793ff0dba110404e84b50292010494880a1010606bc3f2817f079606b406083d707d6002a00ac0010012001c05b81db033a23fc00b933f03b10026003804b0002000c0a784f5003e4ffc00480150dba027200ac0010006053c1498fe31f9611340998773002a020c1e587ab06a603ca00ac00100060a4c7e587731bd6240c9c285d30022010c0ba818305c61b4c37c846301a200ba004c0010006053c14993ff09ae030c226802501d20024041801100763d5c08781151e363b1401580a900f619e2004c01f01160f2c04f804d01e605a43d78009002901360128343043e04bc0c886af00d1007e2cd800100060a4c6cd91f70f6a007c38d872102a2123c1ee87cb0646061a025c0030526001c05b81cf0ba60aac482892b0096013401ec001000613d48fb87b50df21c6c390803c809b012c2b297428097001c05b800309ea1b740ec40078002179c00385132aba012c90b81d902b2076a025c001032a21a201bc513000500ae054802b019600dc762402d88a200b2000c00100c90126234802c808f067c016404585c200b2020d33b005900fe8a6802c80730ec40164035868a00b2019c403005900a60b5802c804f12340164023ae6200b200dd2c10059006699a802c802f050c0164015ab8a00b2009c3bb00590046057802c801b10040164009875200b2002c4230059000e00280e9004a07c42da80030372002408f80470019002607481f10b6a000c0dc80250012041c0144009800200b4032811d01d6002404180af03ed000e000806510d2000400181a101d2113c012806506de0284020811d00960042006c003086e033c0668023040a0d0c013801b03c5000e0128001005a003404180af0006033c03281d110d2106c008806f216100462cd844f014201041b883170cc209941638012801b00140518326800b01bc02e400383a2001400380e9023e0474100800300aa027c037978901050016000800500660192002c1d1001a00fc0008065000a048a006c00100ca21a40e88201001a113c020400d83a2080400680110106027c0534011805a01bc0578043215500360e882010cc60cb407e809f08fe0442003c00100310016001844722dd00060068001000a01bc22384f50c25001602f8025005a000403780150146020c05787f1000e0f6407980fd011e0264096800500210056002800d000201bc223807309ea01343f8811d01a60054028866906e60a5407884430ae65cd40c94015800e05cc32e8014800b1fc40038107021a017c09582bf0071000602f802d002e00043f88005006a009411f80db015e197409e81730d92020c1398048806b1fc409580e5006a036a002c001002e1fc407886c30cba057c0538025000a05c409240178fe2005a000c045005a0094000805701e6013c09d8083015e42f401d802d015e1fc4003800d03f642641dd810280af00b43f8800d000e02c2027c7f1000e05fc012855d043e042c01cc039027a0052022c513001900063f8812d001a485c2898000801b00343f88093018e04c4022865d01e204da024c2cb038e0cd41138235015600dc308884301950116098830f008a00360248093018e1fc400680870d9204b401280290216094c16982870221012602487f10126031c00680f1004a069a006c093018e199432e800d0f99013604980c70fe2001c05a80870d8a101a024c1150051011e0298140807f01bc0a0403d891e0f743e586d30d22011a016c02d009d00c605d80a5006100b601e8065005a00fa01ec02d00924b5c01e807c80930124048402d809202440fd802c807b03fc093402d80920244056819d11fe00f400e8fc1005900c6018814f08c90126024804d02ee080405680530b0a181c47f925500b2235c02d881100c21be402b80de80c31ebc00e881280b7034c073816d01910166026817700920354100404d9022013402c80df00b6164c891886900ca001c04986a30002448202dc059019201240fa819502b201f202cc51300b1015e02b84f280b3016402481f501d201f4278817d06d9016637c804d0092164c289886900ca001c04985df0fb207d4074807d00b2161c1a8894f12a6234c92c892b0fea011c3b986910fa215cc27682a5096611f202cc7d90bbe024c22781f10966171c2e48059102e0ffc0bf829680b3253c4a988d312561334023844b0665015e2e38406809b13d443480650bbe024c02481f51c8a01f2024d8391022048401f806511e605744a7403fa4c660e401ec811015a014c030402d82de0322011c0e70046172428996d900e1008e28980e70a6e01c2006c7f1000f019402f8065001a1b4c01e80070cd20b140288023007e01241be802d2c520f2c0ad8dd900510126028919900c500fe028877d01e6087c1be8083015e0ee2011c049000e19a407882c50572) (q (ReplayFast.packedGroup 3 0x31401a8188801b0564005c001000a000c004800710d2485c0a78395046211049ff8165013a00d422680f3009203ba004c0370009001e62a80058002000c0038005011607cc0228436800b000c004819d121622dc01c8033000900260018001033a240c97385850012020c0038395003604cc01080e080130004003801100160024006803303e608c2005c003000e022c01f8027003a10da004c00300a60044009802c800f000400387b52552106a003c17700070004001800703e60822001c007000607ec117400380024cbc21b80091bd6241449581c10b36000c01e91f708861be496740038002002499784371bd6) (ReplayFast.packedGroup 1 0xc00088690009000e00181950009000e00480070016000c0148442800700240018001000a21a40a793ff001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41139 : (runProg 6 (evenMask 217) (s41139,get4 s41139 0) p41139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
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
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 39] [40] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h38 h64 h72 h78 h87 h91 h93 h102 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3189,(R Z7393 u16 16),(R u1 Z3 1)⟩,⟨(R Z826 u78 78),(R Z4344 u22 22),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u27 Z1578 27),Z5309,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R Z2457 u16 16),Z6450,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z162 u8 8),Z3500,(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z162 u8 8)⟩,⟨Z1028,Z4716,Z1028,Z1028⟩,⟨Z1847,(R Z5502 u22 22),Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6719,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3759,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u72 Z386 72)⟩,⟨(R u87 Z1193 87),Z5042,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2057,Z5859,Z2057,Z2057⟩,⟨Z2793,(R Z6925 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R Z588 u16 16),(R Z4124 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1349,(R Z5176 u78 78),Z1349,Z1349⟩,⟨(R u43 Z2246 43),Z6206,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2970 u60 60),(R (R Z7237 u64 64) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3261 u128 128),Z7430,(R u65 Z30 65)⟩,⟨Z921,Z4461,Z921,Z921⟩,⟨(R (R Z1647 u30 30) u64 64),Z5351,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2499 49),Z6518,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3557,(R Z7657 u30 30),(R u72 Z185 72)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z4920 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1879,Z5633,Z1879,Z1879⟩,⟨Z2660,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u72 Z404 72),Z3810,(R (R Z7839 u64 64) u128 128),(R u72 Z404 72)⟩,⟨(R u87 Z1229 87),(R Z5067 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5980,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2830,Z6978,Z2830,Z2830⟩⟩,⟨⟨Z610,(R Z4166 u78 78),Z610,Z610⟩,⟨(R u27 Z1384 27),Z5201,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2300 45),(R Z6264 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2991,(R (R Z7292 u64 64) u128 128),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,Z7474,(R u65 Z63 65)⟩,⟨(R Z986 u91 91),Z4576,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5408,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6574 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R Z7688 u30 30),(R u65 Z239 65)⟩,⟨Z1132,Z4947,Z1132,Z1132⟩,⟨(R u38 Z1950 38),Z5757,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2694 49),Z6819,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z475,Z3874,Z475,Z475⟩,⟨Z1254,(R (R Z5092 u22 22) u78 78),Z1254,Z1254⟩,⟨Z2202,Z6044,Z2202,Z2202⟩,⟨(R Z2861 u64 64),(R (R Z7036 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4214,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1453,Z5238,Z1453,Z1453⟩,⟨(R u109 Z2322 109),Z6318,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3087 124),(R Z7333 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R (R Z7530 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1004,Z4672,Z1004,Z1004⟩,⟨(R Z1782 u102 102),(R Z5468 u22 22),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2551 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3707,(R (R Z7747 u64 64) u128 128),(R u72 Z331 72)⟩,⟨(R u87 Z1176 87),Z4989,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2021,Z5785,Z2021,Z2021⟩,⟨Z2764,Z6869,Z2764,Z2764⟩⟩,⟨⟨(R Z511 u78 78),Z4054,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1323,(R Z5148 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2227 107),Z6130,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2893,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z755,(R Z4254 u22 22),Z755,Z755⟩,⟨(R u93 Z1515 93),Z5281,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z6366 u30 30),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R u109 Z3137 109),(R (R Z7362 u16 16) u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3207 u128 128),Z7399,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4352 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z5318 u22 22),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨Z2476,Z6466,Z2476,Z2476⟩⟩,⟨⟨(R Z167 u8 8),Z3517,Z7625,(R Z167 u8 8)⟩,⟨Z1033,Z4732,Z1033,Z1033⟩,⟨Z1856,Z5610,Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z6733,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3763,(R (R Z7817 u64 64) u128 128),(R u72 Z391 72)⟩,⟨(R u87 Z1197 87),Z5047,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2066,Z5868,Z2066,Z2066⟩,⟨(R Z2810 u23 23),Z6939,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z593,(R (R Z4132 u22 22) u78 78),Z593,Z593⟩,⟨Z1353,(R Z5181 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2269 107),Z6226,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2976 124),Z7249,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨Z35,Z3319,(R (R Z7443 u64 64) u128 128),Z35⟩,⟨Z926,Z4556,Z926,Z926⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5377,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,(R (R Z7672 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),Z4927,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1885,Z5639,Z1885,Z1885⟩,⟨(R u124 Z2665 124),(R Z6784 u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R (R Z7845 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R Z5072 u78 78),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5992,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2834,(R (R Z7000 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z615,(R Z4174 u78 78),Z615,Z615⟩,⟨(R u27 Z1414 27),Z5206,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2309 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3011 43),(R Z7297 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,(R (R Z7487 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z992,Z4588,Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5414,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6590 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u38 Z265 38),Z3654,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u38 Z265 38)⟩,⟨Z1137,(R Z4953 u22 22),Z1137,Z1137⟩,⟨(R u38 Z1959 38),Z5769,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u113 Z2714 113),Z6824,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z488,Z3879,Z488,Z488⟩,⟨Z1290,(R (R Z5097 u22 22) u78 78),Z1290,Z1290⟩,⟨Z2206,Z6076,Z2206,Z2206⟩,⟨Z2867,Z7068,Z2867,Z2867⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4230,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u124 Z1458 124),Z5243,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2326 109),Z6332,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3098 124),(R Z7339 u16 16),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,Z7552,(R u65 Z125 65)⟩,⟨Z1008,Z4680,Z1008,Z1008⟩,⟨(R u43 Z1793 43),(R Z5477 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2555 113),Z6682,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z3713,(R (R Z7762 u64 64) u128 128),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u87 Z1180 87),Z5015,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2041,Z5803,Z2041,Z2041⟩,⟨Z2775,(R (R Z6880 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4082,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1336,(R Z5153 u78 78),Z1336,Z1336⟩,⟨(R u107 Z2232 107),Z6138,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R Z7174 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z775,Z4276,Z775,Z775⟩,⟨(R u93 Z1546 93),Z5293,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2361 109),Z6384,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3145 109),(R (R Z7366 u16 16) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,Z7406,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4368 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1607 87),(R Z5323 u22 22),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2485 u128 128),(R (R Z6490 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z175,Z3524,(R (R Z7642 u64 64) u128 128),Z175⟩,⟨Z1038,(R Z4908 u78 78),Z1038,Z1038⟩,⟨Z1863,Z5615,Z1863,Z1863⟩,⟨Z2628,(R (R Z6763 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z395 72),Z3769,(R (R Z7826 u64 64) u128 128),(R u72 Z395 72)⟩,⟨Z1219,Z5053,Z1219,Z1219⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨Z2819,Z6943,Z2819,Z2819⟩⟩,⟨⟨Z599,(R Z4140 u78 78),Z599,Z599⟩,⟨Z1357,(R Z5186 u78 78),Z1357,Z1357⟩,⟨(R u107 Z2273 107),(R Z6236 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2983 124),(R Z7263 u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R (R Z7452 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z932,Z4568,Z932,Z932⟩,⟨Z1668,Z5385,Z1668,Z1668⟩,⟨(R u113 Z2511 113),Z6550,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3615,(R (R Z7677 u64 64) u128 128),(R u1 Z213 1)⟩,⟨Z1124,Z4932,Z1124,Z1124⟩,⟨Z1889,Z5645,Z1889,Z1889⟩,⟨(R u124 Z2671 124),(R (R Z6792 u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z455,Z3842,(R (R Z7851 u64 64) u128 128),Z455⟩,⟨(R u87 (R u72 Z1237 72) 87),(R Z5079 u78 78),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨Z2176,Z6012,Z2176,Z2176⟩,⟨Z2844,(R Z7006 u30 30),Z2844,Z2844⟩⟩,⟨⟨(R u45 Z622 45),(R Z4183 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u27 Z1419 27),(R Z5213 u22 22),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2313 109),Z6300,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z7304 u16 16),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3403,Z7502,(R u65 Z71 65)⟩,⟨Z996,Z4608,Z996,Z996⟩,⟨Z1745,(R Z5437 u22 22),Z1745,Z1745⟩,⟨(R u49 Z2527 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3671,(R (R Z7726 u64 64) u128 128),(R (R Z298 u78 78) u102 102)⟩,⟨Z1141,(R Z4962 u22 22),Z1141,Z1141⟩,⟨(R u38 Z1966 38),Z5774,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2731,(R Z6839 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z500,Z3883,Z500,Z500⟩,⟨Z1309,(R Z5117 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2216 43),(R (R Z6100 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2878,(R Z7086 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z724,Z4237,Z724,Z724⟩,⟨(R u93 Z1494 93),Z5270,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6342,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3102 124),(R Z7347 u16 16),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,(R (R Z7566 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1018,Z4692,Z1018,Z1018⟩,⟨(R u107 Z1818 107),(R Z5490 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z6694,Z2575,Z2575⟩⟩,⟨⟨(R u87 Z345 87),Z3719,(R Z7776 u30 30),(R u87 Z345 87)⟩,⟨(R u87 Z1185 87),Z5020,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2047,Z5810,Z2047,Z2047⟩,⟨(R Z2783 u102 102),Z6889,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u107 Z551 107),Z4102,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1341,(R Z5159 u78 78),Z1341,Z1341⟩,⟨(R u107 Z2237 107),(R Z6172 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z810,Z4308,Z810,Z810⟩,⟨(R u93 Z1552 93),Z5298,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6400 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3158,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3236 u64 64),Z7424,(R u65 Z26 65)⟩,⟨(R Z906 u22 22),Z4444,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u87 Z1618 87),Z5346,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2492 49),Z6502,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3547,(R (R Z7651 u64 64) u128 128),(R u72 Z180 72)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z4915 u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1870,Z5621,Z1870,Z1870⟩,⟨Z2651,(R Z6769 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u72 Z399 72),Z3794,Z7833,(R u72 Z399 72)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z5060 u78 78),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R u72 Z2093 72),Z5970,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u87 Z2823 87),Z6955,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z605,(R Z4152 u78 78),Z605,Z605⟩,⟨(R u27 Z1365 27),(R Z5193 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2277 107),(R Z6250 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z2987 124),(R (R Z7282 u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R (R Z7467 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R Z959 u23 23),Z4572,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1675 u128 128),Z5399,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,Z7682,(R u65 Z227 65)⟩,⟨Z1128,(R Z4937 u22 22),Z1128,Z1128⟩,⟨(R u109 Z1930 109),Z5652,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2677,Z6801,Z2677,Z2677⟩⟩,⟨⟨Z466,Z3861,Z466,Z466⟩,⟨(R u72 Z1243 72),(R Z5084 u78 78),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2198,(R (R Z6028 u64 64) u128 128),Z2198,Z2198⟩,⟨Z2852,(R (R Z7026 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z633 45),(R Z4194 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1427,(R Z5218 u22 22),Z1427,Z1427⟩,⟨(R u109 Z2317 109),Z6310,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3037 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,Z7508,(R u1 Z91 1)⟩,⟨Z1000,Z4652,Z1000,Z1000⟩,⟨(R Z1778 u102 102),(R Z5442 u22 22),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2531 49),Z6648,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3682,(R Z7734 u30 30),(R (R Z323 u8 8) u23 23)⟩,⟨Z1145,Z4982,Z1145,Z1145⟩,⟨Z2006,Z5779,Z2006,Z2006⟩,⟨(R u38 Z2748 38),(R Z6850 u30 30),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R Z507 u78 78),(R Z3902 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1316,(R Z5122 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2223 43),Z6112,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2889,Z7112,Z2889,Z2889⟩⟩,⟨⟨(R Z749 u16 16),Z4246,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1499 93),Z5275,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6356,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R u45 Z3108 45),(R Z7356 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z150,Z3491,(R (R Z7577 u64 64) u128 128),Z150⟩,⟨Z1024,Z4704,Z1024,Z1024⟩,⟨Z1833,(R Z5497 u22 22),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3735,(R Z7784 u30 30),(R u72 Z382 72)⟩,⟨(R u87 Z1189 87),Z5028,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u38 Z2051 38),Z5853,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2787,Z6910,Z2787,Z2787⟩⟩,⟨⟨Z579,Z4116,Z579,Z579⟩,⟨Z1345,(R Z5164 u78 78),Z1345,Z1345⟩,⟨(R u107 Z2241 107),Z6190,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2963,(R (R Z7201 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u72 Z820 72),(R Z4329 u22 22),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1560,Z5303,Z1560,Z1560⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6436,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7388 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3202,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4346 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u27 Z1579 27),Z5312,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6456,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z163 u8 8),Z3501,Z7612,(R Z163 u8 8)⟩,⟨Z1029,Z4718,Z1029,Z1029⟩,⟨Z1849,(R Z5504 u22 22),Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6724,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z387 72),Z3760,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u72 Z387 72)⟩,⟨(R u87 Z1194 87),Z5043,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u38 Z2060 38),Z5862,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2795,(R Z6926 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R Z590 u16 16),(R Z4126 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1350,(R Z5177 u78 78),Z1350,Z1350⟩,⟨(R u43 Z2247 43),Z6214,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2972 u60 60),(R Z7239 u30 30),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3262 u128 128),Z7431,(R u65 Z31 65)⟩,⟨Z922,Z4463,Z922,Z922⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5373,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2502 49),Z6522,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3559,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u72 Z186 72)⟩,⟨(R u87 Z1071 87),Z4921,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1880,Z5636,Z1880,Z1880⟩,⟨Z2661,Z6779,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z405 72),Z3818,(R (R Z7841 u64 64) u128 128),(R u72 Z405 72)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R Z5068 u78 78),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5984,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2831 87),Z6979,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z612,(R Z4168 u78 78),Z612,Z612⟩,⟨(R u27 Z1385 27),Z5202,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2301 45),(R Z6276 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2992,(R Z7293 u16 16),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,Z7476,(R u65 Z64 65)⟩,⟨Z989,Z4582,Z989,Z989⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5410,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6578 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z244,Z3642,(R (R Z7696 u64 64) u128 128),Z244⟩,⟨Z1133,Z4948,Z1133,Z1133⟩,⟨(R u38 Z1953 38),Z5759,(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u113 Z2708 113),(R Z6820 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,Z3875,Z477,Z477⟩,⟨(R Z1279 u29 29),(R (R Z5093 u22 22) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2203,Z6052,Z2203,Z2203⟩,⟨(R Z2864 u64 64),(R Z7053 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4216,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1454 124),Z5240,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2323 109),Z6322,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3092 124),(R (R Z7334 u16 16) u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,(R Z7533 u30 30),(R u65 Z116 65)⟩,⟨Z1005,Z4674,Z1005,Z1005⟩,⟨Z1784,(R Z5469 u22 22),Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3708,(R (R Z7753 u64 64) u128 128),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u87 Z1177 87),Z4990,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2025,Z5788,Z2025,Z2025⟩,⟨Z2769,(R (R Z6873 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,⟨Z1327,(R Z5150 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2228 107),Z6132,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),Z7155,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z772,(R Z4256 u22 22),Z772,Z772⟩,⟨(R u93 Z1516 93),Z5283,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2339 45),(R Z6368 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3139 109),(R (R Z7363 u16 16) u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3208 u128 128),Z7401,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4356 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1601 93),(R Z5320 u22 22),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2482 u128 128),Z6468,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u72 Z172 72),Z3519,(R (R Z7632 u64 64) u128 128),(R u72 Z172 72)⟩,⟨Z1035,(R Z4904 u78 78),Z1035,Z1035⟩,⟨Z1858,Z5611,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6734,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3764,Z7818,(R u72 Z392 72)⟩,⟨(R u87 Z1198 87),Z5049,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2080,Z5871,Z2080,Z2080⟩,⟨Z2815,Z6940,Z2815,Z2815⟩⟩,⟨⟨Z594,(R Z4137 u78 78),Z594,Z594⟩,⟨Z1354,(R Z5182 u78 78),Z1354,Z1354⟩,⟨(R u107 Z2270 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2978,(R (R Z7256 u64 64) u128 128),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3321,(R Z7444 u30 30),(R u1 Z36 1)⟩,⟨Z927,Z4562,Z927,Z927⟩,⟨Z1654,Z5378,Z1654,Z1654⟩,⟨(R u113 Z2508 113),(R Z6534 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3578,Z7673,(R u1 Z200 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4928,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1886,Z5641,Z1886,Z1886⟩,⟨Z2666,Z6786,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z437 65),Z3829,(R (R Z7847 u64 64) u128 128),(R u65 Z437 65)⟩,⟨(R u87 Z1234 87),(R (R Z5073 u22 22) u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5994 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,(R Z7002 u30 30),Z2840,Z2840⟩⟩,⟨⟨Z616,(R Z4176 u78 78),Z616,Z616⟩,⟨(R u27 Z1415 27),Z5207,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2310 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R Z7300 u16 16),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R (R Z7488 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z993,Z4596,Z993,Z993⟩,⟨Z1731,Z5417,Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z6594 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3656,(R (R Z7711 u64 64) u128 128),(R (R Z268 u8 8) u22 22)⟩,⟨Z1138,(R Z4956 u22 22),Z1138,Z1138⟩,⟨(R u38 Z1962 38),Z5770,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u113 Z2718 113),Z6826,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z489,Z3880,Z489,Z489⟩,⟨(R u93 Z1299 93),(R (R Z5098 u22 22) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2212 43),Z6084,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2869,Z7075,Z2869,Z2869⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4232,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u124 Z1459 124),Z5245,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2327 109),Z6334,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7340 u16 16),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,(R (R Z7560 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1009,Z4686,Z1009,Z1009⟩,⟨(R u43 Z1802 43),(R Z5479 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2556 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3715,(R (R Z7765 u64 64) u128 128),(R u87 Z340 87)⟩,⟨(R u87 Z1181 87),Z5016,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2043,Z5805,Z2043,Z2043⟩,⟨Z2778,(R (R Z6883 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u107 Z542 107),Z4084,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1337,(R Z5155 u78 78),Z1337,Z1337⟩,⟨(R u107 Z2233 107),Z6140,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R Z7177 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z776,Z4288,Z776,Z776⟩,⟨(R u93 Z1547 93),Z5294,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6386,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3232 u64 64),(R (R Z7410 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z883,Z4430,Z883,Z883⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z5325 u22 22),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R Z2486 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z176,Z3525,(R Z7643 u30 30),Z176⟩,⟨Z1040,(R Z4911 u78 78),Z1040,Z1040⟩,⟨Z1864,Z5616,Z1864,Z1864⟩,⟨Z2640,(R Z6764 u16 16),Z2640,Z2640⟩⟩,⟨⟨(R u72 Z396 72),Z3773,(R (R Z7829 u64 64) u128 128),(R u72 Z396 72)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z5056,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u72 Z2084 72),Z5962,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u87 Z2820 87),Z6947,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z602,(R Z4149 u78 78),Z602,Z602⟩,⟨Z1359,(R Z5188 u78 78),Z1359,Z1359⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6240 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2984 124),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,(R Z7456 u30 30),(R u1 Z40 1)⟩,⟨Z933,Z4569,Z933,Z933⟩,⟨Z1672,Z5386,Z1672,Z1672⟩,⟨(R u113 Z2512 113),Z6554,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,Z7678,(R u65 Z221 65)⟩,⟨Z1125,Z4933,Z1125,Z1125⟩,⟨Z1890,Z5646,Z1890,Z1890⟩,⟨(R u124 Z2672 124),Z6793,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z459,Z3845,(R (R Z7852 u64 64) u128 128),Z459⟩,⟨(R u72 Z1239 72),(R Z5081 u78 78),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2177,Z6014,Z2177,Z2177⟩,⟨Z2846,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u45 Z625 45),(R Z4184 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u27 Z1421 27),(R Z5215 u22 22),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2314 109),Z6302,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨Z87,Z3415,(R Z7503 u30 30),Z87⟩,⟨Z997,Z4616,Z997,Z997⟩,⟨Z1755,(R Z5438 u22 22),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3672,(R (R Z7729 u64 64) u128 128),Z300⟩,⟨Z1142,(R Z4964 u22 22),Z1142,Z1142⟩,⟨(R u38 Z1967 38),Z5775,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2734,Z6843,Z2734,Z2734⟩⟩,⟨⟨Z501,Z3884,Z501,Z501⟩,⟨Z1310,(R Z5118 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2217 43),Z6102,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2879,Z7088,Z2879,Z2879⟩⟩,⟨⟨(R Z746 u16 16),Z4238,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1495 93),Z5271,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z6346 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3467,Z7571,Z139⟩,⟨Z1019,Z4694,Z1019,Z1019⟩,⟨(R u107 Z1819 107),(R Z5492 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3721,(R Z7777 u30 30),(R u87 Z346 87)⟩,⟨(R u87 Z1186 87),Z5023,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2048,Z5838,Z2048,Z2048⟩,⟨(R Z2784 u102 102),(R Z6892 u30 30),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u107 Z556 107),Z4104,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1342,(R Z5160 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2238 107),Z6174,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R Z7193 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z811 72),Z4312,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u93 Z1554 93),Z5299,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6404,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3163,(R Z7383 u16 16),Z3163,Z3163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3237,(R Z7425 u30 30),(R u65 Z27 65)⟩,⟨Z907,Z4450,Z907,Z907⟩,⟨Z1625,Z5347,Z1625,Z1625⟩,⟨(R u49 Z2495 49),Z6506,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3550,(R Z7653 u30 30),Z181⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z4916 u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1875,Z5623,Z1875,Z1875⟩,⟨(R Z2653 u60 60),(R (R Z6770 u16 16) u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u72 Z400 72),Z3795,Z7834,(R u72 Z400 72)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5063 u78 78),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u72 Z2094 72),Z5972,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2827,Z6975,Z2827,Z2827⟩⟩,⟨⟨Z606,(R Z4154 u78 78),Z606,Z606⟩,⟨(R u27 Z1367 27),Z5195,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6252 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z2988 124),(R (R Z7286 u64 64) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,Z7468,(R u1 Z44 1)⟩,⟨(R u87 Z968 87),Z4573,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1676 u128 128),Z5401,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2516 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3633,(R (R Z7684 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1129,Z4939,Z1129,Z1129⟩,⟨(R u109 Z1931 109),Z5754,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R (R Z6805 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨(R u72 Z1244 72),(R Z5086 u78 78),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2199,Z6032,Z2199,Z2199⟩,⟨Z2853,(R (R Z7030 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u109 Z657 109),(R Z4196 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1430,(R Z5220 u22 22),Z1430,Z1430⟩,⟨(R u109 Z2319 109),Z6312,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3042 107),(R Z7325 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3436,(R (R Z7511 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1001,Z4656,Z1001,Z1001⟩,⟨(R Z1779 u102 102),(R Z5464 u22 22),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2532 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3683,(R Z7736 u30 30),(R u72 Z328 72)⟩,⟨Z1146,Z4985,Z1146,Z1146⟩,⟨Z2017,Z5781,Z2017,Z2017⟩,⟨(R u38 Z2751 38),(R Z6851 u30 30),(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨(R Z508 u78 78),Z3906,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1317,(R Z5123 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2224 43),Z6116,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2890 u128 128),Z7113,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z751,Z4248,Z751,Z751⟩,⟨(R u93 Z1503 93),Z5276,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2335 45),Z6358,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3117 45),(R Z7357 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z151,Z3495,(R (R Z7587 u64 64) u128 128),Z151⟩,⟨Z1025,Z4706,Z1025,Z1025⟩,⟨Z1837,(R Z5498 u22 22),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6713,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3737,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u72 Z383 72)⟩,⟨(R u87 Z1190 87),Z5036,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u38 Z2052 38),Z5855,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2789,(R (R Z6916 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z585,Z4118,Z585,Z585⟩,⟨Z1346,(R Z5172 u78 78),Z1346,Z1346⟩,⟨Z2242,Z6194,Z2242,Z2242⟩,⟨Z2964,(R (R Z7226 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u72 Z821 72),(R Z4330 u22 22),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1563,Z5305,Z1563,Z1563⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6440,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7389 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3205 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4348 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1582,(R Z5314 u22 22),Z1582,Z1582⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6458 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z164 u8 8),Z3505,Z7613,(R Z164 u8 8)⟩,⟨Z1030,Z4720,Z1030,Z1030⟩,⟨Z1850,(R Z5505 u22 22),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6726,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z388 72),Z3761,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u72 Z388 72)⟩,⟨(R u87 Z1195 87),Z5045,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u38 Z2061 38),Z5864,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2801,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z591 u16 16),(R Z4128 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1351,(R Z5178 u78 78),Z1351,Z1351⟩,⟨(R u43 Z2249 43),Z6218,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2973 124),(R (R Z7247 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,(R (R Z7433 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z923,Z4468,Z923,Z923⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5375,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),Z6526,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z187,Z3560,Z7667,Z187⟩,⟨(R u87 Z1072 87),(R Z4922 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1882,Z5637,Z1882,Z1882⟩,⟨(R u124 Z2662 124),Z6781,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3825,(R (R Z7842 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R u87 Z1231 87),(R Z5069 u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5986,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2832 87),(R (R Z6981 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z613,(R Z4170 u78 78),Z613,Z613⟩,⟨(R u27 Z1386 27),Z5203,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2307 45),(R Z6284 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2997,(R Z7295 u16 16),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R (R Z7478 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z990,Z4584,Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5411,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6582 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3652,(R Z7700 u30 30),Z247⟩,⟨Z1134,Z4950,Z1134,Z1134⟩,⟨(R u38 Z1955 38),Z5760,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u113 Z2712 113),Z6822,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨(R u93 Z1286 93),(R (R Z5095 u22 22) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2204,Z6056,Z2204,Z2204⟩,⟨(R Z2865 u64 64),(R Z7065 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4220,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u124 Z1455 124),Z5241,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2324 109),Z6326,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3093 124),(R Z7337 u16 16),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R Z7534 u30 30),(R u65 Z117 65)⟩,⟨Z1006,Z4676,Z1006,Z1006⟩,⟨(R u43 Z1789 43),(R Z5471 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z3710,Z7755,(R u87 (R u72 Z334 72) 87)⟩,⟨(R u87 Z1178 87),Z5012,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2032,Z5797,Z2032,Z2032⟩,⟨Z2771,Z6876,Z2771,Z2771⟩⟩,⟨⟨(R u43 Z519 43),(R Z4064 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1334,(R Z5151 u78 78),Z1334,Z1334⟩,⟨(R u107 Z2229 107),(R Z6134 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2904 49),Z7164,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z773,Z4264,Z773,Z773⟩,⟨(R u93 Z1517 93),Z5284,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2356 109),Z6372,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7364 u16 16) u30 30),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3209,(R Z7402 u30 30),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4362 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1602 93),(R Z5321 u22 22),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2483,Z6476,Z2483,Z2483⟩⟩,⟨⟨(R u72 Z173 72),Z3521,(R Z7634 u30 30),(R u72 Z173 72)⟩,⟨Z1036,(R Z4905 u78 78),Z1036,Z1036⟩,⟨Z1859,Z5612,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z6739 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z393 72),Z3765,Z7819,(R u72 Z393 72)⟩,⟨(R u87 Z1199 87),Z5050,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2081,Z5956,Z2081,Z2081⟩,⟨(R u87 Z2817 87),Z6941,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z596,(R Z4138 u78 78),Z596,Z596⟩,⟨Z1355,(R Z5183 u78 78),Z1355,Z1355⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6232 u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2979,(R Z7259 u30 30),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3322,Z7447,(R u1 Z37 1)⟩,⟨Z930,Z4564,Z930,Z930⟩,⟨Z1657,Z5380,Z1657,Z1657⟩,⟨(R u113 Z2509 113),Z6538,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3613,Z7674,(R u1 Z206 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4930,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1887,Z5642,Z1887,Z1887⟩,⟨(R u124 Z2668 124),Z6788,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R (R Z7848 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R Z5075 u78 78),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨Z2155,Z6002,Z2155,Z2155⟩,⟨Z2841,(R Z7003 u30 30),Z2841,Z2841⟩⟩,⟨⟨Z617,(R Z4181 u78 78),Z617,Z617⟩,⟨(R u27 Z1416 27),(R Z5209 u22 22),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2311 45),Z6294,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3016 43),(R Z7301 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,Z7489,(R u65 Z69 65)⟩,⟨Z994,Z4600,Z994,Z994⟩,⟨(R u38 Z1742 38),(R Z5433 u22 22),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2525 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3658,(R (R Z7717 u64 64) u128 128),(R u72 Z276 72)⟩,⟨Z1139,(R Z4960 u22 22),Z1139,Z1139⟩,⟨(R u38 Z1964 38),Z5772,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u113 Z2719 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,⟨(R Z1304 u91 91),(R (R Z5100 u22 22) u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2213 43),Z6092,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2870,Z7076,Z2870,Z2870⟩⟩,⟨⟨(R Z696 u30 30),Z4234,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1460 u91 91),Z5246,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2328 109),Z6338,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7342 u16 16) u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,(R (R Z7563 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1016,Z4688,Z1016,Z1016⟩,⟨Z1807,(R Z5480 u22 22),Z1807,Z1807⟩,⟨(R u113 Z2557 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3716,(R (R Z7768 u64 64) u128 128),(R u87 Z342 87)⟩,⟨(R u87 Z1182 87),Z5017,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2044,Z5806,Z2044,Z2044⟩,⟨(R Z2781 u102 102),Z6886,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u107 Z545 107),Z4088,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1338,(R Z5156 u78 78),Z1338,Z1338⟩,⟨(R u107 Z2234 107),Z6152,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),(R Z7178 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z808 72),Z4296,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u93 Z1549 93),Z5296,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6394,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3234 u64 64),Z7417,(R u65 Z24 65)⟩,⟨(R Z904 u22 22),Z4432,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z5326 u22 22),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2490 49),Z6494,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3545,Z7646,(R u72 Z178 72)⟩,⟨Z1041,(R Z4912 u78 78),Z1041,Z1041⟩,⟨Z1866,Z5619,Z1866,Z1866⟩,⟨Z2647,(R Z6765 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u72 Z397 72),Z3774,(R (R Z7831 u64 64) u128 128),(R u72 Z397 72)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5057 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u72 Z2085 72),(R Z5966 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2821,(R Z6950 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z603,(R Z4150 u78 78),Z603,Z603⟩,⟨(R u27 Z1361 27),(R Z5189 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2275 107),(R Z6244 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z2985 124),(R (R Z7271 u64 64) u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,(R Z7459 u30 30),(R u1 Z41 1)⟩,⟨Z934,Z4570,Z934,Z934⟩,⟨(R Z1673 u128 128),Z5389,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2513 113),Z6558,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3618,Z7679,(R u65 Z225 65)⟩,⟨Z1126,Z4935,Z1126,Z1126⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5648,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2673,Z6794,Z2673,Z2673⟩⟩,⟨⟨Z460,Z3847,Z460,Z460⟩,⟨Z1240,(R Z5082 u78 78),Z1240,Z1240⟩,⟨Z2178,Z6018,Z2178,Z2178⟩,⟨Z2847,Z7016,Z2847,Z2847⟩⟩,⟨⟨(R u45 Z627 45),(R Z4186 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1424,(R Z5216 u22 22),Z1424,Z1424⟩,⟨(R u109 Z2315 109),Z6304,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7314 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3432,Z7506,Z88⟩,⟨Z998,Z4618,Z998,Z998⟩,⟨Z1771,(R Z5439 u22 22),Z1771,Z1771⟩,⟨(R u49 Z2529 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z318,Z3675,(R (R Z7731 u64 64) u128 128),Z318⟩,⟨Z1143,(R Z4965 u22 22),Z1143,Z1143⟩,⟨(R u38 Z1969 38),Z5777,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u38 Z2742 38),(R (R Z6847 u64 64) u128 128),(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,⟨Z1311,(R Z5120 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2221 43),(R Z6108 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2885,(R Z7109 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R Z747 u16 16),Z4239,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1497 93),Z5272,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7353 u16 16) u30 30),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3488,Z7572,Z141⟩,⟨Z1022,Z4696,Z1022,Z1022⟩,⟨(R u107 Z1827 107),(R Z5494 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),Z6702,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3722,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u72 Z380 72)⟩,⟨(R u87 Z1187 87),Z5025,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2049,Z5839,Z2049,Z2049⟩,⟨(R Z2785 u102 102),Z6898,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z559 u91 91),Z4108,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1343,(R Z5161 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2239 107),Z6178,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2952,Z7195,Z2952,Z2952⟩⟩,⟨⟨(R u72 Z812 72),(R Z4318 u22 22),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1556,Z5301,Z1556,Z1556⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6424,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3179 u64 64),(R Z7386 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3258 u128 128),Z7428,(R u65 Z28 65)⟩,⟨(R Z908 u22 22),Z4452,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1630,Z5348,Z1630,Z1630⟩,⟨(R u49 Z2496 49),Z6509,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z182,Z3553,(R Z7654 u30 30),Z182⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4917 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1876,Z5624,Z1876,Z1876⟩,⟨(R Z2654 u60 60),(R Z6774 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u72 Z402 72),Z3799,(R (R Z7836 u64 64) u128 128),(R u72 Z402 72)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5064 u78 78),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u72 Z2095 72),Z5974,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u87 Z2828 87),Z6976,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z608,(R Z4156 u78 78),Z608,Z608⟩,⟨(R u27 Z1371 27),Z5198,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2298 45),(R Z6256 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2989,(R (R Z7289 u64 64) u128 128),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,Z7471,(R u1 Z45 1)⟩,⟨(R u87 Z969 87),Z4574,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1677 u128 128),Z5403,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2517 113),(R Z6570 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R (R Z7686 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1130,Z4942,Z1130,Z1130⟩,⟨(R u109 Z1936 109),Z5755,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),Z6806,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨(R u72 Z1246 72),(R Z5087 u78 78),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2200,Z6036,Z2200,Z2200⟩,⟨Z2856,Z7031,Z2856,Z2856⟩⟩,⟨⟨(R u109 Z659 109),Z4202,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1450,(R Z5221 u22 22),Z1450,Z1450⟩,⟨(R u109 Z2320 109),(R Z6314 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3080 124),(R Z7326 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,(R Z7522 u30 30),(R u1 Z100 1)⟩,⟨Z1002,Z4660,Z1002,Z1002⟩,⟨(R Z1780 u102 102),(R Z5466 u22 22),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2549 113),Z6658,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3684,(R Z7739 u30 30),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1147,Z4986,Z1147,Z1147⟩,⟨Z2018,Z5782,Z2018,Z2018⟩,⟨(R Z2756 u22 22),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z509,(R Z4050 u78 78),Z509,Z509⟩,⟨Z1321,(R Z5125 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2225 43),Z6124,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2891 u128 128),(R Z7139 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z752,Z4250,Z752,Z752⟩,⟨(R u93 Z1513 93),Z5279,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2336 45),Z6362,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 Z3119 45),(R Z7358 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z156,Z3496,(R (R Z7596 u64 64) u128 128),Z156⟩,⟨Z1026,Z4708,Z1026,Z1026⟩,⟨Z1840,(R Z5499 u22 22),Z1840,Z1840⟩,⟨(R u49 Z2591 49),Z6716,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z384 72),Z3756,(R Z7788 u30 30),(R u72 Z384 72)⟩,⟨(R u87 Z1191 87),Z5040,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2054,Z5856,Z2054,Z2054⟩,⟨Z2790,(R Z6917 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R Z586 u16 16),Z4120,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1347,(R Z5173 u78 78),Z1347,Z1347⟩,⟨(R u43 Z2243 43),(R Z6198 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2965,(R Z7229 u30 30),Z2965,Z2965⟩⟩,⟨⟨Z822,(R Z4331 u22 22),Z822,Z822⟩,⟨(R Z1571 u78 78),Z5306,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨Z2435,(R (R Z6446 u64 64) u128 128),Z2435,Z2435⟩,⟨(R Z3183 u30 30),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3206 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4350 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u27 Z1591 27),(R Z5317 u22 22),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6460 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z166 u8 8),Z3506,(R (R Z7617 u64 64) u128 128),(R Z166 u8 8)⟩,⟨Z1031,Z4730,Z1031,Z1031⟩,⟨Z1853,(R Z5508 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6728,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z390 72),Z3762,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u72 Z390 72)⟩,⟨(R u87 Z1196 87),Z5046,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u38 Z2063 38),Z5865,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2804,Z6932,Z2804,Z2804⟩⟩,⟨⟨Z592,(R (R Z4130 u22 22) u78 78),Z592,Z592⟩,⟨Z1352,(R Z5179 u78 78),Z1352,Z1352⟩,⟨(R u43 Z2251 43),Z6222,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2975 124),(R Z7248 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z7435 u30 30),(R u65 Z34 65)⟩,⟨Z924,Z4554,Z924,Z924⟩,⟨(R (R Z1650 u16 16) u64 64),Z5376,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z191,Z3572,Z7668,Z191⟩,⟨(R u93 Z1076 93),Z4924,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1884,Z5638,Z1884,Z1884⟩,⟨(R u124 Z2663 124),Z6783,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z429,Z3826,Z7843,Z429⟩,⟨(R u87 Z1232 87),(R Z5071 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5990,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2833 87),(R (R Z6991 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z614,(R Z4172 u78 78),Z614,Z614⟩,⟨Z1413,Z5204,Z1413,Z1413⟩,⟨(R u45 Z2308 45),(R Z6288 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2999,(R Z7296 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R (R Z7482 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z991,Z4586,Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5413,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R Z6586 u30 30),Z2522,Z2522⟩⟩,⟨⟨(R u38 Z256 38),Z3653,(R Z7703 u30 30),(R u38 Z256 38)⟩,⟨Z1136,Z4951,Z1136,Z1136⟩,⟨(R u38 Z1956 38),Z5768,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u113 Z2713 113),Z6823,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z484,Z3878,Z484,Z484⟩,⟨(R u93 Z1287 93),(R (R Z5096 u22 22) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,(R Z6066 u30 30),Z2205,Z2205⟩,⟨(R Z2866 u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4228,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u124 Z1457 124),Z5242,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2325 109),Z6330,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3094 124),(R Z7338 u16 16),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1007,Z4678,Z1007,Z1007⟩,⟨(R u43 Z1792 43),(R Z5472 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2554 113),Z6678,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z335 72),Z3712,(R (R Z7758 u64 64) u128 128),(R u72 Z335 72)⟩,⟨(R u87 Z1179 87),Z5014,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2038,Z5798,Z2038,Z2038⟩,⟨Z2773,(R (R Z6877 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4071,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1335,(R Z5152 u78 78),Z1335,Z1335⟩,⟨(R u107 Z2230 107),(R Z6136 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2921 113),(R Z7173 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z774,Z4274,Z774,Z774⟩,⟨(R u93 Z1518 93),Z5292,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2358 109),Z6374,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3143 109),(R (R Z7365 u16 16) u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3210 u128 128),Z7405,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4364 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1606 87),(R Z5322 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2484 u128 128),Z6484,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u72 Z174 72),Z3522,Z7637,(R u72 Z174 72)⟩,⟨Z1037,(R (R Z4906 u22 22) u78 78),Z1037,Z1037⟩,⟨Z1862,Z5613,Z1862,Z1862⟩,⟨Z2626,Z6745,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z394 72),Z3767,(R (R Z7822 u64 64) u128 128),(R u72 Z394 72)⟩,⟨Z1201,Z5052,Z1201,Z1201⟩,⟨(R u72 Z2082 72),Z5958,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2818,Z6942,Z2818,Z2818⟩⟩,⟨⟨Z597,(R Z4139 u78 78),Z597,Z597⟩,⟨Z1356,(R Z5185 u78 78),Z1356,Z1356⟩,⟨(R u107 Z2272 107),(R Z6234 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2982,(R Z7260 u30 30),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,Z7448,(R u1 Z38 1)⟩,⟨Z931,Z4566,Z931,Z931⟩,⟨Z1663,Z5381,Z1663,Z1663⟩,⟨(R u113 Z2510 113),Z6542,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3614,Z7675,(R u1 Z211 1)⟩,⟨Z1122,Z4931,Z1122,Z1122⟩,⟨Z1888,Z5643,Z1888,Z1888⟩,⟨(R u124 Z2669 124),Z6790,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3831,(R (R Z7850 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u87 Z1236 87),(R Z5078 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2175,Z6010,Z2175,Z2175⟩,⟨Z2843,(R Z7004 u30 30),Z2843,Z2843⟩⟩,⟨⟨Z618,(R Z4182 u78 78),Z618,Z618⟩,⟨(R u27 Z1418 27),(R Z5212 u22 22),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2312 45),Z6296,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7302 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3388,Z7496,(R u65 Z70 65)⟩,⟨Z995,Z4604,Z995,Z995⟩,⟨(R u38 Z1743 38),(R Z5434 u22 22),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u49 Z2526 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3660,(R (R Z7722 u64 64) u128 128),(R u72 Z285 72)⟩,⟨Z1140,(R Z4961 u22 22),Z1140,Z1140⟩,⟨(R u38 Z1965 38),Z5773,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u113 Z2720 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,Z3882,Z499,Z499⟩,⟨Z1307,(R (R Z5101 u22 22) u78 78),Z1307,Z1307⟩,⟨(R u43 Z2214 43),Z6096,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,Z7079,Z2872,Z2872⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4236,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u93 Z1493 93),Z5268,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6340,Z2329,Z2329⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7343 u16 16),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,(R (R Z7565 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1017,Z4690,Z1017,Z1017⟩,⟨(R u107 Z1815 107),(R Z5489 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z6690,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3718,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u87 Z343 87)⟩,⟨(R u87 Z1184 87),Z5019,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2046,Z5807,Z2046,Z2046⟩,⟨Z2782,Z6887,Z2782,Z2782⟩⟩,⟨⟨(R u107 Z547 107),Z4096,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1340,(R Z5158 u78 78),Z1340,Z1340⟩,⟨(R u107 Z2236 107),(R (R Z6168 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),(R Z7182 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z809,Z4306,Z809,Z809⟩,⟨(R u93 Z1550 93),Z5297,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6398 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7379 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3235 u64 64),(R (R Z7422 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z905 u22 22),Z4436,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u93 Z1614 93),Z5342,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2491 49),(R Z6498 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3546,Z7647,(R u72 Z179 72)⟩,⟨Z1042,(R Z4914 u78 78),Z1042,Z1042⟩,⟨Z1869,Z5620,Z1869,Z1869⟩,⟨(R Z2650 u60 60),(R Z6767 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u72 Z398 72),Z3793,(R (R Z7832 u64 64) u128 128),(R u72 Z398 72)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z5058 u22 22) u78 78),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2092,(R Z5968 u16 16),Z2092,Z2092⟩,⟨(R u87 Z2822 87),Z6954,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z604,(R Z4151 u78 78),Z604,Z604⟩,⟨(R u27 Z1362 27),(R Z5192 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6248 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2986 124),(R (R Z7277 u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z936,Z4571,Z936,Z936⟩,⟨(R Z1674 u128 128),Z5398,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2514 113),Z6562,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R (R Z7681 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1127,Z4936,Z1127,Z1127⟩,⟨(R u45 Z1904 45),Z5649,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2674 124),Z6796,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z463,Z3854,Z463,Z463⟩,⟨(R u72 Z1241 72),(R Z5083 u78 78),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2180,(R (R Z6026 u64 64) u128 128),Z2180,Z2180⟩,⟨Z2850,(R (R Z7021 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u45 Z631 45),(R Z4188 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1425,(R Z5217 u22 22),Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z6306,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7315 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,Z7507,(R u1 Z89 1)⟩,⟨Z999,Z4620,Z999,Z999⟩,⟨Z1772,(R Z5441 u22 22),Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z6638,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3680,(R (R Z7732 u64 64) u128 128),(R (R Z321 u8 8) u23 23)⟩,⟨Z1144,Z4981,Z1144,Z1144⟩,⟨Z1996,Z5778,Z1996,Z1996⟩,⟨(R u38 Z2746 38),(R Z6849 u30 30),(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨(R Z506 u78 78),Z3886,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1315,(R Z5121 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2222 43),Z6110,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u128 128),Z7111,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4240,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1498 93),Z5273,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z6352,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3105,(R Z7355 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z149,Z3489,Z7573,Z149⟩,⟨Z1023,Z4702,Z1023,Z1023⟩,⟨(R u107 Z1828 107),(R Z5495 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2587 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z381 72),Z3733,(R Z7782 u30 30),(R u72 Z381 72)⟩,⟨(R u87 Z1188 87),Z5027,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u38 Z2050 38),Z5843,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R Z2786 u102 102),Z6902,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,⟨Z1344,(R Z5163 u78 78),Z1344,Z1344⟩,⟨(R u107 Z2240 107),Z6186,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2953,Z7196,Z2953,Z2953⟩⟩,⟨⟨Z813,(R Z4320 u22 22),Z813,Z813⟩,⟨Z1558,Z5302,Z1558,Z1558⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6432,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3260 u128 128),Z7429,(R u65 Z29 65)⟩,⟨Z920,Z4456,Z920,Z920⟩,⟨(R (R Z1646 u16 16) u30 30),Z5350,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2497 49),Z6514,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z184 72),Z3555,(R Z7655 u30 30),(R u72 Z184 72)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4919 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1877,Z5632,Z1877,Z1877⟩,⟨(R u124 Z2659 124),(R Z6775 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u72 Z403 72),Z3800,Z7837,(R u72 Z403 72)⟩,⟨(R u87 Z1228 87),(R Z5066 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2096 u102 102),Z5976,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u87 Z2829 87),Z6977,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z609,(R Z4164 u78 78),Z609,Z609⟩,⟨(R u27 Z1383 27),Z5199,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2299 45),(R (R Z6260 u16 16) u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R (R Z7291 u64 64) u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,(R (R Z7473 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u87 Z981 87),Z4575,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1678,Z5407,Z1678,Z1678⟩,⟨(R u113 Z2518 113),(R Z6572 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,(R (R Z7687 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1131,Z4946,Z1131,Z1131⟩,⟨(R Z1939 u102 102),Z5756,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2688 49),Z6813,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z474,Z3873,Z474,Z474⟩,⟨(R u72 Z1247 72),(R (R Z5089 u22 22) u78 78),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2201,(R Z6040 u16 16),Z2201,Z2201⟩,⟨Z2859,(R (R Z7033 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4204,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1452 124),Z5237,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2321 109),(R Z6316 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3082 124),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,Z7526,(R u1 Z104 1)⟩,⟨Z1003,Z4668,Z1003,Z1003⟩,⟨Z1781,(R Z5467 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2550 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z330 72),Z3686,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u72 Z330 72)⟩,⟨(R u87 Z1175 87),Z4987,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2020,Z5784,Z2020,Z2020⟩,⟨Z2762,Z6864,Z2762,Z2762⟩⟩,⟨⟨(R Z510 u78 78),(R Z4052 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1322,(R Z5126 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2226 107),Z6126,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2892 u128 128),(R Z7140 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z753,Z4252,Z753,Z753⟩,⟨(R u93 Z1514 93),Z5280,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6364,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z161,Z3498,(R Z7599 u30 30),Z161⟩,⟨Z1027,Z4714,Z1027,Z1027⟩,⟨Z1841,(R Z5501 u22 22),Z1841,Z1841⟩,⟨(R u113 Z2602 113),Z6717,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3758,(R Z7789 u30 30),(R u72 Z385 72)⟩,⟨(R u87 Z1192 87),Z5041,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2055,Z5858,Z2055,Z2055⟩,⟨Z2792,(R Z6920 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R Z587 u16 16),(R Z4122 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1348,(R Z5174 u78 78),Z1348,Z1348⟩,⟨(R u43 Z2244 43),Z6202,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2968 u60 60),Z7232,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u72 Z823 72),(R Z4332 u22 22),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1572,Z5308,Z1572,Z1572⟩,⟨(R Z2456 u64 64),(R (R Z6448 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7392 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41139 ok41139)
