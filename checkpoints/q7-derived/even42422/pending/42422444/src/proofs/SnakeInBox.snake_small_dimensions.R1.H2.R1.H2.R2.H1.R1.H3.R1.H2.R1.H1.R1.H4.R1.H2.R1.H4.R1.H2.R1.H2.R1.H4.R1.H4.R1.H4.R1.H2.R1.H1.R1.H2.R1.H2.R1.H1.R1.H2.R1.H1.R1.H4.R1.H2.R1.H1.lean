import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s28835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 10920940896786848227336) (lf 837755302798655512) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 52232104534031) (lf 8043744281021662281772) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114734799) (lf 1107960283043528712) (lf 17114734799) (lf 17114734799))) (node (node (lf 86321394720907) (lf 734172511369134104) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 7896107267041817853976) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 1080977172749746254) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371592886) (lf 909805197034340366) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1220629) (lf 810742501865848876) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 1080966175620202524) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 909815644810723340) (lf 14564368537) (lf 14564368537)) (node (lf 17114816703) (lf 9076545764274534137878) (lf 17114816703) (lf 17114816703))) (node (node (lf 7969822190145161576596) (lf 1135023665269669972) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 46734412161093) (lf 6641602578033813061672) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 945863679390810145) (lf 14967038159) (lf 14967038159)) (node (lf 3408169) (lf 945847186716246054) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 1351112876781576204) (lf 7526983234382605828120) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14966972559) (lf 954865387664212020) (lf 14966972559) (lf 14966972559)) (node (lf 16174948529) (lf 107761535320076) (lf 16174948529) (lf 16174948529))) (node (node (lf 25840603766799) (lf 1134996726496591896) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638307680279) (lf 6346391615862070296604) (lf 34638307680279) (lf 34638307680279)) (node (lf 8117540287063797563540) (lf 1144034164602814554) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153058410315284664) (lf 111060607123476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108525703317) (lf 1135002774548742190) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091037) (lf 8855392004271011168284) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139083) (lf 882794047583322132) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227907) (lf 945838392099880982) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 7379382255796850196496) (lf 121506572181645) (lf 121506572181645)) (node (lf 1687752) (lf 9150404808059149271080) (lf 1687752) (lf 1687752)) (node (lf 729121) (lf 115459526295634) (lf 729121) (lf 729121)) (node (lf 3227955) (lf 9076897053841562697766) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13745036271621) (lf 3375485) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819226767) (lf 7895963151853741735960) (lf 12819226767) (lf 12819226767)) (node (lf 14027448465) (lf 9150539922645040398388) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 7748515293456293724172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 113811198828687) (lf 1116982328255512604) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287310998) (lf 7600815248872875294748) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748119) (lf 8043744298613848326220) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578857147) (lf 1098959680723894292) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 47832447000599) (lf 963870386754863158) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226783) (lf 7527046288075924013086) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 11140382753) (lf 6241820749) (lf 6241820749)) (node (lf 3408145) (lf 135251071254566) (lf 3408145) (lf 3408145))) (node (node (lf 855771900802154638) (lf 837756401773428752) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 181425459003467) (lf 9298086847040151207976) (lf 181425459003467) (lf 181425459003467)) (node (lf 9445732885817342951584) (lf 639585920856735752) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3547567) (lf 137447141605426) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756688309946753156) (lf 734173610343907344) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686383) (lf 7896017195049270280216) (lf 16174686383) (lf 16174686383)) (node (lf 133605361377491) (lf 7822320307239519846454) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827109511255) (lf 115458251046926) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 79724190736521) (lf 1144003926154002462) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 6715425576528734748700) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 725157614459142152) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 1098959680724336660) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 819742003801809042) (lf 927851485340483656) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564861) (lf 954865386187816990) (lf 1564861) (lf 1564861)) (node (lf 9298154428528259072156) (lf 16375619700) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3195163) (lf 13556842570) (lf 3195163) (lf 3195163))) (node (node (lf 30239724216359) (lf 981886983012565008) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849541) (lf 7896026213243641315372) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642281) (lf 9127657480) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490125) (lf 9076743951245441122378) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 101166882300070) (lf 7822122132363240767512) (lf 101166882300070) (lf 101166882300070)) (node (lf 1504253957957607438) (lf 1080966176828162094) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 17047617742) (lf 9076437672385918910476) (lf 17047617742) (lf 17047617742))) (node (node (lf 95118293082253) (lf 783715955561054232) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702859460757) (lf 9371846792941266337816) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330785941) (lf 981901279482298452) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440393817) (lf 9224317870850037137422) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 29138736029701) (lf 918828892922937388) (lf 29138736029701) (lf 29138736029701)) (node (lf 4094009373) (lf 7600959364060951412764) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 10805690382) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 945838390623223830) (lf 2105473) (lf 2105473))) (node (node (lf 18924945436) (lf 1144031964036055126) (lf 18924945436) (lf 18924945436)) (node (lf 1459208065542299652) (lf 9371720700947792756776) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14966972575) (lf 1107993268392067105) (lf 14966972575) (lf 14966972575)) (node (lf 3195179) (lf 882796793409601574) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 8043492068447412797464) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 1116994974249844788) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 134149814779916) (lf 16846348531) (lf 16846348531))) (node (node (lf 43433863667727) (lf 774708756574732316) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258007) (lf 7379409283991684235292) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834291348) (lf 1135043458022473848) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056315) (lf 135249863294996) (lf 2056315) (lf 2056315))) (node (node (lf 6641530511650192507012) (lf 918833290969448500) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228309023) (lf 9371927859933582409756) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 945844442366623764) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 1098960780235964438) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489035404) (lf 5829873768000938803216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729259970569) (lf 1135009371954053160) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827033) (lf 1157562557281550418) (lf 1827033) (lf 1827033)) (node (lf 3391797) (lf 107759119401010) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719401) (lf 7379472332187444281368) (lf 3288719401) (lf 3288719401)) (node (lf 16174948553) (lf 9371927873127721943092) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 909804097522712588) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927837191354318991) (lf 783715955963707422) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1515577) (lf 9297915703657241051164) (lf 1515577) (lf 1515577)) (node (lf 14967038163) (lf 8855392031758801862734) (lf 14967038163) (lf 14967038163)) (node (lf 1144052860663316666) (lf 882786897804951572) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 47832446984199) (lf 1135007172595253302) (lf 47832446984199) (lf 47832446984199)) (node (lf 516153) (lf 837768497341038622) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 1056818) (lf 6241755165) (lf 6241755165)) (node (lf 3522833) (lf 14093533234) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627843072142) (lf 9150296708473952649232) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119860593524939) (lf 9371900844932887904296) (lf 119860593524939) (lf 119860593524939)) (node (lf 16242213026) (lf 666607514997129224) (lf 16242213026) (lf 16242213026)) (node (lf 3342661) (lf 7748542345840383574084) (lf 3342661) (lf 3342661)))) (node (node (node (lf 900812294652559497) (lf 810737552788455440) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879653521) (lf 7822239225953552613400) (lf 11879653521) (lf 11879653521)) (node (lf 1089988771796639890) (lf 7822338321638029361206) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8523800663) (lf 7453232281387094294542) (lf 8523800663) (lf 8523800663))) (node (node (lf 114910844559503) (lf 819747502097350696) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622745) (lf 7822230220953321111580) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 88519813251080) (lf 5973385289) (lf 5973385289)) (node (lf 16980549821) (lf 91269531746326) (lf 16980549821) (lf 16980549821))) (node (node (lf 963870386419851410) (lf 1135017068199903304) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2105535) (lf 1116994972773449758) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 1157536166049300518) (lf 8523604059) (lf 8523604059)) (node (lf 3326235) (lf 14093713490) (lf 3326235) (lf 3326235))) (node (node (lf 3154436103) (lf 7822320286348798918672) (lf 3154436103) (lf 3154436103)) (node (lf 121509793849485) (lf 963872586382098476) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175112397) (lf 747672311913824264) (lf 16175112397) (lf 16175112397)) (node (lf 3457359) (lf 9224480033421971603530) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 89070240874628) (lf 3490145) (lf 89070240874628) (lf 89070240874628)) (node (lf 101166882300040) (lf 9371648634557661675544) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027448463) (lf 9298239972726016966702) (lf 14027448463) (lf 14027448463)) (node (lf 17047339182) (lf 9076464693983683182604) (lf 17047339182) (lf 17047339182))) (node (node (lf 112711552966797) (lf 900809545872900120) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152768102548) (lf 8855364980474223640600) (lf 134152768102548) (lf 134152768102548)) (node (lf 134704738771141) (lf 1144030866067931220) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445950812216) (lf 7231799298206673846292) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801122309) (lf 1116987276527599660) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685107373) (lf 9298059818845317169180) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195859) (lf 88520216346638) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056881) (lf 7748515298953851863062) (lf 1056881) (lf 1056881))) (node (node (lf 1286173) (lf 1144034163059310682) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 7527082322370501181480) (lf 125908377247941) (lf 125908377247941)) (node (lf 778321) (lf 111061479784522) (lf 778321) (lf 778321)) (node (lf 3326251) (lf 909818391173873702) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 4228243471) (lf 9371657641756916432920) (lf 4228243471) (lf 4228243471)) (node (lf 5436448841) (lf 8855337974269622157364) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 7231871351402665394188) (lf 2007157) (lf 2007157))) (node (node (lf 87420906365067) (lf 102265521405980) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407757334) (lf 9150296715071022415900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 7896161336625625464904) (lf 65426781003799) (lf 65426781003799)) (node (lf 207816154374234) (lf 7453232284685629177876) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 7822230220957683957892) (lf 981883685752750132) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341855) (lf 6715371534432717832222) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051466) (lf 1098966829697499156) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3449251) (lf 9224470997635414523926) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 837755302261784592) (lf 1302559) (lf 1302559)) (node (lf 14564270277) (lf 7896107275837910876200) (lf 14564270277) (lf 14564270277)) (node (lf 1810649) (lf 630578717978099720) (lf 1810649) (lf 1810649)) (node (lf 3506487) (lf 111057654333490) (lf 3506487) (lf 3506487)))) (node (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288702993) (lf 8043555118842196099096) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 918836590779400246) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 7231790287708884205582) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26939175854089) (lf 900809546275553310) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639543) (lf 7379472334386467536924) (lf 8120639543) (lf 8120639543)) (node (lf 14430134423) (lf 9298140911126400680014) (lf 14430134423) (lf 14430134423)) (node (lf 68727732084829) (lf 7748542319452104507412) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 100615582834835) (lf 113262181245006) (lf 100615582834835) (lf 100615582834835)) (node (lf 499761) (lf 9150395795362336374814) (lf 499761) (lf 499761)) (node (lf 16980353243) (lf 13557309514) (lf 16980353243) (lf 16980353243)) (node (lf 3277079) (lf 16778215474) (lf 3277079) (lf 3277079))) (node (node (lf 270361) (lf 7822176171160722800656) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 9150666016837537234984) (lf 1679437) (lf 1679437)) (node (lf 974953) (lf 7453160220494521352200) (lf 974953) (lf 974953)) (node (lf 3539273) (lf 945863680867319876) (lf 3539273) (lf 3539273)))) (node (node (node (lf 111060205011083) (lf 918823943845543952) (lf 111060205011083) (lf 111060205011083)) (node (lf 168228903354419) (lf 927843788020891672) (lf 168228903354419) (lf 168228903354419)) (node (lf 48933972369477) (lf 1080973874214862920) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775538359) (lf 882783596854001678) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7674566190327676371080) (lf 927833893154439208) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 837769596718465052) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 725157614727577612) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893577470014) (lf 115458787917846) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 84628054252200188107210772) (lf 1080976071694614604) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105533) (lf 7600959365160463040542) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 107762944606258) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 16375513192) (lf 3473693) (lf 3473693))) (node (node (lf 95668787273890) (lf 7822338300747308433424) (lf 95668787273890) (lf 95668787273890)) (node (lf 14027432077) (lf 1144016571477245996) (lf 14027432077) (lf 14027432077)) (node (lf 16174915757) (lf 74773770420232) (lf 16174915757) (lf 16174915757)) (lf 3227987)))) (node (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 2441260) (lf 6641539518842936737816) (lf 2441260) (lf 2441260)) (node (lf 13893197967) (lf 9371765743541136310324) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161131920359472) (lf 9002686724887965515788) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7527046286980976582794) (lf 963859940656201752) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339772796967) (lf 9371900836136794882072) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 1144031965579558998) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554745) (lf 9076473705580984451092) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516071190675) (lf 900815593925050414) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058205) (lf 9371864809538799108124) (lf 12685058205) (lf 12685058205)) (node (lf 8255135827) (lf 747686058761961492) (lf 8255135827) (lf 8255135827)) (node (lf 2105585) (lf 909809595080851478) (lf 2105585) (lf 2105585))) (node (node (lf 4093878285) (lf 1144050655733727352) (lf 4093878285) (lf 4093878285)) (node (lf 1026937276696404100) (lf 9371756729744811786280) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1056861) (lf 1157559258209747018) (lf 1056861) (lf 1056861)) (node (lf 3457327) (lf 9002956955159259398182) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3244411) (lf 1122313) (lf 1122313)) (node (lf 11879702671) (lf 6715371531134182948888) (lf 11879702671) (lf 11879702671)) (node (lf 7583965201) (lf 9371864822732938641460) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 9076545758776975998988) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113810124972175) (lf 954852741669879836) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322663) (lf 6715371533333206204444) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 9298122893429356281928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067229403) (lf 9224119715764967358484) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 30238650343447) (lf 102266796531766) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 7895963155152276619294) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 10066599958) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 111061815083046) (lf 3211535) (lf 3211535))) (node (node (lf 4228112399) (lf 7895909104260166680592) (lf 4228112399) (lf 4228112399)) (node (lf 972891882211803272) (lf 7822338313941447966760) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1777873) (lf 6124958618387998687240) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 1098993765584617522) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92919001391241) (lf 3506559) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703057) (lf 837768496938385432) (lf 7583703057) (lf 7583703057)) (node (lf 185823505580115) (lf 981886985562701878) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298262528114529304756) (lf 91268994875406) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82209907356971112272592904) (lf 981874339568369694) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 8043555121041219354652) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068439) (lf 9298239994716249522262) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020102025499227422780) (lf 9224281845351552991252) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 118209782161559) (lf 131953878917232) (lf 118209782161559) (lf 118209782161559)) (node (lf 1056825) (lf 9150404802561591132190) (lf 1056825) (lf 1056825)) (node (lf 14832803997) (lf 1319016) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 134153572876356) (lf 3424537) (lf 3424537))) (node (node (lf 1319065) (lf 7379481334988652527632) (lf 1319065) (lf 1319065)) (node (lf 12249052440094493409292) (lf 7527082324569524437036) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7584161865) (lf 9127215112) (lf 7584161865) (lf 7584161865)) (node (lf 3293515) (lf 1126007667170279492) (lf 3293515) (lf 3293515)))) (node (node (node (lf 42333143965709) (lf 1080953530431176720) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 1080966175351767064) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1080976073238118476) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 1107963581577969678) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10134659219) (lf 1116985077504344104) (lf 10134659219) (lf 10134659219)) (node (lf 137451705696443) (lf 918836589034569756) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 10805673996) (lf 16711885015) (lf 16711885015)) (node (lf 17114816759) (lf 137449020801046) (lf 17114816759) (lf 17114816759))) (node (node (lf 119307280507029) (lf 963886879429279828) (lf 119307280507029) (lf 119307280507029)) (node (lf 1450145) (lf 8855337962174994251806) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 141301337702450) (lf 14967070935) (lf 14967070935)) (node (lf 3473695) (lf 137455329034356) (lf 3473695) (lf 3473695))) (node (node (lf 57727112241161) (lf 5829873772398985314328) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738445) (lf 8043699245025388494892) (lf 14832738445) (lf 14832738445)) (node (lf 138554573095084) (lf 909801898499457032) (lf 138554573095084) (lf 138554573095084)) (lf 3391829))))) (node (node (node (node (node (lf 17314136068) (lf 3424599) (lf 17314136068) (lf 17314136068)) (node (lf 97318121824393) (lf 7379400274593406222360) (lf 97318121824393) (lf 97318121824393)) (node (lf 1504253957957607498) (lf 9371909854331165917228) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 17114734767) (lf 78074720927756) (lf 17114734767) (lf 17114734767))) (node (node (lf 112709673787531) (lf 734173610880778264) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363716799950966136882) (lf 8043681219631762702360) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311307530437) (lf 1117005969768775758) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050111280234678) (lf 9076707889463073259534) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 15944596496389) (lf 819749701120606252) (lf 15944596496389) (lf 15944596496389)) (node (lf 4094074925) (lf 1116994972639232028) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 88520082128908) (lf 16711885001) (lf 16711885001)) (node (lf 17114783967) (lf 9224119716864478986262) (lf 17114783967) (lf 17114783967))) (node (node (lf 7969822190145161576584) (lf 981902377450422358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734143692805) (lf 6715389554328785485864) (lf 46734143692805) (lf 46734143692805)) (node (lf 17114587351) (lf 107762944901188) (lf 17114587351) (lf 17114587351)) (node (lf 3424553) (lf 1107976775717503014) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3309941) (lf 10000343173) (lf 10000343173)) (node (lf 11879686285) (lf 7600770210677578252312) (lf 11879686285) (lf 11879686285)) (node (lf 1695887) (lf 963872586918969396) (lf 1695887) (lf 1695887)) (node (lf 16577896691) (lf 111060070252556) (lf 16577896691) (lf 16577896691))) (node (node (lf 43432789811215) (lf 1144003925751349272) (lf 43432789811215) (lf 43432789811215)) (node (lf 65425170161715) (lf 6420178592157042720796) (lf 65425170161715) (lf 65425170161715)) (node (lf 9003002018649834406036) (lf 1117024661466447984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854497302812229816) (lf 115458653700116) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117110136316053) (lf 819754099167117364) (lf 117110136316053) (lf 117110136316053)) (node (lf 9298010295745849426076) (lf 9371900838335818137628) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245066955) (lf 909815645347594260) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 9002956946363166375958) (lf 3260675) (lf 3260675))) (node (node (lf 121508719730837) (lf 7600743184681767469072) (lf 121508719730837) (lf 121508719730837)) (node (lf 1753288) (lf 900822191330361384) (lf 1753288) (lf 1753288)) (node (lf 663585) (lf 1098993765584617505) (lf 663585) (lf 663585)) (node (lf 3277107) (lf 9224471006431507546150) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541129293829) (lf 3391869) (lf 22541129293829) (lf 22541129293829)) (node (lf 855780697969049742) (lf 9371702677753190219800) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 9371900851529957670964) (lf 14027432137) (lf 14027432137)) (node (lf 134706483601589) (lf 882782499758440460) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 783713206245908618) (lf 1134996726765027356) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107986675685179542) (lf 7822176177757792567324) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16577667287) (lf 9371909871923351961676) (lf 16577667287) (lf 16577667287)) (node (lf 140204578660539) (lf 1107966880112853012) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 30238650327047) (lf 981884785264377910) (lf 30238650327047) (lf 30238650327047)) (node (lf 17114325167) (lf 7600833264370896437278) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 11141390374) (lf 8389369941) (lf 8389369941)) (node (lf 3440913) (lf 137450094542886) (lf 3440913) (lf 3440913))) (node (node (lf 999887088878010510) (lf 7379409277394614468624) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 181425459019851) (lf 7896161319033439420456) (lf 181425459019851) (lf 181425459019851)) (node (lf 1990885) (lf 9076437670186895654920) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 1108019656671526962) (lf 3178821) (lf 3178821)))) (node (node (node (lf 900803498022609028) (lf 756694357259911184) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879686313) (lf 8043591147639215128600) (lf 11879686313) (lf 11879686313)) (node (lf 133605361344659) (lf 7896107283534492270646) (lf 133605361344659) (lf 133605361344659)) (node (lf 69827109511223) (lf 9530310670) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114908697059469) (lf 774711505823563816) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639129) (lf 837768497206820892) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 725160912994074632) (lf 5973401673) (lf 5973401673)) (node (lf 16980599005) (lf 9076897043945958047764) (lf 16980599005) (lf 16980599005))) (node (node (lf 963857191877664914) (lf 981894680869027912) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564857) (lf 963872585442574366) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 16509747233) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 134153975529546) (lf 3244315) (lf 3244315))) (node (node (lf 3154452519) (lf 1080966174814896144) (lf 3154452519) (lf 3154452519)) (node (lf 13758980293) (lf 8043600165833586163756) (lf 13758980293) (lf 13758980293)) (node (lf 62129453998121) (lf 134149546344456) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359055) (lf 1107996566927245386) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 96768366002312) (lf 7895909108658213191704) (lf 96768366002312) (lf 96768366002312)) (node (lf 14027448523) (lf 7600959373956556062766) (lf 14027448523) (lf 14027448523)) (node (lf 17047617710) (lf 81373255860236) (lf 17047617710) (lf 17047617710))) (node (node (lf 112710479126669) (lf 810737553325326360) (lf 112710479126669) (lf 112710479126669)) (node (lf 103366442524820) (lf 7822338305145354944536) (lf 103366442524820) (lf 103366442524820)) (node (lf 134704470319301) (lf 1080980471284629588) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393785) (lf 1107963581578412046) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46732801155093) (lf 954857689941966892) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 7822320292945868685340) (lf 8389107757) (lf 8389107757)) (node (lf 6241869907) (lf 88520215904270) (lf 6241869907) (lf 6241869907)) (node (lf 1056895) (lf 82470351814678) (lf 1056895) (lf 1056895))) (node (node (lf 155037179559964) (lf 1080983768276009050) (lf 155037179559964) (lf 155037179559964)) (node (lf 1459212463588810756) (lf 7527055300772736909352) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587295) (lf 1107993271278157892) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 9002893904764476096550) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 8855148807692109463576) (lf 3288719399) (lf 3288719399)) (node (lf 5436465225) (lf 1135009372759359540) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 135249326424076) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961448981879765196806) (lf 783715955829489692) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 34638307581975) (lf 7526983236581629083676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1144050657277231224) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 137448886583316) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7822122132367603810436) (lf 927840490224205876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8523341879) (lf 9298239962830412316700) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675210) (lf 945837294265974804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 1107967979624923158) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853224596) (lf 6198808649475800924176) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12101460473106039078920) (lf 1144016571208810536) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827025) (lf 1157562559697469558) (lf 1827025) (lf 1827025)) (node (lf 3424565) (lf 1098986069003108402) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719377) (lf 7527046284777389129752) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 9150666023434607001652) (lf 14027399313) (lf 14027399313)) (node (lf 136905641205973) (lf 1098955282677825548) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 927837191354310794) (lf 810737553727979550) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655861) (lf 6641602571436743295004) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068499) (lf 9150539936938691559502) (lf 135804653068499) (lf 135804653068499)) (node (lf 1135045111048782010) (lf 9002893894868871446548) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10256632915856673923078) (lf 1144014371850010678) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 516145) (lf 7379508364282998194206) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 13153894433) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 852018) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 9297870661063897497616) (lf 1318945) (lf 1318945)) (node (lf 113263389532298) (lf 8043744278822639026216) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007269) (lf 82472499068936) (lf 2007269) (lf 2007269)) (node (lf 3424585) (lf 9002920942854914785348) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597722763) (lf 819744752043212816) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 7896026202248525037592) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970819895442) (lf 8043699250522946633782) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 69826975031351) (lf 747675610448707598) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316510998665) (lf 102265857007656) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622837) (lf 7896017197248293535772) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 909815644542287880) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345000124) (lf 10066739222) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 1144024267454660680) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 1135009371282964510) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 945847192018108454) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 134154512400466) (lf 3375389) (lf 3375389))) (node (node (lf 3691307015) (lf 7896107262643771342864) (lf 3691307015) (lf 3691307015)) (node (lf 13758980237) (lf 981886984891613228) (lf 13758980237) (lf 13758980237)) (node (lf 16175112365) (lf 9002758780282980319240) (lf 16175112365) (lf 16175112365)) (node (lf 3539279) (lf 9224471030620763357266) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 19998818348) (lf 6198817661073102192664) (lf 19998818348) (lf 19998818348)) (node (lf 14027448463) (lf 837769598329077812) (lf 14027448463) (lf 14027448463)) (node (lf 1974385) (lf 9224038646573628030988) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 918823944382414872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134153036538004) (lf 7896161310237346398232) (lf 134153036538004) (lf 134153036538004)) (node (lf 119311307415701) (lf 981902378993926230) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955258445145505848) (lf 7453160227091591118868) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981059645284720644) (lf 810743601377476654) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107357) (lf 7822338307344378200092) (lf 12685107357) (lf 12685107357)) (node (lf 6376087627) (lf 1125988427059118094) (lf 6376087627) (lf 6376087627)) (node (lf 2105599) (lf 9002893895968383074326) (lf 2105599) (lf 2105599))) (node (node (lf 1946329101) (lf 1117024659922944112) (lf 1946329101) (lf 1946329101)) (node (lf 1026937276964864197) (lf 7822230227550390878248) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 778273) (lf 141300801011786) (lf 778273) (lf 778273)) (node (lf 3391789) (lf 9002920926362240368678) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543626759) (lf 3539321) (lf 1543626759) (lf 1543626759)) (node (lf 11142112670088899641358) (lf 6346436649659320827928) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448785) (lf 9371846808334429126708) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 7453232280287582666764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96216999387275) (lf 900809546141335580) (lf 96216999387275) (lf 96216999387275)) (node (lf 101717107859607) (lf 9371657643955939688476) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907479) (lf 8855392028460266979400) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204713140467) (lf 7748380189865518874644) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 7822230220957885309060) (lf 1080962877555081268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819325111) (lf 837761900271173662) (lf 12819325111) (lf 12819325111)) (node (lf 1126020867820241098) (lf 1107974028952256532) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3482023) (lf 9224480004834669281302) (lf 3482023) (lf 3482023))) (node (node (lf 2080563215) (lf 7379400270195359711248) (lf 2080563215) (lf 2080563215)) (node (lf 13490495625) (lf 8855337967672552390696) (lf 13490495625) (lf 13490495625)) (node (lf 1810641) (lf 630578721601978376) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 1107996566926999602) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499205) (lf 3408255) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703085) (lf 9371720692151699734552) (lf 7583703085) (lf 7583703085)) (node (lf 50033618231379) (lf 927843790034157622) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513076) (lf 7748299121773691174926) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 44531361898505) (lf 927831144039825438) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639465) (lf 7527046286976412385308) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 9298239990318203011150) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084797) (lf 909808495569223700) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 118207768879251) (lf 116560716128340) (lf 118207768879251) (lf 118207768879251)) (node (lf 499745) (lf 837769596852682782) (lf 499745) (lf 499745)) (node (lf 14832853149) (lf 17248632906) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 111063828348996) (lf 3293463) (lf 3293463))) (node (node (lf 270353) (lf 7895963147455695224848) (lf 270353) (lf 270353)) (node (lf 44535388921925) (lf 9298239969427482083368) (lf 44535388921925) (lf 44535388921925)) (node (lf 860199) (lf 9076473698983914684424) (lf 860199) (lf 860199)) (node (lf 3162443) (lf 9002956971651933814852) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155085) (lf 927831143100301328) (lf 1155085) (lf 1155085)) (node (lf 20535738419) (lf 954865385785163800) (lf 20535738419) (lf 20535738419)) (node (lf 64327135158341) (lf 1144024268998164552) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672215) (lf 909805195020877838) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7674638256168252850316) (lf 954855490918711336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9150418326558640242840) (lf 7527091322972686172188) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 725160913262510092) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 10067181590) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 84628054252200188107210760) (lf 1117004868713644108) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515697) (lf 7822320294045380313118) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 111055640870945) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 16509747304) (lf 3490077) (lf 3490077))) (node (node (lf 100066833784994) (lf 8043735258429244735504) (lf 100066833784994) (lf 100066833784994)) (node (lf 14832738501) (lf 9371846803936382615596) (lf 14832738501) (lf 14832738501)) (node (lf 15369609389) (lf 1107960283043086344) (lf 15369609389) (lf 15369609389)) (lf 3277139)))) (node (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 2441262) (lf 6715326495137909162008) (lf 2441262) (lf 2441262)) (node (lf 14966972619) (lf 900822192135667764) (lf 14966972619) (lf 14966972619)) (node (lf 13577380161131920359472) (lf 9224047653772882788364) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7527046286980775231620) (lf 981874339165716504) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772796951) (lf 8855401009271242670104) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206549) (lf 1080983769819512922) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775325369) (lf 91269397528596) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108257235091) (lf 927837191689322542) (lf 117108257235091) (lf 117108257235091)) (node (lf 16980091061) (lf 8855364982673246896156) (lf 16980091061) (lf 16980091061)) (node (lf 8255135819) (lf 747678910661312532) (lf 8255135819) (lf 8255135819)) (node (lf 3162371) (lf 9002920917566147346454) (lf 3162371) (lf 3162371))) (node (node (lf 6241361933) (lf 5756068777307456864272) (lf 6241361933) (lf 6241361933)) (node (lf 1026937276964839556) (lf 837769597523771432) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 761889) (lf 1157560357721391178) (lf 761889) (lf 761889)) (node (lf 3522863) (lf 9076743931454231822374) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13745036271623) (lf 3277179) (lf 13745036271623) (lf 13745036271623)) (node (lf 105015105872015) (lf 7379454317788934766616) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 7822347327737772490804) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768852) (lf 76972793675788) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 113811198713999) (lf 963859940924637212) (lf 113811198713999) (lf 113811198713999)) (node (lf 135801968320663) (lf 837761900136955932) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856315822102) (lf 9298239987019668127816) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 139105067229371) (lf 882786895388885012) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 47830836387863) (lf 900819991971561526) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 6420241643651337650206) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 10805755926) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 115459861659686) (lf 3244303) (lf 3244303))) (node (node (lf 6375596047) (lf 8043483056850111528976) (lf 6375596047) (lf 6375596047)) (node (lf 1663051) (lf 7896125290236420390952) (lf 1663051) (lf 1663051)) (node (lf 2105561) (lf 639585917232857096) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 1108000964973576242) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110511187435657) (lf 3539327) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702701) (lf 7379508360984463310872) (lf 11879702701) (lf 11879702701)) (node (lf 185823505596499) (lf 1080966177365033014) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298276040562678857908) (lf 9529868302) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 82209907429036952849072140) (lf 1080953531370700830) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 9371720694350722990108) (lf 8120639529) (lf 8120639529)) (node (lf 16577650839) (lf 9298276037806919712880) (lf 16577650839) (lf 16577650839)) (node (lf 14020102025498824769596) (lf 9002956945263654748180) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 100615985488019) (lf 136351925428344) (lf 100615985488019) (lf 100615985488019)) (node (lf 401441) (lf 900822190659272734) (lf 401441) (lf 401441)) (node (lf 16980353229) (lf 2105448) (lf 16980353229) (lf 16980353229)) (node (lf 3473689) (lf 135253084520516) (lf 3473689) (lf 3473689))) (node (node (lf 1319057) (lf 837768496401514512) (lf 1319057) (lf 1319057)) (node (lf 114912724082885) (lf 7822230229749414133804) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121032777) (lf 107761266884616) (lf 8121032777) (lf 8121032777)) (node (lf 3342667) (lf 9224480030123436720196) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42334217707533) (lf 1116982327450206224) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864371) (lf 1116994972370796568) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 1144026468021420108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050661371822294) (lf 7748515294555805351950) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14161191059) (lf 1134999476013858856) (lf 14161191059) (lf 14161191059)) (node (lf 137451705696443) (lf 927843788289327132) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384921) (lf 17248124940) (lf 14564384921) (lf 14564384921)) (node (lf 140204578889951) (lf 7453232285785140805654) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 101715094446217) (lf 981901277938794580) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105521) (lf 9150485867354883948574) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 135250735710258) (lf 14967070927) (lf 14967070927)) (node (lf 3490079) (lf 137455463252086) (lf 3490079) (lf 3490079))) (node (node (lf 57727649128457) (lf 6198808653873847435288) (lf 57727649128457) (lf 57727649128457)) (node (lf 8117504253868195217548) (lf 7896161321232462676012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131956697825452) (lf 9076707886164538376200) (lf 131956697825452) (lf 131956697825452)) (lf 3424597))))) (node (node (node (node (node (lf 1138821) (lf 3473751) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 7526974227183351070744) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322848423588720623630) (lf 7379508373079091216430) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16174932143) (lf 6124958620587021942796) (lf 16174932143) (lf 16174932143))) (node (node (lf 112710479093899) (lf 756694357796782104) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337364) (lf 8855337958876459368472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785989) (lf 1135020368278290510) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 9224281842053018107918) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 102266125443116) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 1135009371148746780) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 1098966829160628236) (lf 14564270233) (lf 14564270233)) (node (lf 17114783935) (lf 882787994900512790) (lf 17114783935) (lf 17114783935))) (node (node (lf 7969822190145161560200) (lf 1117010366271782998) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412128261) (lf 7822194198753371848744) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967038111) (lf 1098986069003108385) (lf 14967038111) (lf 14967038111)) (node (lf 3506473) (lf 1125991174495420454) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 7822131139562495524888) (lf 12684992653) (lf 12684992653)) (node (lf 14966972559) (lf 981886985428484148) (lf 14966972559) (lf 14966972559)) (node (lf 16846332147) (lf 115458116829196) (lf 16846332147) (lf 16846332147))) (node (node (lf 43433863553039) (lf 734173611149213724) (lf 43433863553039) (lf 43433863553039)) (node (lf 30239992635415) (lf 6715326497336932417564) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 1135039059975962736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153058410315055288) (lf 9932963860) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117108525670533) (lf 102266662314036) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 8855401011470265925660) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 909808497246945300) (lf 138003676356819) (lf 138003676356819)) (node (lf 3285391) (lf 9076743922658138800150) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730829) (lf 7895891089861657165840) (lf 121508719730829) (lf 121508719730829)) (node (lf 1753294) (lf 981886984623177768) (lf 1753294) (lf 1753294)) (node (lf 106390194915959185433296928) (lf 1108000967859552338) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309875) (lf 909834881834975282) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40133315338245) (lf 3416479) (lf 40133315338245) (lf 40133315338245)) (node (lf 1450033) (lf 6641602569237720039448) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 9371909858729212428340) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028069) (lf 9076680866765797359628) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 927828394321764490) (lf 756694358199435294) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9076653869361651826838) (lf 7895963154052764991516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384919) (lf 9371927886321861476428) (lf 14564384919) (lf 14564384919)) (node (lf 1144052860663513306) (lf 7453367392674450538516) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 47830836371463) (lf 1080963977066709046) (lf 47830836371463) (lf 47830836371463)) (node (lf 17114325151) (lf 837765198806106142) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 11141128230) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 13153894450) (lf 3457297) (lf 3457297))) (node (node (lf 999903581619609750) (lf 7526983229984559317008) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 120410416455883) (lf 8043735271623384268840) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876131) (lf 81372987424776) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 1126034055449444402) (lf 3227973) (lf 3227973)))) (node (node (node (lf 900812294115631236) (lf 774708755769425936) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879686289) (lf 9371756720948718764056) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970954121427) (lf 8043681236124437119030) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8121147479) (lf 134149948997646) (lf 8121147479) (lf 8121147479))) (node (node (lf 97316511015049) (lf 783718705078321192) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622839) (lf 7379508363183486566428) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 725162012505718792) (lf 8120901719) (lf 8120901719)) (node (lf 16980598973) (lf 9224470996535902896148) (lf 16980598973) (lf 16980598973))) (node (node (lf 963870386017198226) (lf 1080973872671359048) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564849) (lf 981886983952089118) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 16778535034) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 135253487173706) (lf 3277083) (lf 3277083))) (node (node (lf 30239724199943) (lf 1116994971833925648) (lf 30239724199943) (lf 30239724199943)) (node (lf 112713566560397) (lf 900822191598796844) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500509225) (lf 135249057988616) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408207) (lf 9076897073632771997770) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 101166412513416) (lf 8043483061248158040088) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027448523) (lf 7822320302841473335342) (lf 14027448523) (lf 14027448523)) (node (lf 16107815086) (lf 666609717644263436) (lf 16107815086) (lf 16107815086))) (node (node (lf 112711552868493) (lf 819744752580083736) (lf 112711552868493) (lf 112711552868493)) (node (lf 134153036562613) (lf 7822347312344609701912) (lf 134153036562613) (lf 134153036562613)) (node (lf 117112149942421) (lf 1117009268303659092) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077785) (lf 82473304375316) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46731190509573) (lf 963864889196724268) (lf 46731190509573) (lf 46731190509573)) (node (lf 8389107741) (lf 7896107269240841109532) (lf 8389107741) (lf 8389107741)) (node (lf 6241869899) (lf 909805195020738574) (lf 6241869899) (lf 6241869899)) (node (lf 1056893) (lf 1107967979624480790) (lf 1056893) (lf 1056893))) (node (node (lf 18925436956) (lf 1117012565295038554) (lf 18925436956) (lf 18925436956)) (node (lf 1459212463857246212) (lf 6715425583125804515368) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 778333) (lf 1126007669787672644) (lf 778333) (lf 778333)) (node (lf 3260715) (lf 9076680881059448520742) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 3288719375) (lf 9150296712871999160344) (lf 3288719375) (lf 3288719375)) (node (lf 7583965263) (lf 7822320306140008218676) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 137448349712396) (lf 16846315731) (lf 16846315731))) (node (node (lf 9961593097067841052678) (lf 810737553593761820) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 65424633159703) (lf 7600770212876601507868) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587159) (lf 7822347338732888768584) (lf 48934106587159) (lf 48934106587159)) (node (lf 207816154382459) (lf 747678905359712276) (lf 207816154382459) (lf 207816154382459))) (node (node (lf 7822230220957885309074) (lf 954862087988478004) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228243487) (lf 6346436652957855711262) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253867210) (lf 88520618999828) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 1125982378402840598) (lf 3350935) (lf 3350935))) (node (node (lf 990895282853224588) (lf 6420169578360718196752) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12101532535098593320968) (lf 7600959370658021179432) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2105567) (lf 76974940848136) (lf 2105567) (lf 2105567)) (node (lf 3506485) (lf 1107993268392067122) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703087) (lf 7822194189957278826520) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 9298276004821570879540) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 1107962482066784268) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1187857) (lf 819744752982736926) (lf 1187857) (lf 1187857)) (node (lf 3825655849) (lf 6715389547731715719196) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 9298113889528636407886) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144052310303523002) (lf 9076680871163843870740) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10256777031044749778950) (lf 109963646361672) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 516129) (lf 7822230222052832739358) (lf 516129) (lf 516129)) (node (lf 14832853205) (lf 13154656324) (lf 14832853205) (lf 14832853205)) (node (lf 3293461) (lf 16375513138) (lf 3293461) (lf 3293461))) (node (node (lf 270367) (lf 7379454313390888255504) (lf 270367) (lf 270367)) (node (lf 119860459298954) (lf 8855401018067335692328) (lf 119860459298954) (lf 119860459298954)) (node (lf 1876165) (lf 675614714251886600) (lf 1876165) (lf 1876165)) (node (lf 3457353) (lf 9076707919149887209540) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13624254603) (lf 102265521307664) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 8043600154838469885976) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970954113170) (lf 963880283903017032) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204444672243) (lf 9002758783581515202574) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 114908697043081) (lf 900812295390167080) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416524441) (lf 8043591149838238384156) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 88519813693448) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 107762206408726) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 927853684363739212) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548465) (lf 1144016570537721886) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 91270270484518) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 135254024044626) (lf 3391773) (lf 3391773))) (node (node (lf 10846928735012546469894) (lf 8043681215233716191248) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14027432133) (lf 1080966176693944364) (lf 14027432133) (lf 14027432133)) (node (lf 16980517069) (lf 9076545756577952743432) (lf 16980517069) (lf 16980517069)) (node (lf 3162451) (lf 9224480037820018114642) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 19998818348) (lf 6346391613663047041048) (lf 19998818348) (lf 19998818348)) (node (lf 14966972619) (lf 7527091336166825705524) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 82472767504396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7526974222789667537028) (lf 927831143637172248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1098981675520925844) (lf 8855392002071987912728) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704738771093) (lf 1080981570796257366) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955257345633878072) (lf 7748308132271480815636) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182981059645553156100) (lf 819750800632234030) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091067) (lf 7896125283639350624284) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 10805739540) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 9224254824853300346902) (lf 2105597) (lf 2105597))) (node (node (lf 4093878293) (lf 1135039058432458864) (lf 4093878293) (lf 4093878293)) (node (lf 954875284611965060) (lf 7896017203845363302440) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 761945) (lf 1098989367538040865) (lf 761945) (lf 761945)) (node (lf 3457325) (lf 9076707902657212792870) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 6420223625954293252120) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 7822338320538517733428) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 747674510937079820) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113809185431691) (lf 918823944650850332) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802102669463) (lf 6346436651858344083484) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856315822162) (lf 9298113886230101524552) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204713140443) (lf 9002758786880050085908) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1237015) (lf 1116991674574110772) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 7379454321087469649950) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331868874) (lf 1107966880851607572) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3514795) (lf 11140481062) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 7600761199080276983824) (lf 4228112407) (lf 4228112407)) (node (lf 14027399305) (lf 9298059825442386935848) (lf 14027399305) (lf 14027399305)) (node (lf 2105565) (lf 5534662808028219293704) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 1126010965704917042) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110511187370117) (lf 3441023) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288670225) (lf 837765198403452952) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846528083) (lf 954865387798429750) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040563618382004) (lf 7453160223793056235534) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 44531361882121) (lf 954852741804097566) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639449) (lf 7822194192156302082076) (lf 3825639449) (lf 3825639449)) (node (lf 16577716439) (lf 8855401042256591503444) (lf 16577716439) (lf 16577716439)) (node (lf 14020102025499227619420) (lf 9002920916466635718676) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 100615985504407) (lf 117660227756118) (lf 100615985504407) (lf 100615985504407)) (node (lf 466993) (lf 7379517371482252951582) (lf 466993) (lf 466993)) (node (lf 14832804045) (lf 14093533217) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 115461874925636) (lf 3375385) (lf 3375385))) (node (node (lf 1319071) (lf 9297915697060171284496) (lf 1319071) (lf 1319071)) (node (lf 42336231399437) (lf 7600842279266732589100) (lf 42336231399437) (lf 42336231399437)) (node (lf 974887) (lf 9224047651573859532808) (lf 974887) (lf 974887)) (node (lf 3244363) (lf 9076743947946906239044) (lf 3244363) (lf 3244363)))) (node (node (node (lf 24740152582149) (lf 954852740864573456) (lf 24740152582149) (lf 24740152582149)) (node (lf 20535754803) (lf 963872585039921176) (lf 20535754803) (lf 20535754803)) (node (lf 46734814781461) (lf 963882482926272588) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672183) (lf 78072305303566) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7674638256168252850312) (lf 981877088682983464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12752224443) (lf 7822239228152575868956) (lf 12752224443) (lf 12752224443)) (node (lf 14564384981) (lf 666609719321985036) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893577273406) (lf 134150485868566) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 84628054252200188107194376) (lf 1135019267223158860) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515681) (lf 7896107270340352737310) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 141300800766002) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 16778215528) (lf 3359007) (lf 3359007))) (node (node (lf 100067236438178) (lf 8855391997673941401616) (lf 100067236438178) (lf 100067236438178)) (node (lf 121509793800333) (lf 7822338316140471222316) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980222125) (lf 882780300735184904) (lf 16980222125) (lf 16980222125)) (lf 3293523)))) (node (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 837756402310299672) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 918836590645182516) (lf 13893197967) (lf 13893197967)) (node (lf 1974481) (lf 91268860657676) (lf 1974481) (lf 1974481))) (node (node (lf 7527046286980976582788) (lf 1080953530968047640) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339772698647) (lf 9298239960631389061144) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 1117012566838542426) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641107641) (lf 9932521492) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117108525670547) (lf 954858789453594670) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 7896161312436369653788) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 88520618557460) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 9076707893861119770646) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 5829855753602429288464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14430101705) (lf 7822239234749645635624) (lf 14430101705) (lf 14430101705)) (node (lf 729169) (lf 1126010968322555978) (lf 729169) (lf 729169)) (node (lf 3162419) (lf 9224317884044176670758) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541129293831) (lf 3309947) (lf 22541129293831) (lf 22541129293831)) (node (lf 12819226791) (lf 7600815246673852039192) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 7896161325630509187124) (lf 14027448521) (lf 14027448521)) (node (lf 1675405039931916340) (lf 1107962482066341900) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 96217938911371) (lf 981874339434151964) (lf 96217938911371) (lf 96217938911371)) (node (lf 855785096552431766) (lf 7379454319987958022172) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384979) (lf 8043735291414593568844) (lf 14564384979) (lf 14564384979)) (node (lf 139105067032763) (lf 945837291111596052) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 30238247673863) (lf 918834390481076278) (lf 30238247673863) (lf 30238247673863)) (node (lf 12819292319) (lf 837764099294461982) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 747686058896179222) (lf 8389369947) (lf 8389369947)) (node (lf 3293455) (lf 11140923430) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 6346391609265000529936) (lf 6375858207) (lf 6375858207)) (node (lf 50033081294923) (lf 8043699242826365239336) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777825) (lf 7453124191697502322696) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 1126015363751493682) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261177481) (lf 734170311808974864) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702697) (lf 7527082313574408159256) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 1116994974384062518) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 107761669537806) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072136) (lf 1116982328389730334) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 837765198671888412) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 725156514947497992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599029) (lf 9076743921558627172372) (lf 16980599029) (lf 16980599029))) (node (node (lf 118209782145171) (lf 138550948683900) (lf 118209782145171) (lf 118209782145171)) (node (lf 1056817) (lf 918836589168787486) (lf 1056817) (lf 1056817)) (node (lf 14832738461) (lf 16375513121) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 137452107808836) (lf 3490073) (lf 3490073))) (node (node (lf 1368227) (lf 8855247882485865283600) (lf 1368227) (lf 1368227)) (node (lf 14027432139) (lf 7896017206044386557996) (lf 14027432139) (lf 14027432139)) (node (lf 7047028777) (lf 111059801817096) (lf 7047028777) (lf 7047028777)) (node (lf 3440973) (lf 945866979402203210) (lf 3440973) (lf 3440973)))) (node (node (node (lf 24740957888517) (lf 1134996725959720976) (lf 24740957888517) (lf 24740957888517)) (node (lf 33538661834773) (lf 7600959361861928157208) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632852) (lf 954876383183142990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371822262) (lf 9224254820455253835790) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14161207443) (lf 1144006675268616232) (lf 14161207443) (lf 14161207443)) (node (lf 16778756283) (lf 954865386053599260) (lf 16778756283) (lf 16778756283)) (node (lf 14564368585) (lf 747686058225090572) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889919) (lf 7748380190965030502422) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 6789122479188201341064) (lf 1080980469741125716) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9445588753034933305504) (lf 9298059819944828796958) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587355) (lf 141304022384690) (lf 17114587355) (lf 17114587355)) (node (lf 3522847) (lf 882796790993535014) (lf 3522847) (lf 3522847))) (node (node (lf 10920724719606218145800) (lf 6346382606463792283672) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695823) (lf 8043735273822407524396) (lf 1695823) (lf 1695823)) (node (lf 138554572898476) (lf 9224281838754483224584) (lf 138554572898476) (lf 138554572898476)) (lf 3490133))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 7600761203478323494936) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12322848423588720623630) (lf 981886985025830958) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114456239) (lf 639588116256112652) (lf 17114456239) (lf 17114456239))) (node (node (lf 112711552835723) (lf 774708756306296856) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716799950966136852) (lf 9298059816646293913624) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134705007206611) (lf 963886880972783700) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393833) (lf 9002956941965119864846) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 900814494413422636) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107765) (lf 1144016570403504156) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 9529729038) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 909809593067388950) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6107160605) (lf 1135024764781297750) (lf 6107160605) (lf 6107160605)) (node (lf 1459212463857270853) (lf 7895981175048344272936) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587343) (lf 1098986072023400516) (lf 17114587343) (lf 17114587343)) (node (lf 3522857) (lf 7748515307749944885286) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 103365905588364) (lf 7895918115857467949080) (lf 103365905588364) (lf 103365905588364)) (node (lf 1712209) (lf 1080966177230815284) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 9396092940) (lf 16443662547) (lf 16443662547))) (node (node (lf 43433863536647) (lf 756694358065217564) (lf 43433863536647) (lf 43433863536647)) (node (lf 65424633258023) (lf 837756402578735132) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 1144046259230720112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410180837560) (lf 134150351650836) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117110136348821) (lf 900818892459933748) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309039) (lf 9371909845535072895004) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356811) (lf 945837291111456788) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293443) (lf 9224317875248083648534) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413179532) (lf 9297843639466133225488) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1646665) (lf 1080966176425508904) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 1126015366369067090) (lf 1827037) (lf 1827037)) (node (lf 3326259) (lf 945863679390810162) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719405) (lf 6715389545532692463640) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 9150566944242804670516) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 9224254819355742208012) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837190414786698) (lf 774708756708950046) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1107989974220062870) (lf 8043537106642709839900) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804250415255) (lf 8043735292514105196622) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144052860663513274) (lf 7748515297854340235284) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 47832447049751) (lf 1116992774085738550) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 7379481342685233922078) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 1318962) (lf 8389369933) (lf 8389369933)) (node (lf 3490065) (lf 13556596786) (lf 3490065) (lf 3490065))) (node (node (lf 999903581619609742) (lf 7822131135164449013776) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 120410282221707) (lf 9298113868637915480104) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990819) (lf 6124985639985762959368) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 1126035154961088562) (lf 3293509) (lf 3293509)))) (node (node (node (lf 900812294652502148) (lf 783715955024183312) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174686381) (lf 837769596450029592) (lf 16174686381) (lf 16174686381)) (node (lf 981902380739747986) (lf 9371846809433940754486) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 66528440148023) (lf 135249460641806) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697059465) (lf 810740302842593320) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622761) (lf 7527082315773431414812) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 10805641224) (lf 5973401625) (lf 5973401625)) (node (lf 16980549853) (lf 9224480003735157653524) (lf 16980549853) (lf 16980549853))) (node (node (lf 963870386419859607) (lf 1117002669690388552) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564833) (lf 1080966175754420254) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 909818389160312865) (lf 6376087631) (lf 6376087631)) (node (lf 3293467) (lf 137452510462026) (lf 3293467) (lf 3293467))) (node (node (lf 3691372583) (lf 7600959357463881646096) (lf 3691372583) (lf 3691372583)) (node (lf 14832738507) (lf 918836590108311596) (lf 14832738507) (lf 14832738507)) (node (lf 16980517093) (lf 7453232278088559411208) (lf 16980517093) (lf 16980517093)) (node (lf 3440975) (lf 9224471026222716846154) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 828759099802173576) (lf 8855139800492854706200) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1712335) (lf 8855337970971087274030) (lf 1712335) (lf 1712335)) (node (lf 139654084542638) (lf 9002677717688710758412) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 112711552835717) (lf 102265521373208) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675520925844) (lf 7896134288639582126104) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470319253) (lf 1135023666813173844) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077753) (lf 6124994653782087483412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 1080958479508570156) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107381) (lf 8855337961075482624028) (lf 12685107381) (lf 12685107381)) (node (lf 8255152219) (lf 945844441963970574) (lf 8255152219) (lf 8255152219)) (node (lf 1056889) (lf 7453367393773962166294) (lf 1056889) (lf 1056889))) (node (node (lf 18925436958) (lf 1135026963804553306) (lf 18925436958) (lf 18925436958)) (node (lf 117111747322053) (lf 7379508369780556333096) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 1157540566511796298) (lf 778329) (lf 778329)) (node (lf 3309867) (lf 7748542329347709157414) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 3154436111) (lf 9297870665461944008728) (lf 3154436111) (lf 3154436111)) (node (lf 5436465169) (lf 7896107282434980642868) (lf 5436465169) (lf 5436465169)) (node (lf 1126035163149394130) (lf 747674507313201164) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 9961593105864873598982) (lf 819744752848519196) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93694038668630720082395158) (lf 8855148809891132719132) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232641470487) (lf 8855365006862502707272) (lf 52232641470487) (lf 52232641470487)) (node (lf 207816020156506) (lf 7231871355800711905300) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 7822230218758660702340) (lf 963869287243235380) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523341871) (lf 6641584558137745408030) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967399051474) (lf 1098959680723755028) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3416479) (lf 9076897045045469675542) (lf 3416479) (lf 3416479))) (node (node (lf 8117414157133615890572) (lf 6641530507245635469328) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14027399365) (lf 7822320299542938452008) (lf 14027399365) (lf 14027399365)) (node (lf 1826977) (lf 6124949611188743929864) (lf 1826977) (lf 1826977)) (node (lf 3359031) (lf 945866977925742642) (lf 3359031) (lf 3359031)))) (node (node (node (lf 84122371432581) (lf 3359103) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288703017) (lf 7895981166252251250712) (lf 3288703017) (lf 3288703017)) (node (lf 8855378520966094717072) (lf 900822192269885494) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664330421) (lf 81373390077966) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9346855575561) (lf 102265521422366) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655833) (lf 837764099160244252) (lf 3825655833) (lf 3825655833)) (node (lf 16577650899) (lf 9150566958536455831630) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 9224254823753788719124) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044239291965446) (lf 112162669617228) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 499769) (lf 8043591150937750011934) (lf 499769) (lf 499769)) (node (lf 14832853197) (lf 17248583748) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 16509747250) (lf 3211543) (lf 3211543))) (node (node (lf 270365) (lf 7600815242275805528080) (lf 270365) (lf 270365)) (node (lf 119860593516682) (lf 9298122875837170237480) (lf 119860593516682) (lf 119860593516682)) (node (lf 16443547845) (lf 7231799291609604079624) (lf 16443547845) (lf 16443547845)) (node (lf 3490121) (lf 9224281871739832057924) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13624270987) (lf 900809545336029200) (lf 13624270987) (lf 13624270987)) (node (lf 168228903354419) (lf 918836588766134296) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 981894682412531784) (lf 1744981) (lf 1744981)) (node (lf 136905775538391) (lf 9076545759876487626766) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 6493974569610265067656) (lf 918826693899681832) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622825) (lf 9371756723147742019612) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 1098966828892192776) (lf 8120901705) (lf 8120901705)) (node (lf 69827243728959) (lf 111060741341206) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 84626873552489231146975240) (lf 954875282128011340) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548449) (lf 7527172388865490616350) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 1107976778603741222) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 137453047332946) (lf 3440925) (lf 3440925))) (node (node (lf 100617059377319) (lf 8855337954478412857360) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724033677) (lf 1135009372222488620) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980517037) (lf 9224119709167897591816) (lf 16980517037) (lf 16980517037)) (lf 3195219)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 19998818348) (lf 6420178589958019465240) (lf 19998818348) (lf 19998818348)) (node (lf 1695947) (lf 7822239241346715402292) (lf 1695947) (lf 1695947)) (node (lf 1657395039200477232) (lf 6124994649384040972300) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7527046280383705464964) (lf 954852741401444376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 9298113859841822457880) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1117010367815286870) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554777) (lf 9002686729286012026900) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86321931657363) (lf 102266259660846) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685058221) (lf 8043699236229295472668) (lf 12685058221) (lf 12685058221)) (node (lf 6107586635) (lf 17248190484) (lf 6107586635) (lf 6107586635)) (node (lf 2105593) (lf 7748542320551616135190) (lf 2105593) (lf 2105593))) (node (node (lf 6241361941) (lf 1135043456478969976) (lf 6241361941) (lf 6241361941)) (node (lf 1026932878649892996) (lf 8043591156435308150824) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 761937) (lf 1098989370558283850) (lf 761937) (lf 761937)) (node (lf 3506477) (lf 9224281855247157641254) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 11879702695) (lf 6641584554839210524696) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 7896125296833490157620) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 9002758782482003574796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 96217938927759) (lf 927831143905607708) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015642742935) (lf 6641584557038233780252) (lf 105015642742935) (lf 105015642742935)) (node (lf 12617996333166656897046) (lf 8855401035659521736776) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140204713140411) (lf 9076545763175022510100) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 17044108140551) (lf 1144013272338382900) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819325087) (lf 7527028273677414498334) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 1125988427461771284) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 7822122127965194256400) (lf 6375596055) (lf 6375596055)) (node (lf 14564270217) (lf 7600977385056530694184) (lf 14564270217) (lf 14564270217)) (node (lf 1810593) (lf 78074452492296) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 115455700910130) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261111941) (lf 3473791) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703081) (lf 6715425574329711493144) (lf 7583703081) (lf 7583703081)) (node (lf 185823237144659) (lf 963872587053187126) (lf 185823237144659) (lf 185823237144659)) (node (lf 9150688575524852891828) (lf 9224047654872394416142) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 44533509398537) (lf 963859941058854942) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639541) (lf 7895981168451274506268) (lf 8120639541) (lf 8120639541)) (node (lf 14967038103) (lf 9298239993616737894484) (lf 14967038103) (lf 14967038103)) (node (lf 114852675792889672658288700) (lf 9076707892761608142868) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118208171548823) (lf 119859251011674) (lf 118208171548823) (lf 118208171548823)) (node (lf 466977) (lf 7822239229252087496734) (lf 466977) (lf 466977)) (node (lf 16980353237) (lf 14094180434) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 13154189380) (lf 3408153) (lf 3408153))) (node (node (lf 1319069) (lf 7895981161854204739600) (lf 1319069) (lf 1319069)) (node (lf 12249052440094493458444) (lf 837768498280562732) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8121098345) (lf 91268592222216) (lf 8121098345) (lf 8121098345)) (node (lf 3260747) (lf 9224317900536851087428) (lf 3260747) (lf 3260747)))) (node (node (node (lf 24740957921293) (lf 981874338628845584) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 981886983549435928) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 981896881435787340) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775308983) (lf 1098956382189010958) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252833928) (lf 1080956280485314600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 900822190525055004) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384969) (lf 725162012774154252) (lf 14564384969) (lf 14564384969)) (node (lf 14093889002893308837950) (lf 135249997512726) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 84122774184073) (lf 1080977171206242382) (lf 84122774184073) (lf 84122774184073)) (node (lf 2105529) (lf 8043681222930297585694) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 115459526115378) (lf 8523603999) (lf 8523603999)) (node (lf 3440927) (lf 135256305746036) (lf 3440927) (lf 3440927))) (node (node (lf 1384489) (lf 9298239956233342550032) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 7896125292435443646508) (lf 13758931085) (lf 13758931085)) (node (lf 138554573095116) (lf 9076680864566774104072) (lf 138554573095116) (lf 138554573095116)) (lf 3342675)))) (node (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 3288702989) (lf 7379409281792660979736) (lf 3288702989) (lf 3288702989)) (node (lf 1827023) (lf 927843789899939892) (lf 1827023) (lf 1827023)) (node (lf 1974449) (lf 9395650572) (lf 1974449) (lf 1974449))) (node (node (lf 1171471) (lf 1116982327987077144) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 6198817663272125448220) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406084) (lf 1135026965348057178) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153058410315284696) (lf 107762072190996) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 99516339658901) (lf 1116988376039227438) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091053) (lf 8043735265026314502172) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 882786895388745748) (lf 138003542139091) (lf 138003542139091)) (node (lf 3219847) (lf 9224281846451064619030) (lf 3219847) (lf 3219847))) (node (node (lf 103914386137229) (lf 837753103238496272) (lf 103914386137229) (lf 103914386137229)) (node (lf 14362984648) (lf 7896026211044618059816) (lf 14362984648) (lf 14362984648)) (node (lf 1056857) (lf 1157562556744679498) (lf 1056857) (lf 1056857)) (node (lf 3195187) (lf 1107976775717945382) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133852209159) (lf 3342715) (lf 40133852209159) (lf 40133852209159)) (node (lf 11745419407) (lf 7822176175558769311768) (lf 11745419407) (lf 11745419407)) (node (lf 16174948559) (lf 8043735278220454035508) (lf 16174948559) (lf 16174948559)) (node (lf 1675407238955171892) (lf 1125976880844259340) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 113810124955787) (lf 1080953531236483100) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974287311014) (lf 7527028272577902870556) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415315) (lf 9371900864724097204300) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578857179) (lf 81370840186900) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 47830433718279) (lf 954863187500105782) (lf 47830433718279) (lf 47830433718279)) (node (lf 17114325175) (lf 7379472335485979164702) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 1098966829831716886) (lf 6241869853) (lf 6241869853)) (node (lf 3375377) (lf 134151559610406) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550765582) (lf 6641539514444890226704) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 181424653697099) (lf 8855364989270316662824) (lf 181424653697099) (lf 181424653697099)) (node (lf 1712289) (lf 7748272096877392019464) (lf 1712289) (lf 1712289)) (node (lf 3522881) (lf 135247849914418) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261243017) (lf 734172510832263184) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702673) (lf 7822230218754297856024) (lf 11879702673) (lf 11879702673)) (node (lf 118211795902611) (lf 1135009372893577270) (lf 118211795902611) (lf 118211795902611)) (node (lf 8523817079) (lf 111060204470286) (lf 8523817079) (lf 8523817079))) (node (node (lf 82209907429036952849055752) (lf 1134996726899245086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 7379481341585722294300) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 630578723279699976) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 9224317874148572020756) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 118209782210711) (lf 139650460311678) (lf 118209782210711) (lf 118209782210711)) (node (lf 96718788214909369626001440) (lf 927843788423544862) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 16375881844) (lf 16980353181) (lf 16980353181)) (node (lf 3522841) (lf 115462277578826) (lf 3522841) (lf 3522841))) (node (node (lf 1368103) (lf 954865385248292880) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 7822239236948668891180) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 115457848393736) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 9002956974950468698186) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42334217805837) (lf 1144003925214478352) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299827) (lf 7822320290746845429784) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726246480931749908) (lf 981897980947415118) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1117028513516011702) (lf 7748542316153569624078) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 115458788458643) (lf 783720904101576748) (lf 115458788458643) (lf 115458788458643)) (node (lf 16778772667) (lf 981886983817871388) (lf 16778772667) (lf 16778772667)) (node (lf 16711885013) (lf 88520081686540) (lf 16711885013) (lf 16711885013)) (node (lf 17114816735) (lf 9002758787979561713686) (lf 17114816735) (lf 17114816735))) (node (node (lf 7969714099905612644488) (lf 1117009266760155220) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1613893) (lf 8043735266125826129950) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 909834887673495620) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 909818389160411174) (lf 3260711) (lf 3260711))) (node (node (lf 89464347826477860678582280) (lf 6641530511643681980440) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535523139599) (lf 9371900847131911159852) (lf 44535523139599) (lf 44535523139599)) (node (lf 138553767592108) (lf 945830695518486536) (lf 138553767592108) (lf 138553767592108)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p28835 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdac83082fb166504660f681b3026a0114020804301a6074c04f80170032005401c801314aa046450984ad1072382a596c5030d4920e601c906f007241dc0c88015002604a409980fb08de389428c882788b21dfe0c787f10ec7209c3b144ad8072010409a8a550366011400980150032005c0e980d3008607b408c84ad03a606cc09a8a5502320d8435482fd143912b601c804114aa06443bf907509591dfe0208045143e010c50980cd002e006401c80130efe3a7c83e8d151a2e0df413183f701391dfe09481330016024c04a8263071e353c6a6837d06222872256c6a905f6287208cc13503b2412408c8505205a0d8435482fd16b507b60f68191036604d402280410086034406981d3013e005c00c80150072004c41c84ad06c641843bf8b2d1426287c1738a19060a42047054b2d801e0bb417181f31c391dfe0c8877f14260b9c839477f86ea0dcc1b58191026a0ba41768b35165e1414182817f0262089c5968e21071e2cdc2a4877e895b20e40d98135008a010402180d303a6005c00c80150072004c52a907906ca12b483d8211142542060998e21071e28842a4819d0ee241fe39987df07b112b60098039002a006400b81d301a6010c0208045107204d452a907906c206cc2568e0b032241cc0958e21093a0a32256c1352092137c28085050a0e13ec5ba8b7316f61514387907f167e0c24256507f9c420e642f98394a0f306cc09a809f20f241ec509905920fb0db4108507b83b2046283cc191026a40b48399077a0b241d61878a1ca0e704a47054cfb99f633e41be505b84c60c5c113502d832204d4824902d09be1404282850709f62cfc5ba8b7316f60c242a2870f095b06743b6876f0e5e1cc440587fb095a11ea41cc1b3026a01140208043013e005c00a8039002620e482f80cd0322002c04981d3013e295482d8367023241c6509906f86ca084208cc17d209241bc08c8505060a2d2a837c1d902fa412408c811b0a0a141c5a58b7316f60b5c2a2863720cf0674143876f0f5720bc3d550658c521722816c1d920ca05f252ac09f03aa29540e04839836604d40208043013e417c41c8191036604d40228041008603440e980cd013e005c00c80150072004c833836720e2295450f906f06c20a2c50c8a1d060a0d8419282fd06661aec50d8a2f059640b2838c5c3032205f482485a90a0214140e1813116e60e642a29071167e0c243bf5071a0d618947ae5067832204d48309067143e41bc74e8eab0c520b0475482a9143541be09581290c8613f4835905d013941ae18b828ca0cf06440ec817d209241942808505167e2dcc18485450efd20e60d981350082010c04f883920bf0d8c1b5906105ea2cca41cc1ed002e006441c8e9f1d360774825483983da06440d98135008a010402180cd013e006401c801320ce0274049806d20be0d84835812b02520a3424e848f1ea63d5428b8a55143a20e419a80a5142d41ae1b38365026a41242d485050386084459a505f8322418482f9061032241242808505026241641878b5aa0cf027c833836106ce41ac0958129051a172c24e8f3720db07742e4506ba09216a42808505038604c4468828d20d3172c2e45067a0c241945098263042141960ec90490b7614042828131166a418e18b826306f9416e83090590622416a830c1d50381417e0958a1f09fa41762218a71871e0ee252ac367013e070c19b83410b5216248248a71014a295282cc2f520b2070482dca1d03062d6a599cb3305da287282cc1d503b2287282bc1d503b2284a82ac33305e9285e5a38183142d407680e874ea0a7205c3c650518ba23d92827cf65209b17447b047258eca1c943c6821aa09717342e4418383b214140c1504983b2060a823c1d5066e0702822c0130021410e22c9041878240fe3ea87f0a07b063c35787672077201c41e5039861a40b237bc8270e7512be385856f0ded12b625784ad0b4940de37c8682a06b1be430450338fbe206c3b850318e1615cc37b502f8e161bda816c70d0a960d7c0ce87b7205721143b64ffd8e22352630c835f1032206c3dd4839831e1d9439287d707851ce63f88213904e20e20f6c1b30082000411781ed04261e2438f87390e9e02bc0a6880187fa1f8e25583a48b33214440042ab90a21f8a14ec2171ffa0f020f6c043008206cc11781ed05560a7415280d103a6005c00a83090b3206743b6872f0f6e35241af459983660104021822f03da0a741558309002a074c068859906be1edc397879304411dfe0ce87710e661e5411041ed800207b40a5877f0ea3205c3a8500d8c564032800d001078540a6394821a8e431c840015027845e086a3c8cfff0ec51cb639687908e531e3c393c0030e521c9a812c3c320473ff410d5021906e1ce280fc4d102d1407641b87ee8fab209c3ea501b8f861fb280cc1930319405e139900f08b11fd640387f4a02b205c3f9501381f20042808c45b04ea403e3fa88070f49403638b871306ee0da433d867d09a60af2805c19300360452804c2a704e9401e38b8715091e1942802c8170f45400e1e0900180061f547ffc8270e411f4e3e983889ffb1e3c7fdc8070fb11f4e3e987c3906a1f0a7fcc7170e26133c33d4ff780d603840634ff580d600423c5c8270f153fce268846c9fe307741214435886a095c2f186189fdf0dec1bb81ef0411) (q (ReplayFast.packedGroup 6 0x43f62da85ad0a6143ee38c8c9aa1f3146c1e150f78d621ce422d4fff8d56409239dc1b3006602bc0018fff0e7543360e7810705b205d23afc3ad219a1d7a87ac04904a201dc84f50f382f604ba878c44d04da03d2877c021004606a2876c4430a9e170230cc7110c3143ae22580f2835f075c0d74775861a1b62099c7750ea904b60998007025943a60ac82e321ad439e2e6839aa1cb13dc2c0843d0b81423e1c0843107b1302e2d2908f037d1ede183870d048e302c3db90daa1c7139c09d8170a1c3074c03c85490339437e0e7830900ee067286ec36f06da111c04580f6a1b71c342a186390db51e4600187910311436631380fb091e11aa3a2c2dd09e616943a28170a1af13ec0c050d58c521b1a869c5cd073143461d982109ff318ac7fc50cf87ca01b404a50cd8f821f42865c1070a8a4222864c81d0e8f204c3a350c784b210e406d50c5839e0c34860c54b2132430436d508389a2058a1bbc37706e20a2c84150c3804a0ecc1cb50c190961dce4098772a17f188c2e450bd8766019a3dbc8430f6d42ee1b8836905e942e62e785c8a16b42d458350b781fa189c7f9477d8e2a1c4c2da85ad0a6214b431686c68e6f1cdc3be50b59942061c5b64bab90a21c5c3898cab0bc22eaa859c3b300c542c60118010a15f117425050ad8c6a0b5c14350ab85ae073c279810502e142a60e8854b020a4262850c80d214142260e89088a14f00e410847f98e2e1c4c3fc50a586be05cc3dc8759905e1d62851c7b906bd211621186088f271e4c422874096f71c645bd50a18a8e169284fc1d102ea037c3fec759105e1d0a39ac7350ff9214638c871306e20da484f47af90a21eba84fc2f5194d1d76409875ca13b01bc008509b82b2412284cc30d0339425e07d8468a0f718d483d50958e321c54849c5cb0bf142462d280db0e66203a847c775101142362d287458eb220bc40647338e661d123bac8510ee941e683c87faa11700ac1cd508982ea1db40ce50878e2e1c5438986230cf619f432984ab052e09dc807c457201e09c2842c17701f20592841c7170e2a17142e38652a0cf077410447498e6e1d2240cc1cf20cd1db63b688450ead1f3639988188cb7206c3e646558cb6170c32a5081804200423c3c7370f0d41f603680108c37096421c861aa0f70c1c36d4843908a210a3e3c8070f8d41e64178846a0ef1cdc3af50758e321c542fb507388b61fce00187f3102e1c8a838c7190e261822837c21b0f161fc282fc1b316c9416626883a4a05b145422c4ff18e26161c2e04d4f8aa606b268bc337038d302e19382cb06bd2df6567830b1609046608c819c96f71c4c3054b7183de090a5a3c5a5168e1bca5b7c5a5205e2d1e3d488089463075c2a98a30967f09740f7820e966f0c4c0d5c1d703552cd60eb831306660df223dc33b08f52cce50b852c965f0dcc1b18ff094ab0dac1b182f4947b18942e44a35861e0bd2518c57b0b8128be27e84a2944315ec5158a20945b0e3c2aa83fa945715342a7839a9453345c68a837c944b1c5c28186a694471edc1af4a21887a0ec42e04a1788ce11a450ac62d0a61213e42780a501462d1a427cb710142302a416c84f06bd20460ee82068ff3188c33e41c383aa070a3f0c2a51d6d1cc6314867a895b1cdc40a447b83de0af20e0c32b145105f6398882c823316943b688451015011629c804481a721143c940458aca11ea021c043008206cc022809f026a417a068c36b05e902460eb855d012206b2022c0390032005c0e980d301a2010c0208045036604640be81c120e212b223dc4e108a6169423d880b0ec321143fc474f8e6a20442d2470986161d3a256c1b3008200e400c801703a6034c0688043008a04640be81c1095a027c01c8041008a04d44fc831920b112b601c80150032005c0e980d301a2010c0208045036604640be81c1142627e450c8709095a41f40eb81ab06fa15742af8263144228bc50a83070e9d12b60d980410072006400b81d301a603440218045023205f40e08a1320fa12b23a7c54704420f643cb88130fc112b60e980d1008206cc08c8039002a006400b80d3008601140be81c114321c244fc81d7143e284c09a80cd00260df4131826b04ba28545158a1706061c440528a230e9e12b40d685370ab2157c5128a2f0c72088436d879510362122256c1d7034212b23a7c711060600042b185870b0228c4513832f145228d238fc74f0e3e1d840c44a29859619ac1af902f109f1ed43d4c851109d12b621e8a190b82137c27b850309fa289c516812f144a0b5c00580fb0c6e12b404b853914521cbe1e2852c8e13005c00087090e261c5438b8a31145e28b4183863505ae0a1c3d4872f0f6e0d7c1958a358312052c3b08837906e1d3a0e0c0390032005c0e980d301a2010c0208045036604640be8135013e07540e081c3067a0d042c48a55146a029451e4a5586ca00e441cc20703eb07740fa45bb9ede145c7b341ed908a1ea20bec135013e07640be904909be16a42d885bb0a02141428384fb03862cd45ba8b7316f62aa4387811f169618dc16b81ed095a15042a18b6f16fa0c841be81ad064a024459f8303050e0d7c3d488450f6d12b638784810ff21cbc405882b0b4a12cc34841ed84c6097459f8a1706060a1c3d4872f0f6e08c41af4119836604d40208043013e07b4354811906c6) (ReplayFast.packedGroup 6 0x1a046ba8515073a31ba1bbd1c30efa2ea214ec7170b961c54311865108de1fe48e18b7b04521c642da85ad06ee17dc1e88fef17561424295829d210e35d481183c0853b470c14e8d8e97571c5c38a86230ca211bc389837106d21b1417b8ba91b52421c6be48459756470c5bd82290e2a1c4c87d90710b860ff43628509043621143c74bab975617446d5429d96f608a438c87150e26172c31290950bee1b1410e83d10a120a7287ed025200f0ff483843778b96401c1bb85c8a1f7470c5bd82290e321c5438985d10c1241d46cd8d538bf20ff41e8821d1957451c1df4bab8d52470c87e91c5175621442eb8caa97572eac87d85d7238d2eae38c87170e2a1aac65285d719512ea65d48baa908b3fec1e18d5286f72dec38c871306f60da4422824297531c6438b871523921aac6528ca90bc22ea28e4d0fb238e17845d251c78e2e3272655c7170e2632aa8e2c37106d20bea8e1c7190e26105c304445588e611528e0c42d237f210c3de51bd8c36432486351bb86fe02728dcc3d10bf946de03683eb0795215e3f48856a36b0b9435251b383a6202c40487330eb203741aa8174a36306a40d68319025d46be2ac8313035946b62a68530a35703048d351a9838a071c07c909ca34f0d040e351a580be0bb40c251a389fa13d41cf51a18676467e17182bea33b032c062919b84be03da891c229224546661d383a2a32f210c51151958f1645da8c9c72904314646114918f852e414a8c6c33705e9462e00e9110a31300cc888518787fa41620c5c7230eca062a8c2c1c50195460e18b825b06f945562398eb4870f0e1c3e287d5077e0ff48aa83a4a30314040c0482d905a1bd28bfc7d507810e1e1c383a7074645562559154a2fb115c8bdc3a709560e8a8a3d1470fb543fe87f81f4a2f300646eb5177803200bc39051118e42454c3ea9110a2eb09d48b9d0050e45027604e8019002e3a7a04ecddb003e371204cc09d000a02628afc62d08d611a425e915ea2e3103c8a2516f85ca1a8a8b6c2a904e945ae2e88f68858f0ecc1d142c3858e0d8c1615169803e3a728b3c46f22cb44dc1c6516381f6122423551618ba23cf2888d111077d37361538dcca2bf147c29285c0a2bb17547c4c5d11f11456e2e78396a2b3001c1cd51578c5a11b28aac4570fe21fb43ea87c3077e44441c35153a26e0e228a8c02f002e1c8a81fc3c3207e11628a7c47708ad453681f83c28e7b1cf43c7514b8fe6115a8a4c7d3077d451e3968216a28b0ebc1d05143906e053a8a0c77b06bd44fe1fe81b1019544f63f4880aa27713e4351513982ee008c03351378f86000a89ac2e302c543ce87986f4a26700b43955131805a1c9a897c7270f4a09c2896c507025d44ae37f8608a25320ac42186d6a24f0fd41cd51259b9600647765123852e07d2890d0bd10020f0a88fc51707420e8c1fe84ab078640fc85e511d8a2e410682090bca2370ff43ea83c2a23308fc0f8511788460e8288ac517217a1fc4808878b052e444e10d822903e944461d3910f87fa0e82886c6250dbe1b2a885c63908ad42e631290b8a21311cc22b50f582ee04aa879c74f10b1438e11987990e35433622b901b0719432e28b83c3218309d43d387daa17b145c22d50ad8c2e42663e6880aa11f12742e7908aa0f7153c2974119839e0462831c43721e91d160e88744a073073c8604819860a206223dc2e108f520d627690ca905f073c81c482189da433240dc02321e5205e18390ac902b009485e481383a2438a407c541211d1dd63868774900f1c3c83d47cf839e42623e0c2e720c51a5638786948d271c3c349419d839e0672379c70b0de51bd638586f48de31c2c37840d983a60362348c70f0d21037e0e980de81b7074c06d417583a205d20b8c1d102e105be0e8816e82e707440b946d78e1a1b5a36dc70d0db51b5638686d48db31c3436c46178e22185a3cdc7c10f351ece40987ce8ef7204c3bd472b8f661caa3d3c7b30f4d1da63d987688ecf201c3b34753900e1d4a3a6c8070e991fa640d87e88fbf206c3ef479990361e623cac81b0f29200e41788028ff720bc3fd47cb905e1f2a3b2c8170ec91d2e40b874a901b20d441045a5902a1692405c80f0b49202640685a48f7b202c2d247bb901216921afc7bd06bd1c6e3dd835e80071c6c001472b8e56000a38ec71d000503760e980dc837f07340df50ef83ae43ba596c717165943ae0ed90eaa19f00a486750d783b2435a86dc30721b5431e0e990c68c371c4430d4d4f83ae353a68bc1d51a2d28b62218a2ca1e30b9c83540f783b603da078c1db01e103be0ed80ee81eb076c07a40f383b603ca0d4c1d70351069e0eb81a6835b075c0d641c983aa07220e2c1d5038910d63888434830b07640c2417f83b205fa0c0c1d9030107c60ee81f0a00f189c80346a78e2e1a9a0f9c1dd03e51a9638b86a48d471c5c35146a18e2e1a8234fc7170d3d071e0ea81c68e0f1c4c38346eb8e2a1baa874c1db21e11efe0ec90e881230c7404847b986be1ee43c1c82f0f051e8e13a87a3043112b61af85a5095a1efa3dac7b506bd441e1af87c10f7d414e13a821b0f47414c3d1510588460e92881c06b01c2025a880c0e1018543fe14b8274a0770a0423b8c3a8fb31ac481d87d88e471c8c00150d58e2a1c4c86a473d900e1cf2402c7e91036201241dc8171075))) (q (q (ReplayFast.packedGroup 6 0x429c0ba5229808e09541a48174a44f01cc06f52259012200c25c522383b607544e0825916cd2c0e0ea81d716d2061c58143e583aa075c1f2522183b607544e08439085e2d9c3008b5ea43f07540eb81d91402061c50e521da18e064c0b851418e661c6a5d5c139059e45040df4a2183aa075c35583e597562daa1b8c3e500520dc41e68a21072d486e2a7910ca3df0e841d283a7095647ba90cd2171d4e11d47ac521788e611dc74f51e5a4264792554c1cf03a607344d4805b15514856175864d0d4d125e13280f68923124424b82fea4270e8c21e83a4a4230c5c145520f800206cc0a5520d8c4641a2905c31f04b6089a904c6290d990dee1bd821a8eff47fc28c877ea40f0f3421d83cea40b189436e86caa2af162c38351278052449a85dc43b0c5a35a43169157217611aa857c47508b1420e26783a49afb00847fa473988b21ce4357417b82f6018267dc00701291156239901b08a93396258901097a3076c0ea80c4971f10740644b4b83b6075420c80c49453009c04a49ed83aa076407e9082807b076c0ea81d703b2001c9028cfb004e00f44d989a1138628a408389e9169642bc4f64b4b83b607544e181d91342058c4f5813b1a7528a667d802714510d263ac90a2868f0d1c1a48adf9afa06724f6c18713d900f667d8027007a28a61b7837506f20d9c5144a3b86de0d9c17d4a1f861a1b5a01eccfb240a2b7c0098007004e00840ec81d5143e075c50192071a9a07640ea8a1f03ae280c5c78b4b021e29fc8578a81241228ec5e88145007a3392904c37506f208425a5c37506de07645a54c0583f235625c7c1d903ae280c1ba81d506de058c8578a7f021e2d2e1458a5a95bf33ec0108027000e00141ba81db03aa075c1bc81d919ce05b40238d3b02c22d2c5548abd040e07bc061920b15bd2d2e0ec81d519ce05b469d8161008e0dd40ed8379020a48245c78b4b040e07bc0618c0524170284684520986ea0dbc14547178e2e1e92137c10504dd42be2de85b7215d481e0c38a82a40b00a467dc36706f20dd41b78cfaa3c311048f0520385ce0b7c0f952018b860c5c18d85fe807f1d343e38727022600fc1c547f98a9a15e43fc51ff8a32116a8fec1b31c9d47ee033806109ee112c17f51f985ba13cc0b987fd8ffa037259fc2e1167d47de16e8690a3eb411c19b81c7099a15fc23651f38a3211628f8c4fd09ea0e8a8f7c4572037406c1c5423b80d608ec061833d03e947ae03791eaa3db0e841d284f7077147ae20e83ca856f0adc0fa51e9889603d28f3c2e303e547961dc83a2a3c70d142c581c6a3c3097c05d80f2a3bf15f43618706a3bb161c8edc33f0e0d47661d083a5166b15e459a51d78b0a469a81fc515207d47568df86d6a3a71da43ed51d187ee0ee28e7c23f03e947362aa82fea39701640c251c98cfa1a0c8e3c4f90d4d47161768160a38715ec2c0846ca36b14a48ab47b98f7207f259ac4f71669463e17291b50d4e19c4834518387c20ec417f516f867a057c2c281c8a2bf16248a3c58b0c21440e23c838a9a33064c68c50fd8326338a87dc38d20361162876c1db03aa030a872c02b025543562c281c2a17713d42c082fea12b1be433d50878a520f3283ac6090176182a838c2e50d4d408e33b916ea01b13e4352500789ea117426e4fff85de1a9a7fcc10509ce05c27f7c155030136ae16b86350d21366e2c18d9a9b5303246cfc58502be0cf40e24d9b867e19e43834d998a0e0bc40c24d9389ee14140b24d8f89b60e926bec76d02e135e628386a69aeb28dc5c98107156d35a62a7855508d5356e0199021106e02bc400814e842b08548c14d53842a457a59ac21521d928c610a90e49443085451047c1842a28c22e0c2150f810df610a8b3485ff08542e042fd842a0df2149c2fd06c20bfa148c29306d60a420a9c15321ad2f4689b838a9757061c5824ba98f4e09ca5a3c57706622d1a5bdc3310de921462bb8331095921163d486f48ff31174296477d845243fa1dfc3fd0faa0efa39ec6192192037238ccb31173e04ec51c47178f8e0e2a38ac51b20491c4e01091028bbb145c22c45d9874e0e2a2dac473071516b62e290128a571464808437b8e7a02ba1bbcb6316a6050450e437180da0f941e5429d8c52137210ad1c306e2364c14e8b7b0e321c5c38985d10bb617642ee85d3042a366c5e883771ad108562e191c306e2364c14e87190e2e176c2ec85dd21f62f44311877d1aea08546cc43719ab641c41fe837116f608a42e1852b06f60a7438c87170e2a1c4c2e885db0bb217744288bd119b607bc7ff867d1b5514ae38a87130d8a1424812437196f608a438c871520e2354c83a429d853a356a1b4c21d0bf10a7642291c30b6a16b414e8369217643541b88d9f1b3208545d48ff90a5508568e18b7b0e2e1c4c10a8d8f0c5640341bbc1ef0cf908565bd82290e321c5c38a871306ee19f434085c3095617e410e82150f1e1e343fa900508ae09cc31c863719510dde8e18b7b03de174c6b44371908a0da45bd8229231e1c6438b87150e2619f42e185f90bee08741e88b7b0452085c3c78ffb200e0efa1b4c84506e20da41bb82fb0e2a1c4c31486c50a12470c5bd822921fa35d23becb7b0e2e1c4c1b8836905ee18a47f7867c86ef211486a8d7d06ee470c5bd87170e2616d42d6907106f63fe40f7852b1af2) (ReplayFast.packedGroup 6 0x10bc57c8afb0bda0f940da86ab036d06d60c381d703b626c40e5921f0ad62d14581843315f217b41f285f116fa011c12a87450db206d4423875902e52d160eb853d0a760f942f68af89607011c12a81bb837616943a480dc8e8b076c0eb89b10396165c2198af90be217b45be83e5220e213436c437783aa076c4e08745244609441258b3d168a17c45ae84330c060dda3a2c19903aa075c553853f03b6270406a921f05ba1c3c0e58b03216a28841bb8433087210bc5ae8b6716be17c42f68605167a0f945a283090db20cbc8cb4377833207540eb90b5144215a4553853f01aa487c279870f0b7a16bc1ba81cb06de16dc1b381d90e9e212c3ba83e50dd64824366862d249e1d1409a82c109ba0dda510c36f0b6e1aa43758a2097d7012421b8b63a4561692581c19903aa075c553853f01aa487c279870f160607540ed89c103962d8c5b386012442180c5af87bb168a0aac052840896c7072c8564b0383aa066406a85130ace15945af8b630c0236445b340d5833216f41ba81d501aa061c5b48b030d4d2e96379865d0d492c0e06a8199030e07545b485cb03aa233c91740d5833216f41ba8b0301aa1a9a57fc4db074506660eb819915fd06ee0d981bb211a05ca417c4f305ba42921a3c5d10d2906f62f385c883730e3c6c641b78c0242d20cdc439248906661ba81db03aa072c0eb836703b2255c5b28a7713c206641a3882f193a1c3c27981b90b96481492190b5066215dc0de8c9b033631fc3028c07241a092c050871b17561e64926823303be0afa0cdc1cb03aa2d940ed89e103b229dc4178c9d0e1e13cc1a3819903ae06e42e58957240a490c85a8331037a326c2bb81b7085e028c0cd825117d617bc64f854b0e9e212c36d419b8e3612b4399819b01b506e60ec8a77105e3274279870f068e06640ed89e103aa2d940e58ba51936096421c81bd037206d4196832923f2301c91a924c974b07545b281d7247220bc64e870f068e06dc0cc81db13c2072c0eb8ba5220e43844268beb00ee341404c85ed193e31be2a586da974b076453b882f193a13cc38781b70332076c4f081d516ca072c0eb825104962fac60392150be2180c64f8c77216a152c36d84330aee46fa417c5bd06ea1a9c2e58957245d0d1e0db819903b627840ec8a7703aa2d940e581d706b20b3c16e82d5249a3274612922d216a15dc1a386490c9a327c644854b09da041c36d9039109601dc03c874f17d631dc21c85f119350d1e0ec8a7705ba3274167924d0b7a41c20dbc1d914ee16f431881b7059e0b749269071193906de1b785b70c620d1c64f86eb03b229dc4ab85bd036e04040838c890952128c2e6859f8c5a17220dbc1db13c206dc5f582510332076453b81cb105e167c2ca84f321be32743b9923306bd20be0ed89e1036e2fac03b825103b229dc2de85bf20c631bc41785970a92151484f8c77191200e4538482f83b627840ec8a77036e2fac03b82510c6206640ea8b650b7a072c86f90890ede1dcc0238759174a05c47ff81b5193a1c3c1af434783b627840db8beb00ee09440ec8a7703aa2d942a5921d193a13cc16e9237020220bc0da8346a46f487464e8635184a18c4929521d8c6216f41ba86a6836f18c40cc81db13c2076453b81d516ca16f41ba836f242a327c386854b21c20d5412c8c9b0d4e17c464e8c770c6a13cc2198079184a0a54080819d02321dbc0db875902e1438690a8c9f03b627840ea8b65243a326c2f88c77086601e4870873301b602840519236a1c3076c4f09215193e487464d85f118ee01e40cc81d914ee0dd41b7877121c242a4080828f1849487638681db13c2076453b81d516ca16f41ba81cb243a1a9c64e52158332076c4f081d914ee17bc2fa8c9b18ee01e42a492150ee206740809253020a3092929c37506de0a3a90ac1db13c2185e21c8259069f1f3430b4199869e0d441848199060a06541868beb184a327c2f78c9b24a6076c4f0843903b229dc2de909f09da13cc64492151939494e0ed89e103b229dc1ba83790072011c1088ba4a4a31b6c21991be9a93096421c8d48a48716bc1b390bf0e0d426629e86d4908b17b451047ff8872426430d40d5a43e481431881db03aa072c0eb81d9116226c455392510ad642d438588450c8e19240968afd15c614e427682d5021634dc28d85191a4611f492187ff0ec233cc83b87bd01aa05d2422c1d503ae2a9c198856b07ca288429e86d5108a2102917d0bf245d49462d78367241a1c1a927c5bd06ea0dbc2db8101020e041414784a3184149360ea81d718b22d4c0c38af0a4970a9c49c52498df21b32923c62b099e11b2922c2590c2d42b612c84392159490e03683eb07992d2e0378b4aa4530b649145241845e32aa5e8c06b17a148fe2eb8b66a45741dc3a4922a9b2307541ce841716b6177c6c8523d8c621a9a91dc6f90d4948e6198832d216a180c603523798fe18146034b7b8aee2dea894d1290d2948d601c8047167e2e920dec1bd08720964256835f032e066c3a3875d218e06cc0b841bd84b206f290ec25909e60b741869235037b06f40dd81b706be1d1c3ae921ca46b0c342a5843904b213cc16e84ad0b4a06e40da8749218e064c3a2523383aa2d940eb8331065242d49168c58a46319cc352522f8b7a0dd4352522d8b7a0dd433a86a4a45705d40c980dea14f)) (q (ReplayFast.packedGroup 6 0x41ea92dc41507bd496614683190255495e0eb81db0125495627a84a8a4a70c3c146525185d204aa428c1cd10a1493e0d0812aa49b03ec14852458b864252921c40f0c3a182435a85fca4730fc40768096a46f009c1fc81a1013548d63d3872b029209d2919c31520a948be18a82f49b3b0ccc17e43df87be3672916c3b500c548ae10881f2a447170c9114c2595c630940c38b48a4530edc1d15223897a47c423447178e2e09ca8e2c2b3238a07ca910d05505ea0cd40fa521f8b6616e4254521d8df21b1290ac20503e548262e186090bce1b128fbc3410c21477e3438c28a34b15fc0e151998b8a170c2d4870323071a0c8c7867aa2af068409850e1881e437e30e860ca1b307640eb8128a17739d42e88e78a16b398c856c5d11ccd429e12f80f4a14b1e2c10d4223844a088c17e50958df219f2843c06d1755420e1da83a0a10339942398e60a0e315342aa83cc9d171cac3fb90bc9cd73a2c2ea85d11cd53a2e73785d31d15418e013812ea073171484050378a52421c85d83cea047153417f44a78f92129a803cda7074939a673485d31d01400e72c85d31cc53fe628b9002894f46641c544a5894e16c42524ff3852e1a0a7f7c2a520a5369e30386829b3b0fa417f4d918a5e00ea6bcc519202d060e82481831a9313ec1cf4c7784c2090a603c417236d2fae20b90829757105c1e58b7da3b20f3a5b8c41723dd2d8e10e809a968f1fcc22c48518e1621425a2c1d11755070638581c0905f07444174b3f83a6352259ec1d321592c0e0e9922895f707345a340d5859a03521b8c06d06e12be61d791828a6710ec299443384b210ca56ec0f921612b3e16a8ff8855f1924157404189e6010250fc54b143d08362e7802b093a0e62105c20d06e6082a55dc4f323ed29c607e8ff294430b8c7f749b18af2401a422c629206d1ffe31490948eeb152c3ba47cf8a961f3a3d7c34522ad1d262818ffe8e8b0bc46bc46bb89f2408a327c33923bd190e28291a48baf00641d4838a8a6b110407945338b6616e421e8397072a173c251450f86ca0dcc15e44338872036c864924487cb14d42d3853286ef0aec0fa435189de177c34942af86360bac14ac6eb0b621a9a0ddc5510dd506e612d8242836f13fc35341b5862a1aec375419983a20b54511410984ba0cec5b840d786e60db414540d5865e139c0a0866b03c205cc15887af0ea9010616e869280770354387819903b607540e581d7243e13cc16e81b50c62172c90280d7030e14fc4e088cf248642d42b4803b009210dc5f580410e9e0d44128884b0db62cf42f783e4807706640ea81d7036a172c90280d7030e233c92190b50ad2076c4e0853f0c62035490f84f30e1e072c01d84330e9e20c40db403b8332035c0c381d503ae06d42e59205119e490c85a856903b6270429f863101aa487c16e84f30e1e2d7401d80410be22cf41848077211204145a488350b92190c5b0404183aa076c4e081cb16ce488c21c8b62807707545ae8b5b03b6270427985bd0b7e00e4020803b22a606ec1dc882b071e1d845b081070901035e0da92050332487c0ed81d713620424024804100762bdc06b853b0a72143c57c915303722bf206bc19903aa075c55381db1362487c0da85cb240a22c492190b5066215ac31880d505ba13cc38781cb01ae06ec41888330e9e441c219843915f22c042f885ed16f906ee27981b78cbe47da06bc1d703b626c40cc921f0212011c55d81d5154e06d42e592051162490c85a83310ad60354279870f03960964128824b01ae2c045678add0f761d3c2f787af10960f9440381b6821307540eb81b50b9648144589243216a0664553856b03b626c431880d5243e0b74279870f0396042414a8b0103760d441288acf0be217bc57c925107c906ee0eb81cb243e076c4d881d5154e15ac14a8b01066206ec2198745108a2be214ac259087206ea084c1d503ae2a9c0da85cb240a22c492190b5066206640ed89b1243e035438781cb0a7a14ec29c850d0a1e142c5a283e515f22bf46ce8da7160217d432783e321b209645678ae31b1a34dc1818109071a20bc3e481370e5506d60eb819906ee061c90f82950a7614e457e82af03320a541bb818703ae14ec57c853915fa076c4d881b5160210e412c80d5243e0b7427985d7036605cc1a7875a855f075c1578af88baf076c0eb89b10872096416e84f30b7a16dc06e87430e8e1d6440e81750c3604042ef84a9071e2bda157c1db03ae26c42de85bf007201245388af6852b076c0eb819906ee061c4d881b5160215ac06a921f09e61c3c0e585d70ffd06de0eb8199030e076c4d880d5243e0b741ba83790072010401d820f167e1c9c0ef924d0f4a04e413982ae836b076c0eb819906ee061c4d8856b01aa487c16e84f30e1e07540e58b45036a2aec0db85a510161d3c3a490770fbe212c14a8acf04a22bec57c85ed14420f945be86ab095a42d4196860315b90a565a281d7243e0b74279837506de0de42f783e5100e2b8c14a8101214d2bee0ed81d7136216f42df825100f6037c1ec803900920dfc1dc8af694432d140eb85f10bda2df436c83e4836f06641bb818703ae076c4d880d5243e0b7438781d5086610bc57c8afb0be22b3c3008251216a0cc45108744836b06640c38b4503b6075c4d8856b01aa487c16e84f30e1e07540e58b030866) (ReplayFast.packedGroup 6 0xf5e2e58edb01f24ae20cbc13d003e045493c8475247247bc3d3841724e1045600f8479050209cc3d2879d0e9a1f1c01f880d2016044c08a838b071a18f40cb84f108620f5a93cc13d25652dc600f847516e149c694592ba87af0b740b983d7204f1f7c3ad47298e52409a926c2bb09b6493457f4efb9d6203e477d524d83e6190c0b34d3d801634f45d5523f806a1caa91cc01f08ea4b8269fcd3f175548de69d8baaa313174c7b04f71803a389209ed1891ee204f42e992b4a3fb08bc0d990271ab61e228ccc2a522e9462609e9189054a007c01b9174a31304f46abc5d31e951c762e98f68857300648c4413d827a0ae407d81350b863a6c74e85cb1d4a46442e88ea9099e466496e83a3074a070c8fe87490cf61ffc300923e827b0ae438e8f350b96493479f8479050204f238ec01f0e3a48dc6ab930ea46f1c7415c863108f20a04926813d827a09ca253c3a30e9219fa09ec01f0f4a1e9c3a68727094e044c22f8137027a2d346cf8c168e3b007c15c80fb0b9649c496e8e5b00664b6438e87c9094e0e2c25583a7221e49e28c4c3a9005e454a6abc1b3006609be39187510e4e1e943c7821b0f2208a40fa829704de052a5b1c00b25b63a8215ccf7125c63cec7b882b9104b36a473042b99ee23d246ab92a31ed2209475191910ba23db45b1801d003238946ef82052452001c0059199057208f41119239246e0bfa15cc00b03ea438415c82ff044648da5b1c1b300663dc4003800b0e4e46243c8878f07a20f540c8821916c63892951cf712545209600f847905024b6441252e39ee24b8a98ac1b306f54b8e0058d5717563d7a931c3f124c53ede38086c684770f4494042358ba63eda0bdc0070016038411d817b25c6088c11a8093033e0bf2988c4cf22094c2e114821aa5c703840058ff7018610840e25285882e0e9288cc42108220bfa87dc4d508420e927b8cf7126164c4487d9119003a00642ee87f70f4e4b8c2e992851e954b8e09a8e591e7a38746eb85d124b63d0288ccf7108e64c2c98892e3006e446472c4f718b964c447b85313806e4b8a7b8cf710ba63cfa988d0fb26164c4428b85dd0fe21f541e183fd074a12ac88a92dd1cb54c46985930f8b964b74732530d8aa214b2985d0fb03664c2c28b8826a61706cc87d851700664c2c1c291d38782474c0c7530ba1f6145c975d2eb0e454a369468274904b1f24412519989aa46628bfd17f07194c268a685dca60f1cac3fb87db22414c1628b914d215d4c0e39593018fee1f6c28b9120a5ff135497ec41f07494be60d9818ea1f704d487d801925f24aac95d8f611bba11cc2e88f6525fa496c72f52fda452354422881b3104e142428c85bb25f7170c37c92090d8a107c20786e305fd4be600e92f78016301c67c8baaa1f74bdc87d92bb1cbe11cc88c417b800e08140bd52f7806643ec95d92f588e64b8a979c2770322114c096816b029943ee87d846f08a204d400580ff0b962eac978c1d906de075c1ba828d025943ee20b90fa904b20941c585db0c7949a60058b7ca4b7441421184d524d10f7e92d85270a420f7a940c03322a5446621191ee9b534414211823f239e446497792811b514bbe8828423047e473c88c8da900ba0e82976c18f028e09d2975c765031d496e1e7925b07994ba6121860ca5cf0cec12152e58366209a5becb4b16f94b8e39592e18fee1f248be52df8ba63ce296ec00b220a08fc8e784231b3e032a91fc293247e2da296dcd1517554b66019872aa5af34c45d552d589860e8a914c4c324512df68f5841916f94b4e8af81c4a5a33d2407e8eeaa59f17447ea52cd88ee1162965c01f08f24592964c33703894b1e7aa80fd1dd94b162e68f52a5871f7c40552c1a58203f407c8ec6a5833c4407d8e90a57f4afc07e80f91d654afe77e80fb1d1d4af62e58f8aa27f08a489f52bb8b963d8a7b8c5cb1ee14ae679180fb1d2d3b6e2e58edb01fa3a5a749ce9301f603e478b4e939da203f47494f199da603e478c52b7a56e03ec07c8ef0a56f3a3407e8ea2a56b3a9407d8f68a5674a8c07e85cb1de94ac63fd847ca55f3a8407c8eee9e37172c78d52ad8b963b522eec4730bb94aae00e8e22a5533a8407d8f5ea54f173471052a58b9617347ac52a38b963daa76dc5cb1db54a862e585cd1fa54a7e2c481c4a53b3bb42e78ef4a537006c74f4e139c26007400d8ece9c27391c00f8e12a533018487580669dc311d42398ee0a52f04d407f5295a0ee2132949c5cb1dfd4a462e58f28a51f172c75a481f83fe1e1c40f528d831e1d9c3d2528b850209ca38bc4790e2d459e1e89166a513007c74d5287803e3a9a38bc2810e2d1df63be821aa50b0a9413a528383ea0b840f8528184d249d28a1d1430f3d49e60d99278a4ff3a7407c8eeaa4fb3a9407c8ef29e533b8407c8f28a4f7040407f519183e646440f8526fa4de3a9a93cd021106e02bc891814ea4ef131c3ff527583e207d41708210a4e73d2c0fc8f34a4e33d3423c8e9ca4df03e477a526d828640425a3c517168d49a60059268a4d7175c0179136a4d303847fb80c524cf0d040e250fb80160f3c1e5850907a243ea8bfd17f0f89191632286c6a4cb13d4250526387f20bfa8d6c57b2359498688d83a4a2fb45f41c5525f89a20e8a1efc06d07be0bfc20583caa4bb04ac0eb81a105fd41ee1e783cb0af2)))) (q (q (q (ReplayFast.packedGroup 6 0x4542ea8115023639a62e98f729c67019c0318269041137f6391900522d92dc615484b10a55050e0a1877e947b37f49778e84822b045408d803f147a3d0415484b122da14ac3d28f430fea065c22b84731e7d28f608d803f026a003c005829d25ba0f4c7b28e331cbd065e0078a3c822b065c5b88197023604546f5d1611e81045623a803f001e0f4c08a8f630b9218946f54b638fea1df20cbcb63032e4b5a732c6c50d96392e19c82f49c931b7432c4e33855212c48b680330366450a6adc1b31ab534f67ca85d11f21200628b90cb100240420cbc11b1a7a17441e992b88237065c09a927b023505ee2de817a8237065c09a803f001e002c14e811a82f716dc24f92f0823700fc0cb811b1c66007400c8efb02f604d47128ddf1e760a948fe925b1cc105ee1f2813501fe0a4c01d8e2525523dbc6ef851b02f61df4730876725f138de3d392789c67065c08d8e531e76065c09a877d25ba3c6c3934df98e4e1df26bcc00f241929de28b90428237003c01f8197026a002c14e811a85630f3401d83e705fd046e1588019003a003c01f85c90c520a4c3118197026a03fc1f28a771af211cc08d8deb1bf23ce415291fd1cd137e609a925b1c66174c7244deb8efa3d9c6dec7f523e535e67b192ff026a145c1e98d7924b6070c5b281b31cc935e672585d31c6d29de007803f0b9218a414986230cba378c2398d790236379c2e98df8823711cc28b85dd104e32243fb811b0f4e29dc09c82749af3003c96e83d31b790ac6007803f0b92188c3148197026a00fc007800b053a0ac46bc8f6308e647bc970842324f935e67298135223e4c0c1e983a700663ac4736925b220a38dc25583d522390ac61588ddd1af214647b342b19ca6447c15883d3074e3ac46f54e938f4e4c02729c03723311df63d2878f0ef935e601791770e4641cc5d4c763200a4bb2158c51705611ec623992e08e730f541c342b1805e41cc8bb84ab24c109ee239917c832f065c00f92b70e72363c0cb800f007e17243148623003a007c13d80f90562105c1bf84a507ca14642e98ee11dc91ce60cb801d003e003c01f85c90c52188c13d85d31de50ac6007803f0b9218a4947427b8cba49bc239928f0a3235e48f9882704f61fc43fb87630f4e063413a832905621ec43b987cf0e711c5e28a902483cb1b3c2ff4197832e00fc0078edb01f2363c57f83fd074e2ea42e486290c461c5c0f283bb24d2394c39481151d0d394e3948e5283cb3b540f28e928e2f3b7c38b8fea9dab079408a8fde83cb43e40f287da97533b6c57f83a71b1e0ff401f800f0b9218a4311841701f20dfc25283e51752146476a8475215e35e43f882810faa43e47b14ed58a323b6476a84731dcb0a4c6444ed99d6249ba5d4ced9260a3f9c1408ba89db33b647588ee497532ea491c4edb832e3b6c2e98f2083cf079c13a4efb801e419276dc197007e003c0058edb01fe04042e48623053a174c79685191df611cc8f991ef0fe21fdc1fe87d5247e108c1e18e549df7174c7944729806a1ca20f2c72d0f4e1cac13a81e504353ac6239901b0bb936461b385b706de0be46c84d3d87a63c620cbcedb007e003c0cb8d3d01f2363c57f83a70b92188c75892bf0e2e3e62758c3fd082e3ac275cc5171f2d3ac67588475260a3e5c7c982811af13ac675c8eb11d6a14649844d3d832e3b6c00780ff1dfa3c0c080920d1dfe11cc8f991ef0fe20ff43ea90f91a7a3bea0cbc3d71de20f5c0cb83d7261f0f4c77741978776065a1ebc0f907ad39ce211923f1ce54bde8b6803322e54bae20c83a49bf700cc0d98dfb0e453bfe75a80f91dfd4b8e28c92db806606cc97552d79d3603e477452d1a0ee216a95dc01d0e4d4ae676b80f91e394ad66a18baa9bf71d440a74dbd9b7a37ec0d99065104e14646fe52b39cb6417e149905ea55f3d043118f3e8e6f06fc39b885aa55b007c23a91ee853b105c5d583a50b9241ec2d785bd05394a8e1fe8d8ea527003c8328fb2a523108c742523788463a0a5b1c3bb00162d8c07c9236a51f3be407c8eaaa4fb4b6472f46df8cae194c36f84a0a4f3063c0a18274a407480c10a52718cf6493619f82bca237108c11f860ca0170bac8064f1b9de200cc73043d7a49a0ddc1eb8d8f0b12469a76dc00f007e41923afc6cf04ee19622d6c4db099e03fa1ebcd8f249a03041bb413d89b6441201fc03f027a49fc09e803f25a211d400f91ef07fa0f5c9828f4687af04f401f8b7125a10e2e2e184db0cfd065e00592371ddd00fe1c5803f032e04f4003800b0ebe00741eb85170bba1fc43fb927d0ec61e2c3ea87a71db616b41e185d30ba20ff41d28d8f0956445475b4edb8a2e001c00583d30782086c10c818d04ea0f440f3821d0322026c70b475f8716065c1eb874d8a2e177423987f1223647ba1ebc03f1db50e2e01f8197027a0e2c94885d307a64a3c07c929287a7145c88a84ab074a0ff4865912320490e2e09e83d6807f065c09e801f1e3611e414082730f4a1e743a687c7007e2034089838d071618f416e84f102e60f4c2ed875e9e3749e40cb8d3f803e11d48f783fd2609065e8058d3f08e6065c97b8417003a47ba0cbc197027a4aba69fc13d032e3c6c003800b0b9634fc2d692d69a7f04f40cb8f1b0b96002c69f42b38566485278dc00700163c6c2d692aca017065c76dc13d256d) (ReplayFast.packedGroup 6 0x16c1be871f16ba26fc0d48559072a2d846a5838116b526fe0e6814b06a602cc17180e506fa0014035806f01ce016c38f8b5d00b205dc09083951a5e0d8419f8d4f035a157c36481f105862d846a5838116ee18ac8b14353839a074c0a5806b13820d5c1a981d3039a069c0d68101023e04842af89bf138e272c31c90db108e1eac14347bf863a089a38fc55d03520fec09090d282970a5c8e687bf02ee073c0e68d071a7200cc38f814aa3a707348e691d3009e1efc08b817705c63adc287837d23db233c00847bfa39a474c02d87bf0745270618989c0a3a7074c0e69087138147360e681d1210e28728d7c31305e945f60d391af004604ba862c08b2189361619e857f0aa60714877917c9b030e047ce4b778b762dda697c1f10579349e2d481c484db11341364d1f9a3e360469384791b45347e6978d1f08ee3612697c47308ea34ba8ccc319217d45f60ad8010a2ef0cf47585173a3c61842843c31320a9121e2439086a2d707440e781d3039a27e402789a8a1370b8c84d4d9d85be367215bd173201108f611e82b6a2c304a409785590359426e27d909aa2ab15342be82fea287048c0c04fcf9cfe146c7444f9d9f3a145c28c8fce9f3b3f5c28d8fc88b7716ec7c5c51b0a323d7a75cceb91f3a146c7c74eb98a323ae25a2c0a316893ace7598f871f1611dc7574eb3a2864554759514388f211d47cc512b89ba13dc1d0511b8186438694f80c6a19b157c0d650c58aba06b285fc11f035542ee2c480b9038542ce3cd885a84db09b407950878c4e11aa840c33b04c20bf2839c5030d3d407631286590ca2140c17586a4a037107c895411382da005c0894fe98a9a13d42bc82fe9fcb11041d04fe3864206aa7d1c3d507813e5e22485f69f2b06842b04f938d3a141c0b281631f230cf415f4f678a0e0bc43524f2d8b061b3278dc57b05fd3b8e1cc839709ea473275bc1dd00212d161948b44838315bc0e04b3d8e222cf259fc711167d2bee3858afa9d034a1c7ac4e6f8e1a4312735c5cb032d352600e929a96e3009485948278a0a3522400c2e905191dfe0a18b7110020f4c7b092ab03ba177400c8ddd1afa397c0d98d510efe3d8c23985d11cd63e444138f651ece142491492fa8eff0774773920d1ece3d94258877e9cd72dc40a1880107a64aac0ee85dd003237746be8e5f1ec211cc2e88f911eca41947b34b718286004c2ee880103ba00440368f2d003a380c0d98417250a0e8425584f70efe2dc47164dfd8ba238aa5b8c143003a20047138cf903ba3b9c71484730ba2209c715850925f64192400c14300320074672880116e2174c6eb4b71828600746728801026a37f496f8e6f16e206cc7358e589cdf050c00e8ce50ba62002735c0e100d6441421180c51fee16149334dfd80da174c95a48019e7a35641528801210e3d82672ce270ba638725b8c51723a60e14413429d89620aa478d4145845e414a0a1c29d028a0f4c0a14a3da61a1b1a0a1c14502863b9c7718eb7147a051473780331bfa3f9251ecfe325ee3a020a1cee3028639ac5b84143828a3b8c04f8a3d0a32050c67284ab246e0e92771ceb71dc611cc93e92e09dc705140ee920d1ec53ade6d48144947b0dfc51e929100720e848f68449223539be2e88e829cd700cc9718dfd1fd12dc67418b711d0905160a2901c9753174c7f147518b5214b20a4c31105e9051628b81451d161c845d48722828b145c0a2818f0ec61e843f88275029242f20a2c14524d90a7614e8e6b1cde4b6491c92e108e63adc77380331bfa1d447714ee78c4a172c8364eb7806637f497187511dcd39be5be90b49cdb18948344e6b853a39b473592d924724b8423987511d4d39ae7358e6d83ba4832735c45116fa42049708f970ed21e9c39583d124f21424322c41707910a7614e8e5316fa191425882a91bf639aa3c8c00d0b9119165be8e6f25b21fdc7ca84750ea23ada14ece53053a19145be901a853b394c7d19065026a114414e90bf1cda11cc7c9429d80de0a72322cb7d0b8619123a8c0330e4640143a8846f03661e42322c4170df240d4308826104860d8c19d8335239219149225043882e1be45d5861106ce0de4121452b8dba1b120a1c5190a56050c839501d9ca63ce280dce5925c63d0a7d1c00d1ca64ad2736cfa325c639b27c9cf931e851e4696d879125e609ca7f2c3d30e561ec47f24feb8a2e3fa27f3c1b311993ec62558e8a9f2f0e3486692350f913e5620b87e308ad3e4e8f98f910fee1e9c13a82a51cb13e4628c92e49e5b077484e4f29886204625bec06f16f93c8636e85fe9e37450c8b64f1989ea19fa0a5c1cd03a2052a781c01d0e551d7e802883b04e61d7c3574ce58552339277fc21d0bfd177622885dc9dfb1b742fb4efb8ba23a023c9c79304413b9613480f49a7f407422b45dd9a7e04d4005800f007e0a7408a8f47022a39dc2ee8ee19aae3cd273bc5d11e9517761bf8d3f022a145c76a93010ed239dc7a78d3f026a045428b85dd0fe21f541e183fd074a43541dd803f001e41941f292b29cef4be40078e77241a42ea76ac423220a08fc97783a109ee43841dc4e7388960ee269fc1151daa4ab420b8d3f1ce63c1c7bf83d71db73ecc76cc5d11f6139ce00f92ad2472105c7394ed5822a49fa08dd16b1ed9045608d811522d5046e08a811b1ed93ac617082be822b)) (q (ReplayFast.packedGroup 6 0x164c3f382811abd26be284839e8fcf0dbc1ba828f0b6e16f425181db03ae0de40ec87e708ea11dc6c38b7119de26e44ff89af008e08446ba49b98b5e076c0ea81d70b6e07640838193143234140c390cf0a5a298a3f3c1d503ae2ba45a68187202d164e2c9899f0fcd26d62d78d908b27164c6b549ad9b2e348c9658d7e933f07540ec83d709b6058a3f5c7eb18c604ec5aa47eb828204e45ba47e79b4a17446d045a1854a0ab46bd45938ba6368201ec1db03ae0dbc1bc82270fce168401e85cd0052164a2d0c1db03ae002c67d403d8fce0de41b7822703b6075c2d0803d0b27025400685930b9100f61bc836f044e00846a680730b7a16fc01e45a19a9a1f9c1bc836f044e01cc2de81db03ae16fc2d08095004200f61dc803d1ab20ea467345a186f20dbc1138d4d0b96001403585a10fd526762d785b713391fae2d785b71ab234243f5899d8a5a124a3f5cd5f03ae07644ce812b1a2a11e44f687ea933b16f41ba836f0b6e12a414690d88fd7076c0ec8d3b24d64b6467387c90bb2018a2d0c0050b9635340ed81d90032007c67385a11a290eb62d785b70a620eb23f3c78506f20dbc11383f71a991f46314921c8f6707e46a1479ba32a08623c3d2db19ed1e1604385f28c1f076c0ec80628be70de41b782268b434364878806088c70dbc1b382f4875b28ec01d408f8032007c6714087810e0fac6a8408786fe16fc2db83bb07f617cc0478087075a118a2c9c5af0b6e124c50a85af0b6e14b2249c36f06ce0e7a1d6c1dd20da00442ee83ad022a35da1d6c36f06ce0eb2231c5f1043a0f441b38463037218341fe8d4324823422231c5b70b7e0dfc1dd83fb010e076c0ea80c507a216fc2db837f07760fec043821d07fa43b41148caa875b118c1cfc2f500750d363fa8ffb22410d26249849905fd0bee2af81ae858b1554251420189fe44b20ffc50102cd078e18a82fa834f13ec280846882b714048a14151a41a1a9a0a5c1cd02720b3c1a4816e822f13d42ab82fe82130cf40b281c281d705940e240e58cfe1c1a05ec4a122b6128a05ac12121ad014e02982e3016a0cf40aa82bd00a602d40aa833d01d60b8c05e8059133902f602980b502aa0b8c19e80eb017a34bc0608d9f074902f602980b502aa0cf407580bd03de438205ec1df016a03ac04f80e50b460d6c1a68593039e074c05e80bf016226b44da840904661e6c3f540b5839e03940e6805303a626a402c8a9f01d62aa48b585a30b420d6c1ab8593007204243f3811702961974452809f05c60eb43e8878703fe077c2048aad016a00440a882c506662a9a0a5c10910aa07340e780e50072014c075916b1552074c4d48059153e22942d185a106b60d5c1a6859302962ab405a8011075a054417187d10f0e07fc0ef902f249a2aca0a5c1090fce03ac04f85a30b261022084c1cd039e039401c80531552074c4d48059153e073c0e68109022f229408b41098f060d6c1ab820081d7014c07281cf03a6073401c80eb021226a4554805904da2a7c55785e30b4616840a540eb80a6056c075833d02aa16240e440eb80a603940e781d3039a26a455488a500b22a7c07581178bca2ac4283918e81d7073c07281cd00a6074c4d48059153e03ac5548039034e073c0e68a9f0b4616841ad835703fe045c3c241a783be4b9c0f18aa282b7014c07281cf03a607343f1815b00b60e820adc9a922de26e2084c053067a0554830405381ca07440e781cd13f20cf4084906103a2073c07281cd13f204240e9899b034e112c029826d01e6097c5008d170b16183a029c1cf03a2074c072899b034e017444081cd13f2056c084805300220cf414b808300da071c502857f0b12283450383bd1a1a0e7c8298d72873f08a411781f11acd069e0e881cf01ca07344fc810922de280468b8589073d014e0e781d103a6266c2d185a100720084028805313f6280c1368a0f02bf178c0a5c435103a045e3d983ac8213073c0e880e51102074c4cd81cd13f202e4058810902b6057c4e380108213073c0e880e5039a27e419e81c5039e07440e689f903a6266c05c80b7228d03960a5833d0212045c072800b000e056c0e290610b4e16240d6836b057a069c03081ef018d069e0a580e5067a056c0e285890b16418405b861081cb04240a5833d0396069c16f831905fa267c07281c70b4e06b24cfc11703a2074c843899e834f045c0e881d3034e0c4c4cf8a1d1382069c189836b02960cf405b8d2f02be272a50ec9c1034e0c4c08b814b03a2074c4cf80b100a20df24e5c1170296074405c80b106fa271e029839e9383045c084814b067a07440e981a706da0c4c4cf80f30b56071a0d3c1170212069c0119160822f052c19e82e302aa26fc08b9061038a169c87789c1017a00424e0c14b067a0554969499d816e34ba084c14b067a04241718155133a26fe0ee82bc933b052c084811702aa0cf46be9060822f055419e81171a4e2882084c02102960cf40e881d302120384035806110ba00440ad81c50b1211ec7fb410982960424843808100420cf40e8906102b60df64478010821300840a5833d03a2074c03082e10212267c1be91e3038e09ac307c5890c1d1c7e132822686a70224113414ba3a6052c0e881cb03a60734005806b06a626740728a1d062636748be4353829601bc0358005039a0b8c1a980e501ce) (ReplayFast.packedGroup 6 0x2b4067403d804216bc2db81cb0a5a164c1b3817b011e0dd416081d903b62dc44fc8379001a07740648811007a495c0c589c70b4223a20e5c1cb0b5e05ec2de808f0a52137494241cb96960d9c0bd808f06ea0b040ec802103b62dc42d783790e0e105c308922b048502b605689f883171ecc67340cf93f207540ec8718815b02b40a3814120ad02b64fc81d503b2290409c8b38811f00842e680ad17d6023a064c9f903aa075c0ec88af110204e4452408f815a023c4da9065001a2d2c82140ad933a05ec1ba8367011e0af401085af06de16dc31582f5075a00ec06484cf166602b400790b881930dbc1b382f500760eb40bd8375011e0af43fc8844815b16f41ba86a70cfd023e0ee8463010f18ac2e4407d9a5a34c43438d3280d71e4c06f4021804201f41f58b4b1a9a021c6818d11003a03240c98d2d00d6023c01183a70c1d023e4fc8d4d047601f2035cd4d13f200845a580871a2200cc03e83eb1a06007439086f7036616f42df83b919da033c035408793f2008403e83eb169635341e882b9010e0e9c047860f19ba338400e80c921fa00845a58087074e023c307818b13f2353403e83d1057200841f581d703b2337400e916508de04ac67480fb0229023e4fc8d4d00fa0f4415c8ce70026021c1d389f903b6076403489ed07420e8c1fe84ab011e1cec8918dfa811f00845a58d08810f00845a589f9070a008403e83eb1a9a0f448a9801d19f101ae88780ac80433534043802100d6023c2db85bf00fa0fec1e889f9039611e4965838d005e062c3e28ceb077e2f420e5c07d00d6353401083d113f2338c15c8d2c810f16fc2db807d07f60eb46a68785141a39b403e80211a9a01ac04783d113f2365c677802f222101ae6a6802100d60064673406b804216dc2df807d07f63534013808700d6062c0ec81d70016459c095418b853627e2010c07d1a9a16dc2df83fb06ea075c1b781d913820084005899d03164364095848f0519062e2db85bf00fa0fec6a689c103b600840ec8063074e01ac6a6807d07a227e468a8d09003e4a02064c9f900661c8c3b287da80fb3534064801d00fa33e40ed81d70fcd01f603e899f0192007400f81cb092503264fc836f06f2087c03980c90366089c0c5449393f234743bf8d28819301f406489f9092601bc4cf8d0f0efe342a249c5f30191087e064883f043e05ec24985090f0d20fe064806d0be7105c1e5418b8be6062a3edc1b3031117ce0ed81d503ae17cc5558077138917ce0ed81d503ae01fc03d89a8819301f401e879b007a03242f9883f0fb616f42db84a903b6075c6918d97135a064c23c8a07136d1f6e78187db06de0d9c4d78fa2907f4bc42f980c908de45941ea8d50819317cc0ed81d7007a02640648d008f37172c79040c983b6075c04c836f06ce1e6c67889af01911e6e4fc836f06ce26bc96d45f393f200dc6a18ed513f20e160198d08853700bc0198ce0843f47ac67841e58a364b6a064c1db03aa1cac81487db04520f0c1fe80c88317076c0ea81d716822a8403c89bc826f00cc0d9818a80fb16f41ba836f0b6e0d9c17b81e5136a17cc09b828f0952087c14d81d703b201f4698819315fa28040858ae280fb075c03e8d37032611e457e429b83ae361c690828103262b8a10fcd4d03ca16f42db813709520dbc1ba828f0be626d41b382f70536087c41f8d04843f076c0eb821e8537076c0eb8cf3043f026410e8384826f0eb409b81cb99f2076c0eb806d145104de2f981e51a9a357c1d689b506de0d9c17b801d13f200ec28492db00fa2d2c689407d803a27e401d8e530a120764507838500fa4b6c38686d3043e1ac40e58767257606340c7813700fe29ba0e5c9f903961e3c3d2821b04ea0cbc14d90e28be70dbc1b382f7007614244fc8d71075a17cc3cd483f88f20a0461041e5936a280c1b7836705ee0eb40f2879b1a9a27e401d81db03ae0e1410e8099107e086c1148a150f4a09d414b82a503ea33f250ac50913f2076c0ea876725f22e3c678483f93f200ec28481d90f1e1e343b3900525f2063c13a927919e204e4393806f111e41121c2c9f9007614240ec82190f461e3c3c68767200a063c93c8139028e1c9c5378a75070a1174539479b875a27e40ed81d71ae233fc0368099138208743cd8ce883cb0eb41b7836705ee00ec28489f903ca35c42f9c01d25b62d2c68541e5807614244fc85cb142a36342f9807d03ca1aba03ec83d107e1d9c39687a7031a086493c807d0e4d17ce03985f2942b172c039836f06f2089c01d850913f217fc3678d65141f1abc41e883f0ece38dc95d4a038b96003c31385c89383008450189c0941b00340049256842f1e2c10b459381f6164a503c07b15a9280e3c2925693f305ec69d49ed86ea0de410449cb855235ba4e3cd1919f927060ed81d7004202523d9cc050f6635b2043c1db03ae495c043809482f705ec6a349b9959627f40858ad4933f0dbc1b38529073d05ee4f6817a8fcf00f404c459383ae076424690e488c741944da417b86ea0de40bd8463001e26d42c9899f09b642e410480070b7a076c0ec806123c9164e2c9846302f617744da800f2172362c2e88d8288c7164c0ea81d902c2058c255829708c600ec284901082f7164c0eb81d90fce03e40bd802b02564364237827703aa07640b08163052e12ac80747e79a2a))) (q (q (ReplayFast.packedGroup 6 0x24b42e385c50cb211ac2b0897587e6230a4b4c0651249230e90c8f551ed611e4751464d80ca1932460c5c70d9616ea45fc065001e00248ab449380ca171c2e2849291670c44113487d85da0024006809b012a098c02c88108fcf0bb410447dd821605d23d9c36b04111e4e28d89568f0f019449286e305250ac62e3831105610ef621483bd080d1dc682a82f5127e0cd40f0891c8e7700242e283f30735193649282930b8e17142aa854d0d8a0ce417a83110bfd01962e3864d00ca1cec3b8921b061e153c72586c48ee3003c39d854f0526171c6b4895707ce16ea373c29311610bf6373895685630bd414983390d89019632680650b8a0ac42ae85fe85630ac417e82910012003c09582e9051a0c3c39d854f12ad1cee2e280650c9a17fa158c2fd05220024007812b0b8e0bf4007850908d60ba4146830f0c9a1b2c2d985b1001a169c15885ba8dcf061c467464d85fa003c004831b0abe1b9c148925105191376485807f12dd068603b8079121101960d086e700c9068618b82fd001e0024148906b06e60ba4927822680cb0c5c17e85c70b8a1944175828b034214240328f950935019618b85b10b4e01941a7c379044d019626e81cf0be20bf418b85c70b8a1944175828b03420404318834f0b6214dc1b2824504ca096c131864d00ca1a943b88981132a1c4421c873b0c1619cc4c347718f9e1dc43b987331096287c35482f711d625644a684390096037a326c87d0f9e1dcc4258a1f0d520bdc436406585fa0d3c18b85c70b8a1944175828b020206842f884dd04b601941f481cf001e142423586310c9a1f3c3b9884b1f16287a326c2fd0c6214dc4c089950e2210e439d8987073a1832032c26304b609940e786310a6e00247378981132a21f447d871108721cec4c3860d073a25a4032804b0bc636ca26ec5f10aba06842848631062e16c42d383790e3e089c1b2824509b9068632681a10aba153c45e41a1862e171c17e85c50ca20bac14581010c620d3c29b800f001200341cd849b0342025409588b9116a1e1c3c988b28c9b0c5c2e382fd0b8a1944175828b020218c41a78537001e00240068191025619344c789810a9e28ac4ba849b012a1e1c4b4879389d20e0440784810ff61f723c3c5b30b62016c1dc449b8b8a126a326ce6f069f0c5c29b85c500e61c7c1138365048a0dcc133828d0c621b9c2fb855d0a9e1374326898b131e21dc1868439069e1b6a326c31700e6089c1b2826706e60a3437385c50bee0f9c326473b8aca114c27092b1101119362e3800f1ad20bd490d85ba89bb22f4461885f117e1e4c21c9099069f0d3c42442fd8b8a15542ab82fd00e61cec18b849b8bee099c11342fd8a9a1e1c17e85590aae155400690710b6616c42d385c50f6617fc318849b0c9a484418b836305920b9c17482df0fce22f44618881114e2304457879309e64264423817d0eb22aec34a865d0cce179445d88b309ba0ee409a898d807205ca3f3c7db0fce0bd44c7910d0b751f9e31885a70a6e0c3436d884702fa0bd488685bb1286263455d865d0cc61c1c4c847db801e002400682f506f91ece1488123020215343c385590aae15540069071001e00242e285ff062e41ac1b182c905d60b7c3d987e70fb622843e7877310961dd4354883f85ee0df23f3c9970f9e1dcc42587750d520bdc4ad47db8b8e13cc3ed87e705ea1b2a3f3c2f712b91f6e2d387cf0ede1dcc3ac884b02e21dd409a81c51f16250c09c88d88f670bd445847938d520bdc45847878b8e003c8b1848705210bf62d985a705fa0d2414847858b8a17fa39dc5c50aae15542ff4721866e28d238cc1dd1d2e3ad41528ec08def171c0ee927105851a4e6f48e01054e37c216dc2db0bc21a4a340c0f50d0202e405d8b3a8d032d0c05b8bd48c1f096406e45f39b3618422e0c3a5242615ec0e540578576136c0ee83a5074607d40f9801100ae479428186070d0116fe07c817702c5080e1018205036d16f62af8fe28b6f37646f182811b8916be31492488b4316041cb843b077d164e23491ad08d9124e37386588923162405c84412176071c1b0836306ca0cf407a9085088203d40798177004603e424881a1025204ac24d828c892305dc01184c503960ed47f2922c88c7002c0634461887a112481a43df8b8629c4268818a8043008490143bf80423b8a1a4c0210691045e0108116875b0084840439f804245521c6c0211fd10e160108d9c86f300849314375804244621b8c02125f50dbe01083de86cf008481b42ff80422eaa111c02104450bf60108490857300848ec429b80420dc2147c02123f508ee0108b34843f008457c4215804208520edc0211aa507660108a3083af00847f841d5804217020e5c02105fd06de01082fc831700841d2857b242611a4911902282f719fc177864b036d033e01083e321ce00145d540c98a2a4102056c70b0656428a047c0210a9a128426792131e360e9203ec3b324bd00f6012909c807746d4294800b079d00860ec802103b62dc41ba803d06f208441b7836705ea00ec004817b011e0b042de85af03e6062c05684dd08c2412a01ec36f06ce0e7c1b3817b011e0dd416081d90042076c5b885bd0b5e075c1b785b706f2072c298852d0b261a9401e90b9051e08440f9818b1a8e032455c8ba114722e34082807c819327e42d089ca815b) (ReplayFast.packedGroup 6 0x21220a5c0bb165d0356032800900ce018422581cb0072003c1b5837306c60da440a838709420404094819101aa239448a888912421c34183864d074a1624210853511922064194824f029503561b485c7001a03542c085790b061b141e782f7117a23040f088ea9183077475c895681ab0da42e383a50af6161c20a86c505ee035445ec5bb128503562e386c511d607740f08eb91322226c06a89828f730194004806700c2112c0e580391246222c4738387122619341d2892f0b0e035449b464d8b0219321c3c5c506d60dcc59780e116fa089c51685fe850b01940e583690941050e34e806505e20024177806700c2112c0e580390d3218c42e3800f0b8a077417582e505920dac1b18659070e04bc498839b0286038459787b911820a1445e89231226239c0f08f891f1922f60048061007223fc44688bd11d123fe47f896902163b341538eba92d322140f0888891ff077479b48c180e6003c004800d0dba0bdc4928305106a0df2142c00900c218c414288ad011224943cd82f6850b0024030803903ba2304474888511ca229c0e884ed02160c9c044817511c61d5c3ae8303048e07b41af82851a360a9c69a48c183ba22f4446888903c23a6c23a8f3a917b0774276810b02ea1d5c0f682870606206445581e11d3522ae4818089115d206647f808911551ee6039800f001204bc030803903ba24fc49688f3112e25bc48e81d10492078419388191172022448583031a8a1ee240cc305020a15240ce8d1b205606620a1c2f100120bbc033806108961a742e282eb12620e6c007812f00ca072c1c385c70cb218c4164836b06e60d8c8758227035e47ac21088c1074a02dc2bc858309ae0bd436689691032050c2dd897a903316ec45e4143984a00e415888191a923a3475181431d3925a600485c507363e744ab49318012019c030844b06e624c487583b300ca2df41fd49318b8e171432c800900c200e431882c906d60d8c039808d01161b7417b8953116220662a28931106a2062498c309060a2f5a40cc88b05622062460c3a50b0a23043c880ca918319043379072917f2f0c2a08bba8fcf09ac0ee87e690fb077475847a38ae215dc4c4478789be1404283893f128e1dc631b82d70d211cee199919e8dcf107c1d286e7001a161406582290e763fbc2e98fbe8e77003437385850196160c2bc85c70e761b343628335245d1cee2bc82930ee11b9e2e381dd074a15e42c186e7045218241308243066a1b3439d87718f26135c799473b8b8e1b347f787931f8d1b9e1d2864d8b0618422efcc770c1112262e3800f0911158627e84688ab701941d184c506e9137612e824289271ad42fb448989fa13dc23443f980ca0e8c1d0858107d3103c0e543cd801e07740b191a102d10e1e2e3800f08d215e423543698b8e003c26483a50af611b2188c1dd1e02174c79542b1821e042c440427d83ba082a13cc1dd1d363a7c6e28ea5075207e447641a591ee23e42ef88ec821304240e340658b8a01942aa8557034a09e42ff41a580ca15340d2827d0f26003c032854d090e122400690710c9a3d1c75082811ec509f600780650a9a069424384890b8e155c365864d1ea23aac1408f7884f301942ab854d05610696006806520e2155c2a688c112ad019603285c7001e00242e2800d034a156c2a8855f07360f3423581310926230c4bd86e30b75069603285c7001e00242e28659034a04c413c827d0e76230a13ec64d00ca002400781a50262171c2e2865906223a9c13c810f08d6147c373427984f20874032800f0b8e171432c83110bfe153c6b483e712f63dac28b8f6284f309e432680650012003c0d281310b8e171432c83111d4e22e4082889703ba3cfc48585f104fa064c714427d844a21f4479877112a509e62e380650b8a1964188898106d2242c7a68009001e06940988ea70c9a09e413e8d611aba077479f85370db617dc1f3884d0a9e35a41fc897b118222cc3d18245053e441a1b4c5c506d10c4626e81a50c9a0c443c383870ac20fa446080650012003c09885c70b8a196489388c3130218d44bf85b10b761b1419c82f506d61f44351431180ca002400781a5026213742e385c50cb20e1c89388c312a6002400684dd070e06942a7809b00ca003c09888bf0b8e171432c9127118619344c0863512fe16c41888fff0ee223ca45fc64d03ba3cd41408e9a89bb19342e3800f08d6147c149895d0c72254a1c3c0650012003c0d2813112d2171c2e286590c9a16c41c3854f1456230c4c088b909ba18d424d897f06d61a9a1c3c0650012003c0d281310b8e171432c864d0ac20f443c3897507ce0fcc1c38ea30a2e3a821c3c64d05023d247a383871e891e1e4c7863912f506962e380650b8a196432680090aba0e6c0d28f451eb20a0445f8e9e834b171c007855308d61714004855d0736019432c87871262230c4b7897b07aa06944b48e28834b00342a9855d079a171c0d2899492d3193470582811c3d24c62ae85c5117f22fc0d1849b0bfd1e1e00685530aba0f342e380650b8a19643268f471ec60a042fb85ff1d42099c45f87be8c9b1e1c03285c7001e00242e2800d0c9a196449689690aba154c1cd83cd126211ac46181a3132b39942dd496980ca193449685c70b8a19640078009026225a414989951456147c46149958c9a0194004800f0262)) (q (ReplayFast.packedGroup 6 0x139c6458c7114f204840c2818100aa017c02d8039174e278c127808518f201ec035408589c2322c2738a79024215642718c7109be12ac4ac88690886128425481cb0c4e03f4008846d010a148c516486989c2138c645838f18e1205634d83a4811f0c8418c836b0242060425084a901fa0f7c31390b70ca6023c352473d8aba110c0e5838f0952127c0cf852307f51a6e21d87c08d330c3c19a81b688b3401480a883b04e6116431c86ae8843006400e8dac84031ac410d86ed045218420b6cddf0bba376a06ac2e50b8e035443f816d0b52161c2c086830d3d05b643f806505de0b94178816d111a0a143dc8200850b140c21e81ca84030bac172816d12460bc4446887f0d320354032800f00120bbc03385b70402072c220843f050905b643f869901aa019400485c505de0bac17282f102da072c2138441087a10fc21d881511260e5c183842110d224cc34d85e3124d1a6e12a81dd1bd21cf40f0891288433764032800f001207746eb85b7054a04bc6e5849f09a60592183c7db084221720b6c69901aa171c00780090b8a077417782eb05ca0bc434d84f90a0613fc100816500ce0e642348143035e49cc183816d0fc30aa43f041af83ba06bc6ec489b913637346e948a184ae093c487489b83ba06bc1568df2912b25a4446487f85ee019443f81cb01aa1a7c26a83a490ff13e41d2430783ba49cc4468897060e3aca17bc2f705e20bbc449887e8e7b2cbc04f873c91270024030844b00cd0bde449844b05e21a642dc80d5001e0024006836b06c61a7c23082f710da011c1be489385e21a642dc80d506d60d8c34f8893009a1f6c4a6844d206a0bda449c00f00120034448837d00960bdc42e844d206921fe00782f105ca21fc0b281dd01aa375c2dc85c706d60d8c34f8dd91b961a0c37c82a505ee24e243fc87f0b720354339869e911325148de886a90ff1874304486f8b06182240ac5b90d3d1a7622686088d330bbc1b5836310291646431848b809223b21fbc5c50bf50a163ed893b128a178c6f041af85520a946f641439b96077493983071dd1035606a869d0286019420f81ca82871a7406a843d07f1035634c82ef0286035447885730ace23f447a864f11d503561b1814306d606bc2b980d4835f0bd44a840d581aa1a640a1869d00ca158c0e582c905e206bc1fb85910b1e00342b383a10896110c24582850796095408081750eb61ccc06e84011bb90fde026804707ee15cc2b3848b089625ac4b1864f1299122e43f88770c9e21b21fbc961089621ca183c1f9054e3dca0d7c00f0012003444a85730ace228c44d864f06f9050e06a86990d3a0bbc17282f106d60dcc0a1848b111a221442e8895085e0c1c44981af110e089c1fb83f1077221bc210c04b112106be178848b0286225442e842f060e224c17580d50d3a171c2e281af0cb241741d041af85de0bc4245888505d6222c0a1889510ba10bc183889305ca223406a86990d3a003c004836b0c8e04bc44b81af084221be4378dd88843012c2108890907f3a6c0fc8ea4835f01940d78881056201dc705430785e20bbc44282eb11160b94446863106d60d8c183800f0012003436e883e860f217412a81d305920dac1b988a10e1a0c1c2a388b7110e089c03986db10922134399910701b60c9c04f8b2f111122de1e885c51dfd122e0a180d50d3a18c417782eb05e20b241b583730742122c47388f110c610bc45c822711c60c0c12888bd11de01ec47f8647116d23fe4738065001e002409788f3035e13b40858541114e33d408c48bd80ca110c0e583b9071e0e94479823b0b0a160c27688f5118a23f429c885091730bbc24588f10286218c21783a101aa1a7445c842111dd22e603982ef05d6239c06a869d0c620dac1b188b70dba0bdc47548b787a217142fb88b911f5122e245814306d60d8c02388b691730c1c2a384490db60ee4424837f20fd10862218420916f0bd4436448b8742050c06a869d001e00242e282eb05e20a14097849d0c8e22f41dc428581aa1a6434e82ef05d60b94164836b06c60a14323848b11d2239c479886f02163722245cdd9091621bc49f810b1b89122e6ec806503ba248c434892b116e24b421782551bda371c27682a9020e05cc456875b035e1ccc91342858b8e171432c88b909160a1445ec4431f2d21be43781dd1bad22e6006806509420e3c1e580650b8e0e948a2838d039616142c184d70d8a0bdc1cf89390272233a45bc92310df0a9c6f2469383ba1a4a40ac2f511d51f6e023804d10dd0e7e6ea87931ba1050e06a86990d3a003c00482ef05d60b94178836b06c6050c097849d0c8e1f6c1cf844d088e17142fb439f9ce6171c17a88150d960e7c36348198b061b1240ac2f711d6077449c894d009a37646f282a71bad050e06a869d06e6050c223842101ed1f9615282a71d311ee6474804d127510868e883a08287050c1d043d987b2250409c88d687b304ec0a088cc870f042c08288b88287035434e863100ca171c00780090b8a003417582f106d60dcc1b1844b039603dc07a83b900e6027c1d2837f073615e42c186470d8a0bdc0d5895d124a0df418381430fca0e1c36d884910961f7c3b990a9116a22dc21483d8870f165c2a3840912d9050e183884320561b6c85485471169035634e82ef05d60b9417881430c8e03543dc41918fbe) (ReplayFast.packedGroup 6 0x6a2035c313063a2fb405a807b18f201d4039805518e210dc12881d3064232943868319184e0dac180836102f2322c0cf8085027e16a40f6853d0e9e202c425873301ba0d1c640858900d6161c5b386d7194e2bec31886350cba1a8c65143478a7a028c5b3858b194e1aac36c41ed8b5231e421b8c9b0d3615fc6408b6701460eaa09fc36b062601546388179191602141b08319184e0c8465280b500e60c745f6807b18f2067c2ae8251072204fc6408ca30c6a07b41a34085809202142808a78868f0b5c21b80dd0e8605f41a38daa827f0d84189831d06420c64613805518e202d40398bed00ea01ec63c855d02f2322c652819f07223204128813f03da10dc1b584ff010a0eae06e873f0e860aac3e5840522fe0eaa042c049010a120209fc43703a61c341b583010a7a1d3c40585a510b2212c32d9077027e12846518403192a023c65386ab0dae18c435186bb0cba316c19586f288071c340e984370a7a1eec2cc880b0fd21d3c425836b06020d84201923d0dad100e35486ab194e1c1c32e84b50a2a100a250c70d0e9e212c418830106c20b5c31a8dab095a1b5c32e86ef0d521c1c653413f991610dc28084f514f2325416a804902e604fc8b283aa872310dc0e98ca50e1a10ec0e5850109fe13d453c8ca3192a18d41418c9b0a7a1d3c418866515750a0e21d83c507f60e442fc419f8aba158c2c68125190210ec0e584ff0942328c4238806824b158c4ac856d0aea159c64a8b67193606a43fc8125235105e6189831d17da02d403d8c790aba0154638843704a2074c1908ca50e1a0c64613830106c2150c2668a79096604040cf90db10961d3c2b1828302f213ec0e28511992a15c45b342838ac60dac1b082830396027c21d80dd190200e42b68575209232540ab8b66899b0b54024810b02ea1cf43ab44b386260c745f680b500f631e42ae8073035112c609d817289431d640be850109fe13d453c8ca3192a012431a8abb05aa12cc0b940b5816a1d040698313063a2fb412883010441120601c8049030a29e2143c54718f1067e3a0876110861ccc21b81d30e1a13a42a1863908fa202c36b84510ac61aa428884b0816b0c4c18e8321016a067c8dc8c78816b0c4c18c8c27064232942508ca305ae015463884ef086e0c745f6825101be012453c803901b6027c1b5830106c206142d485011916150c05a8c71086e028c0508851190230243038ca6833f15741898319184e0c8465284a1194618d416b805518e213bc21b831d17da094406f804914f2036c0e9870d06c204040cf8121191619542a18287099a158c3a787bd10621d8434a83a90901133604f81cb038e05e45b381b31c310a1e04f828689430c4c02a8c71086e0c745f6825101be012453c803901b6027c0e98321194a1c3418c8c2706c2141c6cc81a30242322c2748543237231e4141874f1096436a143c5ab0876071c64080a316cd0a0e2b181cb038e10ec5b38575190107b604f80a3016b071c5b3408f86d648c2042c12114f101561908055063a17f2035c5a90b56169c0eb87c1194e1aac64d405586260c84652870d063a2fb418c8c2706d60c042ae8443010a07b42b185a90c96326c29e808f00d6322c02a873d0eae02d464a845305061aac65381d70b1632045b381cd0f7a20542178ba713c60b4c86e803900b61f7453c42838a7a157436b884710921fec3ca847d020206a4039808b13c6094411040b5811e01ac1898321194a07b43258c9b0a7a16a4042870d063a2fb418c8c2706d60c042c2858316ce329c0e683310d56205436b8ba7016a213202ac08f06260c8465281ed0c96326c29e85a90ac602141b5830100aa32542c2858316ce329c19886ab0dae21043d48ba4816b0b4c1279106811f07b42ae831306d6328c04784eb09ca13cc6458c9514f20e3c05a84cd02424992047c31319460c4c1418c8b071e0c8465281ed0c96326c29e85a9010a1574180905d0072023c53c8287108e1b6a143c3130632309c16b85a906d60d840be87590d2205cc0ba865d026a040425084c9058232543338c5a85070c4c18c8c2705ae0c8465281ed0c96326c29e85a9010a110c18e8bed06d60c041b0873d10561d5c3c086910cba0a1c53c8735108e1eac40b82830202190c0c28ba70072093c0fe81df054e0afc62d473586260c84652831921b6309a143c10b02ea0a1c01c87ad07721cd41bf84808e7b210c86d41ed810a110c2ae83130642329418c8c270396137c282850309fa13dc53c8ca31916325416a810b0a8607b440b44b18a5e326a0f6c7ad03da1d7439a882b02e211f42588aba8c970c4c11d8c9500aa02141908ca50e1a0c745f68319184e0dac18085630b5215f42bf857b194e2d9c64081cd0662192c64585430e7a328c40a8ba705a6093c4288a23085e07b44f1828721ba016c0858a78902b1d2435286230b96196239ec05506260c84652870d063a2fb418c8c2706020b5c3308dab106220cc3a79107085e093c4f18ba700ba4372325c321063a424c39e406b89fa01ac11d881480d70c74190855d06d613f41c78443039601ac32585f880d712a424f806b0d450216221855d06260c846528319184e0dac31886350c72328c64584ff0d460e3c39e81cb0952127c035c11d0c56132c236405f863a0c842fe4055863a0c4c5f6836b0602137c2ce84e109c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc434186c505ca07b240fc3c9071a0e9240bc40b22892056236846b100f132424281ca8ffb10f422580c487d3107c1f4469b858e1a6c1d04005800a0bfa39ac4410e691fae2ac849e8fcb20dc0a64261a06a184413092e68fc3136c94247dd8ba237ca2b0c4bd039505b600c816d084201b46ee85611bbe0f4c6ec4561803205b4005837f1bc215842e88de48ac318ac26783a30ac247920b6c0192376004c1bf81dd002203ec0b647cb8af214c23e0cdbf1b6a1dfc6dd4099813216f42ff47bb84b646dc11347ad8afe469a3d5c4cf08da1e5623483a5242615ec2a691f103951e0e127830306bd1e06167814102e111f636b907908f9165e02d859686df01b41b74385861e0e123b8c57b0876072a3b6c5030d451d862c083be8eaf199c31e474389fe3c623a0c36106da090a39fc01f22051a6e2c0869a8e7b00442e291f107311cd605d90a68ddf09741218363041d1b6e16f82bf06c20a3236cc80310a91a6e0158397073210ec1a446958a421afc0e584490c111a0692c812e8ccb183425886088cb70db41b9828c82cb136c15d81650e8a19fa325c5d11faa136c6c785c30ba63e1c15d8da706ed183e8d8812a8bd313ec09540e781ce03120c5c5c3031611b22d2c3a52426075a2cbc25f23d116362ce859715bd15c63b6819c81df0d1407740858ade02122b1c1550391151e37c860a80d710ac035453f886a012c2f1881e8a6b40bc85982328a230ca42ba81be899b012416784f102e512de1d983a089671f943f08e8e89630d0c38344a18ace2d1222fc48509020e7422f448f8bee482c2fd4481872a0e4c00385c308d5117e23284670b864562204c79105fd0d7620b83cf07921e441f383dd0bd20e941d0901b09ee072a029c61b2192014a1acd1b306b20d74202c7fd02e9100e0cd881d0eba05c40ba80490fd50eae313848f212d0c361868c6e872315cc215874e86b7073c2a591bf0ee90d5e18f831b062a2f5a1a3c15703890a1e01c868083fb15a487941ed8c8e1a9a0cfc6470d4506660c88a45020e2f6a0c8c10f020a29320bcc17903222c4c29c8b16832314ec2a08b1e82f315142a4853f197904fe2758770824b073421780a3024904ce2298565244904962ba8c0a823b172c2ff40ef8b16071206ec555016b110c0e540b38a0e0bc435140858cd61bca03ac075010a29040a38a38810b04e409d8b9e80eb2ce45098141166101ae2b6840880bf19cc89d40558ce64032029c4390c1d014616a87dc809f0c4c18c8c270642329418e8bed00aa31c403589e3009e322c028854309d21c344ac830106da0d8486d88471096213442187830bfa157422390dd01e6014c02f8c8108561d3c2b1857516ce06a40588add0389017e8f080b918122d9c1968247220e06641698a7900b22e9a029c039039a07441ab835b00a62d9c53c8c5b016e01646048ba703c207f2028c073011631e4407819121b5013e02f8313063a2fb4042824718120d541ad804f0ab201ac4f1805518e20c84652870d06da0d8403a91e114f23204215812500a22d9c05b80f301de111c1438c790eb24282028c3610626156403589e3063a2fb4042824718124784640812500aa31c4215824f174e0d2c1ad804f0642329438689590632309c180836d016a325427a80dd01e603dc0e5838d016601442c18c9b0022329c29e811d08be1aac3a784a3109618c436b40dd86d60c04223817918f2216442585470db6201c3188ca30d46023c32e902f194d02d61b083130ab201ac4f1831d17da02141238c0923c23204092805518e210ac03a8a7906aa0d2c1ad804f064232943868319184e0dac180836d027602d442580dd0b72111c63c85470f761b6c40385990c62328c25d865d0d45037609d80f301ee027c01c81bf026612c2042c559062601ac4f1836d06c202142b1805f024a32042208535039602e427a851080bf0c4c03589e30116017a042c31300d6278c190831d010a022c2fe4085809e1564189806b13c601546388321194a0c64613807514f202145b3819f027d02161b6831300d6278c18c8c270642329402a8c710ab2013c03a8a7901ba03dc07982d503a21c344ac8301017202c405b8c81181210ac042875d0eb20d7c40483270a7a316c6c28c9a810b0c4c02a8c7100d6278c1b68319184e0c846528559009e01d453c80dd01ee00e416a808502e9037616a81d10e1a0c041b68361084e111c0bc80dd18f2212c09f854716ce169483b828701de02dc6048327065e316c0f68ca6850f16ac01c80e702e604d40e4413f90960734386830106da0b541af833106520cb46538c5b18124784640842b03da03dc01c813e83db0dac18085ab0b72111c63c854709421b6c65186310cea1a8a09fc42b039a11bc386830106da03cc09f809f192a12c409d87550eb20aac2cc8809080a12dc2a38a76833f07340278559062601ac4f1805518e20c846528319184e0c041b6875d02f203dc01c807514f20b54258813f192901d62ac807482f31c342138447050e1d3a09fc4f503960e342c0858319363204653853d0856214206ec70d084e111c14384ac816b1d740b88085820206a2027c559062601ac4f1805518e225641b584df09c613c464a8a790242054c0c2804f002202040d4406b86260154638831d17da02d4039807b18f2157403584e909e2322c53c80758242) (q (ReplayFast.packedGroup 6 0x1504274880b0fbe203a028c46301d5011602880450bce4192028c0450cba1a1415781bd0b86188c315866f0cda19c43a285ed0bde014403a836106020dac18a83210d4e16a426f84ff0a0604b41c98141015a04640698191021e042c505419198da066463a41799d7a3b042398eba81a7347c069810f02f206440ccc3811d96485c76341918a8a06445f98a8918ce01fc2b887808323313c2a281e310a621548158759033a066403f8a4882f331ec62881e310aa1d640cc8a6e81a72bdc0bc8b19140a2bcc08580d282f315042188b070e1615bc5b7832b15e1046668f8321062a0c041ab8179023206d461c8a65183230cc03f8199204e203a0bccc3715d62984617854100fe041c4079033033902b60bc80ad187905e657e8c8714e604140bc8105032232fc0698c688323041416a854900fe0674844876f00721d641078acf0f02204c8e7813503922d5a0a0c393064204b43678141118630f458e819115250506190812d062a0c04367814106ae02b468f81bb02332bbc5738ae50e1615bc45c8118837706d461c8b9914ca3064619807f059a013441a41b58a8a1c2c2b788b9205e214c42a902b0eb206d40838199033a01fc60a41b594ba296c03f88b68333041c3c040ad94be30d45748c17188630b40e8854906561c2c2b780ac828304b40a088c315f905060968141118606645dc8bc9147e2ebc2a4807f0e1615bc0828f288333073c1278191153207045344191820a3a8c7558ea70c7636f44114141839e04b40cc8141118605e20a0ca4714a6292c5268a490e1615bc19581198a8202b62188b6e80eb01442f785ed0e8a0abc32e86eb037614dc2d885570abe3ffc353812d06c60b240568075023205044fe8a4f149a29440cc81b4828307440a08c0315ae2f745fd8c0117c21c2c1958305033213b42b4902f16de2c0c42a885b0852275c3ac9107030e20841248286828304b40a08ad515b226e40da414189ce0664751814102f32f7c0698bfe828305042298be28283139c3c087550f520be40f18bf082332e045c48b83170e2ad45198b8503221384069c1e325a21e0203ac5ed0bde06ec37585370aae157c05682c906c604b42d3865d01a601d45cc8ab7172a2e345c98d75146e1c2c184807f0ade13840a0811880eb01d45638ac5158607f44fd4075860601fc0bc810f033a1dac3b787a90eb201d451c8a411486078e19584ae80eb13b40b8813500ea44140e44179839e2f145ce8bc3179228fc2b4832b0282139c38581050b1a2dba069c5ed0bde06ec37585370aae157c05682c9025a093c0bc870b03c60c0c14a81cf00fe08843cb80d30ee6288c0ce832b021e041453442958606093c14a88c315ea28244048b1c852b449c06781f3220a430c136829500f616ec4dd41e38cba078c5768aeb15d227fc570856909c2114c1958141205e0bbe36c84b883c71c2c16483630cba073c184807f03c6067417c88b914b2441c083885b187e15a481741e38e160b241b1877306be078c45c4179825a05e46248c43188a2bbc5328c1909c2114c2b2830900fe041c0a08d2b0233163408c4179849e05e45948b23164e28440fec45302163a8a0bcc30300fe08843cb8773033a043c0828a98815b04b40568cc3163230e466281fd197d02b616481790c8a02b214ac5b71c4e07e470e4179825a2f645698bf517f206440da8bf6815b04b40bc80ad15ce2c545028af306062022056c1cf06120a5461b8c15186a297405684e1020e1d643c0429586120a542dd8cc0852b073c0e08c6b18d207f608781b588a63a8a0bcc12d049e2eec5c88bbd17722afc08784531da2146c76f405186da0dcc14a40458bce011435086410b9101162f3836b05920bc417582ef05ca17b42f785c90c8241cc34f85b109be13e427f86eb036a0e4c35486b30c5a1ae40288045192231cc6508c9918f6114c1c08f54808b05e40fe859b008a0e443358d62872307445348a6d08a63552022c3030ade1c2c1c8824f038231646288c5514ce10c41c0810b00890e4638585a30dea216442d9107048e0e44449853b0a822f12449cbbd0a722ee21c8c70b0e9e0e442188bb70c0a2e2a2d1c32b1735166e2b7870b11721bd442c859b11262e5c5c8853b08621d3a2cdc1d10b36168c52b8a5d14be0e0445e489391722964026889291730cac60948938ade1bd442a875902e6050460941fd83fa224c61141fd8e162e7c5dd88bf14822f2c195843103a207f2449c303049e315c385832b192631d453a85690a7610c40e884ac82f331b460d8ba30606093c449817918c2202453f489398ca2a0c404c1d1038105e62298f6d0cd6313a028cbf100a205e44498be50332073c5f4870b0ade2f9c21888f5101229345c2875905f701340ba405197ca1c2c17d8a4f17f62e1c5fb8c0117ba07440268541086215a4846805085f71c2c2b78be708620bec08088b911eb10c438583810a8222f45238be303a2011245ec56f0e160cac3358d8916dd0bee17d80730ade1c2c21888b711732f7c5268bfd065619ac0e8853b16dd22de2188d1f101e15049614893959a2b4c568812d15b605e456b8ad5065610c468f887f8e1615bc3358b6e8c930bac324828c8de70cc43794869847615e401483ef077d214622281ca909b0f6c0e548418c4a172c72446e98dd21944900865490671894295482b8c52) (ReplayFast.packedGroup 6 0x1a0c0ce833b0c21067608786bd0e6203542e386830cba077435489bf026a07b43d1819d12bd07b60078009001a47b20eac50701aa07b2087c73101aa171c3418065001e1b1c3628333137e058c283810f0ee20e920cec3310de621643bd81bf013e0982087c5c70d8e1a0c19981490f09036e388870f132500ee31286dd1082172c32882eb01b60c5c01d8267036e067419c883303aa15ec21f85c900ca072c142810e83ab036c01d85cb10820c5c31286dd0ca20bac13381b7033a0ce40af861080eb172411388ef11e223cc47688fd00e601d20cec6dd0c4a3eda0afc343066a1b1a092c57f1a2d0246365857d0d8d01a6216861880a30ccc15f403b8dba172c2fb884101b60c5c312865105d618c4354834f0d4a3d9c805901d0b7216a426f8431042a07540ce812507d600ec048828700a2416c1444051812207dc034805102be074402682d9061a0fec1ad856d08560d5c1ac89f686b72c6c1ad8cd286b307442b68357165630442a28107014a0d621fdcb2519b20d6e41092950ee90c364fa8b2119ae335466484370e1a0c3216cc04d05b2178c21a8dff1be237d440e877f0eba05ca0afc403086e057c5048a95152e2a4c5468711061b15b41ad415f886e074c0af8a9d15360c34548415f809610dc0af4051812201442018a7f150e2a045428a7d03a610a2143c26501e606dc0378345019501468368050824b210431285cb0dba194417580db062e06742dc85b1050e0fec19c822280a307440488475024a0d148f182bf00a104962028cb313d232c46568cb5181a2dcc388854b024910162a28107080a27bc65b8cbb195e303c5bc870d024b0cb409d8124880b1c4420289d913ce270c216832d015227ac0e8856d0276302a202c25705b2011c4278439080911d64d98b0f16122c345888b0b085310e4186c56d08e90a262578289139a2ed45d88bb3175a152c2144289851211f421b870d061a0d6c42487cd03362f342b68bbe8513274c4e7828913a912be5608abd13562b0c5628ac90ada10ac0e9835688fb2f1c5e78bc117a61514214c56d1679100e4d2899b1346268414489a683ab172c36e834f10821894328900b0bee075436583c5050f210406d83170c4a172c36e865105d60a2c84b842883ab10c431285cb0dba194442082eb069e1a9426f901d20163d9c2fb80db062e0ce40ea8223036e099483480691cd60a2c0ee828702020afc7c9841d208e100c183847d035e0f64446440391d2218c47b8885059e100a23ec3071b9510c631286dd01b61b1c2188365029110c631288410b961b7432882eb01b617dc1a7900b0d4a16c42d486c7106622cc1f59211212e14b21a7c6dd0b9617dc42080db062e1894328869708fa0d3c42086250b961b7432882eb01b617dc34b84af08fa0c5c0db86fd0d8e20cc2928579086112be1ee83e70396149c37d883288ff20fc6e2447d81b6096c2a3447589c20d5a231c1b109560f640a3888c86af1c342a1835688630bac31281b7070a0ce441986830d4a16c43a844298d961b1c2be852d0b6248ea1c8c5770e6e1bc21abc7bd10861b5210ac343042908362a7857903950676106828a81b71e6c0ce883310821b7431286c7061e036c2288390833b1e6c2e586dd0bf211143128651108206742a7857d039613e430083a4833b172c36e85f905d6067206dc5cb0dba17e4312865110820bac06d8833033b481419c830f0339036e2e586250b92019406d84ab1cd611a43cd86dd10820d5c363830f07230bd417c83350c210d5e25586250b961e6c36e85f9088a19442be819903950be62a7857b0e5d0bbe33582ef03c50a262b6842b0e1a0d6a06dc79b0b961b742fc84450c4a194442082eb01b60a242a782f9039615f4363830f05150be62e586dd0c4a194442086310d52137c28384f906ae0c642e4897905f2226408388ba86af210431285cb0dba194406d82eb05150a261758833240a0ce418780d7036d036e3cd85cb0dba17e4222862506ae137c06d88330dfe072c03285c881b70d5c26f8841051204043cd85cb0dba17e422286250ca2153c0e5857901b625e42e440db888a137c2a781cb0a4e15e42bf87710b3a165431286310d5213a427683910daa211c424884b0ff61ccc3b9847f06fe0fec03987cf085242fc8628a4f144e2a3c4d280a304a2036a214c8bb0b910e461758cb9130e4194596435782020e44080879b0b961b742fc84450c4a194431886a90852153c0e584f906ad10a642082890b961b742fc86250ca20bac4199205067206721c8c3910dfe20ca1c8c5cb0dba189431886a90af20d5e2e482f992f2261c486830b0a8611f217bc52907910bc671482811c150b5614283a284f71f1c3fa827a82b70ba40ad42afa5123cda14ac1dd022a0042143c6250b8a0024032839907f61b742dc843b0ca20bdc3524221818a499c063420f841e3a5c78984751e45083e1078e9508f23c42107c47708e63a420fec1c702cd078e33581e2839307d410441c19d9a3b74761877f1d3106f629783c8837702dc8eb41b58c8e155c24f419d8c3e06da096c31b0c91043e27c83a2808b0114096810f0333140c1d1410f821e019497f81ca83231f6c6e2412d821e019427c812c82830414083892c825b13540e5411984d60822087c0d5201a034e59683a280eb10ac385857300e902b6385882c80eb))) (q (q (ReplayFast.packedGroup 6 0x89c1b182c9051e01cc04a81c7024e027c81a819b00d205bc3ad873301b221ec435886310f21784349406980d211320cdc89f110a227442e85e1237901a627681710eb61f340348863033623da034c04710f621e443982570bc201a20a0c1a1028222b2158c0450b0a01940ec800d0442435402241999b3e011603292130562072c0cc804508ea1ffc25c921300ca0ac40e5800f0746364c2a24547801e002417a8313061e04a2075c3450a0e19d407545458b8e011407782b125921b340e1921300ca072c00791f116fa2cca2a0c6370e3114ae0e981d110b9149630180c689d30034132825b018d04ce29c8132828306840a0888a897307747c842b1808a171c2bf858b05621b1419b922e895f11f4245c30710c6122c442447d8b6e249223ac36b008a0d8c8c682b1220a071a231c1dd1d66254a226c89711e6011c43a443183ba068423f88f911e6218c453863700ee383a214c1dd118623cc4bf891d12fa178479e822f1cc510160048067110a23b40d2886300923782201c5c70b8a1b7432943878ba638e2158c5c70afe162c36641a185620e1c44b407b80f6068448443fb8b8a3bf2115c1dd067a467a10ac22b042a2612115c22b1312198c4a043f7867a21f21f6c3ed1326178c4b343ed8bc217944b243eb88760fda1dec04723f104164548901020a221a0d0c07b034222a203dc07b00ee0ef203dc85f00f622d21dec8710343068403f8864876f2194024888680b307741348059040d0e4603d843286b7180c06391e286b317847fe43578bca3e7a1a7c29f22810cfe1de853b22790cce209800d018e113430640e98826003411c80e9018d039e0ee800d04ba081c0738242864b0c9446480a510c10c9605480a310cd046606a81dd0231097e0ee88cd119207847a0420f888e0e5a0fbc00d0186110406541d58b8a10ec21f85f6808b484c02240d384be090a022c3a301a601140328505033b1bfc0e540d383aa0674175800f02d2011403285c7001217140ee81f701aa034c37d81cb0d2e1d0c281846907321a04186820f041607e447940d381aa034a186c00903ba38ca0fbc1d5033a0bac00781690b8e077433f81f7061a082c47488f90cce3bda186c04506060e8a0fbc19d03aa0bac0078169001207dc0fc8067008a0c0e03283b70b490bae23183d911050676022800f03ba0bac1718163033907e60ee8dcb1dd207e477942eb808a0cfc032800f03ba0af415f81630df60b640e541ed83ba398c0fc8e5883ab255446b804506721b0c4c1818705ea0c4c45d419d8df20b0a042c3ed072d01160f68085008a171c0ee819d05860e8c115821501aa0754295876c84571984333894a842b26643358946833b01142e3800f033a05a20f6c085008a003c0f6816902c60b8c028895483db262403281dd05862504331898507460e9420f828483ab0e8c28181d482b70b9c9294085810a0114007815b042a05a478683d90456051c44c81ed05b314141d1422b808a02140ad8215001e05a478689390f461aa44a586f310aa05f44a08463036639e411588af030e0a1c4a1422b80ca003418990bf035a0bd44918363066a1e1c8809048842b01140ee85c7001e0b0c0cec16305c60144366800f050e058a0adc085008a003c0ad822b042a06743d186a903ba0b0c4a586f310a6210c4a0893f001e171c2348f6d0d52114c13a89430f4a1af43b389490eea0632115c15b010a1e8c354822b051225544af895309c21bcc42a880309750a2e3738f1c8513051c4aa4287874614140ea422b810a011435481dd1272257c1618331026a0f341438f4082b708540ad893902b60214022800f03ba1aa41618135079a058c17182bf064a08ac143c95f122e08bc1c8422b83ba3d020adc045001e056c0cec19d02d1056e10a8085008a1aa41438215008a077416180851282118c0ad89230a023d0404281b3008a0774161894108c6252c19887a3039a1aa4829822904560774161800d051223a4176904900b2030c7334289801a0b4c0568e6706020c1418180c3120622ac38f42878f460774161894b0de621643bd83311e0206fc04f822f023e245210ac045001e0a5c0b48ef703ba098208fc1dd066a1d0417a4085808a238404288d5023e085446b81dd058623343358ef704c30a947a0421591ae077416188cd0cd63c341ec88830a0207b60ee8f8300ca484c1d281cb0dce10547d941d580ca170208fc045001e0024006816902c60b8c02891ec821f17bc305408591c2235c02285c7001e07742378469010a043c36688d908a6047c161819da26a014208fc8d7001e07740b488cd0cd63eec7cd82a51e49021647088d7008a171c00786a90d8e237c0ce80d500a205a4466832b0cd60214429885510861d6408f86310c72494c465411f80a2233446f84e108de171c2e281d50cb20c3c50f828b114a040408f8781110501460ee8050833b237c23788d70b8e003c2e281dd0ca223743198661033a075439d816883ab3f0c0ee8fa105863cbc15288cc833b003c0ee816311060b0c1ec8f2e821f003c004800d0d7a47b2022c19d021e1cc406a85c70d0601940078045067626fc0b1850703da15ec0e5840d1666003c0ea816283db171c341810f008a0cec91786cc808b067408787310a8e10fc022419d8e62043c06a85c70d06067436683150c220eb481a419d8b8e) (ReplayFast.packedGroup 6 0x77410584050916021206bc03b0be20114007800903ba16e427a84f909f613dc098814101b2125c06b40d980120c34031836b0e3d00ee03485c7001a03642f78267093622cc3df836106d60c5c3638603007609b430080ca8077171c36386cb0122003401d8601079500ee034800d0186003c02280650012077429687f9007604c408282bf0c3a072c0e484fb09ee4a642574105801e00240988065097e134c0e590d70892018c0a0827d020903a619288d310e6028448d40d98b8a17dc18f822706ca01a4247800d01b2030c0a480e9021f233c43680a1122d03a62e285f7063e01940d683650292036470188b110da01e44a7407783da3702034c04501d201dc03481bb22e503a603b80e9024a01a4022858500ca171c004800d0882072c07890d50376071c8f1849109820d8436381ab05f2043c04d40f1839613ec078417982f211dc23c8fa681e303cc0788269051d034e0ee80d281d301dc02285850b8e071c8f183370d9901de022807709ee01a405c83a081b30c7c38f407780d202dc022858500ca0ccc0e54069808a1614032806909f6072c0ab800d21aa104c1104069808a161403285c700ee068418c80d900d2035427c812d03961c84363834523c603a40db40d98632019409381aa80d3068403b831900d20d8c01d828c80d301a40d0807706320664022858500ca171c131867d0e4206b40e386c700e6027c04b80d884c701a41fc806900ee068418c8199008a019413181ac856307747028e07054e3822131c585001a01cc0e281c7098e027c06c86010a49025e004800d0bde17b404b40d98012018c06c830707da1a4c444425187d6113a0d0c07703420c8403480450b0a01942e3800f001217142de8251219a418c08b8263068a1b3436e820684c701142c281a1001e01dc19090cd0b7a418c08b84f500d2071c1bc861d0826113a0d0c07700d201142e385c5032213d40d0865301aa094491886c684a3019419b8547166d0686022858500ca13d40e585c7001217140d082070d8a1b2c1a28546840f13d412841a1808a13d403285c7001217140d48b3709521b2c43483968323002403180650b8e003c2e281dd025e19640d58b3706da0dac10384ae80ef01a400480450b0a171c00785c5001a01dc04a8093034204a413182b10cb217c40a08009001e04a40c842b1808a01942e385c509ea072c1f7921f24ca194c22e80d524621b12131c00d001201dc04985f501290686006800900ee024c04a85f5034102f62e3800f0012171405e41a1808a161403285c7001e00242e287210d960fc40e5838d09f202f60958651052101de03480450b0a01942e3800f0012171403b8721017a0a4430784f503960684365825188ba1fe424f83db072d0686022858500ca00240078077017a0a4430784f5039601a40318199025a187406c8307010b0fb46f0407780d201140078009025201dc0428141007606460cd80c781aa471a042c009001e04a403480450b0a01942e284f5039602f404284a8817b01142c280c7043a037a03bc009001e04a403480450b0a01942e385c5001a01dc27a81cb087e11141e58397017a1fe425481910ca61b848c6835b0d990646022800d0b0a019427a81cb088a10fc1e587f90b8e003c32386cb0d8a14948fa4077807601142c2806500ee18740e54077808a031c03b806902820024007812900c613e40c8800900c607741058009001e04a4031843111cd066e004806303ba035e13e847f0809031e03480450b0a035c0638365038a071c2ad84e8820b077423f88ea81af01dc0348199008a1614481800900c6035c13e88e281af037c4328907086e13c416783b7008a0194007800904aa035c14881010c1e427c0ba84f500f61d6c0e587cd088a10d448740df808a01942e286dd00761e6c2fc84f510a1035e0048063001e0774094810508fd031e03b80690012018c2e3800f03ba031c11388b302520dac37282070d8e035c23e83070b21035e0228055080501de0348199111a224442e8077110e031c44582cb01ae22cc44740d7848a098c12d8267110a225429f889c818f01142c28065001a0c5c8c6822706ca196c12d80d704ce071c01d920507f6031c24a877080ef224442e843711020024031852b00ee09f44428307059a337c0ee830904a201dc06f8daf069e36c20b7c9470bca24ea06cc1dd0012018c10588e911da221443181a511ee012430d8de91be22074152875d099901a606c8069008a161403284f70396112400681d90886171c2e2819b231a1b340b791e28337161403284f70396110c22481d90b8a00341b081c702df123c06340d9808a01942c284f70396110c22485c50926036206dc45d145d01a603480450562055c006806503b2161427b81cb08860f2c22485c7001e00242e28095012e0c742fb80db0b7a463483187f90d99036e022858500ca13dc0e58443089217142fb807302de036c15881570a56109c0ec83450d6a071c04f819b089a10cc4c9889d12ee06844b8444d8a5621ec42e887310e206862798567067d066e43b8433131505be06a804509ee48c406cc0450b0a019427b81cb089207643044069808a01942c284f70396110c22485c500d204b42fb4069808a0ac40ab81350b0a019427b81cb0886112421381d9033200242e2800d0bee0fec2fd831b0522196c83590f10202)) (q (ReplayFast.packedGroup 6 0x256c05e88a106b2243a05ec1cd049e1c6c3e689590bc2186203dc6010c06111403d40ad8e1a1c3c4cb409182c226c4340404d80ce0414148810101d2196c034804500ca003c00481dd001a0d8c16480d505d2031c0b0828f0122025c02680ad11d205bc44687b91bd2175470040ad839a00ec19480ad11da238c47c888509de1c3c09c81710eba02f41af830b01ae23ea05ec253048e23dc30188e4815b07740fc81af027249cc44f889105520a941ab404d801e0ba40b088c5009a233204bc1d909ee02340e580c508924ba2026c2e9110623440fc804d035d02460048067020a019402282e9051e003c03480e902c2035406382c90522040435480910b1e025c46288dd11c2233444186630ae60cac37888d310aa07643ac82fb11a1025e174857711fa252c4518139028502460048067020a019402282e9051e003c03480e906c6196c0ee80ad013e090c305861121d210fc0e584f5017a024404b91b0815b1aa403380e90522040416480d505d202b40968009020a0194022828f001e01a40b0836b06c60bd408381cb09be13dc09388fd1296228c09c81f8824f0cc45bd81bf10aa1d6444781390f7205d2056c067020a0114174800f00d203a40b080d5018e0b24148803b0b8e1aa446388c511ba23844668883049e198c19581d109e602b4817830b0612215446f88cf114a05f435e812705b611ac46d815f04bd04b63bb877b0eb221645bd89991296228c09c84f302e1041614880450b02160c04481050c22200419a854680cf0114032806703b204b42c18089036b04140d0c611066a0bd2096c04500ce13dc032803b0b8a072c22184490bf5019e033861f0342019c1b9836d025a01140328085039601a40228065001e00242d484f509f602f434081aa834316e41fc4067808a019c27d83f88323182c21f8610820f00ec2e2861d0c12036621d85fa818f171c84a4067825a011400780090342019c06c868080cf031c09681a1036e0114034810507f202f419085c50012019c083803b032243742ff4105820a0c5404441a5864202420d0c0d505e5041e02280d989ea0fe2063c04500ca171c00485c50e02031c08384f50952128c1cb845d0bda1b12063c00900ce182406380d90c161cd40dd410786c201940d5810682bf18148954149888210ec21f8250825b01140ee83f9098613141614107801217141cc8067028209e207ac0db040e0e32076c577037d03a602285c703ba196c16f86db070a0a3433c831b0d8d038e1488929127a15044b940bd801e13ec0b084f509f60024007812b0522050403281dd051e130c23f812d11d1023627b844b0395022602285c70af23cb203dc00d0196002404d826d01d201ec158407789f213ec33e8161225501d615281448077011403280770076076427b844b0396160c0d08104807700ec03b8089011a0114032800f001217141cb807501da02f4071830d00ce0b9c07a81290806495207ac00f00d2038c004807500ce0c34170816100ee0b9c164803b011202342e2839701da02f401c821d008a01942e381dd0256050407a81cb09be041c84a812d89663b0c2ea8eac820f01cc455893d111a248c2a48305211103d62c083a081c700ec03b807501da0384022806509f6072c2c0810502be17bc30640bd808a0194007800901aa13e4806830d03961364265810521ae06d40968130812b072c042c58110dd01d60ee820b007601dc042873502be038c004808d0b8a0e5c044804500ca003c04a88a711da23bc03a90750b06072c27a84f909f604ac47980d9110a041c1c08ec880eb00ec03b8089010a025445381cf0e6a057c071808d04ca01142e385c50bde180c11286c5071a01d204ac0770e6a057c120803b01c6022402280650b8e003c00481dd012a17bc301810504461b140e580d5071a13ec09580bd028211fa04ac03b00ee038c044808d008a0194007800903ba41d42c181cb09ea13ec095847f02820fec148408580ee0214034800d0846032a042c26521d203d4220860c80ef01a400680770452030c022808509ee002427d806309f209f42458149034a036404a861101d21be42e88dc2834b08bc6e04149808a021427d84f70012018c13e848b09f201a400680770452030c0ee8de91b7203a406c8095808a02142e284f9001213ec27a803b00ca171c007800d0bde180432885f10d8e02548d78b3706c61a0206cc3ed034901de022808509ee002427d806309f201a4006827d00ee075406c814907da1814062815e83ab011404284fb09ee0024031827d0377122c6f04077808a021427b84f9001213ec031827d00d200341fe80c502be2394192814900ed057e2e381dd0372057c38081a18bde18220a4c919123e179447240d991e2239430281a4810b02142f78069008a01940ee800d029206640dc80d90c1906661ba80c4829302142f7804500ca1c0430480d983b20fe206bc6b711d502160328105039618740828085007502462e391af0d8d02162e283790bed00ee03480650b8e0774006803b0be217d40828091010a072c0ea80c50c1a057c0dc4085812200ec2fa80d90be2002402284fb00c613e4042409184ca1c7c04887bf062e035a06cc04509ee0362092c4c30395041602285c70af22062048c03b0bea01942e38265088e22cc04881ca81b3011403285c7088608ec40c81ca810b) (ReplayFast.packedGroup 6 0x4b0407c83d3082e3c3a0a5c033262903b60a5822903ea0e940ae80a78c22193433c912a814b0ff40a582290286050405380a50152049c0fa803f1eaa054401f83a501da12ac0ae91151e1d054601f8f5503e24a9431881f5052e050c0a883a1074a01743a484ab22de27240a786371a7d05460fa829704e21e7c41b87e3029d052e0a5815102be1fc43b180ed0286050409a803f25f214240ad415f826a1f8c0af416f8e4a4be20afc03f0016116c28483cf02b73e741d083a509ee056c1b8912a82a3054401f800b01da3c3c02b85d11f9905460a8814a82b7160c2bc920882a30f4c093414b807e052c3258f108297050c0a0803f00160bfc1d08151024e18c482982a923220a5c10d8fd50e921e3c92287670295054601f92a082973e7497c41499faa0f5c78841439b52044c01f8f36828300fc72e4133a29a4b32096c5d31ef9049e01f8f4482474c043b492f8823f17447d6410b807e042c75d40f58b8603d2085c03f02163b342e1800b05fe3b1408f92c11d8e03cc26783a5220a0ff472880330366174c1bd8eaf045207d414b928d0a12146c2328ecf23e21be4415411f807e002c17f8ec502163b3408f83a507fa048c7678845052e432a091c03f023e441472883a507fa002c17f8ec50a2a1c5c1a68229045e1e9487f8eae823f00fc08585ad1d99044e2e980f28217174407941078baa3d6a082d1510e96044a07ad2ff0df228f42d740f3807e3d5a078c00b05fd03b61d0800b074a0f3c11d83ca81d314740e540e3807639b2070c4db1b1e16fc0bb80df8b12042206ec36b02a22cb206dc025058e0ecc06c876107410366299914481af0cbc29a40d189c204ca063c43d029102f63188178813715bc177409785a61e0a04ac3b10e79024e2a680da8123172c374408b87661a6a02bc3d700ad022619880ec80f70cf42b1407789fe067a034c0fd07bd019e27e80dc80bf189436f405d889601747724051800e002c06580c500a2083c8cd405180161ff48ce404d8422082c17081f4808b0d0419d816080770134022803b0b52037a022c04d00761e6c028804d008a0194222820d0396160c4194051808a019404a804d007616ac06f404d8076011403285c5009a014403380690b06017c0e5826b00f501a60338051009a01a402280d70c221604049406780a20134034825d00be035c044809280bf0144034804500ca160c380805e80a301440808291009a0114032800903ba13d427d84f70282019c380808b00c609a403b824301c206a203bc03b00a20404148804509ea13ec048808b007205040328077060206aa048c901110e042c485408b84fa013203bc0670df20134380887d008a13ec27c805102020a4403480771196248c49a888b12260ca409c870f048e20ba03bc00f00d2011427d80670df20134380887d02c2014408084f509ee16a42dc803b001216dc03184bd04d2040414881410b8a44ac300842301e6022c2fd406780a20404148804509ea13ec0a08065012206aa028c05100ce02440268069008a01dc06b80930b020682048c361034901de02284f709f6019c026800903ba082c03b8609061a018c0a5860a80ef0774026804500ca082c27a8051001e09ac10482e7103606aa033c051009a01a40228065001e00242c1870100ee0dcc1b582ed05ce019c0e584f5025e06aa03bc045009a160c03b84fb09ee0c3413e407780ca072c833862104ba103c3064051809a01140ee807700a2026c05e8701012213e427b82f5012e1eca05ec04500d2013403b80510136022404984f709f2025c0ee80bd06c6082205ec04d008a01a403b8089012613dc04d805109f2025c0ee80d10411024e032800d039602b40c881dd012502b6209869d0331026e0288077009a01a4022806503ba003427d82ed0122472c0cc87e70c16024e19a84dc811301142c081b480a3013403b815b008a003c004808902520144048c04d007601a402280650b061c0404881ca80a30034004803b009a0bb402c809300ca003c02280890136171402880ad0d7a11741c687e7093e118481a8283072d02b62e386c5062a41548e44051801a01940348009001e0114044804d05da01640cc809b0b8e014405686c5062a0bd408f8365039102b60ee89b102ee082a04dc00f001204ac09882e924a5022627a85e880ef01140078009015a035c27d807709ea04aa03bc045015a035c27b84fb09f2171c366800f00d20224026803b00ca00242e280f5012e026c0638161017a01dc25e852c80ef01a402285c7001e00341b383c500ed031e0ee82e10411026e02284f709f613e42dc804d00760194004800d24ee12fc063847b0a5a0b84308841d078a204404d80f100c5035e0448065020e072a05ec9530012003404d81dd05860a4407180bd120624442a08900817b077416182911d3a12cc49188af00fe0bc2056c00f00d20224026803b008a019400485c50e021be443e8091039613d427d84f70732058409584bd08c617540e0409784d209ac0cd40918b8a019c310825d00f7036430640678b72019402fc1dd001a025c1fc404d807601a402280650b8e003c00486a900ce0a440748105009a0a34929830106320c6c36586c70df2017c04884fb0246072c05688d5118a237446688df09d6150c31982cd00f644a42f088da815b109c49c807b11d60ca40e680ad059a)))) (q (q (q (ReplayFast.packedGroup 6 0x4a140e58449076a118430686092092426c121804f03e502f620b91a307424a1403382f70792207c2a683af0179019e1d0838f00cd02ce00280b3082e0e840a48817071e207a0a4c0050166105c8d1928500ce0bdc1e4854d017b038c24f40678742468c15c80670aaa13242c18833093d02ce20b812f0262209c1b781ad1a9e15741e44085882e02141d2405f8d760b943b683a280bb0b740b9404f8c0e017c02786430741013e11f81ef009e017202fc23f009e07bc02e825d02ee084202ec7ad02c1015609881a30a59013e0ee803f03ea013c35f85c8809f07ec0fa86a901fa00fc005825d068606dc180860703de07741e7805f09be08fc30181970b921b0435980bd00aa02cc0a9804f039231f463f8b5f183e314c6418c81190a14e42b582cb065244a436b91d50c2a465a027c1c900160f3c0a984df0d520c0402e81670aea05240c3804f085a07e4285850d1fbd013e0278b0083f3072418091d519522c1462f8ca505ae0c7419484ad04a62fba0a4cc89193e326c2a1814883931c44386870f19b5059e5b08b6516d22dac5b385430ace1c3c0a44153839a36546d1851716c901760a9870f00ba059c0e68b4882cf059c61581c923a90176216842b085e30c402e89dc8393150c29e8c3e82cf15d42b38b4e82a731046238b51189a312c2a18567039a1c340a4d1c10dad02ce05e80b3185230ac3198c20816702cc31b8635191d02ce65486391919015602a80b302cd02f627a81fe80bf03e407e803f000e097402f8631017a43440fc40bd8292017c31886a303ea03e407e81350c62129401f80070016181c0ee85c90d821acc0a981c9052a02f46658c3b0c6a33320e4c631094a07247d392c10502307a0e4c5171d8a40ec7d2415399a2331c3198cce80bf07d407e803f04ba0d0c0db860700be0e941d0805503fa1894370865280bf03e407e803f000e002c2ee805e829307d407c80fd007e001c0058607029217740a9805f874a0dfc02a805f052a3ee20a9c1490bba07d407c80fd007e001c005825d068606dc11481c9074e0a543018ebd0e7e1b942fc87c5043a085a0a4c2070c621a8c0fd81f5007e181c1a181ef03ba0974114823f0c06172436080f901fa04d40db8301074a0e84255815300ba05241058ed11f5e3f8414091df1fb9082e1058ed71da634943438a7b13ca328c62e8b69193a0964250420b807e453c3fb87a725163b64949414980ba06dc18090d104164b040a48fa7050217448298c2713b630a416882a3167d082e31884a507a6145c05e8e7113e6028c5bf420783ea03f401f825d0392065c0fed0d11f963f4c1e98faa83f7162c11f91a683f30e64162839683eb0d0c38385a702eb16a42c185a4808313cc0be8759008207ec0ba41d58b8a170c8c141af9e8e3d7c3bf8eee82cb05940d740038006387a0e8c5d31c5d05962e88386814f00fc0c5400399ca000c71385cb03a236a4009803f1d6e01c414b803f0b86414c11485d11c5606849428165082e029a0e8c5cb00064a9c0b68e27242a37f42e191c90dda07d411481f31c52170c37c8e2d04361e3c3c687f5200a20ec0e884a704e61ab471284ab2215072630383a083830a5c0e481f48007389c95385cb1c5200fc001818b1c4a11cc97085d31c3a1cac2e185cb007e36a42e88e031c5600cc0b28e148007389c95385cb0956000c70e8e290ba238ac0d084db1c4a385423993128007389c95385cb1c5207540e88e2508e6442497087ed0f8616d439592a70b9638a471381d11c4a11cc41180031b52176c701863d006607020eac5cb1c5209ec0e88e248007174c70e800303a306846fe40038752172c7148e250b6a1f0c001802d1b52380a0e7c363038d0726114902883834a9c1bf85cb007e09dc1788dad1c2a05dc0118069025e04a48f887ea83770a9c0a241b59b3647741d241af9c6a175472641a1807e06820d2c03b20c90686267818a833f29548c0419b8b0a0d1a0cac4fb04190646271887e83133bc496d8e6082f7401c0fa40db8116036a0bcc03f053505c61f381ca82bf00b45a3415d8ba63ba20adc3b1097a0e8a0a8c0171bad05367ba814b8ba23dea0a1c71d1e7505061e98e5e824f143c973411387624b52086d0d5038616241d2410b85da479a080c1011f7a146c7d741018a2e14647da40f383ea4a0c93a8365058103b62e184db25fe0e2c09e86830e8a1c140fe40af8766447a052c3f50729015e27d8b70807f1734089803f014a4af40a1814100ae03ec052810b024e03f401f85c3253a00cc0d9826f015e1d4c3b392f903121424081920f029a0a5c15484ab03e63d6c0bd8464815f1df409340a58286050405780f300ae049c07d810b05021144945879f0f4a1e743d088370ece20343c592f9014a06cc3b38189032a073c01985130e4e086c08681030ba208b4118863f0c7a0534907870d05a21a343da8599096902be02b8451007e4b1a02bc05701e5029601f800b05fe4b1202bc057007e174c79b4057824e00fc076810100ae029405792ce820303b420b8057014a0404057c417028605040578275052e07d4114814a815f050c0a081b3006600fc3cf87a520421d9c05792f9045214247ce81f501ea48cc3e8410182860504019803f07a63f340d9829c80af03b401f800b02a2040407f80570c9600fc1e985d1082e3f320a8c03f0216) (ReplayFast.packedGroup 6 0xec00785c70be611b20d1c951122e02a401d8e57027217cc49c419d8a12003c006803b0526064c00491ed024e24e409c8ef900760a4c3c98eee824f07740934197807601943e541938b8e003c8d290d508d9060e0b5817f23c647dc830417f82e600ec1f281310526003c004800d12ae47b40bc851b0a323c5c03a8e7e82f305e428b8e8903663c9a0bcce8503663c7a0b9c03b07ca0a4c460417187b20a941758a6a82d700ec006816b20f60e920b5c00d079e0f2c291809309120e82098c13102cf003417f4153807601942bd8530826304c401d83e502a504c60b3813100760a4c2e3800f03ba3dfc53892471e0e0b0c7d982ad1271059e01d806506d214c20a9c2930202255a098c13100760a4c3c941378212058a098c03b03ba3e142e98fc0809f07740274125830a05fc17180f6819f136c0b440b3805612340928395076600ac067848d01f61324268839507360ebc1ce85c3102a072c2a980b2824b00ac24680fb0736170c2344067819e019a07bc0fd203d03a601d859e819f120c1d880cf24460e4a033c81701ee03a420a806681e303c424680fb0a9e15ec599411d839613e427f8a1681e3123407d8466810b03c426484bd010a102c1ce880701d21202078d145099212f404280f081ef205c078c0e9079100a60bc802920f9029601484850149037626a8124819f001c01f83988123088407b919b06ca4612042c3e11099019e22f81ca809f189c8344005898a072a001c41700ce0e9426284d707421f840428449039612ac027800307ce207c06781310006013c03387e1000a03c420b83a5098a135c1d080850892072c1f383c90aa6207c06783b921ea12ac603809102a6384a048c41700ce0e9426284d707421f84042844903960f9c1e4881f0aa2142430f8c0709560bfc00683a7009e000c22a809101ba054c7bc40dd8b9619542ff80dd044d024620b8067074a131426b83a10fc2021422481cb07ce0f242a8881f0c3e301c8058137023a02441134137800a03c420b8067074a131426b83a10fc2021422481cb07ce0f242a9881f019e0ee487a82908257375c2ea8de480db174c7ab4067980e013c001841700ce01b41e483a1250a13dc255812b01261354098c1531fb617447ec412b882e0f8c1e4406d8a12019c0278003082e2df494284ab025605ac09884b700da116c73e8f150fde06cc01987e4826304c4942412b8a12019c0278451000603c4002841716fa12ac2bc852f0aa615340958131096e01b47238ecf1c2601b40c98e7d026e3c52098c04f08a2000c2bc852f0b6616c420b83a10772000c02784510af214bc2a6841720f60f1c00290e6816b006c00a8dc4816704c4059812a80cf105c001804f250a12ac03380b502a7146403640b5803a386c3bf8e3e80cf013c2288003082e019c1e583c9001a14241d09285074e12ac2bc912b08aa01b49068f310efe3f12036d1ff21ee1fc4376878b26161842033c3e7082e019c1d084f72509019e1e8841707424a141d38443039619341148389214a1f12027c417009e0e8494284f70792054c20b804f079e0e841e483a707a201b405a806716fa3dc41c487c91de24b64730415389ae024a027c0b500ce0bfc0368f710a122df40c480b500ce4a142bc80030a5e16cc1bf8417074213dc1dc815301e22df43f08167047a080c0f881c7009d059e7308f491eda06ec79d415380060bfc05a8067250a15e429785b306fe105c1d084f70772054c0368f710aa215342a9850901e200145be816705260c8c14890f50311059e05a806705fe01b47b8800d0a122df40b885c90bd6059c042417180060bfc05a806702a601b47b8850916fa18bc0b3c7e10311054e00182ff00ce4a142bc852f0aa2153420b83a109ee0f1c036800d0b9617dc2ff861f044e037404840858006105c3068609010a12c205ac067016903a629180e8816b054c00180f1000a105c0b383cb079201b428483a1250a13dc2bc81bd0b66154c2a680cf07723c447eb8e4121ea3b1c05a901882a7019c0a9816787c63d520a9c0670006105c5be83c90a124a142bc81bd0a9a033c73d8fd70366063c05ac7650ece1e3441e820080cf000c20b83a1250a13dc26784c901260f2428e80670395024e1f383dd0395019e22486648007038c03385cd000501e62e88e0c804317447e8400380ce170c20b83a1250a13dc17f8c0701e200841ae80030a52149c1e380930a4202340d481cb08920ed423092430c1a18243dd825b0c9e0dac18b8185042202d40a988c3158601e44e841539186277c03c81530b6e2ba20a9c079008e282205ac0b5183a16dc4618a8b008e27c205ac8c31771019e20b83a1250a13dc25580f1004200ec83284090b3e019c1e4844307ce0f8c05a81cb0c9a08a40a9811b1eb23d343bf8ef482a7046c90b906f08ad019e20b83a1250a13dc2938694809f08dc8e281b68043105c0338b7d07420f242908527250a13dc0e584490c121c04306804f0d6a00842fe41499c4200546ed4021804206e2096c12d1f5102f62e98df481670ba40c14067809e105c0028c0707424a1415c84f70886019c0b885a7203619342c1860f0c3e17b436482e90d31013e002841701660d841b6836b017a04bc098882706260c840d1804f07420ae4221819d0d9102d61d083a509ae02d2027c417104e2df41e485270742)) (q (ReplayFast.packedGroup 6 0x8ac25c83f706fa0354475895b04aa0ef202ec03b0526011400280c112a202dc3d7895f013e0194007800d1272017411080630396364c4a684c512aa078c42b806a80c700ec14980450f5e257c19580050182254405b886d085e074c2b986090e16027c0068449088a25341e5894f033a255c29d833f032213c44aa8157111d0176022800500b31614882404580760a4c032804512be01640ba84b080b300ec149804512be003c006800923da001403289170196030c0fb841d084a18040eb815323b61c1c4ac84df12ae24e41b18365049a15ac0268139051213ec447404d80760a4c49c8917065a001404f8131001e002400681bf0eee1de43ac879904660a640f088eb00b220e44c6837c808b003400280450196011e2118004808b003c006803b052600248f68005013e0774026804512720b0c09a80890eee1d643bd83310e16073419d83cd04720afc43e815906d6035416f88eb06fa256c49284f300ba025c8558047120a22c41a9886c808b003c006803b052600248f683310aee1bb4002809f02620194154866b0cc602244aa895b0ef613e406a8859008a066405680bb039615e41e78076809b003c006803b052600248f683310aee001404f813103ba40bc42c877b011204d41618261127101260ee82c30b8e03bc19e867b01aa0af2022c065001a032c0fb8581039500160b3807b0126013400280450126054c03d8005087a00242208063009a0774377848b009200ec14981dd1bde1e4c6f34045801e077402281b9018d0126049804d000a10f4220815300f604c401d8293024e01241528938800b01340498607165e054c03d80650012171404a81730136475c0ec85810ec200140548127061a09f439a848b0092226c05e8fe70f81026e04a81730076024c026860700f604c414985c7001e026c2c48163024e05c4341924b0515026e04a817301260134303807b0262019400781dd015204241d183cd05860a140b882150621013603d809300ca003c04d809502e6013400280df02c500162c08004812b024c01d80650b8e003c05185610b25013601d8293012601ec04d804d012a04c4152800f00120774006837d12720b0c05485810b12255409d91ec815301942e380dd05aa19ea04ac09302a600ec149891712ae08bc72a851b1cad013604d809302a601ec01d829300ca171c0078009001a075c8f1816123e211ac0b9804d23da245c4ab8179045e06f2026c5c70126054c00780650136075c8f8846b02e618040068009012a04c401d8293054a01346cd8938809b171c007846b00f60584049858723c604c403280090b8a07741d18171050a0c0c287804d0dee0b7c09786570851026e04980650b720fa2024c00900c600ec149800f001a0e7c1be894d009221b203dc09300760a4c03285c7001e00242e281dd01ce01ec0a980d312ae110421e843b129a0e5c4a7809b05fa22c4054810f0e8206ac090846b1b02254a054c03b052601ec049815312ae039c0698441087e256421e85c5001210ec1cb894f0136003c00691ed0ad60bf4458853b10da096438881d3084e01942e38391120a0c740d581ad024201cc235895321223e742388fce8137024c07380d3087e478c8d3860a80f7039c04980650b8e003c03d81a7081a072a03dc0e700760a4c03285c7001217140ee852f0152255c0e584df09f61404282850712aa254c4a6839912b6114c03d82fd1162466449286570c6e3a1c7e98f9907061ca203dc0e700760a4c8f181c300f6257c09a809a81cf024c20d803b052604c4049857b12ae028c2c385810b8e05cc07387930a3239fc0dd81451fe63f82073c093014605cc007800d00760a4c09880090b1247b42bd89570b0205e40b48297028a3a1428b8fce81a701940e584fb05b102a601d8065001a16ac29792068147171c00791c2812702a400680a307960f3c04983dd01cd024e051800d079e024c06940e7807601942e3800f0a5e069c0e54093801a028c1e783cb0152024c30480e7088a0652049c00f007601942e3857d0a5e069c04940e780760a4c4aa800f001a002405183cf0f5a47b42e3895f02d624e43418169028e19ac77b40a38152028c0cb828681a715f430840a380760a4c0aa80a900ca0e9427d80a30b06072c069806509f6437c0e540d38b06003c006800923da254401d8b2f0c0612c41a189590ce6034c073895b030621b2051c0a9074a13ec01d829312ae2544007800d001205548f685750b8e257c3088331165e05ac304893900ee21643bd80a302fe06042358121030e22c203bc03b0526255c09885c7001e077437a902f0d561974153866312ba3ae44ad807708d5028e09a8b2f03ba1d0401d829300ca0224051818710da22c42cb90e900b244e40d5418391d6028c0f685e100a50556086803b052606744ab80a90306478c4af85c702ae05544aa8683127219ac0c98feb1fd9064e3c985191fc1060e2e3800f0326055c23640a9815205840c18610833b00ec032857f0a61060e00781dd008a177a0b0c03b001e478c0b18d9b02c105ae0ee8741165e0eb430440a982d600ec1498065001e0024006818308a2064c1be91ed0152255c29881970afa25544af813b09ce1844093809b813624e2054c03b05262544007800d032600248f6819d122e02a42e3850908da068c0d48939027206f63c98e548353) (ReplayFast.packedGroup 6 0x47a02dc7dd056641641fe925f074e01a407e84d1229217441e883d51c7a08f420f81c7044604dc05b805a818300cc06040d5813200cc06880410296174477b905907fa0312069c4d101fa497c8f285a90a0a04da04cc0d10132010203dc62700f502666fc85d11e9d016e02d809881a3034402e8dea81a3020402080cd8ba23d0205ac00b0169014601f8050801f03e400740cb8906201a047c4f9011d031e2108148811b430487c4041808202342688f3d074a0ff47ba80c5a1f21c543eb8229200a43fa046cf751cc607947794041818a0a4c07e84d10076497c82c804107fa3efc7e090730a36023432f8669192d031673a8f0b03ca3f02061c411228903062e88f0c817f145c82990cb227e4a3205ece3b00c637c2007c00f00d502ee39390290f4a079a05cc0312605024e049806b016b18b43c892230c5a02d43c840b789a216fa05ac18b09920022049c62d012502ce1179024816317545d4408b968e11bc1cd83d11ff1012e314804a808f022c02340ad816a36b400b8e0a815300fc81c40a38b9a014a04fc37705760f5c6c780cf0b1246aa024c62d0091026e0169306812f48a487d83790e25025601f81a48127147c8b1408d8fb20f0a044c7f3205902060d080808053136c57f80ed0ffe0ad45124027804e01da002c0050051021e002901281030014043407b800a41a201ec005007901de0028ff480d700148584065800a4272031c0051af90186002920c80230014008405d834203a202cc0b309a203c482c4053804a0b1c1d985a10741013600290b880970014825404989a229c407e8794808f00941d983a301b213541df4045a26e175a011c005004616fc0bb8add210a0cf403086db057e02c4094837301024a62020c62701fa1e5485b403b8c561eaa007c4db1b1e038405f85be801b147c243400983960fa48414005800a00ec14980650b8e003c00680450082011c381870500920ccc0e5800912b2180406580ef098e03ac072400980760a4c02285c7008201940238703000a012419981cb0e86254c26f8939122e0c9c32e809f0262003c004800d0c260934306841d02a6255c2358173054a0784475804b10da02e413491ed0ad606fc026877701aa0b9c0be895b027e2492025c03b0526010449c8131000a0124309860d083a171c0228065008e1c0c19981cb0e86003c0a9846b02e60a944ab871112a61c1432e800d019a074c21c911b01a2131c4aa4049808a011c382870300760a4c0208939000a04c403285c7001e0034303860304722564388804901ca03540db830100b203ac03b80b7039621b40e9805d20ce23ac166871b053e012c2f1894d08860f2c0ce846d02e5012e01d82930082001411c8045008e1c1438185c70092039406a860312b2016405b886d013e419c4758065001e03ac0e585c50c36014c40e804b0e8e2534863844300e6123a02ec03b0526001402c80b710da011c301861712b1016601d8293008e181c4a8804912aa15b402287030b8e010438280e51272001404f8065001e002400691ed0652051c0df87790fd201ac4a685030ffa072a024c03b0526011c30389510c0625642168711008a1c0c02089390cba001404f8065001e0024006867312b60b4402491ed018a07342ba808d129a0d44277882910620aac3a78407077614342988956809301140238005027a03ba023c03b0526010449c80450cba00142e3800f001200344af86830cfa1c2c023832b01aa245c11c8241036e0c0402480b703360304436837d12a21824818811911d614ac167885b04aa441a024c03b0526257c02389170082171c022867d0d0613e449c832b0cba001404f813100ca003c004800d23da066405685770176072c81789510996216483d877b02e60a942884041808a1974002809f026200ec149800f00120774006805906960d5402e895b0092366c6cf895f23da011c2bb8917205e090442a885902fa1dec0448135057a11ec17182df11d60df4492804105022aea024c059008a00ec14985c70d0a19ec02486070c02245c1268958809301142e386850cf61c1402c800500760a4c0ee800d00c6012415e80cb05c2180c475825712b1018e01d829312a201142e386850cf61c0c4aa84e500b21974002809f00ca003c0068135056a018c4a6807b00ee058c3fe8505039501ee12281dd122e092410488ea80ef001401d82930c0602dc4ac825910d9018e2b6806b100a12ea02cc03b0526018c4af8d9b00b1018e022865d000a027c098803b0526171c007800903ba0034376870b008e245c120805d12b619ec6cf91ed039a15dc198902f10aa21643d4817d0ef6022409a82bd05920b8c16f87b506fa249413f8aba80bb011433b8059a20a0012023c6ed0452011c3084045800a00ec14985c7001e01143d780590c2210740a9895700ba24e46cf85930b75017601d8293008a1ebc4af80590c22001420e815312ae15a448b80b910da092c0e9806522be0ccc0e584df065e182c385813103ba0174153829903c240bc475885510b60464135817d220e256c348827f04120b9c492405d80760a4c02287af12be01643088005083a054c4ab8569122e02e4436824b0666457c04f8065001e035c0b98663023a256a02cc045000a0d0402e813500b2071202ec03b0526011400280c112a202dc436842f013e003c004800d00ba))) (q (q (ReplayFast.packedGroup 6 0xf40028090806f00c401b8dca807b014c01f803c808700447af403b80624c1a01cc031005e3ba2019c1511d3500960098077018d008e3c58213040100860169131225e452c41187568033145404d40118002050c00c83bb000200443be811b007e36a40d28767013e39842dd92f91de100461dd80010012377c00880011bbe004c00a80171c4a3a8c08d8113013e008c8b892ff0692497200cc3bb001200046ef8f5500320046412802d1bf1003e28a83d5006645ec064400980123d1c01080010022002405880210766445c010800f000200462e68046801f0024010800f1a7a00941d9800101b60e8c1d0803f09560044038803908de2d8c22b4039804a0ecc1ca83f50106015c1f440218042174c0048f60804300240104035817607ac0f4905280433ce40048f611ea600040d7809f20a1003e00480011ebd002605180090042445c97783a7001e04b42ee80630a2e00e401981d10179008600780090002441497784ab00420454031877f220a12ac85e87f70f4e1fc43ea85171f4600d470a9009027a38aa01ad105095642f43f887d50a2e3e8c70b813d02c9008685e87f10f161d8c88e806d0a2e08648ae818d043a01fc7c680971c61003e00492ef0002050a004c00f00123b8200fcf81000208d2004c0090002003c080801f0042027c02a4021801e017a00fc0011e91003e01080090002045401d800f0a2e1dfc00f93010ed21e9c0c7827503620a5c067805c803f00ec020400f800216ec79d8e611ede010c01a8ef103763db46c7800f07fa3a8c00f9000807700241e980011cc200041f285bb0076027c086905f1de100860048021025a01247ae8e5d1e6e010c776804f1eb6363c007930107fa3a7c3d3923f207e0444139404f9d264022024c0011ea9010e15280c4804300040048f9d07ca0084021809f009d010e004800107ca3e7401083d300f500860008e7b0042027c086905f1e210026021800900b2016c0d286f91dc248a43bf804900bb0574779405b80b201b479b40598012145c021809f07a6015677581231cb5013e1e98f05024639c2004c043245200047aa8f491ed204542e98f3b013e069497f80f500121b8c3e892210a12153418781890026007c02a8ea28093136c0ea4043807601041e9805e8077000408d4021800200847ea400180024c4401d4033803a00ca006c00d1d3500ee01d804180d237aa01dc03b0002108c8e78099047e06d4308403b9daa0002019c3d50fa63e8a011c10b20910006011803b006600040408f648077008c0198001209900ce042806707460e9420a821e80470004001802301023b6a011c0010006008c0408e830006000477d4023800600040198eef0002000c07e80228067000c000803300ea3ce2019c003006600ec39392f70f4a3d9413a84cf0c560a5c0bd403b80063d4c228801f2552008e01d904e803708bc068400180460174000400d85023cfa000c023013201040218001001a007c76185d11d7d00367a2800180860104000800d003e007403c8e10801b01040218001001a1744721801b1d910036722801b1d990006020800100e6010c01c80230c5a03a4024810d007e02a405380b5099214dc2d9851f001a076c08b8e810ab21b2c3628339033e0bd4180836b011e0b0402c805b22da013c3d085d50f16444c72c405b9dda007c746404f8366013a02ccf5b003e3aa2027c2a9154a2d6450d86890d16040c84440438002024c01140018046010400080c101aa013c02c80a5009244940d980f30452086c3c490211ab602ac15480431bed0166083804f803205b409540238102013c02c807d011a010402d80231cba007c7274059809e0eec02c80d3009d0236020804f011a01f402d80cb004602dc8b48f44816f08bc0009053052e03dc0d8918706f5008e07e84d10045016e02784d101fa0e8c1d283fd00b6058c05b864303e208a438a91911ea1032e03e80fd09a20abc011c0b7210a0eac8bb8022811b013c1dd80590082023405280cb01ab3d1400c8dd88197032c0dd8f5a819700640dd8de4811b010402784d102da3d141d2805b07fa03dc7ae82970119013e02790b4818336dc00c8e5c809f013c77b85d11de502968bc8f36809f01a402f804f029a03047a080cb014a03cc11480d18a3605ba065c04100260eec715801b00e23aa407d8010814b0ecc0ad83a1014a0fa2060c2a90189013e02781df058603047a782ad0195013e027805e80f73eb42e88fa880bf39dc7a7404f809e01ec02f40c5818a09d202fc05f1eb503163d287670a364be202fc2a900820004149810d036645b45a9879f036a017c41b8b6d16d219840a7404f81a2013c020816d052604348c881b3040a1a845b4870f01aa358c7bd8f771ee6031428d903d0d1e1a341ff8401251a05bc36886d3054208b425640d585524a3428d8f790d0e3dd2068c2c31e820aa4065c10d052606cc5a9405989a24bf402c409381d200fc04940c18baa01d477b404181020104034c5d51cd1016607e84d100fa056c09b8059024a073c0c2405b8b1208f40e3404180820174068804100b601a4856409981d245c401f80a70196076a034c0e900d201242e88ef680d3029c2558033038237ea02dcf4b0082398c02480e91de6029c2558f73055237ea020c08100b642b4020405b81a2026406a8041005a030402d87dd00fa) (ReplayFast.packedGroup 5 0xee026804f000600ec0108f0e8077013c0018055008a002400d8517224a373c01d8ee880ab0084026c04f1e0a17740264051805603fa027c01b1dd200ac00080fe809b00047844035806a355a024c0170091004600080111f1d012e2398738809311dc044404787aa462a021c0c321f6015201ec3a1084601c2015c1df008e0102002c02b0832019401e8005008601442c292ea808f006487d8047008700ac03780870085011e02b91892602174c39687a71e96079c10d40458002013a021c817009100ce0008046805b006c79d402387760022010c0010229006e6d480428033006402190028033000400c804302850066021801b0046006401080e300063ce41578f370e9a3cfa010c0031e72008405780328043000c74d804d1e7e11dc79a80090502375c025802d0fee44bc22b8297095600844228f408033010c00d802300063ce47a185151d36016400c8f37215e1fdc004804a80333d0c0018f39008a375c019801880b3000c79c8f430a2a3a6c79f8477259a04cc3f687f707fa1f0c02584b707423cdc15785d88097375c01991328047008c071801b0086014c00d80431e7e0eec0258f3708e60024052815f1bad012e00d804300463cf42e8804b1e81008e00d80430046014c7a18d410776145402c8f35001202946eb802d22621c8c8c9902922ea1e9441e901504e61abc3db902c80b3145431885cf211e127479a83d1078203243eb900510761d7c13a86b10cd64aba011c01b0086008c029c0031e71008e00d80431e86145479f80531e6e11cc816903f0fe20ff401140538036010c7a1851507763cfc1bf8f350012375c22c802d0fae1e3439183c30782086c10c8041002a0ff41ff82471b1e1c2402c8ee88053173402e401b8052038c00d40458b9e014a014c0690036069401485d31de601d47a5401b80b601142e98f7500363bca022c5d3077601a402292a3016501761f984992115016e2e980031ec101660d9903c808b3dd428a8f608087010c0008f49008a3d440018f470a2a396c0048dd907ca0a4c88f930101361da439680d5031e086c1d780a10452278477281f08087000400180430282000c022829300020f942dd804300b2027c1e9904e80b304345b281b3261d015608981ca808b015472d8059000600246ec80d51e8a00047a48f4b1dce01147a6405980aa012c02f404588e600b40224055800201540018141002239fa02ac00300aa015e000804280ab015c77380030012015401683d31ea605b43958f530f623d8a02ac00900a9015e00080570006010a02bc00307a63d84025905080ab0f4c6ee404f9f9200447d3404380863d22024c41900de)) (q (ReplayFast.packedGroup 4 0x400191890009000600280010046006401a8013002e02b2002c0051e7e00040068003001200446eb80191d36010409e8477020a3ba2002c0610081000600d800b0002000c00280090baa006402b8007006200dc09e8de4800f007497a80471ec601847b240058002000c00480050032015c00f9105000e388c6d684ab00623a2a000c00b0032007c70e8053000200b4025800f1e7e038c7a1400b8016001479b400b800a002c0018f5280170eec0048021000a031c01a4005800a00841d9800b000600f2002c01b002a001400c401580563ce401280211c3a00646eb8041027a441400a80391f610096000802b0059008600f8018800f001c012401f800e009a00bc00700ed002e0358007800e005c022800a800f007c00d80171e82006c00b8d791e7e00fc019800b000e02540018f391bae00647a1802f008601240148e9a803f174400b801b1e79005e0058451000e04d4028800b0bba01b2005c001005a002c00b802100563d5200bd297000d002e00d801e800f000c02b8007003600ec00c8f3d027a0332003c0031aae002401d804d01f2002c00c8ddd1d4200c400b813d000d002e01d800b003202fc15385d3003204f47b9404d8076011400180f9001202742ee8f530172376a022c01b0bba3cda003cd57007e001c04582b71ec9) (ReplayFast.packedGroup 0 0xd8ee10036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28835 : (runProg 6 (evenMask 217) (s28835,get4 s28835 0) p28835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h18 h21 h29 h50 h51 h57 h67 h77 h82 h85 h89 h99 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s28835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1015 u18 18),(R Z4910 u29 29),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1992,Z5494,Z1992,Z1992⟩,⟨(R u119 Z2821 119),(R Z6872 u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z275,Z4050,Z275,Z275⟩,⟨Z1317,Z5015,Z1317,Z1317⟩,⟨Z2162,(R Z5728 u29 29),Z2162,Z2162⟩,⟨(R Z3050 u115 115),(R Z7146 u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨Z1519,(R Z5144 u29 29),Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z6070,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u119 Z3252 119),Z7330,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z614,Z4666,Z614,Z614⟩,⟨Z1723,Z5314,Z1723,Z1723⟩,⟨(R u112 Z2432 112),Z6541,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3509,(R Z7581 u89 89),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4928,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u99 Z2021 99),(R Z5601 u29 29),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u119 Z2876 119),(R (R Z6949 u18 18) u82 82),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z308,Z4114,Z308,Z308⟩,⟨Z1372,Z5058,Z1372,Z1372⟩,⟨Z2184,(R Z5746 u29 29),Z2184,Z2184⟩,⟨(R Z3100 u116 116),(R (R Z7207 u18 18) u82 82),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z498,Z4414,Z498,Z498⟩,⟨(R u96 Z1561 96),Z5174,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2329,Z6194,Z2329,Z2329⟩,⟨Z3321,(R Z7377 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z715,Z4741,Z715,Z715⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5360,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2467 48),(R Z6630 u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3557,Z7630,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z152,Z3873,Z152,Z152⟩,⟨(R u119 Z1194 119),Z4946,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2065 112),Z5635,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2973,Z6994,Z2973,Z2973⟩⟩,⟨⟨Z346,Z4178,Z346,Z346⟩,⟨(R Z1409 u89 89),Z5080,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2219,Z5802,Z2219,Z2219⟩,⟨Z3144,(R Z7245 u89 89),Z3144,Z3144⟩⟩,⟨⟨Z522,Z4490,Z522,Z522⟩,⟨(R u96 Z1606 96),Z5213,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R (R Z6349 u18 18) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3393,(R (R Z7499 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R Z771 u77 77),(R Z4773 u29 29),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5395,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R Z6742 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3620,(R (R Z7722 u89 89) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3982,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1236 96),Z4985,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2121,Z5665,Z2121,Z2121⟩,⟨Z3005,(R (R Z7088 u18 18) u82 82),Z3005,Z3005⟩⟩,⟨⟨Z380,Z4250,Z380,Z380⟩,⟨(R u96 Z1444 96),Z5115,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z5958,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,(R Z7280 u116 116),Z3191,Z3191⟩⟩,⟨⟨(R Z559 u67 67),Z4558,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1643 96),(R Z5261 u29 29),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2399,(R (R Z6391 u18 18) u82 82),Z2399,Z2399⟩,⟨Z3443,(R (R (R Z7540 u18 18) u82 82) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z941,(R Z4854 u29 29),Z941,Z941⟩,⟨Z1955,Z5448,Z1955,Z1955⟩,⟨Z2646,(R (R (R Z6800 u18 18) u82 82) u116 116),Z2646,Z2646⟩,⟨Z3677,Z7801,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4914,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z2002 u35 35) u55 55),(R Z5538 u29 29),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6899,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z287,Z4066,Z287,Z287⟩,⟨Z1352,Z5020,Z1352,Z1352⟩,⟨Z2169,(R Z5733 u29 29),Z2169,Z2169⟩,⟨Z3055,Z7157,Z3055,Z3055⟩⟩,⟨⟨Z473,Z4334,Z473,Z473⟩,⟨(R u32 Z1533 32),Z5149,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R (R Z6114 u18 18) u82 82),Z2295,Z2295⟩,⟨Z3264,(R Z7346 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),Z4690,(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5326,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6561,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3519,(R Z7591 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z4932,Z1148,Z1148⟩,⟨(R u48 Z2032 48),(R Z5605 u29 29),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),(R (R Z6956 u18 18) u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z320,Z4130,Z320,Z320⟩,⟨Z1376,Z5063,Z1376,Z1376⟩,⟨Z2188,(R Z5750 u29 29),Z2188,Z2188⟩,⟨Z3105,(R (R Z7213 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨Z506,Z4434,Z506,Z506⟩,⟨(R u32 Z1578 32),Z5186,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,Z6206,Z2338,Z2338⟩,⟨Z3326,(R Z7385 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z719 u77 77),Z4751,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1834,(R Z5371 u29 29),Z1834,Z1834⟩,⟨(R u112 Z2473 112),Z6652,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3564,(R (R Z7691 u89 89) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z159,Z3877,Z159,Z159⟩,⟨(R u32 Z1206 32),Z4956,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2073 112),Z5646,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,(R Z7010 u116 116),Z2985,Z2985⟩⟩,⟨⟨(R Z351 u67 67),Z4198,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1413,Z5086,Z1413,Z1413⟩,⟨(R u99 Z2226 99),Z5819,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z3155 u117 117),(R Z7251 u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z532,Z4506,Z532,Z532⟩,⟨(R u32 Z1628 32),(R Z5236 u29 29),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z6359 u18 18) u82 82) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3399,(R (R (R Z7515 u18 18) u82 82) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z775,Z4781,Z775,Z775⟩,⟨(R (R Z1918 u97 97) u117 117),Z5402,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R Z6753 u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117)⟩,⟨Z3641,Z7741,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3998,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1244 96),Z4995,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2133 u97 97),Z5673,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u51 Z3016 51),Z7099,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z389,Z4266,Z389,Z389⟩,⟨(R u96 Z1451 96),Z5120,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),(R Z5986 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u118 Z3202 118),(R (R Z7307 u18 18) u82 82),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z564 u67 67),Z4582,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1647 96),(R Z5265 u29 29),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z6420,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3449,(R (R (R Z7546 u18 18) u82 82) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u51 Z955 51),Z4861,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1959,(R Z5458 u29 29),Z1959,Z1959⟩,⟨(R u118 Z2772 118),(R Z6812 u116 116),(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3684,Z7817,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3762,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4920,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u99 Z2010 99),Z5582,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6915,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z293,Z4082,Z293,Z293⟩,⟨(R (R Z1357 u82 82) u89 89),Z5032,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2176,(R Z5737 u29 29),Z2176,Z2176⟩,⟨Z3075,Z7178,Z3075,Z3075⟩⟩,⟨⟨Z479,Z4358,Z479,Z479⟩,⟨(R u96 Z1547 96),Z5155,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2307,(R Z6146 u116 116),Z2307,Z2307⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7355,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z671,Z4706,Z671,Z671⟩,⟨Z1755,Z5343,Z1755,Z1755⟩,⟨(R u48 Z2458 48),(R Z6606 u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3525,(R Z7606 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1162 21),Z4936,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2041 48),Z5613,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,Z6961,Z2946,Z2946⟩⟩,⟨⟨Z328,(R Z4146 u29 29),Z328,Z328⟩,⟨Z1385,Z5070,Z1385,Z1385⟩,⟨Z2205,Z5768,Z2205,Z2205⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),Z7219,(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z510,Z4450,Z510,Z510⟩,⟨(R u32 Z1582 32),Z5196,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2345 u77 77),Z6222,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3333,Z7396,Z3333,Z3333⟩⟩,⟨⟨Z724,(R Z4757 u29 29),Z724,Z724⟩,⟨(R u99 Z1846 99),Z5376,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u112 Z2477 112),(R Z6720 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3578,(R (R Z7706 u89 89) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z179,Z3881,Z179,Z179⟩,⟨(R u32 Z1215 32),Z4961,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,(R Z5654 u29 29),Z2083,Z2083⟩,⟨Z2993,Z7043,Z2993,Z2993⟩⟩,⟨⟨Z359,Z4214,Z359,Z359⟩,⟨(R u32 Z1420 32),Z5092,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u99 Z2230 99),Z5830,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3164,Z7265,Z3164,Z3164⟩⟩,⟨⟨Z541,(R Z4522 u29 29),Z541,Z541⟩,⟨(R u32 Z1633 32),Z5244,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2377 112),(R (R Z6370 u18 18) u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3427,(R (R (R Z7521 u18 18) u82 82) u89 89),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4792,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,Z5412,Z1924,Z1924⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6771,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3660,(R Z7748 u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4014,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z5004 u29 29),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2138,(R Z5713 u29 29),Z2138,Z2138⟩,⟨Z3029,(R Z7118 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z401,Z4282,Z401,Z401⟩,⟨(R u96 Z1458 96),(R Z5127 u29 29),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),Z6030,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3233 u55 55),(R (R Z7313 u18 18) u82 82),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z588,Z4606,Z588,Z588⟩,⟨(R u96 Z1651 96),Z5269,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),(R Z6494 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3455,(R (R (R Z7554 u18 18) u82 82) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4869,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u118 Z1966 118),(R Z5463 u29 29),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2776 118),(R (R Z6833 u89 89) u116 116),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),Z4924,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨(R u99 Z2016 99),Z5597,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R Z2865 u55 55),Z6929,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z297,Z4098,Z297,Z297⟩,⟨Z1362,Z5041,Z1362,Z1362⟩,⟨Z2180,(R Z5742 u29 29),Z2180,Z2180⟩,⟨Z3082,Z7186,Z3082,Z3082⟩⟩,⟨⟨Z488,Z4382,Z488,Z488⟩,⟨(R u96 Z1557 96),Z5164,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u13 Z2314 13),Z6182,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7371 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u13 Z679 13),Z4726,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R Z1762 u97 97),Z5351,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2463 48),Z6620,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3540,Z7615,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3869,Z141,Z141⟩,⟨(R u119 Z1184 119),Z4940,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2050 48),Z5624,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,Z6969,Z2965,Z2965⟩⟩,⟨⟨Z335,Z4162,Z335,Z335⟩,⟨Z1404,Z5076,Z1404,Z1404⟩,⟨Z2212,Z5777,Z2212,Z2212⟩,⟨Z3137,Z7226,Z3137,Z3137⟩⟩,⟨⟨Z518,(R Z4470 u29 29),Z518,Z518⟩,⟨(R u96 Z1602 96),Z5202,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),(R (R Z6237 u18 18) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3384,(R (R Z7493 u18 18) u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u13 Z738 13),Z4762,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R Z1870 u116 116),Z5383,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2481 112),Z6735,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R Z7715 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z184,Z3885,Z184,Z184⟩,⟨(R u32 Z1221 32),(R Z4980 u29 29),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5658 u29 29),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2997,(R (R Z7082 u18 18) u82 82),Z2997,Z2997⟩⟩,⟨⟨Z375,Z4234,Z375,Z375⟩,⟨(R u32 Z1430 32),Z5097,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2234,Z5858,Z2234,Z2234⟩,⟨(R Z3182 u54 54),Z7271,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z548,(R Z4538 u29 29),Z548,Z548⟩,⟨(R u32 Z1638 32),Z5255,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z6378 u18 18) u82 82) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3434,(R (R Z7528 u18 18) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4816,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1950 u54 54),Z5434,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u51 Z2634 51),(R (R (R Z6795 u18 18) u82 82) u89 89),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3668,(R Z7758 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z262,Z4034,Z262,Z262⟩,⟨Z1310,(R Z5008 u29 29),Z1310,Z1310⟩,⟨Z2156,(R Z5721 u29 29),Z2156,Z2156⟩,⟨Z3044,(R Z7126 u89 89),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z434 65),Z4302,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z5139 u29 29),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z6046 u18 18) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3248 119),(R (R Z7319 u18 18) u82 82),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z595,Z4650,Z595,Z595⟩,⟨(R u96 Z1655 96),Z5273,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),(R Z6508 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3464,(R (R Z7565 u18 18) u82 82),Z3464,Z3464⟩⟩,⟨⟨Z999,Z4904,Z999,Z999⟩,⟨(R u118 Z1970 118),Z5476,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6857 u116 116),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3719,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1021,Z4911,Z1021,Z1021⟩,⟨(R (R Z1998 u35 35) u55 55),Z5498,(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨(R u119 Z2822 119),(R (R Z6887 u18 18) u82 82),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z277,Z4054,Z277,Z277⟩,⟨(R Z1329 u18 18),Z5016,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2164,(R Z5729 u29 29),Z2164,Z2164⟩,⟨(R Z3051 u115 115),Z7150,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z470,Z4322,Z470,Z470⟩,⟨(R u32 Z1530 32),(R Z5145 u29 29),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),(R Z6078 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u119 Z3254 119),Z7331,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z616,Z4674,Z616,Z616⟩,⟨Z1727,Z5315,Z1727,Z1727⟩,⟨(R u112 Z2433 112),(R Z6546 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3510,(R Z7586 u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u118 Z1137 118),Z4929,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u119 (R u99 Z2022 99) 119),(R Z5602 u29 29),(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨(R u113 Z2921 113),(R (R Z6951 u18 18) u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z309,Z4118,Z309,Z309⟩,⟨Z1373,Z5059,Z1373,Z1373⟩,⟨Z2185,(R Z5747 u29 29),Z2185,Z2185⟩,⟨Z3101,(R (R Z7208 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨Z501,Z4422,Z501,Z501⟩,⟨Z1570,Z5177,Z1570,Z1570⟩,⟨Z2332,Z6202,Z2332,Z2332⟩,⟨Z3323,Z7380,Z3323,Z3323⟩⟩,⟨⟨Z716,Z4743,Z716,Z716⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R Z5363 u29 29),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2469 48),Z6641,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3559,Z7631,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z153,Z3874,Z153,Z153⟩,⟨(R Z1195 u85 85),Z4951,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2067 112),Z5637,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2982,(R Z6995 u116 116),Z2982,Z2982⟩⟩,⟨⟨(R Z347 u67 67),Z4182,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1410 u89 89),Z5081,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u99 Z2223 99),Z5806,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3147,(R Z7246 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z529,Z4494,Z529,Z529⟩,⟨(R u96 Z1607 96),Z5214,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R (R Z6350 u18 18) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3394,(R (R Z7500 u18 18) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R Z772 u77 77),Z4774,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5397,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2508 113),Z6746,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,(R Z7730 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3986,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1238 96),Z4986,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2128,Z5666,Z2128,Z2128⟩,⟨Z3006,(R (R (R Z7089 u18 18) u82 82) u116 116),Z3006,Z3006⟩⟩,⟨⟨Z383,Z4254,Z383,Z383⟩,⟨(R u96 Z1445 96),(R Z5116 u29 29),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),Z5962,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u118 Z3192 118),Z7290,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z560 u67 67),Z4570,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1644 96),(R Z5262 u29 29),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,(R (R Z6393 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3445,(R (R Z7543 u18 18) u82 82),Z3445,Z3445⟩⟩,⟨⟨(R u51 Z943 51),(R Z4855 u29 29),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u118 Z1956 118),Z5449,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2647,(R (R Z6803 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3680,(R Z7806 u116 116),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4915,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u99 Z2004 99),Z5543,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z6903 u18 18) u82 82),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z288,Z4070,Z288,Z288⟩,⟨(R (R Z1354 u82 82) u89 89),Z5022,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2170,(R Z5734 u29 29),Z2170,Z2170⟩,⟨Z3056,(R Z7161 u116 116),Z3056,Z3056⟩⟩,⟨⟨Z475,Z4342,Z475,Z475⟩,⟨(R u32 Z1534 32),Z5150,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u13 Z2302 13),(R Z6126 u89 89),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7347 u89 89) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4694,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5331,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6562,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3521,Z7594,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1149 21),Z4933,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2035 48),(R Z5606 u29 29),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),(R (R Z6957 u18 18) u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z321 u5 5),Z4134,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1377,Z5064,Z1377,Z1377⟩,⟨Z2189,(R Z5751 u29 29),Z2189,Z2189⟩,⟨Z3108,(R (R Z7214 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z507,Z4438,Z507,Z507⟩,⟨(R u32 Z1579 32),Z5188,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2342,Z6207,Z2342,Z2342⟩,⟨Z3327,(R Z7386 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z720 u77 77),Z4752,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R Z1840 u35 35),(R Z5372 u29 29),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u112 Z2474 112),Z6712,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3566,(R Z7694 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,⟨(R u32 Z1209 32),Z4957,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),Z5647,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2986,(R Z7024 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R Z352 u67 67),Z4202,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1414 32),Z5089,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2227,Z5820,Z2227,Z2227⟩,⟨(R Z3156 u117 117),Z7254,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z533 u9 9),Z4510,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1629 32),Z5237,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),(R (R Z6361 u18 18) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3417,(R (R (R (R Z7516 u18 18) u82 82) u89 89) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z777,Z4782,Z777,Z777⟩,⟨(R (R Z1920 u97 97) u117 117),Z5403,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6765 u18 18) u82 82),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3654,Z7745,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4002,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1245 96),Z4996,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2134 u97 97),Z5675,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3018,(R Z7101 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z391,(R Z4270 u29 29),Z391,Z391⟩,⟨(R u96 Z1452 96),Z5121,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),Z5998,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3207,(R (R (R Z7309 u18 18) u82 82) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z565,Z4586,Z565,Z565⟩,⟨(R u96 Z1648 96),(R Z5266 u29 29),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z6422,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3451,(R (R Z7549 u18 18) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u51 Z956 51),Z4862,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u118 Z1960 118),(R Z5459 u29 29),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2773 118),Z6815,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3688,Z7831,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),Z4921,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29)⟩,⟨(R u119 Z2013 119),(R Z5587 u29 29),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2840,Z6916,Z2840,Z2840⟩⟩,⟨⟨Z294,Z4086,Z294,Z294⟩,⟨(R (R Z1358 u82 82) u89 89),Z5036,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2177,(R Z5738 u29 29),Z2177,Z2177⟩,⟨Z3077,Z7180,Z3077,Z3077⟩⟩,⟨⟨(R Z483 u9 9),Z4370,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1548 96),Z5158,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u13 Z2310 13),Z6166,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7359,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u13 Z676 13),Z4710,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R Z1759 u97 97),Z5345,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2460 48),(R Z6608 u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3528,Z7609,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1173 u55 55),Z4937,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2045 48),Z5616,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,Z6963,Z2958,Z2958⟩⟩,⟨⟨Z329,Z4150,Z329,Z329⟩,⟨Z1394,Z5072,Z1394,Z1394⟩,⟨Z2208,Z5770,Z2208,Z2208⟩,⟨Z3132,Z7220,Z3132,Z3132⟩⟩,⟨⟨Z511,Z4454,Z511,Z511⟩,⟨(R u96 Z1599 96),(R Z5197 u29 29),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2346 u77 77),Z6226,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3335,Z7397,Z3335,Z3335⟩⟩,⟨⟨(R u13 Z735 13),Z4758,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u99 Z1848 99),Z5378,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u112 Z2478 112),(R Z6725 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,(R Z7710 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z180,Z3882,Z180,Z180⟩,⟨(R u32 Z1216 32),Z4965,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2084,(R Z5655 u29 29),Z2084,Z2084⟩,⟨Z2994,Z7046,Z2994,Z2994⟩⟩,⟨⟨Z360,Z4222,Z360,Z360⟩,⟨(R u32 Z1424 32),Z5093,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2231,Z5833,Z2231,Z2231⟩,⟨Z3165,(R Z7266 u116 116),Z3165,Z3165⟩⟩,⟨⟨Z542,(R Z4526 u29 29),Z542,Z542⟩,⟨(R u32 Z1634 32),(R Z5247 u29 29),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2378 112),(R (R Z6372 u18 18) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3428,(R (R Z7523 u18 18) u82 82),Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4793,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1925,Z5413,Z1925,Z1925⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6777,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3661,Z7751,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z247,Z4018,Z247,Z247⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R Z5005 u29 29),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2144,(R Z5716 u29 29),Z2144,Z2144⟩,⟨Z3031,(R Z7120 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z403,Z4286,Z403,Z403⟩,⟨Z1463,Z5129,Z1463,Z1463⟩,⟨(R u48 Z2261 48),Z6034,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,(R (R (R Z7314 u18 18) u82 82) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z590,Z4610,Z590,Z590⟩,⟨(R u96 Z1652 96),Z5270,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),(R Z6501 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R (R (R Z7555 u18 18) u82 82) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4884,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u118 Z1967 118),Z5472,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2779 118),(R Z6837 u89 89),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),Z4925,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨(R u119 Z2017 119),(R Z5598 u29 29),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2866 u54 54),Z6931,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z298,Z4102,Z298,Z298⟩,⟨Z1363,Z5043,Z1363,Z1363⟩,⟨Z2181,(R Z5743 u29 29),Z2181,Z2181⟩,⟨Z3088,(R (R Z7202 u18 18) u82 82),Z3088,Z3088⟩⟩,⟨⟨Z489,Z4390,Z489,Z489⟩,⟨(R u96 Z1558 96),Z5168,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u13 Z2315 13),Z6183,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3317,Z7374,Z3317,Z3317⟩⟩,⟨⟨(R u13 Z680 13),Z4733,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R Z1763 u97 97),(R Z5352 u29 29),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2464 48),Z6624,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3543,Z7616,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z146,Z3870,Z146,Z146⟩,⟨Z1191,Z4942,Z1191,Z1191⟩,⟨(R u112 Z2058 112),Z5625,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6986 u89 89) u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z336,Z4166,Z336,Z336⟩,⟨Z1406,(R Z5077 u29 29),Z1406,Z1406⟩,⟨(R Z2214 u35 35),Z5784,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3138,(R Z7238 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z519,Z4474,Z519,Z519⟩,⟨(R u96 Z1603 96),Z5208,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),(R (R Z6238 u18 18) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,(R (R Z7494 u18 18) u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u13 Z739 13),Z4763,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1871,Z5384,Z1871,Z1871⟩,⟨(R u112 Z2482 112),(R Z6737 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R Z7716 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z185,Z3886,Z185,Z185⟩,⟨(R u96 Z1229 96),Z4981,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5659 u29 29),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2998,(R (R (R Z7084 u18 18) u82 82) u89 89),Z2998,Z2998⟩⟩,⟨⟨Z377,Z4238,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5101,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u99 Z2235 99),Z5869,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3184 u54 54),Z7275,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z550,(R Z4542 u29 29),Z550,Z550⟩,⟨(R u32 Z1639 32),(R Z5258 u29 29),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z6380 u18 18) u82 82) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3436,(R (R Z7529 u18 18) u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4827 u29 29),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1951,Z5436,Z1951,Z1951⟩,⟨(R u51 Z2636 51),(R (R Z6796 u18 18) u82 82),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3670,Z7768,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z263,Z4038,Z263,Z263⟩,⟨Z1311,(R Z5009 u29 29),Z1311,Z1311⟩,⟨Z2158,(R Z5724 u29 29),Z2158,Z2158⟩,⟨(R Z3046 u115 115),Z7130,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u65 Z441 65),Z4306,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z5140 u29 29),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2275 112),(R (R Z6048 u18 18) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3249,Z7324,Z3249,Z3249⟩⟩,⟨⟨Z605,Z4654,Z605,Z605⟩,⟨(R u96 Z1656 96),Z5274,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),(R Z6526 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3465,(R (R Z7566 u18 18) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z1008,Z4905,Z1008,Z1008⟩,⟨Z1972,Z5488,Z1972,Z1972⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6861,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z4912,Z1023,Z1023⟩,⟨(R Z1999 u35 35),Z5511,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u119 Z2823 119),Z6888,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z282,Z4058,Z282,Z282⟩,⟨Z1330,Z5017,Z1330,Z1330⟩,⟨Z2167,(R Z5730 u29 29),Z2167,Z2167⟩,⟨Z3052,Z7151,Z3052,Z3052⟩⟩,⟨⟨Z471,(R Z4326 u29 29),Z471,Z471⟩,⟨(R u32 Z1531 32),(R Z5146 u29 29),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z6090,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3255 119),(R Z7343 u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z617,Z4682,Z617,Z617⟩,⟨Z1730,Z5320,Z1730,Z1730⟩,⟨(R u112 Z2434 112),Z6557,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3514,(R Z7587 u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u118 Z1141 118),Z4930,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u119 Z2023 119),(R Z5603 u29 29),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2924 113),(R (R Z6952 u18 18) u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z310,Z4122,Z310,Z310⟩,⟨Z1374,Z5061,Z1374,Z1374⟩,⟨Z2186,(R Z5748 u29 29),Z2186,Z2186⟩,⟨(R Z3103 u116 116),(R (R (R Z7209 u18 18) u82 82) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z503,(R Z4426 u29 29),Z503,Z503⟩,⟨Z1572,Z5179,Z1572,Z1572⟩,⟨Z2333,Z6203,Z2333,Z2333⟩,⟨Z3324,Z7381,Z3324,Z3324⟩⟩,⟨⟨Z717,Z4745,Z717,Z717⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z5368 u29 29),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2471 48),Z6646,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3560,(R Z7689 u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z154,Z3875,Z154,Z154⟩,⟨Z1201,Z4953,Z1201,Z1201⟩,⟨(R u112 Z2070 112),Z5642,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2983,Z6999,Z2983,Z2983⟩⟩,⟨⟨(R Z348 u67 67),Z4190,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1411,Z5082,Z1411,Z1411⟩,⟨(R u99 Z2224 99),Z5810,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z3152 u117 117),Z7249,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z530,Z4498,Z530,Z530⟩,⟨(R u96 Z1608 96),(R Z5224 u29 29),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R (R Z6351 u18 18) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3395,(R (R (R Z7512 u18 18) u82 82) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R Z773 u77 77),Z4775,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1899,Z5398,Z1899,Z1899⟩,⟨(R u113 Z2510 113),(R (R Z6750 u18 18) u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3635,(R Z7731 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3990,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1241 96),Z4990,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2130 u97 97),Z5667,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u51 Z3007 51),(R (R Z7092 u18 18) u82 82),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z385,Z4258,Z385,Z385⟩,⟨(R u96 Z1446 96),Z5117,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z5966,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u118 Z3193 118),Z7291,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z562 u67 67),Z4574,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1645 96),(R Z5263 u29 29),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),(R (R Z6398 u18 18) u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3446,(R (R Z7544 u18 18) u82 82),Z3446,Z3446⟩⟩,⟨⟨Z953,(R Z4856 u29 29),Z953,Z953⟩,⟨Z1957,(R Z5454 u29 29),Z1957,Z1957⟩,⟨Z2648,(R (R Z6804 u18 18) u82 82),Z2648,Z2648⟩,⟨Z3682,Z7815,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4916,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u119 Z2006 119),Z5544,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z6911 u116 116),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z289,Z4074,Z289,Z289⟩,⟨(R (R Z1355 u82 82) u89 89),Z5029,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2171,(R Z5735 u29 29),Z2171,Z2171⟩,⟨Z3066,(R (R Z7174 u18 18) u82 82),Z3066,Z3066⟩⟩,⟨⟨Z477,Z4346,Z477,Z477⟩,⟨(R u32 Z1535 32),Z5151,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u13 Z2304 13),Z6137,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7351 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),Z4698,(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5340,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z6566,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3522,Z7595,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1151 21),Z4934,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2038 48),Z5610,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),(R (R Z6958 u18 18) u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z322 u5 5),Z4138,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1380,Z5065,Z1380,Z1380⟩,⟨Z2193,Z5761,Z2193,Z2193⟩,⟨(R (R (R Z3127 u29 29) u53 53) u57 57),(R Z7216 u89 89),(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R (R Z3127 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z508,Z4442,Z508,Z508⟩,⟨(R u32 Z1580 32),Z5193,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2343 u77 77),(R Z6210 u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3328,(R Z7387 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z721 u77 77),Z4754,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R Z1843 u35 35),Z5374,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2475 112),(R (R Z6717 u18 18) u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3569,(R Z7695 u89 89),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨(R u32 Z1210 32),Z4959,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),Z5650,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,(R Z7025 u116 116),Z2988,Z2988⟩⟩,⟨⟨Z353,Z4206,Z353,Z353⟩,⟨(R u32 Z1418 32),Z5090,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2228,Z5821,Z2228,Z2228⟩,⟨(R Z3157 u117 117),Z7255,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z534 u9 9),(R Z4514 u29 29),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1630 32),Z5240,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2375 112),(R (R Z6362 u18 18) u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3418,(R (R (R Z7519 u18 18) u82 82) u89 89),Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4789,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5404,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6768 u89 89),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3656,Z7746,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4006 u29 29),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1247 96),Z4997,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2135 u97 97),(R Z5711 u29 29),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3026,Z7104,Z3026,Z3026⟩⟩,⟨⟨Z392,Z4274,Z392,Z392⟩,⟨(R u96 Z1456 96),Z5122,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),(R Z6006 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,(R (R Z7310 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z567,Z4590,Z567,Z567⟩,⟨(R u96 Z1649 96),(R Z5267 u29 29),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),(R Z6426 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,(R (R Z7550 u18 18) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R Z957 u17 17),Z4863,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u118 Z1962 118),(R Z5460 u29 29),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2774 118),Z6816,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3697,Z7832,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),Z4922,(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,⟨(R u99 Z2014 99),Z5589,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2859,(R (R Z6918 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z295,Z4090,Z295,Z295⟩,⟨(R Z1359 u82 82),Z5038,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2178,(R Z5739 u29 29),Z2178,Z2178⟩,⟨Z3078,Z7181,Z3078,Z3078⟩⟩,⟨⟨(R Z484 u9 9),Z4374,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1549 96),Z5159,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,(R (R Z6178 u18 18) u82 82),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7361,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u13 Z677 13),Z4714,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R Z1760 u97 97),Z5346,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2461 48),Z6617,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3531,Z7610,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,Z4938,Z1180,Z1180⟩,⟨(R u48 Z2047 48),Z5618,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,(R Z6965 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z330,Z4154,Z330,Z330⟩,⟨Z1396,Z5073,Z1396,Z1396⟩,⟨(R Z2210 u35 35),Z5772,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3134,Z7224,Z3134,Z3134⟩⟩,⟨⟨Z512,Z4458,Z512,Z512⟩,⟨(R u96 Z1600 96),Z5198,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2347 u77 77),Z6227,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3337,(R (R (R Z7490 u18 18) u82 82) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u13 Z736 13),Z4760,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u99 Z1851 99),Z5380,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u112 Z2479 112),Z6732,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,(R Z7711 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z182,Z3883,Z182,Z182⟩,⟨(R u32 Z1218 32),(R Z4968 u29 29),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5656 u29 29),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2995,Z7060,Z2995,Z2995⟩⟩,⟨⟨Z366,Z4226,Z366,Z366⟩,⟨(R u32 Z1425 32),Z5095,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u99 Z2232 99),Z5839,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3179 u54 54),Z7269,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z544,(R Z4530 u29 29),Z544,Z544⟩,⟨(R u32 Z1636 32),Z5248,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2385 112),(R (R Z6373 u18 18) u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3432,(R (R Z7524 u18 18) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4797,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1931,Z5423,Z1931,Z1931⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6778,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3665,Z7752,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z259,Z4022,Z259,Z259⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R Z5006 u29 29),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2145,(R Z5719 u29 29),Z2145,Z2145⟩,⟨Z3032,(R (R Z7122 u89 89) u116 116),Z3032,Z3032⟩⟩,⟨⟨Z404,Z4294,Z404,Z404⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5131,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z6035,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3235 u55 55),(R (R Z7317 u18 18) u82 82),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z591,Z4614,Z591,Z591⟩,⟨(R u96 Z1653 96),Z5271,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),(R Z6504 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3460,(R (R (R Z7556 u18 18) u82 82) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4885,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1968,Z5474,Z1968,Z1968⟩,⟨(R u118 Z2780 118),(R Z6842 u116 116),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,(R Z4926 u29 29),Z1095,Z1095⟩,⟨(R u119 Z2019 119),(R Z5599 u29 29),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R (R Z6946 u18 18) u82 82),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z299,Z4106,Z299,Z299⟩,⟨Z1368,Z5052,Z1368,Z1368⟩,⟨Z2182,(R Z5744 u29 29),Z2182,Z2182⟩,⟨Z3094,(R (R (R Z7204 u18 18) u82 82) u89 89),Z3094,Z3094⟩⟩,⟨⟨Z492,Z4394,Z492,Z492⟩,⟨(R u96 Z1559 96),Z5172,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2326,(R Z6190 u89 89),Z2326,Z2326⟩,⟨Z3319,Z7375,Z3319,Z3319⟩⟩,⟨⟨Z697,Z4734,Z697,Z697⟩,⟨(R u99 Z1796 99),Z5356,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2465 48),Z6626,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3553,Z7617,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z147,Z3871,Z147,Z147⟩,⟨(R u119 Z1192 119),Z4944,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2061 112),Z5632,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6990 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z340,Z4170,Z340,Z340⟩,⟨(R Z1407 u89 89),Z5078,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u99 Z2217 99),Z5797,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3141,(R Z7241 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z520,Z4478,Z520,Z520⟩,⟨(R u96 Z1604 96),(R Z5211 u29 29),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),Z6242,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3388,(R (R (R Z7495 u18 18) u82 82) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u13 Z740 13),Z4769,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1873,Z5385,Z1873,Z1873⟩,⟨(R u112 Z2483 112),Z6740,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R Z7717 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z186,Z3974,Z186,Z186⟩,⟨(R u96 Z1232 96),Z4982,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,(R Z5660 u29 29),Z2110,Z2110⟩,⟨Z2999,(R (R Z7085 u18 18) u82 82),Z2999,Z2999⟩⟩,⟨⟨Z378,Z4242,Z378,Z378⟩,⟨(R u32 Z1432 32),(R Z5104 u29 29),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,Z5954,Z2238,Z2238⟩,⟨(R u118 Z3189 118),Z7276,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z554,(R Z4546 u29 29),Z554,Z554⟩,⟨(R u32 Z1640 32),(R Z5259 u29 29),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2389 112),(R (R Z6389 u18 18) u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3437,(R (R Z7530 u18 18) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4834,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u118 Z1953 118),Z5437,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u51 Z2638 51),(R (R Z6798 u18 18) u82 82),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3674,(R Z7797 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z264,Z4042,Z264,Z264⟩,⟨Z1313,Z5013,Z1313,Z1313⟩,⟨Z2159,(R Z5725 u29 29),Z2159,Z2159⟩,⟨(R Z3047 u115 115),Z7136,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u65 Z447 65),Z4310,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z5141 u29 29),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2279 112),Z6050,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3250,Z7325,Z3250,Z3250⟩⟩,⟨⟨Z612,Z4658,Z612,Z612⟩,⟨(R u96 Z1658 96),Z5275,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2430 112),(R Z6532 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3467,(R Z7578 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R Z1010 u18 18),Z4906,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1977,Z5489,Z1977,Z1977⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6862,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u82 82),Z4913,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z2001 u55 55),(R Z5537 u29 29),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2833 119),(R Z6890 u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z283,Z4062,Z283,Z283⟩,⟨(R Z1333 u18 18),Z5019,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2168,(R Z5732 u29 29),Z2168,Z2168⟩,⟨Z3054,Z7155,Z3054,Z3054⟩⟩,⟨⟨Z472,Z4330,Z472,Z472⟩,⟨(R u32 Z1532 32),(R Z5147 u29 29),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R (R Z6113 u18 18) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,(R Z7345 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u13 Z622 13),Z4686,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5321,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6558,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3515,Z7590,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4931,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2030,(R Z5604 u29 29),Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R (R (R Z6953 u18 18) u82 82) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z319,Z4126,Z319,Z319⟩,⟨Z1375,(R Z5062 u29 29),Z1375,Z1375⟩,⟨Z2187,(R Z5749 u29 29),Z2187,Z2187⟩,⟨(R Z3104 u116 116),(R (R Z7212 u18 18) u82 82),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z504,Z4430,Z504,Z504⟩,⟨(R u32 Z1577 32),Z5182,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2335,Z6205,Z2335,Z2335⟩,⟨Z3325,Z7382,Z3325,Z3325⟩⟩,⟨⟨(R Z718 u77 77),Z4749,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1818,(R Z5369 u29 29),Z1818,Z1818⟩,⟨(R u112 Z2472 112),Z6650,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3561,(R Z7690 u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,⟨(R u32 Z1203 32),Z4954,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),Z5644,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,Z7000,Z2984,Z2984⟩⟩,⟨⟨(R Z349 u67 67),Z4194,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1412 u89 89),Z5083,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2225,Z5818,Z2225,Z2225⟩,⟨(R Z3153 u117 117),Z7250,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z531,Z4502,Z531,Z531⟩,⟨(R u32 Z1627 32),Z5225,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z6358 u18 18) u82 82) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3397,(R (R (R Z7514 u18 18) u82 82) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R Z774 u77 77),Z4777,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1906,Z5401,Z1906,Z1906⟩,⟨(R u113 Z2519 113),Z6751,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,(R Z7732 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3994,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1242 96),(R Z4991 u29 29),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2131 u97 97),Z5671,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3009,(R (R Z7093 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z386,Z4262,Z386,Z386⟩,⟨(R u96 Z1450 96),Z5118,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),(R (R Z5974 u18 18) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3201 118),Z7292,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z563 u67 67),Z4578,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1646 96),(R Z5264 u29 29),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6417,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3447,(R (R Z7545 u18 18) u82 82),Z3447,Z3447⟩⟩,⟨⟨(R u51 Z954 51),Z4860,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u118 Z1958 118),(R Z5455 u29 29),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2771 118),Z6810,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3683,Z7816,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u116 116),Z4917,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z5547,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6914,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z292,(R Z4078 u29 29),Z292,Z292⟩,⟨(R Z1356 u89 89),Z5030,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2172,(R Z5736 u29 29),Z2172,Z2172⟩,⟨Z3067,Z7175,Z3067,Z3067⟩⟩,⟨⟨Z478,Z4354,Z478,Z478⟩,⟨(R u96 Z1546 96),Z5153,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u13 Z2305 13),Z6142,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7354,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),Z4702,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29)⟩,⟨Z1749,Z5342,Z1749,Z1749⟩,⟨(R u48 Z2457 48),Z6604,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3524,Z7605,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1160 21),Z4935,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2039 48),Z5611,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2942 u89 89),(R Z6960 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z326 u5 5),Z4142,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1381,Z5069,Z1381,Z1381⟩,⟨Z2202,Z5764,Z2202,Z2202⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),Z7217,(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z509,Z4446,Z509,Z509⟩,⟨(R u32 Z1581 32),Z5195,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2344 u77 77),Z6221,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3331,Z7395,Z3331,Z3331⟩⟩,⟨⟨Z723,Z4755,Z723,Z723⟩,⟨(R u99 Z1845 99),Z5375,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2476 112),Z6718,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3572,(R Z7705 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z178,Z3880,Z178,Z178⟩,⟨(R u32 Z1212 32),Z4960,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2079,(R Z5653 u29 29),Z2079,Z2079⟩,⟨Z2991,(R (R Z7039 u18 18) u82 82),Z2991,Z2991⟩⟩,⟨⟨Z354,(R Z4210 u29 29),Z354,Z354⟩,⟨(R u32 Z1419 32),(R Z5091 u29 29),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u99 Z2229 99),Z5829,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3158,Z7256,Z3158,Z3158⟩⟩,⟨⟨(R Z538 u9 9),(R Z4518 u29 29),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1632 32),Z5242,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2376 112),(R (R Z6364 u18 18) u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3424,(R (R (R Z7520 u18 18) u82 82) u89 89),Z3424,Z3424⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4791,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5406,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u113 Z2556 113),Z6769,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3658,Z7747,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4010,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u29 29),(R Z5003 u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨Z2136,(R Z5712 u29 29),Z2136,Z2136⟩,⟨Z3028,Z7105,Z3028,Z3028⟩⟩,⟨⟨Z400,Z4278,Z400,Z400⟩,⟨(R u96 Z1457 96),Z5126,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z6018,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3224,(R (R Z7312 u18 18) u82 82),Z3224,Z3224⟩⟩,⟨⟨Z586,Z4594,Z586,Z586⟩,⟨(R u96 Z1650 96),Z5268,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6442,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,(R (R Z7551 u18 18) u82 82),Z3454,Z3454⟩⟩,⟨⟨Z967,Z4864,Z967,Z967⟩,⟨Z1963,(R Z5462 u29 29),Z1963,Z1963⟩,⟨(R u118 Z2775 118),Z6817,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4923,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u119 (R u99 Z2015 99) 119),Z5591,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6919,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z296,Z4094,Z296,Z296⟩,⟨Z1360,Z5040,Z1360,Z1360⟩,⟨Z2179,(R Z5740 u29 29),Z2179,Z2179⟩,⟨Z3081,Z7185,Z3081,Z3081⟩⟩,⟨⟨Z486,(R Z4378 u29 29),Z486,Z486⟩,⟨(R u96 Z1556 96),Z5160,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u13 Z2313 13),(R (R Z6180 u18 18) u82 82),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7370,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u13 Z678 13),Z4722,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R Z1761 u97 97),Z5347,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2462 48),Z6618,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3533,Z7611,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u119 Z1181 119),Z4939,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2048 48),Z5619,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,Z6968,Z2962,Z2962⟩⟩,⟨⟨Z334,Z4158,Z334,Z334⟩,⟨Z1403,Z5075,Z1403,Z1403⟩,⟨(R Z2211 u35 35),Z5775,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3135,Z7225,Z3135,Z3135⟩⟩,⟨⟨Z517,Z4466,Z517,Z517⟩,⟨(R u96 Z1601 96),Z5199,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2348,Z6230,Z2348,Z2348⟩,⟨Z3339,(R (R Z7491 u18 18) u82 82),Z3339,Z3339⟩⟩,⟨⟨(R u13 Z737 13),Z4761,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u99 Z1853 99),Z5382,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u112 Z2480 112),(R (R Z6734 u18 18) u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,(R (R Z7712 u89 89) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z183,Z3884,Z183,Z183⟩,⟨(R u32 Z1219 32),Z4979,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5657 u29 29),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2996,Z7067,Z2996,Z2996⟩⟩,⟨⟨Z372,Z4230,Z372,Z372⟩,⟨(R u32 Z1426 32),Z5096,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u99 Z2233 99),Z5848,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3181,Z7270,Z3181,Z3181⟩⟩,⟨⟨Z545,(R Z4534 u29 29),Z545,Z545⟩,⟨(R u32 Z1637 32),Z5251,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2386 112),(R (R Z6374 u18 18) u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3433,(R (R (R Z7525 u18 18) u82 82) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4807,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1948 u54 54),(R Z5432 u29 29),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u51 Z2633 51),(R (R Z6793 u18 18) u82 82),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3666,Z7753,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z261,Z4030,Z261,Z261⟩,⟨Z1307,(R Z5007 u29 29),Z1307,Z1307⟩,⟨Z2146,(R Z5720 u29 29),Z2146,Z2146⟩,⟨Z3035,(R Z7125 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z405,Z4298,Z405,Z405⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5138 u29 29),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z6038,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3236 u55 55),(R (R Z7318 u18 18) u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z593,Z4634,Z593,Z593⟩,⟨(R u96 Z1654 96),Z5272,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),(R Z6506 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3463,(R (R Z7564 u18 18) u82 82),Z3463,Z3463⟩⟩,⟨⟨Z989,Z4899,Z989,Z989⟩,⟨(R u118 Z1969 118),Z5475,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6846,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1098 21),Z4927,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u119 (R u99 Z2020 99) 119),(R Z5600 u29 29),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R (R (R Z6948 u18 18) u82 82) u89 89),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z300,Z4110,Z300,Z300⟩,⟨Z1371,Z5057,Z1371,Z1371⟩,⟨Z2183,(R Z5745 u29 29),Z2183,Z2183⟩,⟨(R Z3099 u116 116),(R (R Z7205 u18 18) u82 82),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z497,Z4410,Z497,Z497⟩,⟨(R u96 Z1560 96),Z5173,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,Z6193,Z2327,Z2327⟩,⟨Z3320,Z7376,Z3320,Z3320⟩⟩,⟨⟨Z714,(R Z4740 u29 29),Z714,Z714⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5357,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u48 Z2466 48),Z6628,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3555,(R Z7621 u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z150,Z3872,Z150,Z150⟩,⟨(R u119 Z1193 119),Z4945,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2064 112),Z5633,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6991 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z341,Z4174,Z341,Z341⟩,⟨(R Z1408 u89 89),Z5079,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2218,Z5801,Z2218,Z2218⟩,⟨Z3143,(R (R Z7242 u89 89) u116 116),Z3143,Z3143⟩⟩,⟨⟨Z521,Z4486,Z521,Z521⟩,⟨(R u96 Z1605 96),Z5212,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),Z6282,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3392,(R (R Z7498 u18 18) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z749,Z4771,Z749,Z749⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5393,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),Z6741,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3619,(R (R Z7721 u89 89) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z187,Z3978,Z187,Z187⟩,⟨(R u96 Z1235 96),Z4984,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2113,(R Z5661 u29 29),Z2113,Z2113⟩,⟨(R u51 Z3004 51),(R (R Z7087 u18 18) u82 82),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z379,Z4246,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5105,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z5955,Z2242,Z2242⟩,⟨Z3190,Z7277,Z3190,Z3190⟩⟩,⟨⟨Z557,(R Z4550 u29 29),Z557,Z557⟩,⟨(R u32 Z1642 32),(R Z5260 u29 29),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),(R (R Z6390 u18 18) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3439,(R (R Z7539 u18 18) u82 82),Z3439,Z3439⟩⟩,⟨⟨Z936,(R Z4852 u29 29),Z936,Z936⟩,⟨Z1954,Z5447,Z1954,Z1954⟩,⟨Z2645,(R (R Z6799 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3675,Z7800,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z267,Z4046,Z267,Z267⟩,⟨Z1314,Z5014,Z1314,Z1314⟩,⟨Z2161,(R Z5727 u29 29),Z2161,Z2161⟩,⟨(R Z3049 u115 115),Z7145,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4314,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z5143 u29 29),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6058 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u119 Z3251 119),Z7329,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z613,Z4662,Z613,Z613⟩,⟨Z1712,Z5293,Z1712,Z1712⟩,⟨(R u112 Z2431 112),Z6538,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3503,(R Z7580 u89 89),Z3503,Z3503⟩⟩,⟨⟨Z1014,Z4908,Z1014,Z1014⟩,⟨Z1981,Z5493,Z1981,Z1981⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6863 u116 116),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28835 ok28835)
