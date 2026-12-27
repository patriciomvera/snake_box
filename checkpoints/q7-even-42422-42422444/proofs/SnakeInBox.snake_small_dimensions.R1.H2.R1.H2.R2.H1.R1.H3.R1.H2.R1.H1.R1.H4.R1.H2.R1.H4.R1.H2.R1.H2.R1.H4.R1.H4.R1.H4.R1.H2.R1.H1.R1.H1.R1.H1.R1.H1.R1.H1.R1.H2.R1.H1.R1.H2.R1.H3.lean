import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s30123 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 6641602569237720039448) (lf 286731) (lf 286731)) (node (lf 3288719401) (lf 891795194289242132) (lf 3288719401) (lf 3288719401)) (node (lf 135804116066455) (lf 9003074048749571244070) (lf 135804116066455) (lf 135804116066455)) (lf 3293463)) (node (node (lf 43433863536651) (lf 9002650693891923230728) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416639129) (lf 1099008059235991572) (lf 12416639129) (lf 12416639129)) (node (lf 1621361843598065704) (lf 8707773038774536716358) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3342667)) (node (node (lf 84628054252200188107210760) (lf 8559928838321111941132) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548465) (lf 9076843001849941131286) (lf 1548465) (lf 1548465)) (lf 2007157) (lf 684626312694005776)) (node (node (lf 30239724216359) (lf 9002686725987477143566) (lf 30239724216359) (lf 30239724216359)) (node (lf 1941709) (lf 8560036937906308562980) (lf 1941709) (lf 1941709)) (lf 2072701) (lf 1080958476085461027))) (node (node (node (lf 110512261177481) (lf 8043591158634331406380) (lf 110512261177481) (lf 110512261177481)) (node (lf 32439284441139) (lf 1107970178647539732) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626072694859) (lf 127556637229126) (lf 67626072694859) (lf 67626072694859)) (lf 3490079)) (node (node (lf 927837191354310794) (lf 9224047651573859532808) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 138001528610971) (lf 738672805616582678) (lf 138001528610971) (lf 138001528610971)) (node (lf 2056427) (lf 9076897073632771997770) (lf 2056427) (lf 2056427)) (lf 3473761)) (node (node (lf 87421711769739) (lf 84671790792716) (lf 87421711769739) (lf 87421711769739)) (node (lf 1468220762355195970) (lf 7305658335394219212826) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1684415537923154006) (lf 702645109250031640)) (node (node (lf 57727649128457) (lf 9224110705267177717774) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465225) (lf 945846087204618276) (lf 5436465225) (lf 5436465225)) (lf 14093889002893308837950) (lf 837769597188259894))) (node (node (node (lf 10403045515) (lf 1107970179386490906) (lf 10403045515) (lf 10403045515)) (node (lf 134153036562613) (lf 13556596756) (lf 134153036562613) (lf 134153036562613)) (node (lf 1794253) (lf 129757942218856) (lf 1794253) (lf 1794253)) (lf 3457327)) (node (node (lf 46732801155093) (lf 9224110701968642834440) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091067) (lf 10066739222) (lf 16980091067) (lf 16980091067)) (lf 1135039063399415980) (lf 3244397)) (node (node (lf 17044242358287) (lf 129751768203276) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638012041) (lf 945840589646479386) (lf 15638012041) (lf 15638012041)) (lf 66528440295513) (lf 774708756574732316)) (node (node (lf 8560118005452542083208) (lf 137448483930126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 133605092909203) (lf 9224317882944665042980) (lf 133605092909203) (lf 133605092909203)) (lf 3293443) (lf 1135019264605519939))) (node (node (node (lf 112709673787531) (lf 16509837430) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015642742935) (lf 1044943972181000212) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523603999) (lf 945866977925742642) (lf 8523603999) (lf 8523603999)) (lf 3506497)) (node (node (lf 100615582834835) (lf 7453376393276635529224) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325111) (lf 1125982378402398230) (lf 12819325111) (lf 12819325111)) (lf 139653681889454) (lf 3506553)) (node (node (lf 303139) (lf 9529622542) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 8707809043382299934746) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 68727731871803) (lf 981874339568369694)) (node (node (lf 1062952877965025444) (lf 9002920913168100835342) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 2007253) (lf 945847186716246054) (lf 2007253) (lf 2007253)) (lf 3244301) (lf 1135039055815114819)))) (node (node (node (node (lf 1335435) (lf 8855392004271011168284) (lf 1335435) (lf 1335435)) (node (lf 7583703081) (lf 1098960780235292692) (lf 7583703081) (lf 7583703081)) (node (lf 135254360244374) (lf 9224471006431507546150) (lf 135254360244374) (lf 135254360244374)) (lf 3490073)) (node (node (lf 9961593105863934074890) (lf 738665108095533064) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16711622837) (lf 6125012669280108625942) (lf 16711622837) (lf 16711622837)) (node (lf 136355549880520) (lf 9076897071433748742214) (lf 136355549880520) (lf 136355549880520)) (lf 3227987)) (node (node (lf 101165338640520) (lf 891789696731086860) (lf 101165338640520) (lf 101165338640520)) (node (lf 614467) (lf 9224470997635414523926) (lf 614467) (lf 614467)) (lf 1675405039931916340) (lf 774698303698001936)) (node (node (lf 100617059377319) (lf 84671925010446) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523139655) (lf 9224119724561060380708) (lf 44535523139655) (lf 44535523139655)) (lf 14020102025498824900668) (lf 1135001672419401772))) (node (node (node (lf 109962438246537) (lf 9371756731943835041836) (lf 109962438246537) (lf 109962438246537)) (node (lf 1482805) (lf 891802890870751252) (lf 1482805) (lf 1482805)) (node (lf 12765696389844702937114) (lf 137452242026566) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227941)) (node (node (lf 79724190736521) (lf 693629112761401352) (lf 79724190736521) (lf 79724190736521)) (node (lf 137451705688218) (lf 8707601875600417259542) (lf 137451705688218) (lf 137451705688218)) (node (lf 62129722712109) (lf 9224480049914646020200) (lf 62129722712109) (lf 62129722712109)) (lf 3162467)) (node (node (lf 8043618172539944263826) (lf 7453223273088327909388) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 13826064583) (lf 9076545766473557393434) (lf 13826064583) (lf 13826064583)) (lf 140204444672243) (lf 837759151089598488)) (node (node (lf 128104447402149) (lf 8707610878401625505806) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448785) (lf 7453376408669798318116) (lf 5436448785) (lf 5436448785)) (lf 140204511772862) (lf 963872585778118714))) (node (node (node (lf 1155085) (lf 409633) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 16375513108) (lf 31339772796967) (lf 31339772796967)) (node (lf 2072789) (lf 134156257230956) (lf 2072789) (lf 2072789)) (lf 3277107)) (node (node (lf 10182981059645553180693) (lf 9127215112) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12684992669) (lf 127553416003606) (lf 12684992669) (lf 12684992669)) (lf 17114734827) (lf 3506545)) (node (node (lf 87421577519247) (lf 909804095509250060) (lf 87421577519247) (lf 87421577519247)) (node (lf 58829174317131) (lf 1107970178647736346) (lf 58829174317131) (lf 58829174317131)) (lf 113643749955258445145505848) (lf 981874339434151964)) (node (node (lf 26941055082509) (lf 1044913185855258638) (lf 26941055082509) (lf 26941055082509)) (node (lf 1089988771796639890) (lf 9224471005331995918372) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3449251) (lf 1117009263874179139))) (node (node (node (lf 774704907479523466) (lf 945866981079924810) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1107989974287311014) (lf 1044946171204288532) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 194620672196642) (lf 1062964968028782642) (lf 194620672196642) (lf 194620672196642)) (lf 3211591)) (node (node (lf 100615985488019) (lf 8560199052099731406856) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 8707754997987748134934) (lf 12819292335) (lf 12819292335)) (lf 13577380161131920359472) (lf 3342715)) (node (node (lf 1368227) (lf 945833992576466958) (lf 1368227) (lf 1368227)) (node (lf 981897982156300426) (lf 9003056027753991962650) (lf 981897982156300426) (lf 981897982156300426)) (lf 13946306041455445884986) (lf 837761900606865448)) (node (node (lf 1433647) (lf 9003056021156922195982) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 1125991174495420454) (lf 52232641470535) (lf 52232641470535)) (lf 3244303) (lf 5829855753602429288464)))) (node (node (node (node (lf 40134926082057) (lf 8043618178033072422952) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 747682203089190932) (lf 11879702673) (lf 11879702673)) (node (lf 8120901717) (lf 14093533234) (lf 8120901717) (lf 8120901717)) (lf 3293467)) (node (node (lf 96216999387275) (lf 909801896485748744) (lf 96216999387275) (lf 96216999387275)) (node (lf 1531963) (lf 7453178242589612261398) (lf 1531963) (lf 1531963)) (node (lf 1925227) (lf 9076743951245441122378) (lf 1925227) (lf 1925227)) (lf 3391829)) (node (node (lf 50029859676187) (lf 6124994649384040972300) (lf 50029859676187) (lf 50029859676187)) (node (lf 14228750536) (lf 7305649328194964455450) (lf 14228750536) (lf 14228750536)) (lf 139104664576213) (lf 900799095143424016)) (node (node (lf 1384489) (lf 8559982882616152113166) (lf 1384489) (lf 1384489)) (node (lf 52232104501263) (lf 115459727441956) (lf 52232104501263) (lf 52232104501263)) (lf 139105067180221) (lf 954862087988478004))) (node (node (node (lf 1812045835) (lf 9529729038) (lf 1812045835) (lf 1812045835)) (node (lf 64324987412517) (lf 11140382740) (lf 64324987412517) (lf 64324987412517)) (node (lf 16846119115) (lf 134153975529546) (lf 16846119115) (lf 16846119115)) (lf 3162407)) (node (node (lf 96766755192968) (lf 8707556831907562078216) (lf 96766755192968) (lf 96766755192968)) (node (lf 4094124061) (lf 91269531746326) (lf 4094124061) (lf 4094124061)) (lf 62129722466349) (lf 3309923)) (node (node (lf 1286173) (lf 91268860657676) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 111061009776666) (lf 48933166964745) (lf 48933166964745)) (lf 140204310421687) (lf 981874339165716504)) (node (node (lf 128105521160359) (lf 9529868302) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618231379) (lf 8560199067492894195748) (lf 50033618231379) (lf 50033618231379)) (lf 1056881) (lf 1135009371618508858))) (node (node (node (lf 24740957921293) (lf 13557047370) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307680279) (lf 111055640870932) (lf 34638307680279) (lf 34638307680279)) (node (lf 2072733) (lf 137455329034356) (lf 2072733) (lf 2072733)) (lf 3391803)) (node (node (lf 47830836387863) (lf 127552476479496) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 137449020801046) (lf 4228341815) (lf 4228341815)) (lf 16174932143) (lf 3342709)) (node (node (lf 104464276209814) (lf 7748542315054057996300) (lf 104464276209814) (lf 104464276209814)) (node (lf 58829979639883) (lf 8707755000186771390490) (lf 58829979639883) (lf 58829979639883)) (lf 136905708437736) (lf 1134996726765027356)) (node (node (lf 97318390243469) (lf 7453376396575170412558) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327403610195) (lf 111061815083046) (lf 64327403610195) (lf 64327403610195)) (lf 3178761) (lf 1117010363385823299))) (node (node (node (lf 1171471) (lf 5534662808028219293704) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 1126010965704917012) (lf 3825655861) (lf 3825655861)) (node (lf 16242262178) (lf 1108013059601662002) (lf 16242262178) (lf 16242262178)) (lf 3342663)) (node (node (lf 963857191877664914) (lf 9224281838754483224584) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 17114325167) (lf 7748542320551616135190) (lf 17114325167) (lf 17114325167)) (lf 132506990739632) (lf 3473789)) (node (node (lf 1315079681179164706) (lf 6051207674188580175886) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1679437) (lf 9224434971037418749978) (lf 1679437) (lf 1679437)) (lf 140204713140459) (lf 1134999473396146216)) (node (node (lf 97318524477583) (lf 9076897040647423164430) (lf 97318524477583) (lf 97318524477583)) (node (lf 65426781003799) (lf 9224281855247157641254) (lf 65426781003799) (lf 65426781003799)) (lf 3227925) (lf 6641602564839673528336)))) (node (node (node (node (lf 1188989886728962057) (lf 7527082324569524437036) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686381) (lf 945840589646282772) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 16509747250) (lf 1794139) (lf 1794139)) (lf 3473693)) (node (node (lf 783713206245908618) (lf 82472499068936) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67623924949019) (lf 9002704744784033169430) (lf 67623924949019) (lf 67623924949019)) (node (lf 1630370142566047818) (lf 9076843030437243453514) (lf 1630370142566047818) (lf 1630370142566047818)) (lf 3318163)) (node (node (lf 10404368998033204142090) (lf 7453160222693544607756) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1630279) (lf 9076536759274302636058) (lf 1630279) (lf 1630279)) (lf 1135041812513849524) (lf 1080943082922598416)) (node (node (lf 57727112241189) (lf 90169483231246) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197967) (lf 135250937036836) (lf 13893197967) (lf 13893197967)) (lf 1139548161054703804) (lf 1116991674574110772))) (node (node (node (lf 5033385995) (lf 10067386390) (lf 5033385995) (lf 5033385995)) (node (lf 134702591025317) (lf 1098969576328445972) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003407855771) (lf 129756465823826) (lf 138003407855771) (lf 138003407855771)) (lf 3326247)) (node (node (lf 14161240211) (lf 6125057697579801018376) (lf 14161240211) (lf 14161240211)) (node (lf 8389107741) (lf 8707610882799672016918) (lf 8389107741) (lf 8389107741)) (lf 13429788191944845393964) (lf 3260777)) (node (node (lf 10478020867438799912972) (lf 108861046964236) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12101532535098593320968) (lf 134150754304026) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1117028513516011702) (lf 1134996726496591896)) (node (node (lf 128105521160329) (lf 127552879132686) (lf 128105521160329) (lf 128105521160329)) (node (lf 1522266157846519874) (lf 9224281854147646013476) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3227907) (lf 1135017065582231619))) (node (node (node (lf 9887797112474236461066) (lf 15838576673) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 65424633258007) (lf 135247849472020) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054863) (lf 1044943972181000242) (lf 6376054863) (lf 6376054863)) (lf 3350935)) (node (node (lf 1252047977422454807) (lf 137448081276936) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228309039) (lf 1044917583901769750) (lf 4228309039) (lf 4228309039)) (lf 139654084772046) (lf 3309943)) (node (node (lf 270365) (lf 9224416948942327840780) (lf 270365) (lf 270365)) (node (lf 99740291233317385855918146) (lf 8707773014585280905242) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 2056315) (lf 783713199668355102)) (node (node (lf 130304812884133) (lf 9224263827654508593166) (lf 130304812884133) (lf 130304812884133)) (node (lf 1531272257522515988) (lf 134151559610406) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293449) (lf 1135026961187029059))) (node (node (node (lf 43432789811215) (lf 7305550239107557474312) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541145) (lf 1062977062656868372) (lf 3825541145) (lf 3825541145)) (node (lf 66527500509225) (lf 1126034055449444402) (lf 66527500509225) (lf 66527500509225)) (lf 3195211)) (node (node (lf 1253401) (lf 9224479997138087886856) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 9224281846451064619030) (lf 1564861) (lf 1564861)) (lf 16846348531) (lf 3383707)) (node (node (lf 94569275629730) (lf 7453160223793056235534) (lf 94569275629730) (lf 94569275629730)) (node (lf 13758980237) (lf 91270471270436) (lf 13758980237) (lf 13758980237)) (lf 9372081034555501134010) (lf 918828892922937388)) (node (node (lf 12819226791) (lf 738672804676943892) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 8707908129171172032550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162391) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 548875) (lf 7822194189957278826520) (lf 548875) (lf 548875)) (node (lf 7583703087) (lf 909809593067159572) (lf 7583703087) (lf 7583703087)) (node (lf 135254360342726) (lf 9076861025044543668262) (lf 135254360342726) (lf 135254360342726)) (lf 3326231)) (node (node (lf 43433863667727) (lf 9076437670186895654920) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 1126034055449444372) (lf 16711622839) (lf 16711622839)) (node (lf 136905372803241) (lf 9002920943954426413126) (lf 136905372803241) (lf 136905372803241)) (lf 3359055)) (node (node (lf 84628054252200188107194376) (lf 675616911396077580) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515697) (lf 9224416954439885979670) (lf 1515697) (lf 1515697)) (lf 68727597867093) (lf 702640711203520528)) (node (node (lf 1324083581899038754) (lf 9076473702282449567758) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1679501) (lf 8707610890496253411364) (lf 1679501) (lf 1679501)) (lf 68727732084845) (lf 1116987273641484332))) (node (node (node (lf 110512261243017) (lf 8855247897879028072492) (lf 110512261243017) (lf 110512261243017)) (node (lf 1378131176279400482) (lf 1125984577425457172) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 50033349713947) (lf 129755660517446) (lf 50033349713947) (lf 50033349713947)) (lf 3522847)) (node (node (lf 1187857) (lf 6051225685288554807304) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 7305649325995941199894) (lf 104466222637210) (lf 104466222637210)) (node (lf 1925323) (lf 9224480033421971603530) (lf 1925323) (lf 1925323)) (lf 3490145)) (node (node (lf 120407194820755) (lf 693631311784656908) (lf 120407194820755) (lf 120407194820755)) (node (lf 1468220762757849154) (lf 7453232287984164061210) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1684415537923153974) (lf 734173610880778264)) (node (node (lf 97318121824421) (lf 91268994875406) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465169) (lf 1098968476816916516) (lf 5436465169) (lf 5436465169)) (lf 17114816759) (lf 981884785264377910))) (node (node (node (lf 13624270987) (lf 11006148641) (lf 13624270987) (lf 13624270987)) (node (lf 134152768102564) (lf 14093533204) (lf 134152768102564) (lf 134152768102564)) (node (lf 2072795) (lf 134155988795496) (lf 2072795) (lf 2072795)) (lf 3506479)) (node (node (lf 46732801187861) (lf 91268592222216) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 108861718052886) (lf 12685058221) (lf 12685058221)) (lf 1080994218401956012) (lf 3285391)) (node (node (lf 86441664369572614550798358) (lf 134149814779916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 127556839325832) (lf 1044919782925025306) (lf 127556839325832) (lf 127556839325832)) (lf 66528440295481) (lf 810737553593761820)) (node (node (lf 8560118009301034123400) (lf 891790796242960398) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 133605361344659) (lf 9224416962136467374116) (lf 133605361344659) (lf 133605361344659)) (lf 3318163) (lf 1135020364117164099))) (node (node (node (lf 95118293049483) (lf 16778215457) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802505322663) (lf 1098987168514752532) (lf 135802505322663) (lf 135802505322663)) (node (lf 12987084340326780502048) (lf 1044946171204288562) (lf 12987084340326780502048) (lf 12987084340326780502048)) (lf 3522881)) (node (node (lf 100615985504407) (lf 9002902895471056437256) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325103) (lf 7453376400973216923670) (lf 12819325103) (lf 12819325103)) (lf 1974385) (lf 3187075)) (node (node (lf 319523) (lf 78068681179150) (lf 319523) (lf 319523)) (node (lf 129207314784459) (lf 9002956948562189631514) (lf 129207314784459) (lf 129207314784459)) (lf 69827243630651) (lf 1116979577060089886)) (node (node (lf 1062946280693858444) (lf 9076707889463073259534) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 1044926379994791974) (lf 1761367) (lf 1761367)) (lf 3326221) (lf 1135043453861691459)))) (node (node (node (node (lf 1335443) (lf 6641602572536254922782) (lf 1335443) (lf 1335443)) (node (lf 7583703057) (lf 1107967979624251412) (lf 7583703057) (lf 7583703057)) (node (lf 5973401685) (lf 9224480013630762303526) (lf 5973401685) (lf 5973401685)) (lf 3195163)) (node (node (lf 9961593105864873607183) (lf 747672307484491784) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 12416524441) (lf 84672461881366) (lf 12416524441) (lf 12416524441)) (node (lf 136355549880488) (lf 8560235117180634153034) (lf 136355549880488) (lf 136355549880488)) (lf 3277139)) (node (node (lf 12349284488) (lf 909804095509004300) (lf 12349284488) (lf 12349284488)) (node (lf 680003) (lf 9224480004834669281302) (lf 680003) (lf 680003)) (lf 1675407238955171892) (lf 783705503086960656)) (node (node (lf 95668787273890) (lf 693632411296284686) (lf 95668787273890) (lf 95668787273890)) (node (lf 44535523106831) (lf 11006263332) (lf 44535523106831) (lf 44535523106831)) (lf 139105067245805) (lf 927837185984806947))) (node (node (node (lf 109962438312073) (lf 9127075848) (lf 109962438312073) (lf 109962438312073)) (node (lf 31339638579237) (lf 909817289648668692) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569931) (lf 115462277578826) (lf 14698569931) (lf 14698569931)) (lf 3260709)) (node (node (lf 792713258540826760) (lf 7305604282303086018568) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1548349) (lf 9002749780780306956310) (lf 1548349) (lf 1548349)) (node (lf 68726792478765) (lf 9224471044914414518380) (lf 68726792478765) (lf 68726792478765)) (lf 3195235)) (node (node (lf 8043618172539944263818) (lf 7748371178268217606156) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14362935495) (lf 9224119719063502241818) (lf 14362935495) (lf 14362935495)) (lf 136905775538391) (lf 837753098071392280)) (node (node (lf 97318121824393) (lf 9002758783581515202574) (lf 97318121824393) (lf 97318121824393)) (node (lf 7583965257) (lf 8560181053094384680996) (lf 7583965257) (lf 7583965257)) (lf 1056895) (lf 981886984287633466))) (node (node (node (lf 15944059559947) (lf 1056818) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772796951) (lf 16509747220) (lf 31339772796951) (lf 31339772796951)) (node (lf 1745053) (lf 135255768875116) (lf 1745053) (lf 1745053)) (lf 3309875)) (node (node (lf 1243039680132481045) (lf 108860778528776) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091053) (lf 129752439291926) (lf 16980091053) (lf 16980091053)) (lf 16175161551) (lf 3178869)) (node (node (lf 105014032031895) (lf 945832893065084940) (lf 105014032031895) (lf 105014032031895)) (node (lf 43435877294091) (lf 1125984577425653786) (lf 43435877294091) (lf 43435877294091)) (lf 113643749955257345633878072) (lf 981870486714081308)) (node (node (lf 33538124849165) (lf 1098956382189010958) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089990970819895442) (lf 9224480012531250675748) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 3482023) (lf 1135023665269669972))) (node (node (node (lf 918820095555379338) (lf 76974940848136) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107989974287310998) (lf 1062960569982205972) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1990891) (lf 1098993765584617522) (lf 1990891) (lf 1990891)) (lf 3227975)) (node (node (lf 118209782145171) (lf 8707773004689676255240) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292319) (lf 9002902903167637831702) (lf 12819292319) (lf 12819292319)) (lf 16175177961) (lf 3375485)) (node (node (lf 1351717) (lf 1044913185855012878) (lf 1351717) (lf 1351717)) (node (lf 1053955576194228362) (lf 9076843004048964386842) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 13946297033705294348346) (lf 954855485616971816)) (node (node (lf 26941189316623) (lf 9076842997451894620174) (lf 26941189316623) (lf 26941189316623)) (node (lf 65427317907539) (lf 7748542329347709157414) (lf 65427317907539) (lf 65427317907539)) (lf 3457297) (lf 6715299469142098378768)))) (node (node (node (node (lf 1188972293469110281) (lf 6641611587432091074604) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686383) (lf 10334978068) (lf 16174686383) (lf 16174686383)) (node (lf 5973385241) (lf 15570108466) (lf 5973385241) (lf 5973385241)) (lf 3375389)) (node (node (lf 113810124972175) (lf 1044909887320129544) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624059232307) (lf 7748326147769501958166) (lf 67624059232307) (lf 67624059232307)) (node (lf 8255283307) (lf 9224317903835385970762) (lf 8255283307) (lf 8255283307)) (lf 3424597)) (node (node (lf 32437539397643) (lf 82472767504396) (lf 32437539397643) (lf 32437539397643)) (node (lf 1671368) (lf 7453223280784909303834) (lf 1671368) (lf 1671368)) (lf 1135043461982863572) (lf 927820693310300176)) (node (node (lf 26940786663461) (lf 9002704740385986658318) (lf 26940786663461) (lf 26940786663461)) (node (lf 12322848423588720590862) (lf 127554355527716) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16980598973) (lf 981883685752750132))) (node (node (node (lf 5033271307) (lf 1062927586042937358) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 945847186716147732) (lf 64324987412501) (lf 64324987412501)) (node (lf 14698504347) (lf 135253487173706) (lf 14698504347) (lf 14698504347)) (lf 3211559)) (node (node (lf 96766755176584) (lf 9002704737087451774984) (lf 96766755176584) (lf 96766755176584)) (node (lf 8389107771) (lf 7453232285785140805654) (lf 8389107771) (lf 8389107771)) (lf 68726792233005) (lf 3342691)) (node (node (lf 15944730714125) (lf 7748380185467472363532) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 115459056353306) (lf 57729259986953) (lf 57729259986953)) (lf 140204310192311) (lf 981868287690825752)) (node (node (lf 128104447402121) (lf 108861181181966) (lf 128104447402121) (lf 128104447402121)) (node (lf 12470404365078758056002) (lf 8707773020082839044132) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 3162371) (lf 1135009369000796218))) (node (node (node (lf 42333143965709) (lf 14093533217) (lf 42333143965709) (lf 42333143965709)) (node (lf 65425170161715) (lf 115454224252948) (lf 65425170161715) (lf 65425170161715)) (node (lf 6376087631) (lf 137455463252086) (lf 6376087631) (lf 6376087631)) (lf 3473723)) (node (node (lf 47832447000599) (lf 129751499767816) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341807) (lf 891795194289471510) (lf 4228341807) (lf 4228341807)) (lf 17114685647) (lf 3211639)) (node (node (lf 104464276209806) (lf 9002920912068589207564) (lf 104464276209806) (lf 104464276209806)) (node (lf 50033081278475) (lf 9002902905366661087258) (lf 50033081278475) (lf 50033081278475)) (lf 136905708437688) (lf 1134992876326379548)) (node (node (lf 130304007577765) (lf 7748524301755060109326) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972369429) (lf 115459861659686) (lf 48933972369429) (lf 48933972369429)) (lf 3211529) (lf 1135024764781297750))) (node (node (node (lf 25839664226315) (lf 6124958618387998687240) (lf 25839664226315) (lf 25839664226315)) (node (lf 3825655849) (lf 1044950569250865172) (lf 3825655849) (lf 3825655849)) (node (lf 1908841) (lf 1126027458379579442) (lf 1908841) (lf 1908841)) (lf 3408201)) (node (node (lf 963870386017198226) (lf 9076842994153359736840) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325151) (lf 8560199059796312801302) (lf 17114325151) (lf 17114325151)) (lf 16577896691) (lf 3506557)) (node (node (lf 1315079681447600162) (lf 6124994650483552600078) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 59928551710733) (lf 9076897047244492931098) (lf 59928551710733) (lf 59928551710733)) (lf 140204578857179) (lf 810742501865848876)) (node (node (lf 11879702695) (lf 9224470993237368012814) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 8560235097389424853030) (lf 52232641372183) (lf 52232641372183)) (lf 3277077) (lf 9297933711458680799248)))) (node (node (node (node (lf 9740205152083657228297) (lf 7600869300864496861228) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 11879653521) (lf 1044919782924828692) (lf 11879653521) (lf 11879653521)) (node (lf 67626341195859) (lf 16778215474) (lf 67626341195859) (lf 67626341195859)) (lf 3490077)) (node (node (lf 927828394321764490) (lf 7305586267904576503816) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11585104751533025091634) (lf 9076491721079005593622) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1941739) (lf 9224416983027188301898) (lf 1941739) (lf 1941739)) (lf 3375457)) (node (node (lf 10404369013426501156891) (lf 8707538819708075819020) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 47834058006599) (lf 9224110711864247484442) (lf 47834058006599) (lf 47834058006599)) (lf 1135043461982617780) (lf 1116971880478695440)) (node (node (lf 26940786663433) (lf 738668407570071566) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893165199) (lf 137449960325156) (lf 13893165199) (lf 13893165199)) (lf 2089087) (lf 1116991671687995444))) (node (node (node (lf 9597722763) (lf 10335035418) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460773) (lf 1125991174495322132) (lf 134702859460773) (lf 134702859460773)) (node (lf 138003407790235) (lf 134154512400466) (lf 138003407790235) (lf 138003407790235)) (lf 3457325)) (node (node (lf 115459056910483) (lf 90169080578056) (lf 115459056910483) (lf 115459056910483)) (node (lf 12685107381) (lf 9002758787979561713686) (lf 12685107381) (lf 12685107381)) (lf 139104396091597) (lf 3309929)) (node (node (lf 10537361549) (lf 111060070252556) (lf 10537361549) (lf 10537361549)) (node (lf 15638012103) (lf 135250265948186) (lf 15638012103) (lf 15638012103)) (lf 1144050111280234678) (lf 1134990677303123992)) (node (node (lf 6789194545579406164104) (lf 129751902421006) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 118211795902611) (lf 8560235096289913225252) (lf 118211795902611) (lf 118211795902611)) (lf 3252619) (lf 1080976068271767587))) (node (node (node (lf 9887797121270329483274) (lf 16375513121) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 65424633159703) (lf 137447141163028) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054815) (lf 1062958370958917682) (lf 6376054815) (lf 6376054815)) (lf 3375425)) (node (node (lf 1252047979033067543) (lf 909801896485994504) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341879) (lf 1062931982679687190) (lf 8523341879) (lf 8523341879)) (lf 139654084772014) (lf 3342711)) (node (node (lf 270361) (lf 9224479999337111142412) (lf 270361) (lf 270361)) (node (lf 99739700883462732043010058) (lf 9002920919765170602010) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69827377979483) (lf 819744752982736926)) (node (node (lf 130303739076749) (lf 7748542316153569624078) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 135251071254566) (lf 1745107) (lf 1745107)) (lf 3326217) (lf 1144034163059310682))) (node (node (node (lf 43433863553039) (lf 7453124191697502322696) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 1099005860212703252) (lf 8120639513) (lf 8120639513)) (node (lf 1621361844068098120) (lf 1126035154961088562) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3244363)) (node (node (lf 13745439023113) (lf 6051171644292049518604) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564857) (lf 8560235088593331830806) (lf 1564857) (lf 1564857)) (lf 16577880275) (lf 3408255)) (node (node (lf 98967322140834) (lf 7748308128972945932302) (lf 98967322140834) (lf 98967322140834)) (node (lf 15906480331) (lf 747687701452734500) (lf 15906480331) (lf 15906480331)) (lf 9372081034555501002938) (lf 954857689941966892)) (node (node (lf 11745419407) (lf 747680004065902612) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 9003056034351061729318) (lf 135804116164807) (lf 135804116164807)) (lf 3211543) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 141841429446666) (lf 7379409283991684235292) (lf 141841429446666) (lf 141841429446666)) (node (lf 3288703017) (lf 945838390622994452) (lf 3288703017) (lf 3288703017)) (node (lf 118211594469526) (lf 9224434977634488516646) (lf 118211594469526) (lf 118211594469526)) (lf 3408153)) (node (node (lf 9961448981879765196810) (lf 675614712372822024) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12416622761) (lf 1126035154961088532) (lf 12416622761) (lf 12416622761)) (node (lf 132506789159081) (lf 9076707920249398837318) (lf 132506789159081) (lf 132506789159081)) (lf 3162451)) (node (node (lf 10268885128) (lf 693631310173995020) (lf 10268885128) (lf 10268885128)) (node (lf 104466222612656) (lf 9076861016248450646038) (lf 104466222612656) (lf 104466222612656)) (lf 66528305913909) (lf 711647908310794256)) (node (node (lf 1324087979945549858) (lf 9224047654872394416142) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 15906480269) (lf 9002758795676143108132) (lf 15906480269) (lf 15906480269)) (lf 14020102025499227619388) (lf 1135001672419213347))) (node (node (node (lf 92369178460297) (lf 9150395803058917769260) (lf 92369178460297) (lf 92369178460297)) (node (lf 1378133375302656034) (lf 747687700647411732) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 67626072694811) (lf 134153707094086) (lf 67626072694811) (lf 67626072694811)) (lf 3178789)) (node (node (lf 9346855575561) (lf 6125012661583527231496) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705696443) (lf 7453223278585886048278) (lf 137451705696443) (lf 137451705696443)) (node (lf 16846250187) (lf 9224435013918372233320) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 120407194820747) (lf 9002704739286475030540) (lf 120407194820747) (lf 120407194820747)) (node (lf 118211393167559) (lf 7748380193164053757978) (lf 118211393167559) (lf 118211393167559)) (lf 1684412239320891446) (lf 711652308504789016)) (node (node (lf 101716168335525) (lf 747675606824828942) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436448841) (lf 1107975676205875236) (lf 5436448841) (lf 5436448841)) (lf 17114816703) (lf 1116992771199623222))) (node (node (node (lf 13624369291) (lf 11006910500) (lf 13624369291) (lf 13624369291)) (node (lf 134153036538020) (lf 15570108436) (lf 134153036538020) (lf 134153036538020)) (node (lf 1794205) (lf 135255500439656) (lf 1794205) (lf 1794205)) (lf 3162419)) (node (node (lf 1243022086335823893) (lf 9076545756577952743432) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685058205) (lf 111060741341206) (lf 12685058205) (lf 12685058205)) (lf 1135037413930401964) (lf 3457393)) (node (node (lf 86441664369572614550798350) (lf 135249326424076) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663051) (lf 1062934181702942746) (lf 1663051) (lf 1663051)) (lf 66528306077785) (lf 837759151358033948)) (node (node (lf 8560118009301034107016) (lf 909805195020877838) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1089990970954121427) (lf 9076861023945032040484) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 3326211) (lf 981901277938794580))) (node (node (node (lf 95118293082253) (lf 16778272890) (lf 95118293082253) (lf 95118293082253)) (node (lf 135801968320663) (lf 1126008766681628692) (lf 135801968320663) (lf 135801968320663)) (node (lf 876611) (lf 1107996566926999602) (lf 876611) (lf 876611)) (lf 3547567)) (node (node (lf 118208171548823) (lf 9224263824355973709832) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325087) (lf 7748524306153106620438) (lf 12819325087) (lf 12819325087)) (lf 62129722695761) (lf 3219847)) (node (node (lf 417827) (lf 891790796242714638) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 9076743924857162055706) (lf 129207314800843) (lf 129207314800843)) (lf 69827243499579) (lf 1134996726899245086)) (node (node (lf 1062952877965025420) (lf 9224281842053018107918) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 48934106587159) (lf 1062940778772709414) (lf 48934106587159) (lf 48934106587159)) (lf 3162383) (lf 1144052854756982908)))) (node (node (node (node (lf 10872832138) (lf 9150422816960100646942) (lf 10872832138) (lf 10872832138)) (node (lf 11879702701) (lf 1125982378402168852) (lf 11879702701) (lf 11879702701)) (node (lf 5973401673) (lf 13288128562) (lf 5973401673) (lf 5973401673)) (lf 3244315)) (node (node (lf 9961593105864873598986) (lf 9126969352) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16711622825) (lf 693636809342795798) (lf 16711622825) (lf 16711622825)) (node (lf 131957033337000) (lf 8707809069770579001418) (lf 131957033337000) (lf 131957033337000)) (lf 3293523)) (node (node (lf 1269787) (lf 945832893064839180) (lf 1269787) (lf 1269787)) (node (lf 14295867593) (lf 90170288537626) (lf 14295867593) (lf 14295867593)) (lf 139104933028083) (lf 810727102260609040)) (node (node (lf 100066833784994) (lf 7305604285601620901902) (lf 100066833784994) (lf 100066833784994)) (node (lf 52232104534087) (lf 108862657576996) (lf 52232104534087) (lf 52232104534087)) (lf 16980599029) (lf 837768497676632116))) (node (node (node (lf 1138699) (lf 76974471151628) (lf 1138699) (lf 1138699)) (node (lf 33538661834789) (lf 945846087204503572) (lf 33538661834789) (lf 33538661834789)) (node (lf 16846119123) (lf 127556905664586) (lf 16846119123) (lf 16846119123)) (lf 3309861)) (node (node (lf 79724123619464) (lf 7748326140072920563720) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094124085) (lf 9076536757075279380502) (lf 4094124085) (lf 4094124085)) (node (lf 68727060930637) (lf 9224480052113669275756) (lf 68727060930637) (lf 68727060930637)) (lf 3228003)) (node (node (lf 8043618171440365453450) (lf 8707601870102859120652) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14362984647) (lf 10335174682) (lf 14362984647) (lf 14362984647)) (lf 140204444672215) (lf 954852741401444376)) (node (node (lf 128104984289447) (lf 9076545759876487626766) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965201) (lf 9002902910864219226148) (lf 7583965201) (lf 7583965201)) (lf 1056893) (lf 1080966176089964602))) (node (node (node (lf 42332338626571) (lf 13288128545) (lf 42332338626571) (lf 42332338626571)) (node (lf 65424767508531) (lf 16778215444) (lf 65424767508531) (lf 65424767508531)) (node (lf 2072781) (lf 137454792163436) (lf 2072781) (lf 2072781)) (lf 3326259)) (node (node (lf 1243039680132513813) (lf 111059801817096) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091037) (lf 134150485868566) (lf 16980091037) (lf 16980091037)) (lf 17114734799) (lf 3277173)) (node (node (lf 105014032031887) (lf 7453376395475658784780) (lf 105014032031887) (lf 105014032031887)) (node (lf 58829979623499) (lf 7453376403172240179226) (lf 58829979623499) (lf 58829979623499)) (lf 136905775554793) (lf 1116978477548199964)) (node (node (lf 59926403915789) (lf 1107963581577969678) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089990970954113170) (lf 11140481062) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3514795) (lf 1135023662652096579))) (node (node (node (lf 918828892453707914) (lf 8707493781512778776584) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1107986675685179542) (lf 1098989367538040852) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925283) (lf 1126015363751493682) (lf 1925283) (lf 1925283)) (lf 3260743)) (node (node (lf 118209782210711) (lf 9002920909869565952008) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 9076689879462610255894) (lf 17114325175) (lf 17114325175)) (lf 16175177905) (lf 3416479)) (node (node (lf 29140078370853) (lf 1098956382188765198) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173263995018) (lf 9224416956638909235226) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 13946306040904549089338) (lf 981877088682983464)) (node (node (lf 34637770711055) (lf 9224416950041839468558) (lf 34637770711055) (lf 34637770711055)) (node (lf 65426781003847) (lf 9002920926362240368678) (lf 65426781003847) (lf 65426781003847)) (lf 3178773) (lf 5829873768000938803216)))) (node (node (node (node (lf 1188989885655154697) (lf 6862999537914772619308) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879686313) (lf 84665750994964) (lf 11879686313) (lf 11879686313)) (node (lf 8120901705) (lf 15838576690) (lf 8120901705) (lf 8120901705)) (lf 3391773)) (node (node (lf 113811198713999) (lf 1107960283042840584) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638576115739) (lf 8559982887014198624278) (lf 34638576115739) (lf 34638576115739)) (node (lf 7315742795) (lf 8707908148962381332554) (lf 7315742795) (lf 7315742795)) (lf 3359063)) (node (node (lf 50031738724379) (lf 675616913275142156) (lf 50031738724379) (lf 50031738724379)) (node (lf 1736904) (lf 7748371185964799000602) (lf 1736904) (lf 1736904)) (lf 1135043461982863540) (lf 954842291477438480)) (node (node (lf 31338833174565) (lf 9076491716680959082510) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893198023) (lf 129753378816036) (lf 13893198023) (lf 13893198023)) (lf 16980549869) (lf 1080962877555081268))) (node (node (node (lf 1812062219) (lf 270356) (lf 1812062219) (lf 1812062219)) (node (lf 33538661720085) (lf 1044926379994693652) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407855819) (lf 137452510462026) (lf 138003407855819) (lf 138003407855819)) (lf 3260711)) (node (node (lf 10403111059) (lf 9076491713382424199176) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 7748380190965030502422) (lf 4094009373) (lf 4094009373)) (lf 13429788193594314408012) (lf 3178857)) (node (node (lf 10478020867438799962132) (lf 9002758782482003574796) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12101532535098123534344) (lf 127553684439066) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1144050661371822294) (lf 1116976278524944408)) (node (node (lf 128104984289445) (lf 111060204470286) (lf 128104984289445) (lf 128104984289445)) (node (lf 1522263958689046594) (lf 9002920925262728740900) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3195139) (lf 1144016570873266234))) (node (node (node (lf 42334217805837) (lf 15570108449) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239992635415) (lf 127550328553492) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523604059) (lf 909835981346619442) (lf 8523604059) (lf 8523604059)) (lf 3506491)) (node (node (lf 47832447049751) (lf 134149546344456) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341791) (lf 909809593067388950) (lf 4228341791) (lf 4228341791)) (lf 17114685615) (lf 3252619)) (node (node (lf 104464276177038) (lf 9076707888363561631756) (lf 104464276177038) (lf 104464276177038)) (node (lf 58829174300683) (lf 9224263834251578359834) (lf 58829174300683) (lf 58829174300683)) (lf 136905708339384) (lf 1144003926019784732)) (node (node (lf 130304007577741) (lf 8560181040999756775438) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135158293) (lf 127554489745446) (lf 64327135158293) (lf 64327135158293)) (lf 3227913) (lf 1135026961187029027))) (node (node (node (lf 43431850270731) (lf 78074452492296) (lf 43431850270731) (lf 43431850270731)) (node (lf 8120639543) (lf 1098993765584617492) (lf 8120639543) (lf 8120639543)) (node (lf 66528037642313) (lf 1099008059235991602) (lf 66528037642313) (lf 66528037642313)) (lf 3424585)) (node (node (lf 963870386419859607) (lf 9224416946743304585224) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 9371806279240076607646) (lf 9002920917566147346454) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16846332147) (lf 3539325)) (node (node (lf 99517413531813) (lf 82472901722126) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679563) (lf 9224470999834437779482) (lf 1679563) (lf 1679563)) (lf 140204578791643) (lf 837764099630121004)) (node (node (lf 11879702671) (lf 9224480000436622770190) (lf 11879702671) (lf 11879702671)) (node (lf 65427317907479) (lf 9076743931454231822374) (lf 65427317907479) (lf 65427317907479)) (lf 3293461) (lf 5829873772398985314328)))) (node (node (node (node (lf 92919001391241) (lf 7822230229749414133804) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686377) (lf 1062934181702746132) (lf 16174686377) (lf 16174686377)) (node (lf 52232909905947) (lf 111063962566726) (lf 52232909905947) (lf 52232909905947)) (lf 3522845)) (node (node (lf 927837190414786698) (lf 7453160220494521352200) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11585104751533025091610) (lf 6125057705276382412822) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16846266603) (lf 9003074068540780544074) (lf 16846266603) (lf 16846266603)) (lf 3408225)) (node (node (lf 10404369013426366930954) (lf 9002686724887965515788) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12027664488512367419458) (lf 91269800181786) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 2023543) (lf 1134986279256350736)) (node (node (lf 57727112241161) (lf 9002749776382260445198) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813011087502) (lf 891802890870865956) (lf 113813011087502) (lf 113813011087502)) (lf 115457138711704186634616894) (lf 1135006073083625524))) (node (node (node (lf 10403029131) (lf 1044919782924886042) (lf 10403029131) (lf 10403029131)) (node (lf 103366442524836) (lf 409620) (lf 103366442524836) (lf 103366442524836)) (node (lf 1126020317460381850) (lf 135254024044626) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359023)) (node (node (lf 29139004497941) (lf 7453223270889304653832) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107373) (lf 9076545764274534137878) (lf 12685107373) (lf 12685107373)) (lf 132507057627309) (lf 3342697)) (node (node (lf 103364630364300) (lf 115458116829196) (lf 103364630364300) (lf 103364630364300)) (node (lf 13490512009) (lf 137449289236506) (lf 13490512009) (lf 13490512009)) (lf 2039929) (lf 711654507528044572)) (node (node (lf 8560118009301034123428) (lf 134149948997646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410819158163) (lf 8707809048879858073636) (lf 120410819158163) (lf 120410819158163)) (lf 3260675) (lf 1117004865827602499))) (node (node (node (lf 9887797121271134789642) (lf 16375619700) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 101717107859607) (lf 909835981346619412) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523604047) (lf 1098987168514752562) (lf 8523604047) (lf 8523604047)) (lf 3408193)) (node (node (lf 10256777044239291973655) (lf 945830694041829384) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4228243487) (lf 1098960780235522070) (lf 4228243487) (lf 4228243487)) (lf 131957100495022) (lf 3424633)) (node (node (lf 270353) (lf 738668406630416398) (lf 270353) (lf 270353)) (node (lf 99740291179273090748661770) (lf 9076707896060143026202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69827377979451) (lf 837759151492251678)) (node (node (lf 130304812884109) (lf 8560199055398266290190) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443416787) (lf 137450094542886) (lf 16443416787) (lf 16443416787)) (lf 3178765) (lf 1117024657037197379))) (node (node (node (lf 25840603750411) (lf 7748272096877392019464) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416639157) (lf 1108013059601661972) (lf 12416639157) (lf 12416639157)) (node (lf 1621361844068098088) (lf 7748542346939895201862) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3260747)) (node (node (lf 84628054144109948558278664) (lf 78074720927756) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564849) (lf 8707809041183276679190) (lf 1564849) (lf 1564849)) (lf 16846315731) (lf 3506559)) (node (node (lf 98967590576290) (lf 8559964868217642598414) (lf 98967590576290) (lf 98967590576290)) (node (lf 13758980237) (lf 7305658340891777351716) (lf 13758980237) (lf 13758980237)) (lf 9372081034554964132026) (lf 963864889196724268)) (node (node (lf 855780697969049742) (lf 10066509844) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 118211661586583) (lf 9076843010646034153510) (lf 118211661586583) (lf 118211661586583)) (lf 3227927) (lf 7822131139562495524888))))) (node (node (node (node (node (lf 1204363) (lf 6641602571436743295004) (lf 1204363) (lf 1204363)) (node (lf 3288670225) (lf 1062931982679457812) (lf 3288670225) (lf 3288670225)) (node (lf 135254360342678) (lf 9076897053841562697766) (lf 135254360342678) (lf 135254360342678)) (lf 3424537)) (node (node (lf 9961593097067841052682) (lf 693629111150739464) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416622745) (lf 6051225692985136201750) (lf 12416622745) (lf 12416622745)) (node (lf 136904835670185) (lf 9224281872839343685702) (lf 136904835670185) (lf 136904835670185)) (lf 3195219)) (node (node (lf 12349284502) (lf 9395404812) (lf 12349284502) (lf 12349284502)) (node (lf 581699) (lf 9224434968838395494422) (lf 581699) (lf 581699)) (lf 1675407239156768820) (lf 756683904920084496)) (node (node (lf 1324087980348203042) (lf 6051225688587089690638) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1695823) (lf 9076545771971115532324) (lf 1695823) (lf 1695823)) (lf 14020102025499227553852) (lf 1135001675037114412))) (node (node (node (lf 109961364504713) (lf 9297969755648862617644) (lf 109961364504713) (lf 109961364504713)) (node (lf 1378133375436873762) (lf 11006148628) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 67626072629275) (lf 135253218738246) (lf 67626072629275) (lf 67626072629275)) (lf 3195173)) (node (node (lf 82209907429036952849055752) (lf 84671522357256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 137451571470490) (lf 7748371183765775745046) (lf 137451571470490) (lf 137451571470490)) (node (lf 1941613) (lf 9224471042715391262824) (lf 1941613) (lf 1941613)) (lf 3539297)) (node (node (lf 8043492070650799079562) (lf 90169349013516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117661570236615) (lf 8560036932408750424090) (lf 117661570236615) (lf 117661570236615)) (lf 1684415537855774774) (lf 756688304778575896)) (node (node (lf 92919941079177) (lf 8560036925811680657422) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965261) (lf 1125990074983792676) (lf 7583965261) (lf 7583965261)) (lf 17114783935) (lf 954865386523361338))) (node (node (node (lf 909811796654784651) (lf 11140382753) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1499191) (lf 15838576660) (lf 1499191) (lf 1499191)) (node (lf 1745101) (lf 137454523727976) (lf 1745101) (lf 1745101)) (lf 3195187)) (node (node (lf 1243039678521868309) (lf 9224119709167897591816) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091061) (lf 115458787917846) (lf 16980091061) (lf 16980091061)) (lf 1135039063399170220) (lf 3482023)) (node (node (lf 86441664369572614550765582) (lf 137448349712396) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 50033081294923) (lf 1098962979258777626) (lf 50033081294923) (lf 50033081294923)) (lf 113643749955258445950812216) (lf 954852741669879836)) (node (node (lf 1417261) (lf 945833992576712718) (lf 1417261) (lf 1417261)) (node (lf 981902380739747986) (lf 9224434976534976888868) (lf 981902380739747986) (lf 981902380739747986)) (lf 3350935) (lf 1080980466318344259))) (node (node (node (lf 112711552868493) (lf 945866977925742625) (lf 112711552868493) (lf 112711552868493)) (node (lf 855785096552431766) (lf 945866977925742612) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 876579) (lf 1126010965704917042) (lf 876579) (lf 876579)) (lf 3162439)) (node (node (lf 118209782161559) (lf 7748542312855034740744) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325179) (lf 8560181045397803286550) (lf 17114325179) (lf 17114325179)) (lf 13577380161132188794928) (lf 3277179)) (node (node (lf 1351843) (lf 909805195020632078) (lf 1351843) (lf 1351843)) (node (lf 1053962173398221003) (lf 9224317877447106904090) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 67627146502203) (lf 810740302842593320)) (node (node (lf 1062952877763625100) (lf 8560235084195285319694) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48934106488855) (lf 1107976775717503014) (lf 48934106488855) (lf 48934106488855)) (lf 3211535) (lf 5756068777307456864272)))) (node (node (node (node (lf 1122313) (lf 6641602578033813061672) (lf 1122313) (lf 1122313)) (node (lf 11879702697) (lf 738675003700232212) (lf 11879702697) (lf 11879702697)) (node (lf 5973385289) (lf 13556596786) (lf 5973385289) (lf 5973385289)) (lf 3277083)) (node (node (lf 87420906365067) (lf 891787497707831304) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711622809) (lf 7305604289999667413014) (lf 16711622809) (lf 16711622809)) (node (lf 136355079848104) (lf 9002956974950468698186) (lf 136355079848104) (lf 136355079848104)) (lf 3342675)) (node (node (lf 32437673631771) (lf 1125976880844013580) (lf 32437673631771) (lf 32437673631771)) (node (lf 14228750536) (lf 738675004639838234) (lf 14228750536) (lf 14228750536)) (lf 136905641320629) (lf 837759150552727568)) (node (node (lf 100067236438178) (lf 7748326143371455447054) (lf 100067236438178) (lf 100067236438178)) (node (lf 43435743043599) (lf 111061680865316) (lf 43435743043599) (lf 43435743043599)) (lf 16980599021) (lf 918833290969448500))) (node (node (node (lf 1006739467) (lf 9395511308) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 1125990074983677972) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569883) (lf 129755928952906) (lf 14698569883) (lf 14698569883)) (lf 3326245)) (node (node (lf 96766755192972) (lf 8559982879317617229832) (lf 96766755192972) (lf 96766755192972)) (node (lf 4094124077) (lf 9224110709665224228886) (lf 4094124077) (lf 4094124077)) (node (lf 68727060930605) (lf 9224480056511715786868) (lf 68727060930605) (lf 68727060930605)) (lf 3260771)) (node (node (lf 8043618172539877081226) (lf 9224110704167666089996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1646665) (lf 108861986488346) (lf 1646665) (lf 1646665)) (lf 140204444672183) (lf 954846689523949592)) (node (node (lf 101716168335497) (lf 9224119712466432475150) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 7748542328248197529636) (lf 1728595) (lf 1728595)) (lf 1056889) (lf 1116994970222878778))) (node (node (node (lf 24740957888523) (lf 13556596769) (lf 24740957888523) (lf 24740957888523)) (node (lf 34638307680295) (lf 108856349179924) (lf 34638307680295) (lf 34638307680295)) (node (lf 1679517) (lf 135256305746036) (lf 1679517) (lf 1679517)) (lf 3359035)) (node (node (lf 1237015) (lf 115457848393736) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 135249997512726) (lf 1564735) (lf 1564735)) (lf 17114734767) (lf 3309941)) (node (node (lf 87421510402190) (lf 9224263826554996965388) (lf 87421510402190) (lf 87421510402190)) (node (lf 58829040082955) (lf 8560181047596826542106) (lf 58829040082955) (lf 58829040082955)) (lf 136905641238713) (lf 1134992876326117404)) (node (node (lf 11068532865974057410572) (lf 1125977980355887118) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1744981) (lf 108862791794726) (lf 1744981) (lf 1744981)) (lf 3547567) (lf 981902377450422358))) (node (node (node (lf 918828892453732493) (lf 639585915219591176) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107989974220062870) (lf 1107996566926999572) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990819) (lf 1099005860212703282) (lf 1990819) (lf 1990819)) (lf 3293511)) (node (node (lf 819742003801809042) (lf 9076707886164538376200) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819226783) (lf 9224263832052555104278) (lf 12819226783) (lf 12819226783)) (lf 16175145137) (lf 3441021)) (node (node (lf 1315075283132653602) (lf 1107963581577723918) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1053962173398212746) (lf 9003074042152501477402) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 140204713140467) (lf 1116985074618228776)) (node (node (lf 1360121175547961358) (lf 9224434964440348983310) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 47834326425623) (lf 9076707902657212792870) (lf 47834326425623) (lf 47834326425623)) (lf 3195157) (lf 6198808649475800924176)))) (node (node (node (node (lf 1188989886728896521) (lf 7379508371979579588652) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686289) (lf 891797393312530452) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 16375513138) (lf 8120901657) (lf 8120901657)) (lf 3440925)) (node (node (lf 113811198828687) (lf 1125974681820758024) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624193450035) (lf 8707556839604143472662) (lf 67624193450035) (lf 67624193450035)) (node (lf 8255266891) (lf 9003056054142271029322) (lf 8255266891) (lf 8255266891)) (lf 3391835)) (node (node (lf 10404224882845128286218) (lf 7305586270103599759372) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1736908) (lf 9002749782979330211866) (lf 1736908) (lf 1736908)) (lf 1117027414004367540) (lf 981874338628845584)) (node (node (lf 22542605918217) (lf 6125057700878335901710) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 134151425392676) (lf 113813078204559) (lf 113813078204559)) (lf 16980549821) (lf 1116991671687872547))) (node (node (node (lf 5033287691) (lf 10066599958) (lf 5033287691) (lf 5033287691)) (node (lf 64324987297813) (lf 1062940778772611092) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 127557442535506) (lf 120410684874907) (lf 120410684874907)) (lf 3309863)) (node (node (lf 14161207443) (lf 9224065665972369047560) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 8560036930209727168534) (lf 8389107757) (lf 8389107757)) (lf 13429788193594314407980) (lf 3211625)) (node (node (lf 10478020867438799962124) (lf 9395650572) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 99135754527527676485877768) (lf 129752707727386) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1144050661371822262) (lf 1116976278525206552)) (node (node (lf 128104447385737) (lf 115458251046926) (lf 128104447385737) (lf 128104447385737)) (node (lf 1522266157712302146) (lf 9076707901557701165092) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3219847) (lf 954873077803057219))) (node (node (node (lf 9887652997286160605194) (lf 15570313320) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 65424633258023) (lf 129749620244500) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376087583) (lf 945864778902454322) (lf 6376087583) (lf 6376087583)) (lf 3522875)) (node (node (lf 1252030385236410391) (lf 135249057988616) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341883) (lf 945838390623223830) (lf 8523341883) (lf 8523341883)) (lf 17114456239) (lf 3277175)) (node (node (lf 270367) (lf 9076842996352382992396) (lf 270367) (lf 270367)) (node (lf 58829979607051) (lf 8560199061995336056858) (lf 58829979607051) (lf 58829979607051)) (lf 136905574121656) (lf 1144000075715338268)) (node (node (lf 103915460010125) (lf 9076689875064563744782) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531287650886656082) (lf 129753513033766) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3260681) (lf 1135026963804553306))) (node (node (node (lf 25840603766799) (lf 639585917232857096) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 1126015363751493652) (lf 3825639465) (lf 3825639465)) (node (lf 62129453998121) (lf 1126029657402867762) (lf 62129453998121) (lf 62129453998121)) (lf 3490121)) (node (node (lf 963870386419851410) (lf 9224434961141814099976) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 96718788214909369626001440) (lf 9076707893861119770646) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16443662547) (lf 3359103)) (node (node (lf 810742502202319010) (lf 675618012786769934) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15906480331) (lf 9224480007033692536858) (lf 15906480331) (lf 15906480331)) (lf 9372081034555501134042) (lf 918828887084204067)) (node (node (lf 105015105872015) (lf 693636807732150292) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426780905495) (lf 9224317884044176670758) (lf 65426780905495) (lf 65426780905495)) (lf 3326229) (lf 6715317487938654404632)))) (node (node (node (node (lf 110511187435657) (lf 7896017206044386557996) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686353) (lf 1098962979258581012) (lf 16174686353) (lf 16174686353)) (node (lf 67626341195851) (lf 115462009143366) (lf 67626341195851) (lf 67626341195851)) (lf 3359007)) (node (node (lf 927837191354318991) (lf 8707538817509052563464) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001394393243) (lf 90170020102166) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906726091) (lf 9076861044835752968266) (lf 15906726091) (lf 15906726091)) (lf 3440993)) (node (node (lf 10404369013426501148682) (lf 6051225687487578062860) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1468216364308684866) (lf 747682203894595610) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 66528440148023) (lf 1134986279256612880)) (node (node (lf 57727112224777) (lf 9076536752677232869390) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465229) (lf 909817289648783396) (lf 5436465229) (lf 5436465229)) (lf 14093889002893577273406) (lf 1135006070465912884))) (node (node (node (lf 13624254603) (lf 1044919784603189274) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675520925860) (lf 13288128532) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1794261) (lf 137453047332946) (lf 1794261) (lf 1794261)) (lf 3408175)) (node (node (lf 46731190542357) (lf 7748371176069194350600) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107357) (lf 9224119716864478986262) (lf 12685107357) (lf 12685107357)) (lf 1135039063399416012) (lf 3457387)) (node (node (lf 1302559) (lf 127552744914956) (lf 1302559) (lf 1302559)) (node (lf 128106595147913) (lf 891797393312727066) (lf 128106595147913) (lf 128106595147913)) (lf 66528440393833) (lf 756694358065217564)) (node (node (lf 8560081976655523119240) (lf 135249460641806) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 120410953375891) (lf 9076743930354720194596) (lf 120410953375891) (lf 120410953375891)) (lf 3285391) (lf 1135019264605519907))) (node (node (node (lf 95117487743115) (lf 16509747233) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669479) (lf 945864778902454292) (lf 135802102669479) (lf 135802102669479)) (node (lf 6375989279) (lf 1126008766681628722) (lf 6375989279) (lf 6375989279)) (lf 3473729)) (node (node (lf 1252047979033116695) (lf 1125974681821003784) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341855) (lf 1107967979624480790) (lf 8523341855) (lf 8523341855)) (lf 139654084542638) (lf 3449251)) (node (node (lf 1335331) (lf 747675606019375118) (lf 1335331) (lf 1335331)) (node (lf 99740291233316286277107722) (lf 8560235090792355086362) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 68727732002907) (lf 927828389891694622)) (node (node (lf 846773498580074636) (lf 8707773007988211138574) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443416787) (lf 909818389160411174) (lf 16443416787) (lf 16443416787)) (lf 3195149) (lf 1135039055815114787))) (node (node (node (lf 43432789794827) (lf 8559928836122088685576) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416639145) (lf 1126027458379579412) (lf 12416639145) (lf 12416639145)) (node (lf 1621357445551554600) (lf 8560199086184591867974) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3293515)) (node (node (lf 84628054252200188107210772) (lf 639588116256112652) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548473) (lf 8707908120375079010326) (lf 1548473) (lf 1548473)) (lf 1126035163149394130) (lf 684626310546522128)) (node (node (lf 1368103) (lf 8707538820807587446798) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 7748380198661611896868) (lf 130305886871693) (lf 130305886871693)) (lf 9298289549712696230074) (lf 981879287706239020)) (node (node (lf 3288719405) (lf 82466727706644) (lf 3288719405) (lf 3288719405)) (node (lf 135804116164759) (lf 9224416963235979001894) (lf 135804116164759) (lf 135804116164759)) (lf 3277079) (lf 6715371531134182948888))))))
set_option maxRecDepth 524288 in
private def p30123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16bc2a3416f82c205ba18ec30706390c86183832082e305840b840a782ba029a07ec15b01f903fe0ad80fe8203056c08045858b5a16122c4c5ad0b11161e2d6858686bb0c241ae435f86120d7a1adc30906b50d66184835886c30c241b044e78b62139a32bc6650cad1876332861c8cb31a9433b46218d4a1882002c6590009193632c864c8c07196430145f78cb217da2f1c6590bc5176e32c85da8c231a6430846018d3218022fac6990be9176634c85d889331b1c24c46418d8e190231dc6c70c751a4e36f86928ceb1b7c33a46978dda1a5a328c6ed0ca11ad636186cc8c1f1b0c30745f38d8617ca358c6d50d81178636a85e08d4f1b9435b45d38dca174a350c6e30d951a7e37186b489331afc24c44698d6211a2231c6a708c51a7635084628d371a7c23146618d3a118a32fc69b08c50bde33082f68b8b197c17b40058b8a00121dac30b07690ee618583b88287055c0a1414582ae051266fc16519bd08960b28224830b058c0c2418382c6060a191c307064504ae15e812a9a6305846a646a3850a34c2104c5b10411062e0b4818a831b05a40c6418f82d2063a0bcc16702f105de0b3817682fb059c0be466385ee118c35186628cb7196c17b4da385ee19943314da18292026a6cfc39b0659354e05a81491aa533c60b18cf09a3f125c2498c2e9a1f010468f46f9860e0fb468745b7806e16da31ec6f90c79367665d862699ef059467b4d0f8842343a6cdccbb0c8d0c7e65f831e9aaf05846ab4d9987ee0c8a2dcc0350b71365e29f85249b2b0c1c1918d938a4a364633686d78d861b5a0b9c16102e51b9e36186e6844f059411346698dca19a46c7c307063d355e0b9862588d2355c3124cd982ca33626b2c1651ac9190e0f786210d4a190a6c6c0b5029203da660c30719811abe35783b89b1718cc0c24d1f82920282666c1c709811ace35984688d5b1ab466645e982c6347a2dcc141011a00142dc85e88207056405f82790205144628884709b13087c05844e98b6213a26c3c21703c9361615c85869b0713e46974d818502041a6b4c49b09c1051e2318d69028d35fe0ac82b1022a04d2527c231046e293a2f5c27b082e118c2f580fe9afb00fc1b446398c7206126afc03d1abd35ee19e83129af31bcc30dc6a50c3535de27984709aeb0cf40154623816e13dc65a45cf8b9e188a6b9c33b065135760208d5c9ae302d46b7c03d0019181e36f86068dc303a4006461582b2044422b8615026d182637086a50c1135b6021800c9ad7039c0844d698c3e1a6a2f5c6070dbe1a7a2e5c5cb0bd5187e37c861e9acf191c369c6e50da5359614c8cd89ac7069c0bd422382c6088a2e4c46b0a2505ee0b3817a8a97118c2a585c90d3d35861a083128d531aa423446c58b961b126afc0b90019357605a800c9ab701140064d5989ee11c26abc6e30d513556184803706b9354e020812e8d170ee42dec0050d161b0c2de4d51802e346631885d18dc6174231cc6391a320c826a7c0b9008200326a6c23702e5352e2d5856508c6167437b869a857f0afc6a4c2e10609351e27a8470825708340f241298256001c0944d45887e350e22083168cbb197417b4d41808a0cac1ce4cf39a820bda36ec17503891a8e2e786a68bf733cc2fd45c98b921b7230ac4630c2a1bb434e46918dda1a422e6c5cd0d46118a378c63b0d8e1bc26a0c65b0def1be437b4d3f8dca17ea69ecbc108462ee269dc11f1a731a24306c6d50c1934de14c89369a6b121c2ab4d3389f211c2698c175058608fa697c49d08e134b62d284da9a17342c2fd4d2b892a291a694c67b0d11349e36a85e89a4b168c29d464f8df2193a691c4a108e116862d5845d0b41348637686148d2b16c427482f70d8a1b1c32f44b78b5a16c425b468d8df21a52341c6f90d05170e346850b0b861b3a68fc63303051aae35584689a3b18d42ffc6c30bfd19be34c866e9a37338c31845c78b8e18e268cc5c70ce1345e1858d0e8bcf1b942f34d0987fa03da2dbc307071e34220c3c1630b6e061a68ac30702c632fa324c66f0d3218da2dfc6490b7e344e2de80049a230c2c1f68d0f86460ee4686c6691a171b943434d09892a334a33dc6d50cf516ce2d9800499d3058c674462f8b8e18ba683c379062d0ede18583b680bb00c402e4cc5800a33140b945ed8dc617b2682c03102660472681c25707da33da680c4e508f533fe34c868c8d5f1abc2344cfd88d20edc357c6af19f71b0c3454cf986761222319c4690c661b943554cf786160ee41138cf58d1a1a643254cf38dca191a678c199030933be0b1825719b311a466c82268b6f18cc2db8647044d33b609980cc99d732cc32342238446191c2db8633030933a612b822699cf1abc2344ce58c8a338e371862499c3337c66c846899bf08c411245dd8dc6177266ec309092a16ea66dc23308d2089466cc6af19af1b0c32445b98daa16e266ac0a900760272669ccb906c119fe34c867e8b770d7c33d85bb19a316e40024cb9997219ea667ccbb0cf1333618484689997061c65eccbd0c65332623486b10b83170c2e08004998f0014662c6250dc616ca02ec13300b9330e01d800c99830c8c65fc669197b16dc2dac5b5000932ee3728668997316ec65bc6ad08d132d61fe83cc99671b943194cb182c6061a23bc16504450ece18583b284130eac104847709d1) (ReplayFast.packedGroup 6 0x3ca61ae8c0e8fbf3c9c0ec82c702f91efe0b28163031e2f323ddc1a903191e0619783330652303231dc63b0ca51dde3c087bb0eee12bc3df47818f0212c425687848f031e0425987de9e4f05840b28b8a9e4b155c29b40898002022400b85d10bc93c8e1998f2181f60062780c53f1e02120278fc2cb06093c7621a8e249e370c8c78ccefd01b53c5e17580ed02a93c5633785d91b1e005c1c380a301393c4e10a82bd06093c460b280f901f603bc5604f0f8352123a786c1a902f13c2e1db8f098bee1a3a783c3ef1a2d18e618386389e0b12ec781c449062d3c0633786ba88cb119c23285b49dff037c1918efd8c0619c22efc4db1b86062a02dc05b002e174c2ef4efb886a0db277cc497084e0d82669c30919a53bde6598cbb0642147c0c24cbd82c6095465e4ef5816e0ffc27d83c89a6b0a3469a4d7980aa12cc09b8d790b0d3bce04f809d01da0bac02081508a670bb429985a89d070ddc7414ef1851e042a10fc21f01653aae0ce84811d560612777c40106593bb621a84fd06da001c1e54eeb870a0c4a774c4eb09b93b9e220844707950aa6036806b042e02c2153c4eb0985091615382f90551090e12282ff04853b9601785c09dc733fc3674ee1870e363a76fc1a703193b760c8817a8b3f0b7c2cf4edb8bfe035a76cc6f70b3d009e05480269daf1a9c36984811bda14926c5c1631b153b560ce81828c73058c1fb825b0c713b4e12a84769da30cbc6c74da180823682767c3610cf23b362f380889d97338c0b8462582c218940b84ec988460eda763c03906c132e665c83589d8b339c761ccd708ed3b0602180a08d5f0fc43574ebf808a10dc1b64ebd807e0de41b54669871e19a46aa4ebb8d8e1a1a6d2c2591b493ae61cd83289d6f069c0154eb587c60ee2759c19903053ac60d381789d5f08dc0b84ead82d211c274ace950449346e68d81829d57171c35e45bb861216ea727c1911c9d3aa624d84709d4f379419145218a7e1482752c66f1b1d3a8e316816e8adb1b9c2b64ea1806a170274fc0e902a13a760b384709d3705942344e9988420ee2737c30b1cdd3a5e12a8cd89b9700bc6e54dab805e36aa74accf5076d3a4e0b78e918c4e32cc0c24e8f8d4e120265eccbd03093a361ae86698cd219e2745c5db0ce13a260d3818a9d0f127c01f837f06d53a1624d84d89d07127c1b54e818592079273fc2ef02a539f6011828b021510e627e843901720f2a73dc0a1013639e610880b29cef33fc1dc4dbf83d236fa73ac3ed064539ce6cd84769ce30cbc1954e6f87e2378a2f1c5e30d0139b6098812c9cd7091c0c64e698bc23342733c2570309399612d81849cc708340bc4e61887202e47124e5f86020c0c1204e5d842a079272dc259044d39660a880a09caf0b0c10683049a5b12840fc8d2c9cab14fc2404e5384ae11da728c53f0a0d393e114817a9c9b095c70fc1850322387a725c6d70c69387e70f817a9c93138c23f4dc599763712705c3f11c15391e1f683209c8b06a40c54cf399e6167a721cdbd0d7d3906278821d043205e271fc3f11c2538f61f1832a9c770dc418b4e3987c60c8a71bc341062938d61e783ca998f331c0b74df386e237ca36fc38f0dbd38ce27e800b04dd371e1e283e31b8d09be18b8441079509b613782fb04d91b7e36f8d8e9c63147c2404e2f87be0c52716c19d030938ae12d825712ed06e60dc85529c530f6c1e54e2787be0c5a712c4fd0799388e1488128836306c4710c25d0319387e11484768d5b0d7433d86ac9c3b0cbc1874e1b86c234a41db4e198cde0c8270bc4a11a8d06b60f981ad0315385609d81269c270f541da4e1199ae0892707c2591bf538361e783b69c17096c06f457d867a0c522bdc57d08d615ea704c19702dd333e66783608dc71b8c36c46558c421952703c33b065538161b88e03879e0c5a700c315088e0c4a6ffc41907711976328865c9bfb08c40b94dfb846211da6fcc32f1bef0f3c18a44798a4a11e40c24df5864237661978dd9062937ce20c835e85b7149429085ab05b6352e6a5859e9be302a40144def86660c826f6c247032206320bbc1a702ed37ae29f85089bd31b8c2344de786260c5c19783cf0642379668683b49bc703ec6f0c0db0bfe344a6efc5c11bbb192c23b4ddb829202626ecc3cf0769375e0c7818b029a375613f826a85430a7c1504239847206940bd4dd388ee03041da4dd1846611da150c2a10609373e0f981a3031537361c183169b97029402d4dc9871e33026e3c3151b8b0cbc1904dc3843a13c26e0c19f02dd36fe123818e9b7b0f8c6ddc387065936e667f862c9b6f07ec0c54da9845e36a26dac3d5046636ce1da8cf508ed36c627a858d0afd36be0f48dad89c613726d5c0a519a2178402d4da988ee369e67281729b4b1aac6c2c6d30a49354e25086c49a9b0af40f24d4b8b9a1bf26a0c2591b2d340e32085c499b714fc1ea85088ddb0c2c00246e582ce35c2371ccff07691b7e1ae86d5865e1b361b883128d97354c55b46c799760c82362c1671a8d17ee23b85fb01b51b0e1b9835c8d83166c29046bf88460ee234ec38f0645139e27386c50d391ade16b8d4a8d4b059466d45eb82b617aa34cc1631a0519de0208d408207104c08146658b5a36122a4c5af0a9104de0ac8136826b056409a413982b204e22cec5ab0b39167e2d5859e8a8f)) (q (ReplayFast.packedGroup 6 0x112c60b8777147a39f429f82c30e6a1e5c05e874c88cf059403b8f2f02ee02340c781f1011230541ca8c0f0942306c6a2805b062e11241f083db182e30442c184210fa9016e03b8f2f02ee02340c781f1073605944d88f27034e232404486790352068c0c8800106e20e0c227844d126e1d3c05281c700b50ba61928e0083e30cb426e84df094214ca046cf2f03f20232044c15f1e4e3cbc03b849b08e219e40b281a7119206a460981a3032205dc42588490002119c1c383950736303c4d880b103e224dc05287190112005c0f482030baa17640c784db1a4e19ec35d853105da021c6aa83610902306426382dd08ae0e9c2a185410556198a0f8cf2702ee076c1c284c282ef3cbc7938177034606a427881651e4e3cbc0bb81a7119201dc33c84e3032206a4609847f0d76176400b80a30cfe07c419682e9126e02944d881fb1de61e12174c1db070a01bc109c44b062d07c605180771e4e05941c3839b1e5226c418b80a5126e112c0ed806e82ef3cbc0c58213011f3cbc0c5818d05d23c9c795866b02f501de7938f2f011e01dc0bb81f71d1105de0bb8f27011e3cbc0d387bf1d6206320bbcf271e5e023c03b8f3702ee07c474441779e4e3cbc04781a700ee05dc0fb818a82ef3c9c797808f034e01dc182817703ca02a438980249e6f3c9c79787bf011d023679784c70312023279ac4a51a653ca6000816508ce0dc41bb8f289d633c9c263817902f6074c335c27d0609131e7978f27013f068c0d28304811f05944648f2f00ee3034793878503f6373c0c58e450322069460983331d621aec23f848109c6023c60a849b09ba136c1c382ed1b1e131c182408f82ca3c9c797807703f63914609878502be129c04784710bbe0bb42988c190b5214fc3628c16811f05946068f271e5e01dc0fd8e4518260ccc0af800108ce12842518c1b181e023c1c38d8f0cd619ec79a8ef906c2003459684211e29023e0b284a3181e128460d8c0d1e4e3cbc03b81fb1c8a304c199818b03221e1426f809f0146005c2ea85d10cf63cd433380a1011e0c8279ac00102ca119c020803b165a24dc213837306bd023e176807702ca30340af808f001a03a4560815107de3c5605c8c10813f1e1417681fb013a027c020815104ca16a2758cf2702ca3034797807703f639146098333031606443c2800108ce19bc2ec867f1e2a363c19080170086010401d83870146303c5968937013e3ac460a8dc306e613741af84a1084e306a758c2eb02be059424d8d6908e214c42d48c1909fa0fb4608471189460e641b540779e5e3c9c03b86ff834e3ac4744818d02f619a60fc871080ef3c9c37f81651362303479788c900ee05e40be81a30352304c19980b10cd2303c796c4a31caf00fc3c5c3791c3519a6114816508ce0e3c3348d8f06e2199c03783170bda04c41e780cd147901de0b289b11e4e07440588165119205947978f2703ae074472b830503f23b7c560818f048e0bac131807718320e1c796878a9e67174400b4f2d82ca3cb278dc3ef0769395e7938f2f034a395c0bd46ff9e4e3cbc37f817b1e56395c6e78f2f060a07e40c54e579e5e1c1e13e818c8dff059460689b1126e3c9c79787591cae1bfc19788c9014a00042338191034606940d48017182617542ec85d10cf61aec333847f1b1e1b7c2718387181e128c26e81f90e0d395e6e780aa8eb3069c7588e891b9e05ec0fc87591cad3c3e0c880169dbf09840c7478b87ee3c6a3afc18d05d21c4613e8e568dff3cbc79381650dfe23240d380288dff3cbc7938165001e02943888333182606a47878ef10dfd1d66385871385020632385c0af00491c1e0c4808d06091c16179815282ef05dc13e8ede8dff029437f871100221c1a03bc0770ebe1d64382407780ee1c2c041871280ef01dc3ac878a9e6306a4141818c9e5f05940b18bcc9e230bb42d44ee389b2138410984f09c370c5c21f836c8eb301ec03c87588fbf160c28547bb8842386a3c0c421076d1c760be828502f112be7718dea811b02341c383011e4e05940b18bcd0f7e232478889b10fbe305425781c70596075c49b80ab014a1c743c0818d000206440d4805b09e212b438c478182ca3c9c0b18bcd0f7e23241978329181a0ccc60981a91e5512be0b28f2702c62f343df88c9011a0e1c3dd8c130f0205947938163179a1efc78887df182a3cbc16282c70f76304c180874f1e56064425780a30e130e0c03744af82ca232400b85d90d7611fc0588709095e1c723a7c165182a26c44648937015602943a78709095e13c438c4f2f82fa3c9a3efc7df011a059478889b109363c9c0b18bcd03b21eec3df8387098213142718f2f181a0e3c1bb8c0e9e5f05940b18bcd18262324194818d065e064423f86bb070a176449b80a5002d3c460b281630f0a2f323dfc1a71e551e160fd818e8e9f1e143a780510e3902360b28163179a06340b28f270cf21efc788893703ae0232788c1651e4e058c5e681a7119206440f481fb13620294044408d8cf20594793817d058a023451e4679865e38021aec447062902360b28f2702c62f340d388c903220004233818f03d207ec4d880890146029449b806f00d20dc4003803f181e0d7433c85d30bce0064046813f1e213cb607d8a3c9e5705e4161817a898f3c9c0ec800102ca119c335867b0fbe1304263849f06e2) (ReplayFast.packedGroup 6 0x28f271cc3871c7118c67ff81990c62338c80f504d865e00aa825c0b91639412605c8a42930f00bc4c35047947a411611b8c1698eb08dc63a4f558062058411b8f54a0872b7405a8b46a0832b0405a8b2ca07f073469845bd82ca0c1c2de4d0d9faa343478d503d8bda1912731c0351cc540ee1198cec99cb33941125039816a284281bc3d51e3540d60e68dfca06708c47d35031846208bc524502f87aa33b2816cbd7039a24c2675ced319d63ffa815c5e7010d40a629f83f704b23652813c64b044940960cb8e919d22407a811c6371961408621d836ea03f08bc0b8501d845e406e12a9019832e405e7488170a02b00d46645013845e291a808cb3d09262cda6b2c4931ac9403e29e84809d430c1c750500d845e3e9a805c2b5026d3ffe0cc8ffea013063c13f818aa00f086c0e24e0b9a3a382a054c3071e5101a60548068a00b069c6db5003816a284a800c1911ccd3ffe12a81849413282405a8a1e9ffb19c43478f909ff33fe45874a1d943a02d45034ff187de3fc47ea4ffb81f2032a7fcc0b5154107160c5818f04fe07127fbc1991d5d3fd63378ed1879e3b441884ff384ca06327f8cd0d07713fbe1178ec49fc308dc1ea8fe09fdb1ddc0654feb8466032a7f4c64d0dd1398e0028e630d1e0eda7f3c19f1f3f3dcc7cf4fe59b723aba7f1c0fb046e0f540cf8fe181961ddc7574fdf8c5e3aba7cdc3ef060e3e6a70ec3711c393f7605480271ed200a27ecc0071fb13f6e1f783229fb302a466a809b1faf0bbc0a84d179d7a0de41c38d171ea116f62de8f1a9fab0fbc1904fd3842e07827e8c03913113f3e1fe832a9f9b0b0c0f04fcb8512155a7e4c9ef13693f1e18082c5058602c40344fc5936a18a624a89ba897305cc25c86b10c513f0e7298fc199ea0ed2222c44500d93efe6b38d969f7b19c41904fbb84c607e40c74dd5831e37540c54fb9836606327dac2e11f693ede29f8da49f6b0b8c0c74fb385de05524b6c2110161258e4b1896d045e272a761c17103bb3b0c31541d583ba07541824fb18d6a14227d7c62f0c9a39aa4b1c231046e258a7d6c2311cd53eae211835e9f530a4466f4fa78c5a192c735c171032239ac23b4fa5836600aa7d1c28d0aad3e861f68de89f3f18b40b84f9d887e111c1b64f9783323e5a7cdcf990d1e1afa7ccc039000927964f28dea9f2f096c0c28e4b1b2d3e561188e5286d70e541b7844106d53e4e07c80189a2f106468b4f9186460e1c6ff836e9f1f338c3228cde867f0cfc1954f8d9a7e036a7c5c68106bd3b4e1188ed29d9711dc0cb8ecb0c893e2611881709f0f27942854f3d9ee21aca4f7c49713810d3e1a6834f1e79279635a862a93bf279424b849313bd27964f2849513dd3e1621084970e693e0e29e85389f03091c2cd853a9eff135c29d4f7d87de33de14c842519ed3a5614c84251d293dee220836e9ef3270424989ba9eef1a3c04746df806e1b7a762c1651d8936960b28da49bd30c2c6f4420b82ba082a345c1650d15372601b8dc899c305846704e15807a385235bc4550d6d3dd60b28f289ee705842e045eb8b5e17aa7b8c3071e09074613f81d08ef3059c3bc4465805e1192793c4a11a6535e615b8d789b330c1c6cc4549882e15220e0c49f1e4d06fe0e08303037d057e20b815e996b02dc65a484b807e212a774c49b1dd13bee2528efa9df300e477c4eed894a3bb2692c4f91a493cde1758f369edf0bcc2d44f6d851e041a77bcef709013dae7238de587da37927b4c28b020d3d9e1bb8d7a891713ac2454f6587aa1cd27b1c3f7064113a6132818e8407080c2744f6186060c0411e454984f615227afc401065514a629484709ebb1bcc2c44f5b89fa11c27acc49b1aed3d5e67581849eab33b42f685b28b8708c42e183b49ea71a842854f51807e0db276bc53f1dad3d3e1f68de69e9b135c2bd4f4b893a13ac23887970ade12fa32bc6570de91e5e24d84eb09b5139e1cc87968417082c1d684e69e93127c01f837f06d93d1e0db81789e8b15342444001800216ea2b8c57108e1167e230859e9e733ce42a94f4387da384a7a0cf050ce2363a79fc4411b613cf62de83b6900b05640ae81570fda007c4024f3b8c1a046279cce170b513cde07681509e5f085c0594f29806a0012793c37706d93c160b180049d6309943c244ab82c234c411b84690956142a106c2cb041a077a69dc1e7084a34ea2c5c49d09ea162c2bf4e8983b60e142618f050989398e68985f319ae03346aac115044933f619e832a86c31a041b0477983a61de265cc46b0a260a2428c484b86f20da23eac4fd1dcd1efe1fd832c8f2f128c1b747778be618aa3a7c4490e9b113418b4735861633f232ac2d5053a19540a2471986761232389c1cd02dd1c1e1f782551b6919ae19785bf8322123a2a3c54d0a2900060008003092e32e216fc46105be05122a1c2b90b0915062df82268a670a1438344c788d60b0c16384c488cf076c0be41e7884a0ee20f1c48b0512143c12041d383c60c040f341d184fa05ea0c4c20b075a13a20bbc27f041e06240e1415f84f6151a047c425076d02360ec81d3060902260e881d70609016e797805b03163c9c731808e80ef010c1cb836a80b701dc797808d031e05dc23384db05da131c0b281f10112305479381a9182606940af805b08e214c460c85a906260c5c362856f0aaa))) (q (q (ReplayFast.packedGroup 6 0x59c5bc846f08da0ed42e187c50d1e16043268cdf0522459e2b0857f17b94596237800b22c70f6c137516182d22f340b38b7917b208c4237800b1f520f245e9824314620f543c8477d85322f723bdc169001611bc1e48bd3062e059c5bc8d451b9a0e0449881d317ae07343bf877b07621df27d4ce0102d22f340b38b7917b208c4005800908da0c346a2844b07b63e741218bd317a21e4c2119161163a19147d4812ca2c30f3c0b4816716f22f645e6823108da338c35081730a16071c2c084c517ae12cc121878ea2bf059c121515d86f20c4a8adc169001945660e68172a2af00bc4d8514ba296241a484c965005e24228aac02f124d454e0228b0ca0db11dc117896082c305848364ccf806e333a8a8c3070b813e661848f988d170c2c345420b8b62082a7a0c3071e8142160b48d3296b305a46bb46eda10a2d620b1c1630dd9453e0b48d5e9fa300dc7e8507b808a41ea810c045204112ae36784aaa29b00bc4de5149a2923b0a8a5c02f12c145261178a3ea28f00d44dc5145845e29121b5c03f06d5088e0be822302f1450e0b38d76a28313d424e8eac9997085416581e482cb0594665513f806a268a89ec38706cd047e0b2811ea27705a489cc4a51a8d44de69f86870771377e0b28dde9fd308947f4856aa26b05a46b64f7b80863dea2a3c4f30a8d44ce2758488a2630fb45cc512f81f203d2896c66d0ce2335c895c5c71c993f061f68fc0a2530fbc894835506ae3c1a894c16519820d44345507b894a41ea810c4a52041152e2d7854aa227444c5c651278a32144c114853d08ee359e6b385249f833f041da86870d1e32cc32690a31ca54496327829c95df2d5405a8aeea247095470f5121a146089a88fc159223d428e11482212145447e0ad80c69f830fb47e08ce8a23b2cbc05a8ac2a23705ec0be81a50111446613181f7031d445e0198938a22b055c0ad80d6a2271bfc46545698b5616b42b45111865e3f52887c3ed0769443601c84230d15442e2518d76a21313cc2a68512a12f335c3738225212e15aa883c4931845441614c8d04a2071e144b05101884630d287fcc29092e307287ec3ed03cd1116019892083b73d241bf81db088943ee10d80b09d8f342c1da4e4388461a3c3408e431d8d43e624b8ad0a1ef13ac24650f5a12a3742111c2290322088a879cacf016a2cea878c23d0512144a134c27f04d143be24b8a4c8bd717ac00c41bd843606f2876c25907e236ca875c00b1c2d43a680384eb214934e669c8d04a1cf00bc48950e5959202d459a5067a0ce2b2a871c0fb01b533d614c808f19ea33a2580cb01016a2daa594cb29016a2af2784cf090769438681e8476a1bf40f40654bc1975e125c5e050dd807200d44ed50db9856125c61f50d99a3e31322a0c1650a81435e14c8c4ca1ab0a2c08450cd82ca43326c1c00b1b052fc62118bf0a1a708cc74a4fcd842e3f32868c191203d3fb67f68170a19f099405d509b84b2426a0eec1dd203d43367d786b2a19700d40a090c51a25432661a84f51861047e2128299006a050408f8d12a18f16ac6a54a0b944202d450550c58bfe037a861c4472183112c1544885910a02d444350bf956202d458e50bd8a76134c19650bb806e268a85ccb0d216f02d454f50b589e6153428b50b382760aa2858c32f1e4142be2a68534a15b109c1af50ab81d606321e0c3c108e142a672281a90ebf05ec3af81788fbf08cc3ef50a39dba0612319c1650c66428a853c037136d42961cd81fb03e21e12851c2551d8a393c0c250a18a32144c84fc2890aa940560b1901486d7128c1b5509d892a30d284dca9b04aa2ca284bc581212d426614c8b9a9eb712947ad509784521462665c25519952eb61198baca12b19143508deaa12710046cf509181722b1a847c199203d42365e980b71561377e12a8ddea1170aec120454184aa150283ec2331d892d6683e8b58a11303ec06550878072303a842c039185d420e0cf901ea01b05842e0900ca103067c316901ea0ff0e6c4d1507d80722cda83dc43b06d941e631b8184a0ef125452050079b3e0e6c0fd87851b6e41dc8038ef2a0ef367c1cd81fb0f0a36dc77980210651047e307811e8dc70fc412c86e31b2d41d667f86d8a0e714fc1f88da49e6f001c6cf81fb0f0a0e6c79b80a0a0e30a64614506f82aa04a2836c1cd1b553dee03b83971ef541ae19980fb033a00627d5c0391f552a865d080b7154141a61ea83b698d72b7405b8c6a86c300e41c780a906c10a0e1418556a0a30b940a84cc78332331a546d051017202dc5464a5394a602dc4ff4ad995b202d45a14ccf871e333c34e435387de0d4a7edcfdb017202dc5434fdb962a02d45534353860e11a43378cff1fb60ee41a98cc89cc705947315067816a2cda832c9fd016e290a831cad11a4a2b3a830cac5016a2cc2801d00313f940e681c89faa0bf2b3405b8c3a88fb16c42d7847ca0bb043405d505b86a20ee282cc5ad0b5e141a5abcc8b01722d5a539ca1b017229ca57dcafb017202dc54a4afb96be02d457d454982b2056c06241018a9218240804a2d817228b257ecafd017202dc54b5057987202e459b41138226089282accff1f4d195e32b829ca09341245094cbf860e32fc7ea4d93845e29025b0cd931ec52bf657e80b516c1413607c904ca0a70734565505195ae02d45a0504fa07e) (ReplayFast.packedGroup 6 0x3f3403651bf82ce0f8412151bd80aa25027b0c1671ec146ee0a480f0a373002c23851b79962347406f4dd38c8e1a1c6e94dd987da191c3258cbb19fe37628dac33b1c01327664e8231176546ce0d581af060943662ca8518a13b13dc1ef826e9a5f13f46974fb98842334a68fcd1f213a43627bdc4a51ef53e960c186498c920c8a797c377062d03867dc8fa501c23602273c04309cd019e0338f2e891b05e418984bd091946c621185baa35f0a0408551ad867a3f3a8d5c49d210946a68c28012a34f17043258e5a9e3b129478e8435000e0dba8d2c4fd0789468e7068310876737e41d951a186ee127c25f519f81f6344c2f980c4a33b124c234519b87de33027c5c4211f151c460218710a3330fc48bd519787de45ea768ced1076d37666ec8e46a32b18bc359519380b21784668519189f214e28c7c2311d85463665986aa8d8700cc24a86c2a31700c47de518987de3ff28c3c0310b8146162e885b29aa3065c6a88184a307065c0b851818b8218da8bdc30b22f545fe67d8ce6a0471704811517d99761aaa8bdd16d077145e6682860d19a145de1178cec9bbb17046ee46c78d8e191a870c307071e438418e41dd845e07727dec3071f7945d61f18dc8a2e70ddc1895171832e3e7a8b5d16b19bd45be19d8314a2db0014347516b8b82192a7dec0051f793e2e0028f8a891314dc264848899bb0dcc66e515189f241e2755c53f1d5544de6c790e1800a19c286fc4fd20f1432e24d8e9ca0f3127474e405f8b8218b202dc05b00bd3b9602d8ee49a7b016c69e431f80b60c7a7d0c05b1f413cf602d8f3c9f0b016c7c246af80b61aba7cdc05b21950d8602d8360998f016c663435380b60d4a794c05b1e51331602d8cc49d43016c75040a980b602a265fc05b197d3e6602d91509ecb016c7cc4f1f80b63e6a77ec05b1ec90d3e02d834e9993016c6644dc980b6372239ac05b0e69334e02d8cd29bd3016c6f445bb80b616ea737c05b1cdd1ab602d86ac9bc3016c6f04de380b6378a2dac05b0b6916ce02d85b299a3016c6684d1380b6344a359c05b0d65339e02d8ce68d53016c3544cb780b632da234c05b08d11aae02d86aa800b016c00245b980b616e2660c05b198116de02d85b699bb016c66e4dab80b636aa2e0c05b0b81000602d8497000139a610a81c29c3f05ec0be81a31e3d0bbe3fd818f05de0c12402c5ed21111ff677e83208d731ad435c47fb831a083c0c747f9843602ca3f6cf5909e11ca617c823c88530bac079814e868f0d1c330869708510e4e18d83928dc300fc00645f18e520032134c347085104f63ae800c8193108c08c4065858a08f202bce69106e015c1e7806501c60c5418b832f089e2012032c13d10a639a441b8057079e056c0ac831700ca03b422787f9076211043fd406582b605640ab844f0fe9015e734883702b605640ab805701d203843fe844b0fe9017e772907880af015c421824704d2212202bc15b02b2091c4248057045211dc064883480af017c0b3882f02b205740be81c7001a00b441a911f00ae17842f8405f909239a441b824700be09741308065108609a686f883480cb069c031c08902f1017e734883702b205740ab8247108e019407080e3106a437c4218167001a088c02f80630fd9019670f88471cd220dc0ad815902ae091c134883521be210c0b3822300ca017c37087f484d3056c0ae81570fd2009417582689c3f39a441b824704ca21244238e1f10693a0610a8e809c3f437c421911f0bde17d4659864b1c3d437e11790e1223d3cee79d86888193192c2fa80c89cd304f44298247106a44542fc85ff0bda19b488f83cf062a0cbc19e8fd5109904f61238849226e437c09e8837106a08bc4218d6302f6211c0c891150bfe18d40c2413da1be44dc424805b02b2057405b8835045e210c0b3800d02fa00b40e3813d1abe0114417884f00ae0c24734413da1be212441a822f108602dc0b3800d226e08cc42d817d02f6056c0ac815d02ae45ac09e87ed003a1fd209ec2c900c604f28b5c0b701da170a86fc24721be212289bc849048e08a486fc83502b6056487080c4a1a70f748b04d6b850235aa785c2dd028935560ce83330c71352613e8d489a7b0c2c2e04d3187aa08cc86f8dd09a370f547858cec8de30f547578d3119da03342858205056e073c378866488f31b4c6598cbb07da095c23c8e4697ef0f548694bf183f23b7a595c1971a3605c2592cd55076d2c4e5928b1b162a10845894b259a7a109c2128bae96472c8c5fb8b25084e2faa591cb2b084a10845914b2b97e22caa328d13701bd0a6e328829aa2d3054404c5167855a09dc32d516587a617328b0c4f707953ea623b864719763d8a708c4f5214136c608580ee9a8713ac3bdc449097d170e27b83df07910c7e199831e85cb170c6a182e489b3138c26c42e585ca170e1f085c285cb0c5c6d884470ef50a9612282a505ca049a6d8c3710b8605a45e6816716f211bc005844f088e3b9c2268519045236c45e8837b06fa2f5c49881d3039a05cc3bf87870c563ea47084db188de170c2898519051205a45e983e302ce36c47d5c2bb047936c60b485c3001600242368db1025a2f7458e84970d7e34a47d545c382d22f648b28bd30b860f545184fa9852211bc0b4846d0b02459a2e1c16922c23ea418b8441179a45945e983e317b2)) (q (ReplayFast.packedGroup 6 0x1aa0a8c28901aa05441f0903082a311b41448449088e035413c84c5087e00247ce83cf08de28f46078237182e0f746088f85183615fc15e846d051210fc237844900123e7460780d5046e305c1ee8c11079e01447c28c1b0afe15dc1738515088e131425f821908960b94182828d051e153c0a88c1303321cfa144c0d504f20a248189046853f08dc51e428980a211bc86c4279a026305206ac05104f211bc14480d50e9a1462144c27908de002c137805104f21e440348c3907aa291a13cc051001211b42238449089610fc3c78743037a01943b984c500da46f20dec7930e861e74237800b001211b43c6857f23890356237800b1892035461d8ee704f20f2c22581bc84f3305c028842d085e09146288b3905321e320dec0510e86002c004846d089210fc262879300ca1e3409691c081ab3124028846f001211b40348f9d088e1124225843f186213143a18793084201942bf8c5080cb11bc23682bd01aa15dc173806482a311b411b80bd01861cb4223843f098a1ce40248b22827b04f4117823718dd04f653d823114a904e609c822f18e904e652b8231150103f652d823115050196151810d00c903560058009054901a61c0831680cb01443c7879d0572156414f8d790cca1dcc3798b230c36012409b405188de11b40b391bf21e2457c28982891f9a1dd47e6844100ca01a406a815100a215843a480fd053204cc51e40fd9f9a110403280690012002c3bf812d0e820e040248167039101460a880651f9a11043a0877f00d2035409c81bd00920024005812d08de3b9c0b387ab0e8a0144387813d01fa0dec0e4cb13161904f63d5800b001211b421384250266044409e870501260dbc533415180ca3f34220877f00d20024005812d167a05443a080d5056e457c28085850dea002400580651f9a11043bf812d00d22cf42d6822902ce0b944318c1b17360a540e48614837b0024005812d0eaa1f6c3da81150ac22cf209cc0d500ca3f34220877f027215742ad87aa82731d0406a82b70b5a01a4004800b00ca3f34220877f025a11bc77390f1237e457c28982890a0216542c286eb0dea1bdc59e813902a31d140998a4c827311bc289816908da059c16b82e510c6306c5cd8c3f0392073409c8da3189a1d240ca84c100a21db438b8483037904e616b846f08aa04542ce874704ae0ec489340d58012002c0328fcd08821dfc09690f10ea21ec43eb811501aa1f942b28b3c81ab43c48df87cb1f9a11043eb8009001601943bf812d08de3b9c3d88751022a2ccc1d887d322be144c14481670a5a1ca42d440698012002c0328fcd08821dfc096874108de3b9c87891bf22be144c03487510f961ec43eb82b5022a04dc59980d50c26106c1d885650c3e1f4c3f2852d080e16a47b780cf059e050c3b2406980ca3f34220877f237e04e403487a70f8a04542b080d48273002c0328fcd08821dfc2378ee70e8a1d242b080d5128e0df48808c3e81ab002400580651f9a11043bf91c280d31d0415b8fcd088211bc87891bf22be144c144816707ae01a411e82f9027215842ae87610fb60b5408785a9026e14b429786130f9e1e8c30f845b01aa050a09cc16708de43c48df915f0a260a241eb8069047a0be43a082b700ca3f34220877f0f561d742ad845702221ed409b85a90c261474296852f0d1a1ea43d083b101aa102c1fc40fd96621084599406987ae1d0415b8009001601947e684410efe04b42378ee721e246fc8af8513051214042ca816902ce3d8411e82f902a6054406783ad01fa0df403481bb04f218146908137027216242a14279873e158439882790ed9162608a82990e6202fc51e439f801600243d585f10ed20e7c08140fd856e002c0b4800902ce1a4c30b861b01fa181c379800f0b1206ec25387ad1a6e17c43b48279817e104c13c80fe8d27002c0048137027234dc2a1c0bf0be103f615b800b0012185c30d86070de6162425387ad1a6e17c405f841301f90eb6004800b00ca3f34220877f025a059c23790f1237e457c2898289047a0be40a881530e820adc28085950216039403483ad026e1eb430d84a71eb90eb60b3846f21e246fc8af8513051208f417c8f6107ae1d0415b85ad0012002c0328fcd08821dfc0968ee71a6e1eac3d4855b084e109420587b5075a25421ebc741056e002400580651f9a11043bf812d08de43c48df915f0a260a24280859502ce150c37786f30d26186c09b8139017e08f417c83d70f561cc4087810b0ec2054c4a38069801201a21ebc00b0012045408885f1027a3db407287a90762102c1eb47419f9a110403290f10b2a1e1c79f87408eff002c004877e9e7f43c47e6846f237e457c289828908da059c3bacfab1e7d1d0600580090e821dd43bfc2bb05491d063bf87410016002414891c5822a15848e1c12d16791eb60b38b13123d18566d1819504923b0a032c46f21e246fc8af85130512059c03243ad801211b420c836f0732133405781530f5a1c3c3ae83ad00a218528e0c115167143c62268fcda37e0c5a589c921039a2cda2cac16722be3f3422684510b2a2c4a7e6c2c3237e11bc0b390f0964711b40b381d3097e08640ef473980160024398873905721624379861b026e043408a82a30be12c4e7e681d2873f15640b481670ac22c4c59181970ed10d1e229839f068d3f36004816700d6) (ReplayFast.packedGroup 6 0x174c8588314812311dc81e908880c3062c1a08d6101c200a48ad809100c202ba207c3851ac110361ea83b70d0a33fc67184aa87f305f40bc8229032242246fc8f2087bb36646cd8e5a87af00d40a083ef1a75025604a896c875b35147a442bd841e06ec17d81fc843f14fc74786aa83e30e6c15e821f03e10eae24b84270b7501ee03d81828753086c05543a584ae38b21d0c5a309423b8a1cfc53f1ca21ae4240439386ee1c421a3c0f900290ce6263817c866f1fe404c43018332095c80b42f184ae3aaa16ac03d12750b3624b8c50847f0c04181823e85830dd483d42ab8a120a3635086a884d30fec1ff8ae280f701ec00b4211861600c4689420d8b46128426d4209894a0a22103c33d0407100c20480b7085a13f471440af842202ba0c4c2f10b51051e1178233162d05161ed8316828712fc10684c2826f00e4018893a826b00e4213849719a504560cb810384ae3a4205eca17151e2c445a78b3f0c622c82053ccf90e3201be146855280a70cf4700401f806e334a00ec2cd05960b1c40382c1102a0bfc155801f102e040c0378823014e11242cb84430aae2084412847500a6007440d40a78886029c23982cb058e2084029c2cb058e007c40b806f10460eac08182cd100e0b0440a82ff05560c0422684491032207420780531052135c40982030d92186c32c8d7f067202f4087c00f0215029e23982cb058e007c40b806f1046040c166880705822054155881b08862084224801d903a103c1d58159022a114c2e684630d92187410481891afe04dc40787f1017a012400e87f880df040c16582c7003e205c166880702b20b0440a82ff0602029c4128415026a20a426784cd1026206c1d08449028613c4239806f103e110c4108453021e118c405861d1afe02f4072810680df0e8418d84590d36197c33a8683066e0e4c007807100f601ba0a1c4bb061d01be6c487f080a70e940ac81150aca0d1c22a81471036118c038861d0b9e01bc09b880b00a6024c3f8413585960b04163881505ae007c40b80a7104a105408182cd100e05642268443103220841d2856508aa352a053c2cb058e1dcc0538829028611c4265881b028a165c09a414588ba0b2c16082c7102a0b5c16688070a3a168422186fb089a208434b8819022a1594134414385960b1c3b980a71052007c40b82cd100e056416088150a1a04d428e852b103e1134221840d103220841d286b6826b0bfc2a94103858e0b2c3b985b10b5616bc4118829014e2092058c56f0ae1029e17c85930b521324294406f85aa051200fc2cd05960b1c40382c1102a0bfc1558301089a164c22484431032208408a81350c2e186469086070b96007c0a18807103a200403780b3016200ec036406f801e0084081880e803f201c40c801f102a208408a881d02b201bc3f880530752029c4008905121e20b420986610836107c486890b09463afa053c10b001e008c0538207101d007e05e810b1cfa003c00f880f0fe2014c1d48207014d04d609b813500a602f43f88143803e042a087c815021e16bc0ac82ab103a104433084631a42173c09a80bd102a0b5408782ff0286033c0834147874a198469081370092014c05787f0817b02f440080bf103902f606180bd100501e60ab83a300f2117c0a3439388b20e4a1bdc52d1e710b9e5c68c23039a24e216fc2bb05c60c1215ec39b1de6367a15cc1f1031d0ade3af818a856b13ac74242a59a8a0702151c46d001909e6683843f10950866183917d1c8d07860188986837b15b467341518dfa188416f40d58332222a035c3710d5901961848cc880a310a40a94009801201ac0b3806507c21d3423780510a320024035816700cb2e2c5cb8233144d00260048055889e084a004c74f01aa01443ce806b08de059c00485190f222e5c513858307aa2e6c7198b9080131d3c028843f037a01442258743088e10fc3ce846d0012129c03284c4801301442258743088e1e3c035800902ce05443b9806d0966015449641518012059c0e982bd04f101ae3a782e5054601ac0a884a700a211bc0b3879d03c21e3c220844f088e06f428c879105220864281879907060c5469a81d30ece1dcc0cc8197039a24fc71b886a84330894322838319c645644a141e180a20a8c3ce8151094e059c25684b30f2a1dcc10c81e105920af46a281bc85470a8c035805108de0a3c81842a3854601ac1178151094e113415b82b5120d0a8e035822f001211b4151844d08860db452042a380d608bc028846f001211b45208f9d0a3240c2035c00908da01ac15282a3089a0ae2152c2e700d6002423682a50573110c1b68c0e854b01443c78151094e059c3ce84ad09661e54152877280d70544253805100d60b9c3c782b906e61dcc49b84b3056e1e72173c05108de002c773844d088e304428c8791182e0b3e1ea8a3c8573059c25381d300a21e3c15b879d095a1e54152c21903c20b2415e8d450f1a1d0c3ce846f001600242368793025a15fc08a8561169501ae0a882a500d624dc15ac4a7039a0dcc3bc406b854a0544253846f001211b40b382b7147a0ad411b83cf087e112c036806b042e078415e857f182e0f7460d8f8518210ade004816708a201b403582cb1fa50ad618b82a580a211bc2268447147a146482242a3947a08dc028846f182e0a3e1f08518851310c41b642799fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x214c137846f09fa353c01d8d6d10c620ec1d5884e80cf373402bc01b07b6214a01dc01b10a600b4018800d017220ea00dc15b00ae20dc00d81570076213406c85ff0cda3f541978d3f0d0e37dc78d4057803600ec426884900ae059c421883502b605641178121018a0f3c2f78dc50629015e01d884d0036019c05a8de7106a20ec043884f06f220bc018805680cf0034016883500af00ec426801b06163ef4689832f0be614a2010c4971f71006e01d884d07de0fb441b885f00363fcc0c88835004215744214021803600ec42683ed10be0fbc41b8ff3106a0644132815b02ba42a40d38855105621241998013023617542eb8229046618342f9817d10b614a488f84f31cfa0f3c072831700ce1faa00dce01108e0cbc00d824700ae038c415401b8076213442383ed10be0fbc41b83e30616006c1a08855004206440cc852f108617cc2fa816702f6192c1148d13005a003442480b5044a20ec14c8d2510c500861978835007621341f788370aba210c2a1815b02b205742a480c704520f3c0bd83171cfa008422787e68a87059c01d884d061617bc2f98cbb1966363c2a1882f0a9e344a2aec15b02b215740b887770189157611788488a9f00b4018800d016a20ea2a1c03b109a060c0f4838719aa20c41c78f2d109d14be41a885502b605640c88199108605ec11480c4803720ac197884702b60574071801b0baa0052071c15d1aa2210c07181910a5d038e0ad815d01c6061200dc60d065e211c00d882b0322065c421852f82f608a441a811b82b605742a480150193174c2f7401b90560cbc01d884d0616056c0ae801b0ba617443338d8f070e046c42180c9109e14bc01685b4819300ec42683ef106e0f8c0ac8157071e20c46c6883b00720322297c62706163a0c42c8713105e3af424886aa823700ec426832f02b620ac0ae801b0ba2199c6c78387007621341f783ed10be059c2ec85d30616039423584f910c6467442c8e89105e16d4016803100660034741906081cb0f8c01d884d07de20dc1f6885f1092175c2f9815b02b2055c29c88351de2031c2a480f30762088405a811b107500ee0ad8157007620dc072833d105602b42ea85d71a4e17fc06c80d707c6091c04a84cd908e09544244411a01e14e204ac15b02ba055c196818d031e0e1c0f48095011620c404b90d50fd1039618a803b106e38f41e7815b02ae3b1c06c403b807620d442484cd067a3d7c42f85290be617d4315864b0822210c117901f1ca606440728846882300ec41a8849099a0cf429485ed0d0a3d7c42f842910aa02d441d83150dfe0f3c42380e119ea0edc42d88630846104442745299bee447a266c849106a056c0ac815d105614a42eb85f30a92447c114822f079e210c0bd8315062e05f473e844f099914a60ad815d015a004c01d819101ca0846423819d01db46d442a40e5a1560caa056c15b02ba0cbc19d801b10aa06440ce819f0422211a01dc15b02ba00ec0568e0701e603c442a824700ae0bac415832b065e0394423825d04ca21242aa80ed0bae006c0c8819f04230adc42140ed906a335c23b82290be6056c698911f045e216c1e788431c3e146a072c15b02ba067471680e39a32006a056c053015a20ec0048210815b02b4076882b029220c407180e5064f00b4073c00900190396415830b02b6057407385b5105e174c3728013032e210a056c40110be0f8c01d815b02ae1c8c0778247015a35bc41780e5109e00cc0738d5d106103960ab815b00761c8c6ad40ad82ae056c0ac87f5106a20ec22880ad1091021e01c8086815b04846da8cf7079e216c43184f5224d00ee01d80e500a6153c424403b99fa02b44158009007620ea108c82b001a00b401d83e3010e213c6b6883101ce00fc41740e790560c2c0ad815d02ae118c2da83870ba635cc00985290a5e2152043c15902ae108c79d86be80770034016830b02b2055c01d882f010e20c46b6884f084604643078210810f056c0ae815708c616d41c385d3064e0cbc00a403b805a05640ae8157007600fc418884f0846046430585e71b76021a071c30b02b605741728847001a06340168191235102b6424815701c602b42a1840101ce217c8ad800d108e095c3ad454f8a86100442f80e7106a20ac6d88287051605ec0c68843022a211a2a1c54301ed02b60718041007a02b42a1c057235d02b641a80f707c604841e7916f10aa0c5418b844f015904860ad81591e12031a071c0e501c605247038855001235bc0068121015a19dc19340ad82b2057419e8e7d015a20ac0c687ef0a5f0674423452b892e0e3c7dc452982b605740ab8013002a0644197818d03160ca46b580ed012a1fa228ac167001a00b4689450d8b6a34fc06c44d78ba217e2266c0670fcd132e1f68d9506463a9c2828e728993169c1318f24898f233425fc49511a512ee0fb8ede85db07e42ef82ed031d12ce12c8fa8895b14fc1fb825916c1120e6878e391b19090613582f9048111b6248846880d70e3c01b806b062d06ce01b8f9880c306cc0304463805e029481585b488bf04fc1f180f688bb0fec1e683c9887e0f22171c2e31e25115e15d8d488897229c5978333166910a671b84471af5107e19d83fb0655106e28f8508882b45b41da441388460edc01c830b22d91046005913881c308cc84a8e52815f11dc0488647079e) (ReplayFast.packedGroup 6 0xbcc1bd42df850a0b7a153c0410141020e24d82a681030dfc388407f9f1e184a03ec30700fa46dc06f8eff0bfe0204689407d860e01f43388323010601fc811407d8b8e3dc403e8cb0852b063c7bf832c84f316442604119800e0de468381191afa35ec1cb90c08233395c1b2827880f300c465f813307a60c2c8c585fd1a2616cc1d8860f0bba45e408c8059052a01e2398c0070f150da600383751a8a0da2396cdd301b51c661ea87188a1b050401a80fb0a191ca6185916d20d11c8e24a82990b06109c7f447198616398a00ec01d0b311c5e1bc87108e1f461400c46fd8bea422237dc49719911bde7578db91c251bd637a8c6d084e318237ac423084a319a379c53f07e209646b38e0e8c4300c431046ef99fa0412375c30b183d1b761bc907a8d930c2401b900c8ccb095c332468d83321a3235cc22f19ca407a35bc02f1a251a36346901e8d5f0e1c2c246ada32a407a34dcfe520d11a5e24a837305751a4e1ea8de88d1b3dcc31646838072019233bc42320d119d612b81990ccb3d5c6fd465f84ae406232cc309092a1aca32bcb25019918860e68cc48c3f00747a6461d87aa024230dcf651c85186668985f32111185e01b85c08a9310842a44615800e026a309c2310c09182e199819d0d4e3bda304c00701e5181e1758e9e8b0f248449b8299128d15862b086570b0d18160cf81708bfb0c1c89b45ef861641ca2b2c5ef0ac91036185840c848309f412040e187aa03822fcc49b1a8517c6184910c823f0c2c08f45ef819e426a2f2c4970f7517561838ce68b9f00e485642d5808a0b522e6d0050eb1116614284588b9713cc85745b1816a46ea2d7c01b10a51686005884c869f0c241a744ab8c5a12aa2cfc3071e7916762a684f30a260b1c85a4595862e112424d84c4882b0c2c20a4593968609545934589800e39ea2c2c00703f602822bfc1cd1c1115de185849306e600cc7c54549a2fe0ee213dc1cd137505460a8859e81ff105c07f410184aa095c080415f8a9231745278b9c81ff09ec07f815e8ae30e64810456d84aa07722b2ca8904ae2a6a2aecb2f07da2cca2a7d1250cb515262a4822f0462298a2a4cbad1451150e01b8c0e8a670c2c69e8e9a8a5f10b47124529845e290a292c3cf1c6d116610a86dc84171164105451786161aba06ac0d502ae289a28ac0311225141e27a84cd893a11be004847081ff182407f442f846207341becda719bd0c7e70c808684c7098c12f830485cb13ec1e64287884a34e40474107850e041a16bc371057700e48d841db807e076a151c3331d4a021a146c3f701f60ccc78c8f62843b06dc1a0848c84230c1c18f416786ea0c5a04ec3071991026e04d8fd70139057627d8ea882b7001c84e4159839a0dcc6e54157832e067c51a413b833a22ea090cf630cde021a06ac89301aa222208bc5ab19e503de0cb819911a103b611886a90d42141a072c5ab05ae3b648b340e3889a442206ec2371bd606647ef86d081b300cc03240ad894a0d9a04bc199202d02562a68f45091e08740dd409386161aa2045c43f06cd021e183846880af0aec7da87fb00ad01de1468dea80cf00c48bc40578a660c1201dc0971f65000e001800b109a33f4001800b109a006c429815d02ae20ac01d8837016e015c423832b065a02b41c385d51a4e019c07b818f012e07a4045883080cf002c426882b00060cac05685d719ae00ec41b801b10a602dc2e1885b048e024a02bc0030016213401d88371c0e215400d8853016e170c42d882b00ae006c42980030016213477a884910be39c41784057807620dc001801b10a602dc005884d1056381c42a819d0b86216c0ad815d079e20d4424801301923faa01dc82b02b6055c01d85f901ae13340ab882b02b600ec2fc80d7048e1794067800300160254426403b906a002c42685d10bda02b4294400382b60574001882b0076015c2fc85d10025015e005884d0036214c1fe883707c6056c0ab80d88077000c415800b109a00ec421819f01d900ee0c880031056002c42682b70421000e005884d0036214c1fe883707f6217c1f1815b02ae0cf421488550006096c06e86010db2365c717885a8007000c00d885300ee02e41728d5b109e0c2401d40038036214c03b80b9001621341fe883707f6217c1f1815b02ae000c06c85ff00ce20ac19e84290a2a015c42a8e2f1086211c7cb885a80ef002c42680771056056c00d885307fa20dc1f1815701b217e42e880ad1a7e191c717885b010e024e4248dd11069021e005884d0036214c1fe883707f6217c12c884880ef002c426801b10a60ff441b883b07f6217c1f1815b02b2055c214807710aa03642fe8d3f0c02183432386d9022e212414c825908ee218c2928d97045213f429e885b07be145a03bc02d0016213400d885307fa20ec0188035007220bc418884f06fa01dc1cb8fd9054500ee005884d0036214c1fe803b106d019e005884d0036214c1fe8837001e0f8c0ad815902ba055c06c85f90ba200541978067010e20c41cb884f006600e4417883b017210bc09d81051c2a024c3f34087801621340178037105e0dac427406780160ca44264057805a456a01dc3e302b6055c286400b80ae0c1c033882f001620c4017831706e205640ae91928017019c4178057060e05640ae831706e2021c005803b2325021e18b83710036)) (q (ReplayFast.packedGroup 6 0x144c3a5852d0ab61d5a134c30706120c341858c7d050a121c060c44d0a8902fe1ae830d017e080c3d183090afa0c943b683fb07fa11342438551020a0f6413488e901822bcc23a8a6884d3041405f82030f460c2426b8269033e067425882b717de09b45598bdf0a7e09643d244d7861223b40cf819d09620adc5f643d986121dac3b8876f0e4e140c1cf432586ba0c94186857d065e02fc10187a306120c2c26b8eef06ea11344738c8b1926323457884e50ee20f642c18c8e89cb067c0ce8baf056e2faa26bc4dd06ba0c9418682030f460c241858c8b19263234648844d031211ac26b90a10aa1135e184830b0b92139464744b186122ee455288bd176a28ac07d873b0b062eca05fc0bf06ea051405f84dd0dd5042610a8d4c817f04241ed83150962042422c87f9017e13c41fd83db0012135c10187a306760c946a7861504de11ac0c444f182120f6c26b84b10812116418483070f4632041018c87062a0c5c2cc83430b06038c64144d782120c2418383fd183912c608483db0afa1f6a1d4cce30e2502fe08483db017d09a6184820311e21e8c475858311de154426b88e8817f042405f83fd04d212c40c882030f460c241f1857d07520c54197833b090e154418b844d1ed213c4476895314da0e7c381870089e3198427883090d221c54474469186121c0c48c89550d22252238ac8ef113a236c386c2590f311c0e18480a513c625e44e2869184b2114a330c71b0e2913c61848a6b14e2242c44889670b061a42243c4f721421134713439f95ea23b407d8a6c8183326c64a8583192d02fe134810903220c241838c850cc202fc71b8c7f050a121c64184f10aa214fc19780230f921cdc1cf80c114b9121e27b826f016e1022142c309060e1e8c6408203190e16042c18c8309ee428205fc66106120c1c258894d13a21e8c6408203190e09a408488e10752029405f871f0b06320c27b85190a26427c2438314817f1c54184830708a21c0c52e80c3017e1c34380828502151a46052871e8cc30f6c084454586120c1c6418c85068215442a2426982120f6c1848307096204241fd87a31902080c64382691906160c2ccc309060e253427d831704de297405c844d089e2d34099875284d30c2418383fb129a274413483ff09f6389c1378a5d0172113c5a6814f02821cf22a2c4d718fd13c6183830918fe32143d18c810406321c2a88c830b0614fc3f18449062113962c184d78a7e1f8a258c459021111d607d873a88b30f6c6e64453a1c6135c790428b8c02438a084c30b06120c1c63e91b505160f84184830b02121e8c1838c7d1c020a2c1928203062e11340c485c919721552145c309061604246488c8b0f4632341018c93191e15442c1853f0e9e1f8a084c309060e0c2c63e805306120c1c1858c7d0212322c0c888e705163ae4184830b060e31f42008af1065e0f8418b83d989e61134289853d09021aec2ec8f2114cd0a2e185830911ce43ec14587a905970f846e6428b86120c1c1858c7d08020c241858af114ce3da43d541098f46370c184830b1f461e8c64682031926323c2c181090fba1f8c22685990f7a0b2c258878282130c24183830b18fa1e8c10184011f460a2c6468c93191e160c5788c8b10d2219c2a284751c020c9419e810911ce0f641e784f087b31d3418587e10f9a1f0c3cf873b09ca116407d878907b212c434887c10cc2110422987d886231134188447586120c2c3d18c8d0406324c2c185050e5e1edc23a87e108921f1a3dbc7b908921eda397c309060e0c2c63e840115e20cf408488e709e31fd439784490e750a2e184830b191a324c647858315e2322c1838c7d06060bfc14585990e761f8c27887e108ea1ee419e88e70feb03ec533420386160c2410187ef8fd630aa38dc71b0a061c7a101c4dd04051f961838c1c84071f9410147eb89fa1fa60048d228e7b04cc39e47e780123d6a3f2c0091e6a1f6e183830918391f5e19d8e2e8fa70dd471347cf8012385a3e5c0092271026e04d80b31cf20bf472c47c58012351a3ddc19902051ed620c913c8f63002469747a387021e8c18b47a78a7e03ec39b47a387b61e8c3d387ad86120c2c61547ab81f61c023d4c3090616254447380a513b51e9e24f8f2f06ee10fc1b3832522e51e8e3c786eb860e1baa3d0c37702891e761ef80688f333efc6e84795865e3baa3c9c4f71d511e466f48df904311e3e1c0814480cb1254032478da1c6342c709478b853229323c3c02f10d51dfe1dc8d0b21c514c62988f10890b12146e14779839a24f23bbcc3f0b0630ea3bacc39092630fa3b9ced51b5e1d9a3b6c3db02cd06260c48ee289bb0dd43b64189831216a426e82fd09e11db61ca84a31a8a0d9a3b4c25b1cca392c29344d9805e00d4482447b8da61a9c29f852108f6166c26c4767833a11fa13dc8fd04f626623b2c007060a3f1c88d47618346069488d823b06091d7e803859786763ae214acf2101f60cbc71e80da851f373c279829504c608ec2cb828e8ebb3f546fc8f1a8eb71c4422084e68d3b0fb434e4759892e1aca3aace650c2e18da3a8c6050e9336746f746178612185a208c3e308211d1e01b838f0bf91d160168f988e87125c49d474187c6363239fc3ed010e33fc0f3473987da0f4e1ea841487630e3c37c437b87da3ff21b2c0091e4d017e02f8e0885e7) (ReplayFast.packedGroup 6 0xc7a006cb0d0e9600340a38b310f4602fc35586b3196618bc326879f04ae06140cc8a1b1ba22da23cfcb43168e3fdc50a479b952a2a647fb89f68f131e443d241478e962c340068b31028e2d9c5af8b4108e3125c0cc873c828f1d2c5868487001b0034598814708e2125c3c44471817e2d2c45b8b7504ae0d045118e9120fa064487b87a4828f003c0a3400d817e2cc40068b671682125c3cd400d801202fc27b815b07be11c471b8491001a22a444382571fdd0036004873b04ae096c546800c8edf065c3cf4147817e051c24b876f115222cc443825720f91dbe05f8497032e1f1c3ac873b0c5e095c3b747c7832e287c0818b46828f2d2c45b8a2304ae051c76547c387da11e43438e988f83095c0ce86ee8f570fb48bd479180123aa23a5c74b16751dbe7578a148e972c343a587cf0ea51d8e3308b328e971d2c59d474f817e45c23a5cb0d16621f043c8874f0f9e1d2c71b83cf0ec61dbc24a85c919ae3e542478b3e8edf2d445a283ed0edd1d8e5a98b6f07da12546f4474b8f9e1d2c05f87710ec62cb23a7c4290f561d2c3e388b10e9e22a23a5cb6f11662d1c24a874a8f57002405f8d4709221aac4538cb30f551e4628387910f7b0d0470041b9a1ee06e489947918f7a22cc4548f9504ae191c65986d30f211ef63e481970f7a19945a987c30f9b0fb424447bd8f7a2d1a3e4c42906763bac3e187c7115219940c890f68f8f065c28f866514291ef645387bd16591f0e05f8b47116624940cb80332302399a3e0c7eb16651ef6118865e8f731a1c82d46618cc21a423dbc3cf1f091ece3d6832a8f5f1e0c59847ad87c63a623d5c1971cce2cb23d4c1990f4f1acc317901f14411e9624b849516e11e7e3cf8b4a8f47125c5b68b4b03321e7e0818a228f37095c7f78a188ed700243b5479980663e622e0c0bf0b811e4e05f8ce08f2332c40c281e903221e5c245859b0a7a148a3c4c0bf0d661934596825716722cb46e88a128f07125c59e462387fa188a3b9c4fd16651dc624a8b368edf08c47e147538ea62ce23b5c98b1986248a3a7c2570e9e17223b1c23104ae3b121e4c3fd196a02dc1e4475783321bba3a9cb2d0cea2cd23a7ccd71bf51d2e0cb873d84ae1bba39dc1970ddd1cde1ea823321e91cce29887968e5f39fc077472b89363a2210cc33304311c9e07981911f251c964028684862302fc234866f0a9a13cc29c83e31bd20c841e7832f06224422247c3ed0f2112261c28de684ff0fbc12a8db2812b0024279854d1aee0254247827f09111c8e19d8f5e8e4308bc6d9471f9e02391a38ad12d0e291c6e1f683331e0237ba38acfc10e0737e4723451f87aa08dc75786f7202e18ac28f8fb08e030fc412d90e31a3a399237dc0bf04ae37742e082290c6e40040bd466b8a7a19aa377c0bf1b151bae05f90cc8dc302fc0cb86ac802308c412c83f71c1e12cc761864700223e32360c0bf1d89158e2b185268cd732ec65983210cd60612155c0bf05551a461ec84411c4d19861fd848787be121a311c4f7016e0f24311446d817e11b222ec4fb08b90ad689982b50a7a1b02324c0bf0df518561f1831e8c03002437045e9870e1dca2e4c0bf092a339a2cccdbd22f50a560c286370bb2180414a457d845e3fb22add1071851151605f85e88a5b19240c24503845e284a028c05101e113c61e7841289cb13ec7ce83ca82d305a43c944b1982a435c59b4475806e4382221c0bf19910f1e1b883cf06be34a43c043bf84621c8a1cfc1cd1b510a0e29a82830a750a060858105050203021aec49f09890c3614c82248617468422181c086130c4c183c6ff21520d0a120c7311985080e1f08316818302dc68440bf818202fc0a286ea8183030405f8144818313743d640bf8a0602fc06081118172135a05fc0bf096103061ba87db018202fe1ae833b017d0306060844101a313ec1e2830d1c01030670381110dde04440608cfd08820f642a88202818333f41ba80c102220c24195832f061a35148d283c7029e0f642a8830b073e034457b8af3152222745018ad515f20efc178823305322acc3cd87af0482015a068c30908ea034429f830681a303443e8447591d203ec534430b86120c2c39b8725077e05045ae8b570a7e2d6a1dfcaf715e614fc57a430791de03ec537420381820dd4184896710f627744f189790f4e2782088c0b707fa0cac1868441078d030622384e50a060dd4184830701821e8c10184411902321c004844d18aa04441df90d308e91396272833b06b9139605f80c186ea0c241838d9f0a06111c22084f107b20f1c1c08c87190602dc18a80c109c9034606887628a070dd43d644e586ea0c241838c8111c22b8c1ec8c8314ba04142c180fb09c913c621691a481830dd41848307190214041e291a509f6321c2c180c089cb113439d44d78882111c1e344b186120dd43f244759aba320c5a68583053209143d943bf88820f2c27d84088223080c1ba8309060e0efc1dd80b7062a02e405f833b068231545a688e1190e29745718105053203ec399872b089e1c8408890510e4909a61348c0c8587397c16181e487b30f7c27b83c4864b0954048428582fa1c7484540bf86ea02fa134d071165d02fe1ae80bf06860c3422082030f460c24185830718fa321c640826909f611647738a5d089e11344a685990172160c5a68c830266))) (q (q (ReplayFast.packedGroup 6 0x16fc5868b2d001a21663b888588b7f00343b9914100a616fc4438b2d1516284c59c9031114e096430e488780a62a1c58b8b0f11460fc412c878d141d16fe029800d22821dcc5868b2d14262ce481888a707aa16fc59a89e50c2516fe70381b106760f8c2a985bf0ded1dce0068b310ee62ccc27e84cd110e22245968b3b0ee22c345458b3904b2222e11886c091130f7c18a832f165a2cec5868a8b142608bc259488789fa133441f8b2d0ee2221c586483f816e42723a4c7491b811dce5978b33166200345868773236a19843b8883e910f214c59c487b89fa0f223b9c7730999166601b859919a521a624b87ac90cf08c4431c7a31f4d1eb60108469070e33fc3d6832c890b3ae485284851b6d217e6de8e9890b72cb442cc84d1425215611887da90a71aac31786a919ae3eb2426c22f0dd5212e24a8849806e110a3c4c2310f11211e11888438c2e3e9a41fc6ab0c5e1aa466b8b391f5a2cb23cfc387065e0ad23cdc23104b21e2601b881e8ed7170436c47639b0a18921e6c1b3010d02f612c881e816308bc3ed400d963a02f40588b31079a003458687830ec606643528ce3165a1ab47c48a1e8ec72da45b6849708423bf450d459d996632ec2d184a1030a060c12381e91a4a38e4270400d86ca00322c9c02d08850f3600680b1166a2c34279846f0922066459686ad14250c463538624817b2ccc058800d166213ec05e83110f12167459a8593166213ec3c483cc8b3b2c3c58b859d09f6458a2c9c3db1de90c4605e800d09f602c45988b0d062202dc23784910b260f361e68b2c8b272da45a18a7315f6164c3f2431189f6133459a83110ec612545a28b6f19d62a5a3b1c3cd0f3e18b467185b30c2e00cc3b543cd83320f3230ac62f0d5516767ed8a0f0aeb09543f243cd8d4a1bbc67182550f350c4627d83ff079a0a0c2ba846e817b003418880b107be3bd405e84fb08de12447138e2f065e185422083d8887f32ec312442d87be0d0c18a4311816200345988311085a2d7c5a0876316c633ac1188a93080233f4456874f006e424c4c7442d801a0f1e27d83fb07b635141e240d187f610b4068814486232c5458784fb079219845438b1708de095424887e5141d09f671b83c71ac102c658680b1166200341b283110f062cb459c82310d4a09f46719182862302543e3831087671704813431194261dc43548cd7165e0c441238835165909f659e83b3114d02c600680b116650256214833b012902c658680b10a5e2cc427d878904fa3bd41ff80b7087d14be1ef874d221108f67458f2081632cc427c84cd0ee22c3459980b1047a09f63548a8b19ae2ce47698b2c847b0ffc05b852e816313e42a683df0b3a442485a823d016209f429b483d86a23302295c0370a5520ee67d8e0d212d20de67d86b2906b08bc23b47598b8218da21fc43f07990f060e687da817f02fc3ac400980120f0203bc0bf00ed0906004824080bf02fc02f470f817e1c3a418c0091ab1143605f850c8d1b02fc34646b7817e1ada417c0bf1f3d1ab605f86ac85e700241794621817e1882416c0bf231920ae05f8fe68c3302fc30c4829817e3eda0aec00902b902c600480b081db02fc0764067817e019a412c0bf233d1fb600487ec88c702fc2314823817e469a10fc0bf043d06f605f81bc90430024885481f817e377240ec0bf2339206e05f916a903302fc8c3405b817e016a40bc0bf1dc920560048d5a82cb02fc0b24813817e44a2407c0bf1bbd202e05f8e96900f00246b64803801234ca2a0c0bf0a8120060048f348c6702fc31947fb817e3e6a3fac0bf2029058605f81608fcb02fc83e47e3817e331a3f0c0bf1e511f7605f8d648fb702fc66247d9817e3d523e8c0091e951f2605f8f748f8f00247ac44ab817e12aa3dbc0bf19791ebe05f8da48f5300246af47a78012353a3d2c0bf1bc11e8e05f8f728edf02fc782474b817e378a39ec0091add1c860048d5c8b6b02fc2da45b3817e16ca37cc0bf19a11ace05f8d128d5702fc35946a9817e339a352c0bf0d511a6605f8cb688d302fc2344625817e1aaa002c0bf000916e605f8daa8a2302fc2dc4471817e355a20bc0090a210e360048d7685ef00246b84297817e1a9213ac0091985051e05f8cd8820302fc67740938452151a006cb1d017e2cc43a5800d16ee2c6424b8b4901261ea45b5409396ee2d24598849701262d942108101116a38dc1e7873482032d245bb80bf032e125c3d34093817e11cc5bb8b31092e024c5b98231028e22d471b83cf14420aac359907d04ea17dc06584170201051e05f81970c49024e5bb8b31092e0f7c71b8a210dc222d2006c74b161a00345988147012611c424b8297091e1dba14bc421033206540c9883d107e2d0c50d8b4f04ae1a6411786f907da0a4c14b8db307120e348b282f688e302fc5a58b5516da095c1f68479033214b4343905b0d55024e5988053012622bc45b84711151152624b873c812702fc59881970a92125c390809319ce1cec34f8cfb0f663a641978e308e432d0c0818a1a8a932d2c12b87af0e75051e3d187210a920fb40a34549817e125c2a44147828e0ecc4554147817e108424b81970ede339c67d81468edf2cfc0818a168e432d2c5aa825707da1dbc45b8e37079e1c8451147a388521e8c3db916e8f471dbc45b43b38f6e38da0a3c3ed0766) (ReplayFast.packedGroup 6 0x46d452b4a87806a170400285b30c961a3c2f691b518fa238462a8e37079e195c52e4a818f223f1253dc36513ad29e64d88a69937225843dd89be94cf19bc6f74a63983239945604a5794ba23840cb8eaf0f9e320a52aca4519d6293e3e78a48827b16d465982571cce196440f8199045e04f42838a78920b31143468a4a91d316d465988e90332399c3468a6e91d329a44828c988f7329044828c32808f1fac02345cb8f720d944df434f983a10a44664047869e26dc527804703960d3c86e85cb0b6a23a461b45cb985643746e483e30d66335c60885a31a4a172c1238dfb187501be87b806f2265293e0e5834f143f43743598cd712150d3e02381cb143e26d41a78a4f14a313e450a4a4f8072167a510c03904621d3c71b8882869f26d401c84230f5626fa187c35b06e20d3c1e7830e943f072c023803501521a04072838f142f1d1c211836106b60d3c1e78e1c88bf1ce4528441d848e117a072c5590b5e303c2508a191d421b643258637006a0fb43d5841d01c90d862118360942b124423748eb8e722902023c1cb008e437447581cb1856283e0328c3891d7072c023849d21ba1f1440188ea808f072c5078047136a072c7e28682808f011c50a81cb136a283e50b8a0f006a072c50f8065006a31040cc882f0f9e04e250fc035185a06644178c0f143708c43e78c30941f46d45074a19900630ca507c0351a7a192c3e78365141d285e02381cb070a0c5c1e78413116200d469e864b0a0e285a50ac3851429285e6078c331f2a30c250ac4f1062d011e0e5810d008e039a475c5c10c9623aa471c32f002d222662e8c891112238a507cc0d184a3e5461340e584ae399c6748e530a4e064c07249f7846e346a32bc22f0cad072e3f381ca938b1b5c15a4241800e0dd477d41cb839609045c849259e6616ca0e5c2c103951b76325843586ca242a206c4fd086a02dc71441cb839609043f38b328483249436e824080fb0fbc12a807c848309045868241124a12941bc8f51075a1f1420c8b37167210345094925924a15c41208b0d124a15c412089250726284c59681c91b52263e12b89869317095c2654955832e3e92492c955124a262c8108387126e1294401894504ae132c3e7894293170904490892592aa24944c59021070e263c01789c493cb24b44ba49c5894a200c4df825709961f3c4de498fa0420e1c1208cc107da0fbc02284a5100643cc073498b92aa09044c4802f000a19c43478703130f0d9459d492592aa24948ab9021070e33041f78ac112db0114496495584820b04487492d816a039a492c2411659243e26e8b2e8fa31f3c61242418fa20904487476786661d9a487c90f0396249c018892d1291243e49287d192aa243c0e584a512da0de475e8f51070e10644cc80350f921f424b6c955039623ec2528803039624b45cc4967826608cc1ea80cc92ab072c4a9c4dd171923ee018803511f525460438cff0cde0fb47c8494d81f203cc54f49259ef624924a4c365173124b67b888e6924b072c5c6490f83962e2a486c1910c5a407c5214241894a0902296c25b07ee14b2485c7cf11d5054e17d815290ab26041c68982839722a40e5420986f208223e8c5fd0d1e0cbc8d141eb86ee07047418419070e3b4207ac13f01e9072e0e581eb0fa224f421a84e68fa321540e581eb008624dc2528803128a0dec12b864d08ee08bc48345c58a0e305a0f5c855039617140188043094a200c3e88f710ce207ac6088c3d120b08bc477c257103d1f465218d1503d517160e588550fa200c469e862d07261714476c8ed03321a343898c1491db304c620822f07811f4601886b30be612940218f7106f634f4316880318321f4446b857f0726312a3e8ce37079e45dc52543a187320e822e2ca4511de291a24cc803183109c63378cff0e0507ae21a84fd1df6111c6e341cb8fa2072c46d89b113721a344b041cb8fa2072c1b287e711d9072e42a87d111b6072c49b893f0d1a241a0e5c8170c6e2414678862d033205c4138816f03963acc0f681eb0e26236c7b8800b0ab20d141b288e710c2110c24c85c4920b236c7b8836511ce3112477c1990e251ed63da83b691cf1a3c33887038e06443a3e8c4a50fa2236c4d888030b8226fc325825720d91f463de84a51006236c3e8893710d625140cb87a311cd1f463de84a51006205c31686370c9611bc27a87d111de30542bf88c891df23bc0cb857f1cce312a477c8d71f2a2352476c93d182230f44db8c3704ae066402d48eb982230f47ca8c3a91d306642ce485589ba2152473c6371ccd236e018803511f922f6118874e90ab21546108c0d03321294237880109ea309c3328c24916f12943e28c24916313e4266485590aa22a62528e5690ab1f4417388a9094a1f14612885518191f462528377028713ac0a187d0906f20dc1db48ad8fea26ca454c03112711d663ac8184914746d460f46cd8066334a1acc32f0d9a0d623dcc3ed08f2095c3dc852c91270abc2a74891816e09d2305c60b0b6922260cb8e66803f108400f485b892e212242cc3ed1b9116fe20c83d8801b00342df8b31161a216c58684f9099a21622dfc5bf001a2cc4586885b8f06216a443ce77010d1dce3eb86608b7f003459887730b7e2cec586888710b321645964887961a141c1d7855d165a284c59c8db51bda1bda2dfcb3b1662)) (q (ReplayFast.packedGroup 6 0x15d451e8f710d1e19dc60b457580724102255d1b51819039611b83d51c261a1467f85ed19c61a8425586f080df072c04a88e900de04f43e78c2b186230cc05b8803158a2904248857480df23a409e8095008e072c4b491b5183a30ac05b806f01c925ee81886c091d304f43e78095039623a48da897b183a30c48308707148125ee6188c331006124435286a90bda335c67d8a4107aa195a4b4c00d017230aa485cf990c9501be12b8a41158a08bc748880f09660644018806e91d3072c09e88e91b260b5a474d1b5183903960728c0e912712443208803159d2226409835290bb2b0c60e88cb032e197e12a81850c6a171c66b885d0cb23e544eb40e59482233411786e10cbe03923f7c0331225025604a80470f73010407345ab880236322cec59d1831126611786a50d521b046718cd7049e092480f8173044a064c44940958fd602540e5800d185600e42d54095812a072c00684990f9e108c01c87230f56104c1e78e3706ca313c45e88d68e4700e420985f1000a34f41e783e30c6e192c71b8e0710ba14747ca88888dbb38ec1af4499812a072c0068047039612640e584430922200c3dc4499806212621bec23106f907d60fa83048ca709d449b449984ea24ea214c275120d08f611e8fd481cb124450c4095808e072c006813d084600e413a89370b2e30343d586970932127460a406f865e37c449d40478396011c006809500de039405a89b112c225d431889b881cb01bc0e58047001a025405a80b901ca271c4b489db12f608bc853880e81cb01bc4d891b50ca626ca037c1cb008e003404a806f085202d407280370b9730b452086311589039602381cb001a025403780e5085302d460786170c6e10a2037c1cb008e003404a806f0172172c335c0371855172e05c85ab8b821b721a7c0b5212101be0e58047001a02542d5834f006e46d40378c1c869f072c023800d012a0d3c2d5d1b50b5511b6017893a81cb11b40724429982606644e888b114c50d3e0e5804700de10a41a745ab816a30346078ac10a3f0fbc6e442a9870a0aa204ac51f0396011c00685ab012a1c8c2e589b70cd626e47308ceb12ea0ffc53c45cb8b960c9c22145cb936a26e40cc85ca8e4702542d5851f0ca61fac4db466b936e27844de465d89fa2a02329c1cb008e00344da86530cd61974016835313c919ae299865d8922200c4df46538ab218ec32083ed04ae189433587628c830d5c1aa8d10812b02542d5851f039619044df89b9116206647e286ad12c1190628f80950b56147453440958a3e16ac32089b30396194c12a817f137e13e404a8a81111626f2329c9750e4626fa320c96104ae3a440cb88e9136518ee12b85c111de18dc325822d1cce32c4674819305a60a740f786410ca516ae31d81cb008e003428f865d00de16ac3f78dc907c6398442bc36518791fbe0e5884e8b5714743f786171b92192c1f18e61121501be2d5884f006e1d1c7b8832f0cb20d9462587cf00dd213e1b28c328b570fb413882570ab218dc32586d91cce32c47298ce90a4e064c0f6822d0b560a7400189e28cbb197431dc63b0a3e11b602380370c2e18dc3258a1b000a15640018a1f116211b451082311bf61f6c41782490326066442b884e94431964624446d88da1f1250fc037188a066441782310f9e313a50dc55904ae23bc7338ce9196208b40c9819903da0a74001885713c7193c8b349e187be10e232ec63b0a3e10a601b80470c2e18dc325865d13c210a44f1846d1005278e46b87cf117a313a4f0c037000a217661384f9099a1964611465d8ab2095c4778e671f2a33a4658822d032607b414e80030c9e1f3c42e91668c77147c0e58047001a18ec01781cb0e7a24ea31dca1b0cb90d3e2e08637000a197411886ab0922200c1a787c519410d3e7338197069d073e15781cf0c760a72428c1cb1481213e23b8225049e224a32ec5c10c9615643ed882f08ee08940ca8193049e0abc14e884f10a219724ebcc250a0e308a28fc9b10a3e275a4aac9d1181d147e4aa81cb008e003428f8c131162304460c8439079e141c60b80dd1479147e45889551826066460c8507182e147c51e4955936225544ebc13d13a300dc0328c1492ab04f40e587eb13a2304424e880313621f3c1c7831918320fb40378341061e23240f4895493a312744018c0d0a0e241627580a691d310a443a46658d421a9221fc43f0d390e761f68fbc861f0e74774413d8396303a023c7eb008d01ee1b28a62808f072c023807b061e04f433247a386ca292a09ec3650072001409e89048ccb3044023807b03961994187447d88fa196a332c039000a1a3c51e867721d6305a278ce0b1cc90c3e607830f13ba06641b289e321d619944f0430f806a03961b288e880f71fac0e5807b061e03944db803908461eac2788413079e1f3c1b28a2113e113c61b289cc861f03944da42d79bb2394a072c0e505ae0d9450f42d78e8e0cbc1c78035000a1a04211830f06c103960728c2a80f7072c4e8807b09e2065c8da80390b8218dc4e989c30826399c1e789d7062e294416b44f1a36a274c278887880f7072c4e88a57236a00e42da85d3000a1a043d18637032e307c2118413079e0c5418b832f06e201ec1ad4a57839627448da8c1f08260f3c71b88ca89e313c471b49d194ae46d44e84a57806a2a1c00787a30c5a) (ReplayFast.packedGroup 6 0x109c5ee434f869e02dc1fe813508fa125c5c489af17d200dc8d685c3118e3024118882a88fb04d41a780b707fa1aac3178849134a265c8d685c310e6184c4d5447b892e2f721a7c47b092a0d3c4248972869f11ec24a834f109226b223dc47d09c213243ce847a89c3301442d89a888fb2afc42d8972869f11f423482590c2e1b041a7899688f711ec23e44c99816216c4d6447d934a216c5f4447b84b211ec5c489af0f12302223dc259092e02fc234864d0c2e265c6fd89aa86770cec7e744459ba228da21ac03908890d761bb835c85bf125c2e7420f841e0b7a001c16b0005101e17d84c8826b46d42038661068a04d4088800d0072304c5c98867188510a6119881e826b304c6238661068a10d40068135070e1efc214443581721174214c9b917262b24622879b1885101e8da8bd4814f107c3eb80a6869f08bc4af426d909a2582115c85b17b904461fe81110289082e11780fc82a312846cf84e10b46101a08ed0750d7d041624a88388037000c00d807b83962e3a00dc01b008e0414029806f000601ec08e8039217104762da847900062522082c04700de222400d805300f503963368cbb0bfe1cb203dc0031719011e0018b8a8037006c0018a268037006c00188ba8037006c0ce847302fe06fc00181cb008e01bc03d90b7001901ee2118039082617c415d85c10b6600141e7840b092a1aec2e88681062a0c5c1978371002e11fc105835a80df000c5c84047833a05fc067825501f604143ff836504d9006e001801b1ff22a8401c80050d1e19dc8758ba280370674001801b0e020d945d2401b9742000e03781cb000630b4001807b00de011c00d811d021a02e407280710ab218ec443411d8396047400640f387fe3bd4079813d879e3fea08ec07b000601bc08e803911de221a08ec07b000601bc8a240e58066167200dc0e50007000c00d8850800701ec02380710396000c08e813d0cbd047600d811d13f904f601c822a8037006c03d83270d19006e08e801b20ca01ec00d806f039604f461580b70b9504f608e801b039604f41a7800c827b01ec01c868c823b01ec03781cb019e172c08e807b03321edc3188047006610a208ec07b019e01bc0e585cb00f618c40cc87b7003600e4824407b80de304c09e81510396047405c800d210e066406785c10c6e01ea14dc0fb002504f614d81cb023a11ec02387a7027a003216cc25b1831054600d80c3158211ec0a8829b8ca6011a0a8c0470396197c09ec031033201bc51e88190c5a23b475785c4823b006c60840e5803601bc61b40c38de2304200dc13d0036030c444801b018601bc072863114a9039612a8a4518423a4402980f68187006c072804700e2156423d819908fa030c1b28c1881870fc43b4815109e1006e09e80e5008e01c4061811d03320a6c01c801b04550a6e8018103046b0d94879411d818604f4072806f023a439401c8423148a08bc8bd87ab103e0f8c62282471a49047609e80e500de011c87280390869030e09e80e500de011c2ba811d01862b6421187ab06ca31c208ec04700de039409e87e3018701c42ac8a3d033215d42e086b3105e18b431b860f046a05bc7598185208207fc16c8423082607bc061863f0536047241cc7351c0a16ea3f1cad90aea10d621187e322f504f609e81cb086a06645208103109d11f606783af20b90396072847d1072224c444804700e2072c00d822b006600e400682750e42244a449c0e7107211f40378047039600b4020800d08461eac443c365188920e621a80e50396221a23ec04704ea006c4498839033203940238071045600cc48386ad020612544a288b1128108ae0cc882f0b8208ac116862d0c6e1aec0b78eb3030a07fc12781ef0c7a11f2449c04704ea039441c81cb127630740cc806f008e072c52085cb0d1a040c0ee80311866091c2d5800c910f039c016868d14812176019893e9073011c03780e5039630b40738041001a17c43f1c3e31b3e30823a9c721080d167613a893e81cb039403780470396304c6078199019e09d449b80330b821f8c31b81cd14c622c460a42bb8576381420940e588f6039409e804703962b0413a89370066167432fc721001916760cc84230f5616742da449987da221a23dc06f1825039607280471582424c60640e580de011c0e58c19181e2b046068275126e00cc51e80e502c61aaa072c5590922367c3e283e30e421d4c0728c16886b01bc0e58c2c86ab0f8c197847b0c4d02568da8a5e80df0d540378095008e072c24c865f001a02e405a865f20922b1c12a8e910322065c46783411be224f401984348cbf00e421ac5c10c961fac21a44998cbe0d540378095008e01c40e5885d001a02d44518889003621742ac90031072224c24c48a390ba15647b8863b111219648798d8320cd217601c841308461eac1e78e37062e0dc415d84910f46200c117874f11ad1c8e68181ee8cbf02548da81cb0e46003405a835500de011c5618a3f0cbe08bc42e8191101e0d040198df112711c8e3f5806f06aa228c3e7872286ab0d5403780950396237447480cf0fd641724e3c039013925a61a08fdc91d33c5400648dd94a615d43e78c6b046e1d3c3f587bd11b91bc605b8ac08957315c05b8ad286ab01bc3e784ab0de20fbc60b8a3d07aa40dc7538de90d1e0d5400246f189561f3c03780952082))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263b68008829f00bc4904111805e24c2004c4b7029e04440048ac4829f00241e38c330012303c12c87eb029e1dcc004841f1a3e1cac61a8743099a00bc40f441f84b2107a266ca41046630c2264c02f0885121e83b8a6a883f1aac3268c311ba229020a7c76d096e1db420f876d029e00241e38c32829f1db424380b9016e46d400687eb0ee600240a78c34890f0d7c24386610012044439e893b0992335c35b44c9981e30c47078ac4890f0034264835f0a3a121c088814f8ab2091428e8009181e30b46188ac5053214fc0a0814f0aa22032264c0090fd630d225bc009136911f626e8b8e88bb137461a44458b8218b43258d931cd5107e0048b8e87eb213452043c9806a0a64411433b806a0a642a04301845e0c3216cccd70d510b4e117803505320eca140d033186109de6df851084bf08cc5c24155944a08c451c40bd82aa3c5c17c82ee812f1bbc72786c08013097c05e8975001202dc193400984be02f404b800909f6432c1e4806512fd002612f80bd00120d143f5835f00a604444be887112ee260c7e487c084bf1fac05e89ef017a025c0048633136108ae0bd8e6902f902f63f580bd1092044487c420191de393c73341658f6e06440bd8229101d02f61a2809702ca13ec86580371a3e02f20f6c17b1d0205f20b2c009012e059460c8009012e0594068805306be20b412d8c131c5a23220b2c03704aa185c31b880f04520594029835f11ae38b462241658c2e18dc76e8e64812f002404b800302ca26620b6c20105a60ab413b872282cb00248da8097000600dc43d84fd02ca13340328aa882cb000c023825502ca185c1f18637172638b467e88ba82cb00dc12a87b70c2e1e940c8863701f22e4c7168d751175054e68f8442822f125c62940ed892a125c5e34097812e03b44d8409781da266404b80ed0c4613dc3c8834513be002434c86250d6234fc659897504aa44540c28cb1028e1b040c982d303de05b431e9167096e20ca076c09709ee285442440a789f611ba04bc09702ba03b204bc0a70012025c08b89cd1392273c4cd89cb0332125c05f821f0b8e0cbc7328fcf12ed045e05380970012044401b81170c922e9a08bc1170332212424b8ae10eaa31ea08bc0370c9231ca04bc0a70012045c04b8153133e26744d08257092e11720a9c0091f9e0cbc0a9819902ca08c40b8862719c61a9c3528e55092e27d20b2c00913e615244f84153801227ac4f6822b13d1025e04b884901fb125c5cd4097806e03f41188849092e054c346809704ae2a120a9c8ef195103f601b8849092e329c657868d01fa0c0208bc009022e097c0a9849713da27cc67589a0822f00dc08b8443092e2c2c5578b030cea2c2208bc03704aa203c2a086170b6a0ab431b86d91a7e445422187b702ca125c13b820103da0a045e18bcb179214fc6cb852307ea045a140cfff0462329a12fc983130225c44c2822b84ae08c424b86c0814f03b427580a682a7095411540ed84be03b427d83c9067625d2076c2d904be0d140a989df022225f44c18977130225fc4b889850a7e160c076415384be0cec088c0b707fa46b408880510502054c085433b9092125424b8b0685b30b6412f833b15810b6620f825f00120b6412b844500120b6412b8849067f125424b8cac85b3097c16c834513be0cfc4ce845d8fca257219fc0090d521cec66b833f07fa37ec4c0433f867e37ec44044458676260a16cc25f0012212424a8497160e32ac5e383fd04620cfc80c88f684bf0b6427d83fb08de097c12390bc84bf1114004825f068a347c60986ef03322e2a12fc345088a002412f89df0455111620f82d884bf00dc2218617092a125c31b825f1ffe32921a7c495092e31da16cc009069e095416c435f87b645ba1a7c3451a3e212411589b084bf01945e34135806600dc47e40098fd60022060c2590ff5002600491b501820fec27d87bf08de134c29d853504be19842ab40c1801246d406089b1069e19844e089bf026a02fc32689bd12ea09646e88960869f270424b826d133108ae36089bd0462266209ac6ff016e0ff415b8111034a042c02840c1845600248da81350cc2030442d86170d760adc7008191065e314472a8c528183185c1a780c0826b00248da8135006e019437f8c41188e00dc2d985d10c2e192c1af88d1056e3804052819111c50f1624b8c4686bf24fc23387a904520c3459a434f89ee11a42488eac84572124068c4971835030630b864b0c5a00dc221849718a203047358b9a818308c41198a2e8013268c0048365001213ec23e8037017b13ec1fd80bd08320f6c1e240bd800a1a041af83710289002611584fd001202f401b8065018102f6004822b1aa6002411580370c2e019405e40c1a0f22f9205ec64b09fa21ec83c8c011572300c12c844480130d3c06889a3069e13f40048037088612542668b8280131dcc8da834f017a13f40048037000a19642668be4801300dc0608c07046220ac462833d094235ec19580090fa9030601b84fd0c2e0014221864b0d9e1964248845d0462337c6fd8e0f1bd6394414883cf0b0215e4264824708721c1406044c98f222ae222ec791180102f601b8b8117c62ff405e8bfb0a0e01945fc40bd806e08c405e887b156d0d3e4d1834f09f6117423ec495092e1e44602445d87f60d1422e80b9065a00341c3803719a6) (ReplayFast.packedGroup 6 0x3a6409f86870d12161465d867b070e0d6418e47e3816a36dc0c88785048e1f8a3ffc3cf22220c52357cb8d0ffa181c3c2824717361abc5c587ff226233da357c785048e003405a8b8f153e1084097813f0d5e3c1a419c22f04b2376423b46078ffa048e0fd878509ce0e6476081230c0d20b6608809318551c7e199819f0e3d1e263c48ba0904b0344607482390ba30b2408c0fb1db61aca3fec75f0ffa307c3fe8c29226a30742108a3f171a30343dc800d04d20c0432586111a0a09d449c47fda26a1ee400687fd172230ac5218c3f182200e448583008ffb1ee489a87fd001a1ffc3c28db71d62091c0c887e307de20442128cf7210e45ea408cf1f18691ffe5cd8b8b0f0a3ac41238f7d153d1ff63dc91350ffa436c006868318551ff63dc91350ffa00343c2824710221ffc5258c53092e213460c4811986630d41f68cf7181d20361f686bf0d1e1934123880d092e1cfa406ca4d106a306a3ffc42300721eaa3fec7b9161a2e645cd878507da091c67b8b8a8ff729040ee8c0e8fc72b040ee89fc8fbf0ccc18f477f87de1dfa0dec6a919ae0a641138f8103791f5e00287d58062251a3e0c7fd21c5194652381cd120d0afe11d8518825f0fbc3284127825e0afc09347bf833a1c023dbc7e11eed096e12d8e6e85cb02dc17247b387aa3faa3d2c00917191e6e2b589268f13024c5d74773887a26621f5c3eb1a1d1da61ef8e271be6371a3aac2991032409a1a3c34701dd1d0605b880689cb02e421b84e48e5b00bc29947278886078647d81e1123d1c8e75a8d8c8e0b2ee45e386c3125d1bc629c846880df01bc5bf40018842000470287348d9b108436646dd805e1b7229cc02f1f310eee1dd853887ff09943938ff285cb0ffc17246e987de1a4a2dfc3ed074d019e03385bf1f791b760528ecd0b691ade06c89268ceb00cc493466187da330232fc37707b63bb232cc4d1031517a61f683770bd116fe1f185be8ca7341c1e7808e8ad70a642b5464984aa3f541f780e48c7f19c46e3463d817210dc869463b87aa1f7a309c0070549183639f8b0c8bd70ddc71345e9a2e60c5c19783cf1bca0c822d5c0310d65160639c8a268adb124c5ca4529866614a22b5c42500cd14a62f48d8e87d739e46d043a786663ef21aac34500a6110c01c800d0ebe055c09a4329a0621f3c5264157807a0e0c859409ba36a01fc001809b092e314c24b800304ae055c0cb81bf83ba29320abc00300a623620a2c78108420f3c36e409b813601fc0298443005a00e40198145032e055c5b589570e7a29f42b68b0082af1d5c35682551416039a0a2c8f303321ab444a409b80fe095c39d807f00a623443dd888c80ff01fc5ed807f0136124424b875f18a6051442389be828b1f14627409b909a292c03fd1b5065201fc0df809300a6055c117835508f608bc1a284690d56051435686c119fe18bc006819f048e096404d89a7156e1d0474c4355806e20ac4348bfe82af0ca403f81bf08f6024c23486250bb233fc3538a3b1d320fac1f88157146a3a641f184210f660cb41978387090211fc00083a70bd50ca603f83550651145e09f808486ab0d1442686c90a2d0ca603f834506520d5428bc75f1f910d5603f8093068a186c00684430656293439e84210a2e400a194c07f21de212203fc32900fe06fc2b58093045e0f5420d835520fe35ca1aac093045e0f5420d852909220d5220dc0370c2e207c20a86cf083515ae194807f037e46d429484910f8a2f62294c6ad033e2f521aac9a317aa41fc3098eb906aa367a194ca3100ff01fc11780930dd63ebc248868f0da21f14364852907aa384c6f583e31c0e0ca2294c75f137901fe8da807e865700cc48343298ebe26e203fca45037e024c0cf8a4f046201fc7d78ec305221a3c35e86d1048e3954728818f065e1604195832907c637fc7a641bf8ad614a4049822f00a6230c0df8faf07aa1a3c36883b51bd60f8c70388d08ad7014c446822f0d5a1b040c88247031a230a294c053111912fe24b88d8887b10842cc43fb84b239ba122c03310d506fe24b84bf11aa450446c409380122e440048093037e2f4c0048053119e065c12290a7148608bc08181dd203630f412385ab158d0916294874e837f05fc1a2860c812700245c88345001a0fec004805300720d145e988cf117a000c0cb8c3b087a30fc12290db000a1acc21382990dd2335c2b5881119d20c342c081bf012630f21fdc3fb068a003400480390c47290c30ac22f10c518360048bd30c1a26dc30a84a70909185600490e9187118360048b91006e283c01b800910ce30ec28390db0885181630a87128be3213452145cf806e00cc47f459d87aa16722e5c22f1ca517167d786d08b3b08cc03b405b80b6393c40f457985320a1a0a8c39b02a1154624a8c148a931934895453b892a30e226bc009187d0ff624a8bd687f700245c841458d4a1aa46718cd7061a026e5c48bff0c0a231a004c009016e0ff426b81448013002404d83fb1b3d14d661980331289148e01989308a2304cc41244f1a18a1aca270c6990c1a34121afc743128d097e0e68b78831300cc032409b86be026a0aac155045e097a04dc0090f4e1fac0048eb907360cf41ed84590136001c137831708d60e040c443c5878a30b207ec0fd171d134e1668c30896f1dbc355441f8062110a1e3c4930c65)) (q (ReplayFast.packedGroup 6 0x1404750864b006a20ac40f830d049a44ec4108c52849b1f2436d86711cea0fb4723824d07220e2c198854b05b50fd6750864b0c5a40c473543d394860b4c89d8c3e872b229c01a861511190df601a8a6d14ea0aa61c780a90d02285a0a3c38f1df1024e399818e80ff01fc5c6807f0012024c5d08147174e13745cf8421092e16644cd409380fe0aa4049837d092e1dca1bec14700fe2e6a154c07f08f9056e21b82a880ff01fc606807f02b626ca132c4e904ca1cba1aad09d1849056636185e302b1056e0a3807f02b643fc4248c1c85cf08bc2e2863a85533e748b0429f87be341a0adc15b00fe051c51f83ad185208bc88386ea82b701fc14f8c1f00fe24e40a382a9008a056c1348c25085e0df461181c706ee3c0c1ae42a9927200bc15282e7016228fa14fc14700fe30a414f84c912710a7e249893918460a941bb8045062e2cbc13483cf050e28fa03fc07f1362002426e882d028e01fc14f84dd104a10f4607429f80fe051c60d407f828e01fc26e89c1053e26d213cc02f051101fe8da84dd00a6051c0bf8279055201fc01b835510ce12445ac84d285530aa46178c2d072a24ec1c28317088a0f3c0cf802d006a039c8308a4101f615f21cac02f08890aa646688d9053f125c1aa427989ba051c2538d1f07e907562758d2d093a06c40d6830503aa09e2045c49d06ee022c7974213807a0e1410982a885130294492424186ee41ea0eec23319b5051e0a38c0d0012051c60889b109ba303c01b87cf182e07746098e07147a0f8c1e941dd8f9e305c607805311922e2c01b829f1055051e0ee8147171a002402982890f12266445d8b8f006e001434790eb06ca2e5c5cc824121720fec51342418cee289a0a3c1dd09b226cc20289b30482307c1a28147184e43ac61282311f5e1a3c1ca911d1c7e28fa26cc00902fe46d4144882d09b2136c24883f586aa0fd226dc559210a3ab404d90c9185a30cc43386f3006a4182144c00705110a9e7ce816681830fc406041dd83ba2e340048b911332014c4a98b8f006e22ec51380050c2e16cc3e7868f0c9617b45cb8e131ba208cc1ea83e3048e032c30c894c83bb0a9c0ee89b3080b28fc3648c1c83bb10144b08a41006e219c0ee44d9936a01fc1aa88b11f8910161938614872b00d443342a7854e26cc3008939005e44ec4338c2486b700bc49e42a786d60b041ad8989054e25821adc2c106d612943e2835b09b2219c524408b872a022a1adc289005a1852144c4a506ea0a22153c8db0c2907760bf807f06aa22c4248849516b231220a3c801183904be607863d165902fe05f87eb023902fe08e80bf001230340978345023a077405c800d017e00e40a341dd817e047400481dd1819086e24d87910a62136a0eec0bf025e09d41ac8147868a209404e40bf9b6e06443c28247017e04bc1a2811d043600340a3816903ba43bc4bd41479a3e07743c58146817f04bc1a28785048e086c0069099044e193405f8b9a84371e9c08e412f82461e146db824703221fec5c74123824644d208ec75f0239049e2118104823b086c608811d025e43ac6db81910f0a091c10d81271721086e08e812f043630346db819106ca43ac5c58c1718320fb437b8a3c843704746db81910f0a091c153812f06ca43ac3c2824706b636dc0c88785048e43ac10d435b972e2e641f68db5144d0c762478c1885070cac520420d87de11a46f4866f0ffd047608e8c11023a2e446db81910f0a091c09787cf024f463c61d411da26a04bc093831d06b6083408e8c0c841b07ec27c8eb1041a168c2758405050504761ad8785048e07ec3dc800d181e305c60c842307da04741dc859b0d0e1e5c3698d9718250d6e283812e86b300cc49b431d824e44d46078c151716125460a8db7032209d43028936824f049c6db81910f0a091c153d1491719049e89a812f0a0a049c15387b9116204bc006850703f61e141238db7032200e4211835907da04741dc859b0d0e1a246b48cbb0cf60e1c18e86d506b50a9e093812f1162049c282913518660a9c09745f187aa29022c2cead11d64322153c49d0ab229041178ead219241547a141278a0a44d40978585024d086e8188ec2824f049c00682a7043504761f6811d0a4d0d668c78c4e854f00e42118683092a1eac625421b824e00346db81910f0a091c13a87cf026e34f4761862d046232743898942824f0d641538db703221e1412381dd03f6402402080990436049c20c8d2b0932292a153c3591b6e1e140c8824703ba07ec80480410f0a36dc04c821b024e106415383871a2229ba282d135025e141445885f1025e2e4c5c78785048e2e641f687b9001a1afc34386d30a0e365c5cb435983f60d622f8c785048e07ec09787971dd2168c1c385071732132c5cb4505a26a2e3c5ca84950f0a091c09789490a0a1f3c5cb450587da3e8436085050ec51616250908486b305246eb41bf98321c7c60b412f825e304409781bf0c0e436c2f841bf972204be3af86af0f0a36dc1238191025e4524606412f8d5e181c3fe812f037e209484386f51072303a0dfc7fd025e1e1412381bf084a33dc14c83ed07de089c325867f19fe0edc1e7831706e20b7c5628eb1186506fe3c287fd186a0434867880d18a504be6db81910f0a091c006812f037e306a097c785048e36dc0c887fb092e10843f183ef025e) (ReplayFast.packedGroup 6 0x303c02281c4803b004460a804d003a004403f8075007e305c609823f02ae02940e681d3035a090c51e80ab046e1fc203acc1b092601d4221423f82ae24da026c01111910076008803f0582303a008c01d0022013427b8a1504d9013603f803f0022007411f87cf13de110c4db81351112013211fc011047e00fc00e863d136908fe00e89610022007403f823f049a26d211fc22f09ea13cc4df86eb136e26d42f48f78803b004400e803f039302e484e419f808a07aa00ec07f002200741a286170f9e0b6c01b85b519761a742218491092e03fe1c68c52803b01fc01f80ff033e30ac466801d088600bc49d8dcd03920bdc52083cf0d0a2b1411788048393373417b83cf1e362b1200ec07f01fe067c0088c2b119a30d42488d1f003a00bc3a1823f0f9a30aa00ec5011f3216d400e86d9197630b40e4823f871a30ca0e4c3ed1cea1e7c723419f802200fc03f819f09460724017823f1cae24f211fc4a3071a08fa03ac4690cde176403a423f808a128c4a8802f1cae25120e4c07f007e07240084205871a30f20e4c443033f01140cf802f03921dd41d6893c839300bc248838d1cae07220e7cc530926312a0e4c947128a124c2f48940833f188c2da8cbb0d6633ec002849106f60e34629849303d6312a07fc7cf002101d60cf83330093005c03a8d8e803b16d465d8f990d7618b407f40118092004400e8161937a26d442984970cba2702024c07f009200fc0088161046200dc0868319079a185c3ed882f103e125c32585a1040a09cc6e48cdf07c60abc1688e610539058603f8049002200743f5861709a6021a024c011003a01fc02481c9005e24ec3d4803e809300746184011802226dc01f8011003a26f44da804910ce00cc47e804d85ee25d2024c01100fe007444489b480230584024804d046200fc0868011006e185c3ed882f103e21243258205092e125466f82d1039d004601f816105ee013400e807f119a30ac56280111866084c6178365186a0b9c5204161809a01fc00e803f02c208c40868319047e00dc30b87db105e207c325820504e6337c16882af0b42212424b829d90ca153a11fc93b005e07267cc903282c31564118810d063207240b091ab093a156449d8c2b186600bc2c241618ab208c4086831902c2072601b86170fb620bc40f864b0d9e08141398cdf055e0b442d0829d0c9e416432d4161846224ec0a18c2e809b013403f801d02c230c401b838f187631442698fb882c305841c291ab18763d3c6274161987630c46248495087e051e1b28c4e809b01fc00e804d187630c4628894309a60e3c366404d91aa01348d58c3b18622164627404d9892250c0b083731861007601f8045009a0b0422c81c50486074c0a3896304f6007441389bd1376160c4e04147807e013402281c5028e11640e48941005e219a0e4c23108b20b040a189470926214a0a3c4592062250c0a18c48809b051c01f8045038a26ec01f8045058207140a389bd04623de44e0858302ae074c47e827b0fb6007425c8827009a08fc05587f2828f00fc02281c5039230e403f803f028e0b0402281c5039230ec118877702ae074c49e8779014a00743f98827047e02aa0e4c03f008a07140e4823106160e440ab8940872300bc431430b839200fc0ab823102860b044a382e7120d072601f8045038a31240e481571285072601781cd20621f6a0a3c875028e233c02281c9075a223446a88d305ce23620e4c1c90f0e110a0e4c8d909260724002802f038a21b20e4c6710d1e07ac4694147808a10ec83d81c106f2235443a88d310d608c40a1c02f078102c624e8142807f02c401f8b2c815300bc491403f816226c4058807f007e072460780a90d02051c3e78c1a839302c401f807f182e072460882cf981e02a434081470fd6306a0e4cc0f06c20724248880301a1072601a80a90ce21a3c0e48c650cee29620e4c69d08bd00fe03f80b1007e07243e98c10839302a4251868f0ce22d643818c18807f02c446482cf1822305c03f8ea1061600fc3f58937147a07243ec8c1506630f3c797430b8fd6306c0e2881d18290716741830b09da13ac26881c4859f01fc19884a3059d0cc601a85b50ba602a43478671000e1c0c60c836518361edc21281e7079e465c1f1831515820cbc1ff42cf80fe02a460b837b18320d9460d82cf0f6d0726316903f14b6124c04340b18162262405881c9136a3f443598cd710ce26f43e78961060227020e4c1c90fa60cc21c5c6ab0c9a0c044b04331839202c403f89b705a71f3c4e082d31376127c2f48b59137d0b4e249873f104226fa0e4c07f01620b4c4de82310392270414c881b08b2236a0e4c4a50cbe0722169c9b7137a08c416989c105323a5440d83cf1a0e236a169c231094a0b4c0e4c1c913750b4e2f491ab137d07263108e5711f902c60e4807f01620b4a16dd0db010d0b4e00687c90d0200d43e782d3028e185452642d3986a0b4c52041c980fe02c41fa800c81630cc40e482db053e17ac509814f162602c216dc2db0663072403f87d307e90936251846e81ff420c199819f1c8e0ccc240870f197e03fa0e4c07f072a09341988b3300fe0c64509822f09460e3459d855d0bd2345c0e4814f0fb50cc61ca824d05b72ce425188671cae053a126c3f507a61f24347824d045e128c1c6832921fa292a126c3190b42))) (q (q (ReplayFast.packedGroup 6 0x2e3c0068fd1055107565c78037071e0084557803707de11d46fc85bc838b024c008807f038a22fc4548baf071e00dc25086170b6a084465d8bbb10062efc6cc8087154e12540ea8bbc838b01fc00880931152071411f8eeb06ca0cbc3a38bb6847f01fc00881c506ca2edc425823e838b0fb46e48b8e812700440e2826d04e622fc495807f071e00dc00886f90dba084433d81e9177606bc5de80930f2109ce03f838f006e00441398021125e230436e821117861e440f4809284e71be433d83450e0a03b47dc426d80fe07141c78037068a004418c86f90cf609b445f892b0dba08440d781e917760c3c5de426d80fe071401b85b51976004434e8948847f00441b28bc4838b004411f8b8f002245540088b9100fe3e64367800500fe00442518a27124e2e6c2b5915306f62e645ac81c5172e18ec5ca423f80fe00443e7823f175e24a40178a2b176a1ce41b28bb6848700448aa423f80222e440088a270f9e08fc1608b0c847f2e5c0f3c2330e31074e1f781e6839b2504249894683830fbc1f68af6835f0e3c36140758a7630aa01fca4b071a2922008c03f002226c201fc01100fe00fc03a81ad035e1fac4128160835f004401f8075035a126c0d78543088506be2a1807f035e30440dfc00511cd05861e68c0e80eb00444aa8011007e01fc0d5881500ea3cb4055c443005e24da03ac4910162304439887cf027218bc055403f802201fc01f8075059e0032054c551181d01d601f87a1002200fc03f8f2d0fd602c403a403f802201fc01f849b025e0584608800511ce02a40d7c825210a30620b0c07f007e04bc24d801122e60ddc1978317079e3044026c0050bfa1a3c3da403f802201fc01f87cf016201340069087015101363e780b11e5a01d201fc01100fe00fc0069087009a0584630806518d105861b08c0e809b20946088365009a303a01fc01118223cb401f8d3d0c5a02aa09cc0b106ca239c60c40a9879a11a469e8c6080eb11a42218ea10151004603a801100fe04e41a28161229e04d43f58fc90139058609c834500ea004403f800d02c21f3c0b489df138d0586008807502720d140b04139802201d409c87d3136904e609c87a102c104e60d787eb1ef101d6008807f027201d40b487eb006e3e64316864b1f5a0b341e64075908608bc03a413980fe004409c81690f4206fc8a7846d1f320a020dfc00d1d420a0209cc01100fe04e40e6800d229e11b47cc81c082733cb409c81ab8172205209cc7d3007e1fac7cc80050c5a192c7358fad0d5604e42498c50802306ac4db8011035609b2008c07f002206ac0df89ef0f9e46ac4de89bf04623ebc3478f4312c106fe314826c835f214c4de41ab802201fc0d58345079a436c3e78847187506ae30b862d006e192c7358615071e00841944075806e34ac221401183a601d44da801100c225b40d68f2d094609ec0df82ed032206bc0d591b302de18bc11f8f790d5508fe3e7843b20420d9415089630c3e37520e9c07503a626d43008731092209b20e9c075136e01d44da898911b601fc7cc82d30c5a192c7d689bc8363236c4c4407580fe01d40d8823f0e7a043479681d31dd60e141978317079e343483041d3a0c22904419884d18660d9468f41b180ea01fc0e983ad025e3e64316864b0362110c7d690db0f9e323a0d8c12f0b6617b4002868f1f32192c3168385062e0f3c1d6800d0cae3eb40d841d380ea074c03f423f9e5a30aa0e9cf2d001a07367508035038318b43258fad039901d603f8075038206b42368c2b1f3218b43258fad000a239c30a81d2842730cc3e38c3083a729bc3e38a6c838301d403f8011038230ac1ad896d037e3e6448641c1838211b422241cd98621f3c0a941c1808a25b425181bf032207040178907122608bc1f78faf1ff9070630a8f990ca23a8a0dfc18d031607cc6c0870a82b30014347867102b101d603f8075025e3e64325862d1f5a0014735822f148606c6347867111ce0564006837d0f8e29ba0acc49b22e60ddc1978317079e0edc20c8ee106cd04be0168035054a003203ac07f007e3e64316864b0c2a39ac328816f032206341238a13044e0a64194403f91b6053a00fc385003b17e418b4011802226c403f8011003a01d401f816918221f1c3e780d1071e00dc097838f003d04be3308c7a807f01fc03a801d002200fc09780b90b860f7c86983e3087210641a78cce825f01fc03a801d002200fc3e788c918220d3c1c78037025e3ee463b412f8a3e0e3c0ac8ac1016a1cf449b4075803a004401f810d025e00fc0088075181e06b60228433038101d600e801100ea20846074075802201d46078c11094600fc022807f0022254460c407580ea0044058cc1b0926305203ac01d002244ec607401d80ea0074008807f01a20f3203ac01d00ea00fc03f91751cc102ae60b8c15209e24da03ac07f0022007403a80ab18da125c1e640ab80ea01fc00e838f002200fc055879109fe232428f8ac1016a13a439e81e9068a209401b8c1b126e10840528ece81570e3c464851f158202d439e8c1502b224da03ac011182201d48d5807f003a004401f88c9037e46ac24e807f071e00dc8cd8c1918262b0434e821309d602c45f881b10cce24dc1b881ad060a17742c88ccd1b9501d60088c11002201fc00e8365009b305460c8495087d0076008803f003a) (ReplayFast.packedGroup 6 0x15dc56344b99852307c2bb8c1c8583347c1608c39185e2b2c39082bb166d08fe25182a681cb09541f780e5047e0aa201fc03f126e1e7401f8c0d182208140df849f8f8e3062102c02d00660a94607415b893e056a01fc507007e24e4102802d054a0af409a872112260aa43378cff0eba1e9c49e42058df61f1c4a2419f89220e34049403f8f3a00fc016803309d900fe280800508861bec338868f0922081401f838d184e314c049856b033e12e2276c2a509cb30ac09a82bd183a29043908ac5051709541f7828b0551136e3908a1289b309543a544d18922029a264c4dd147d13065268497148112e625c8b38897f24f461f8c110eaa2cca25cc38d1675121e2588b3712820a1c626447d92261e64562437b936e26c41bd89be804b05e47958d87004910ce0198799101e10cc2a0447581e6110a236c00915da0574574446b826a110a19fc57716610b9e19f82e688bf31042498c46853b0a74606444589ba2b0a21fc8d90926234a21ecc510926312221dc387002510d63198912842b08540f28ccb05fe151c0e144338c6e428a218c4dd07a510be26e80a8883b154c245440589ba01d21ffc037006624021fad0e712e90f4e616849518810f0625085a50ade0234260437b8a920dea1d2c63307210e56611849518390e4660f8c1d05760df6597872115850dce0b28ace86c30acc608435d8e2a2cca1a7c19104f10ca663081bf18c90c8e191849500ea1c54625432398561c546194311936e1c544df42cf859e30aa187c039171d0c2e018859e85e300bc0df42e79946124c64f42db862211fa0b0c16113610b4e0478c3485a30aec59e42cf92761cb44da42c19846313461c8c2f0a5626ea15ec137086a2cc209ac13508da26d2159cac1041a3032096c17b03da042409642af848e06741998def0a520abc240427d894e124c058827d18510abe1f1846b1f050aa631b864b22450a7626e8c0e850318cc563427d9a3e1dd446c8f2d128e00bc232805b19761acc0b28cfb00c202146fa427b80663372139c009105906c6159856081e703cc0d841819a56121a0a8c52317a1053e0048150823b004415e409b82d6026a07ac04509c903ce01a814e817f01bc5bf407b817e0042037c11d002101ae05b80f2804326640358b9100222de40108b8d09ba01bc03d8507048603d203dc4dd171e137407e81810f5a2e6a037c021171a01bc03d8849092a01bc1398b9504f622c4482427390921254139806e84f72e544938b9300a62e2c45888bb1732119465983a484e72e545cb8053171622c477588bb120a2e6419782f1172509960b1868f20d10786210827c80df01bc07e80f58302110a037c953004301ac5c8806f01ea00841e683450a0e090a07ac06f01ea2e3c2518b9907da345c8aa81be81eb20845c7406f81ea0784035801100dd07860088b79171603d403d838f06ca2e5c4c58b9881eb01ac5c880f503c1060601b8b8e81eb03d42518379075a3af47a8826d070e10642348ff50e6903d65c5915502b209b4299408587c6091c2d985d10df2349c05280130636005c00a818101f203d40424013848e00bc2d985d1014a1b742318181027e44bc009423f99fe1d720f0cb8f00430e3c01b8021173501ae3d2806b094620c40f082078946029a0f0c01116f22e645c5845922aa078200ec377003901ae0088b8b00d613ec3c8824304f506ce05c826e80d706cc121806b16f106ce5bc8b8f0366141c01b8b9903c32e5c513823311dd06ce07e806b971e01ac5cc8b97144e095c6e881b30c9501ae1ef806a83bf021c1fb8a6683ab2a9c0048aa2825f0d4c320919906a2466a08bc093088503b687c8ac48127045c619407f948e124c526406195a2124c5654023897e2332008c02300222e2a011c01100462662028c3f70d8e396a011c01100a2008c07e827b00fd008e028801100463cb43d081ab04da1c9a011c07f002201440498061025e45cc0d6861301da3fcc0118264825f01fc00880511e5a09b4378892681db2e6c5c88b0d153e0a641eb406180220144796806106ee06b418b83cf17362e444938b0d0af2289a030c01100a201fc030804504da128c5c8895117310186008805100fe09b45cd8b910c1a2e62028c0ed00fe004403087cf03c20d943f5805103be04bc496802d03a9077e0ef838f17322e5c5c99029153d077e5d78bb517622edc55286e31bf212b2097c0ed03c2014403f801106ca1fac097800d03be0aa45c841df975e06fc5db405186ca1284796917306ee090430983170862112410381df00a20d9c8d080230cb1077e1bb8365094210c4224836706ba468427684d103be0be46ea41e18fd6078411f80111721090e0e28b8e83c301fc00888011e5a090c3e781d597322e442c08b9681db01fc18c827301da0e1477583170bf20d0a076c1e103aa004403f80ed04f70f345c7427383c2024c03f801104f609cc0b480b7171e00dc1c786170b6a192c65d8a271176249c5cb8463064610746e8427b83c2024c03f801104e62e3c0ae838f006e16d465d8a9f1b322e62139c1e100fe00445c78037172a1be433d81af124d03b60768bb909262eca0f0c4a31cae024c3d081ab03aa01fc00881e11f32021c136c56d173507563f58092838b12545ca4093812607140ea8f2d00fe00445d78bc1079907560e2809300fe004479681d505ee)) (q (ReplayFast.packedGroup 6 0x12c467888d11b2059444c856b114e25b401187ad1199012e467888d11b2232c2b588a7009600bc43a872101ca2262025c8cf119623640b288990e4221d429588cd02b2234c13e8532807f0f7c84e8e27062a02dc22083d90686038c204401380961374009804b001200fc6078a3d126e305c60883d50066104c0a280050b66099459685dd0832080c4d880a50d560d441a684630b72016409f81c702620a140944013802613740254013809600fc0048085026a00142e081650d1e18dc100809106ca26fc61e8c33128a292c5678c4f00b6099470983e308860d440094091810a04d42e086370402059408b81350b82192c221835f098203b42698fc91dde100421d8dd0810b00248da8091000a17040b280850d1e18dc1008365187a30cc5258acf189e19dc0fa4091857a0a0c390836904aa0a540ce8822810b17040b286370402045c221909301d9012e0258085012204dc3f38937181a304406cc139005e00c44d8857116590246042804b007e303c51e8937181a305c019836518321ce43f58c10810b00fc025809101b21f9c2528801025a0614042802d005e0cfa042c185000a170434786370c9608045258373184e30f44df8dd1010a384a09bd1730b1e0d0c27591a081b300fc02580910fce129406c8803030a00c409b8a43147e1c545254185927224f438a8944826f1f9c09681370ae2054e1ae8b3a826f08cc1be8c1f04aa1872096cc25189e1c5461d40d98fce05942d985c10bda18dc1008801189e292c5678945187a08cc39083d519da2cea048c091026a012c0b285c10c6e192c10080d92242207a06cc135109e0d945678c27128a03644df4091807e012c09682bd05060a2c390843906c202441b4412d8b8218dc100812d028e1e8c2e086370402192c2d985ed02ca08cc6e88247026e2cc449d8ac5186633b403583d5185504de2e082330c6e08042d985ed000a1a3c0b28365159e2cec4a2867719da30f41e784fd016e09ba096c5c10c6e0804390836506e502461198255079e024206cc0851b9102ae199821e809700fc0258c1b147a24dc06c801d0162305440e8443015617642fa8819005a26c4596872115820acc1fc8c11058610dc05c812c81b3209406c404b807e054c0168137054a012c16e83f5030a088c0f6914a8447251c01789c083db03cc01682a503da00bc4a081cd06561f941ad8257040e25120f6c9bb1ef20cac3f289b704ae10dc17289be830b45344a1404b807e05fc067825504460b0c0bd81ed0322435472e818505f20bfc31b863504ce176466b804b1ba229341e38a46809729244a180fb0536012c3fb42dd85ba0dec483803104b50dee119837b0a2a2a2c0308ad115961f9435285830656095c3508ac7159e142c21b80b909f638d21bdc2330e821c8425f83d5090e0cac4a3803116790cae24986650c750b766288a490656250a0cdc39907d504de0a9803f026a04dc15e80710e420d841b4828304aa374407d86471a7e32cc87180d71962061422d82dd0336190c78543698fde2b121b0cacd184a250c2198c3086572b34403872120be15ac59c41538b8218dc002868f007e054c251801d04020cac6288c53149a31340538c3f088641a413e841909ce2702195c5c10c6e08040b2864b000a1a3c195881d1282291c6118acb1896374411980a7076630e42588e130e4202144dd432b959a313c5248943087a029c61d856b0e5a2ce439089bc82a700fc0a985c10c6e08040b2864b000a1a3c1958c5118522b446298a4d128e30d40ae8dd1187e19dc7098b3d010a1c844e0432b8b8218dc10080050d1e110c26084970426024c119815d0766436c193c56720d10bce3908b3b166201ac59982bf884241a212dc4db13f9007600e834322e5085677891331cfa122a101c009182228f43908ac100ca096c60a9151183100fe6a9803e83eb1c8459d403f807e07d449b8145006600bc6078203136105160048c11000a1a3c34084dd183620940a28c0e83eb13740fa4203872e0da440341f58012080c09a82bd064e46d439082150a6a13cc8a183e1035e390418b839b1b3e11342c48513057e32e4179814d03ea137a10ac215065600cc49e89130f7e24fa10acc2b14822b143df8c2c84071bec0cf8442835f0e04101403f807e06bc10a87cb031104e600281390885062649b8c150312303a10ac1af007e02c449b837b042a00bc01889b1165a18f4390836086f724dc05880d981b2303a10ac0b1088506be01f82150f9606ba19fc37b136506be11f81af051704d415e84e50e420cac0198939127a0a2c48941af847e0cfc37d81af06ca30f461989450d2e2cea0d7c0050d021bec11f833f06ca30cc1b98945184e06bc3908310867f30e4611871506ca312a11fc4f507be42747138315016e11042c683d90a2610242a68342842b085419f802d047d12e64108ace867f00fc37d844305a31244167c38d039d085610a84f707be427471380b9016e113415e851902ca17041148ad11516192c1864215842a04d415e84e50e420cac0198947127224f4489842104aa1dfa10ac03f1a3e059400285c10df619c434786810c960b0410a8947127a051449d42159a3e05fc25c84ed042a1c8416786df136e15dc4e042159a3e085461a82d1187d085619f830d045205f40bd8215149615ac61e433f867e2cca276cad1158a) (ReplayFast.packedGroup 6 0x5843958009012e01d468f849508620d9462480e11895025e0b086ab036606dc390876f012e00e44c741b78366156409b80090d521ad40b08633236a0a045668ac90d261f940ee83e3048e418a0d9c165026e1cac00486a919f617cc35581610c6606cc390876f012e1bb401c824704ae07b459c41b38502058e5688acd06562b2a0b0c165026e1cac0048a3d182e10bc608869308d20f8c30b8d9f136104de0b281370e5605840db81b301ca07d460f89b30d5600dc0b141f582ca04dc3958161036e06cc07281f5043a1aa435583cd0be626dc4de82bb02c63bf41ea8233052e26240168419019a0a4405a8e6c83eb1aa41e68cfb138226dc15f89bc836f060451f83cd12c106ce09b81650e5606cc1ca89b3006e12da0d9c7eb026e05840b2872b1a3e1aa41e681b319ae27044de82f704660c344c4416182ca1cac60680a902c104de0b2872b036e34ac51e8a3f0c6604dc4fe8891148506de0fa8201036e059439580e5074906de0b2872b03ea080407281b70406087614087150c66025c3548acd159e091c35a823307aa1a4c28483e30a7a4642101c0970d561c8412b876f0072261a100c7eb036d07d60b2872b03c6304405482b305761c8459641e388b205920dbc1b702ca1cac68f81e30c660e4404b82470d52335c35585c71c9a33ec2f9859f058200e40f68b390e422b320f6c1650e56347c0f6869306560f8c59e8d8d15a107b611981650e56347c61f82f30501078e0b28891036705943958d1f0d521aac3198cd70b8e2b345688acb1c9a08cc56780ad061a13ec1e781b3151506de0b2872b182e305460d85c919f60afc22c8c1081cb347c0728394836b0d944c141898606397c1154185833a3dc42da87590ce21af465982ae82cb004c02d8053181e28f449b8c17181a00cc0b28c111ee21ce43478c19057e0d9460d41658f1e016c0c4415b967600c44a2414d89de06d40f14147884a2cc204cc14d013104de1e682bb041a04ce12d8960825b0f543929036821305f4084817a822f30c461a8c2f015b160c2498f530d49021637e86ce80f3389c1ef8f71088218fa02dc01300a6016a02ec2bb04b5016e02d8085015a124402e87e70f4240440e68031014e1bec0e7405d826e02b4042805b022e01e402e803116661c544c3407986ca061202ec05b010a02b40098029026e045c04886fb130e1be42f086b30be620045258861189630f402e8967025901761f08133062e0c547088371065e3904228805d00f212a440441178922045c8088775039a00c438a8f710d660b4434785f3087a059c1e7808f2076293208bc2a506ee45cc0168317065e045c1e7804d166504de05680130052021402d8939026e1f9c3d0855a826f308451f8c1f026e0d9461382570e6e22da09bcb2f04d230a41438331220d02b6042805b015a04dc2cf80f30e8210d40188633151500a610e8028826f021405687e700b624e45978269006215045618741115902b6042805b015a129409b802d054d04de2cf8939083e2cba056c08500b602b409b802d01e60a9407380bb019e0b740a38031127a06142c389470baa13cc0a9c4251075051e4108152826f016c2cf80ac822f1acc3078f710d1e0ddc8b98317065e0f3c7a0838706ce10641db8a43127a441461f40ad947e24e45978c1f04d230a421284e0810b016c15e8085026e1bec056878f1a3e0d946198495189502b60568d1f01cb0d9419140ad857a1acc2f98f710da21a3c37d84a7015a0394520893b166230ac2838147099a40ba072cf710d1e261c42b8ec90a0e051c1ea87a2815b1acc2f985c10c96436c0cf84c106be134c11983d520d2142c6e883b319da093c0d8408580b60af40b2859f147e24e460e8ac3010a02dc1aa878f184609ec3f2841904ae0b946134085965e307415d8c1e80b7045c02d896d0eda0394056808502ca0aa43378cff0eba05161ad89b6810b25b41fa80850df60d9456740e5808a0a940728145055219bc67f875d0ae21dd20a2c571010903962b8855a80b7045c09b805b1a3e0d94191806b0df630cc0328c4a80b7045c3c7810d026e039409a86fb00b60c4461981398cf21d1a02dc137026a3dc4368868f027230ac52081350b82192c37d84a709220e3402d8213099a0c9c1124139826e04d47b886d10d1e129c24b805b826a12441b2838d21b63f242698a4d06be016c119906907aa142c12781b10765039608687a70f721c8407281650df608d407641379272307487f803306ca1bec6134117822e25b409b80ad0b3e18cc1fa40ad927226cc561802f015904de08b801312da04dc01486ab0c66171c3268ac31c9a167c56784b907420b7209bc1ad022f1aac08b81350009045e31986ab0f4e0e443908f7101cb0da4154866f19fe1d7449e8033185502b612a805a81230a941bb9173005a0cbc2fe8d45070e02b2014c1b71e8e0d047958d87005102164b68045054a0182035c2bd0f4e04d2025c04502b5004e00988c90026012c446806b001208fc3f388d5119a08cc12288ef11ae1284053406b80d6233c8da88d1111a354c1b288d501c2235a035c8cf11961c541b288d680b3226c455872110f1012e009804b00b209143b688cc80b322340b285b30b8222642f686370c9602dc100909d11ae23541198dd1048e01aa025c01310d6012c02c824509ba233202cc01310d6)))) (q (q (q (ReplayFast.packedGroup 6 0x14c5e7802917ba11ec2498bd117ae0e4c1d689a303ea24c2014c7cf17b200a45e8849517ae1e4427c8bcd032a2f545ed81b31e8628c20d9cbdb0d0a1a840ee8a30832b0d040dc40298f9e2f642488195126206cc403839309ce0e642b891b9083215cc58e8ee3005228c44fb8b788367268c0ca81110fd213e40f141958922395a0c9c239011a05e40be823b013d024611c81f303f202340488304829b093479681a91e1a05b40bd8f2b029a07920b6c1a902f6432c2458f310a1e154a099c06f16f101ae0538345026601ac09980a7079a04dc1a28013088600e400680b90f4e0bdc84e897504aa25ea099c13701c2029c35486a519ae338c0998c3f1486110c3708301203e00b401990a7119e2ccc0cc893d125a25a461b4133814e0d14099844306a600b415e892d06d104ce05382bb01c2029c0998b3d007a0d4c4968ad08267029c3548cfb0a563a641f78133014e03843548cd7026e20d412784430d5a064c0ca81991f0a33ec74c83e907de102c1e781ef0d321ac418c85a1068a000418b838906960e143318695058216b425a413781c2029c0098b9b0d5233ec09b8b9108423a6424c83e307de2e6451382bf172e13cc2cf81bd005a42e4073413781c2004c5cd80a70d52335c0108345144e04dc5cb8233061a1e9c00641378c4a32ec3548013068a0f7c27b8dc70832425c14c800d01721cf435b41019d763a62070c0030026029c070884506321684010807106ca2e6412b81010d821bbc3128cb302da32c2070c013000600842ac80a7068a06c413984a11b3e0f8c3e28a270d262e5a053c3450026125c0538003026e06c413982430026000c2838b97004222c42cb8a27173203845c941378026029c0018345048604dc053800300261ec45c84137814e000c0098491038a08140d987c511622e5c5138b9907aa04da102c0a7038a000c1d7879109f208120e2c003002607120ffc64107da20f434541178b521e5a053c1ff092e06c424b8117006e00e401980a70c8227043c187a7187d029e1a28d1f092e12441a2801301fa024c4a380a7003e05bc62341178446045c2d98ce3092e0d14009822d17960b9c117868d203e1d3c6548191041623e2116c5b319c6125c248834500260e3407e8d1f059a1a3480f88bd188e064446c820b868243da08bc491092e12540098a2f150a0e34053820b150605bc53b874f022e29fc29288968447125c0098b9b11de0d1411784c083ff125c0ff422188ba07fe1a2822103fe026c4124221802603f20ffc49109ae0e340ff833d236a088453f8ca711ea31cc0cb88bd06ae1a6a110c009033205bc63c8a5b11be08dc34d83570e9d07fe11184d709220e347af8053001208848da8eb903fe08b4105816f203623d2116cc7914b6237c7f18c728447088404d8c1a83ff28344c28b0903fe2282110c0131d7200820ffc197046e00dc417416f843a088c10e800302de29320f7c293045a08920b7c1990a8a1aa437386ab0c5e1d5c124824f08d2185c0b8816f045a08840ff856903de16bc6814223800643ba10ec68d0332407c316861719fe338c31883450006004c01c8e91001a091c1a286a5092e0d5c61f90f90e463f22102c01300422e641f687c308f22e6c343801b0d7e1ee458642038ae22c720b0c3d502c1080655d83d513f507d6017815883db2ca43dc41eb892e123a095c12b02f2083c0be41e3837e2f6a0dbc013171906ce0098003172506c60098b8d000630a20b2c55f0a15058611b84af1e8501de03b8df9043d054e35e847e828f1e64499406b80d6110a09bc3ed221e3dac7538687065e0e1c36982b4815b0fdc73286390a5a18d41978387138902863378cff03d50176210814680b7139c1de8166804b08dc0564013804a3cb4012805b01423d9c009405b80b60094050805d181a24dc0b08c1080bb028401285eb00b9036614c81528143016c06c802500ba20843e580a10162303418e8c10814301743e9802480f30e6c050402580f203640124091847605f2012c02500f30b2c02e4025804a016c607402580b6303403c8025012200cc0df805d00b6127a048c05b126d009602d8025182901e602d802500ba24dc019807918b6315c84e8e270a0e02e41b88c5f07562cfa03cc93700660014048805d09ea01e46084091904a3044340867100ba13dc3b4402580b6303401284a7015202446074025894e017484e84f71c4e0f7c05c80b7062a0af422083d9089a102428991090a7a3db41a180250322016c02e83d907c60f7c18a832f000a3ef435e848118b10126199866f0bb2012208bc413103e00141d98837049e1b440d8850a8123110c01c80330b9e248c4a5872106a6245202ec09100ba0dac04880d980a6004a048c05d01223cb402d409180ba3cb408b805d026e24dc6088c0d0122036209bc11700ba24dc6088c0d026e05861028158826f306c60a80b1103a0acc40c896d1659045e3b6805c81cb421c596405d82ca1cac02e8c0f099a30c452081e318560f5408b813701ca294461980e1236a0f4a09bcc3107aa045c3f286930556091c12b83e30a7a464461940978fd6347a02ec05d02c2059439580971a3e12547e28365006e1bec625409780ba05840b286330d56025c3728fd10edd025e02e8975006e1dba02ec16102ca04dc3958009012e0604521863300b9025e09b8165236a) (ReplayFast.packedGroup 6 0x268a024c00b008e3de401489a280170124280800b008e048c00881a91e5a05e4161817a8093002c023812300221244024843d22860532024c4910246004474e84f9029900d6854806e8017011c00580350052124426e8c21179e048c00886c5184a01248428c2709921f9c60f8c0d03ba1a842d9404989ba00a45e78123136600bc7968938806b011c26e855a8017008c005845f00c201d4009826d00fe00d40e78115016100d6023806100ea01fc04480352022008c009826d033a124407a838d0eea10f434d8eaf083218b427380491ef10226011806100ea061430581ce80eb2f742498bd680c30224030849100ea1dd4418843d0046025c0e781ab0161025e1038046811301d43ba804702463de40118333016e18040e6802f014a11941d382790ba6179c1f18191002a062c07c81e90a2e03c203ac0230666011c0918f2d039a3de40178cbf00c20e9c13c83ed03223fcc0e7400b808e00a404b808900ea002c04b806f00460ccc02388a912da04cc49e8b33024600c415b89b703220a22099c491008e421401188a90666048c15b80f3032216fc054c94504f226fa005c0230666025c02380290ab2002c2488bd717a61f145ec8801179a2f6c1f68e470a7e199c336869f19f61b5c68083b50772365c29083d104a61154863409780ea1034023407580ea1f9c0234075808e00a4011849100ea01ec0998bd717aa2ac45e98bcd06660fbc1d38ff10e921d44016841904be08c41b687cb06f224d203ac047005201d4044cbd5186e048c4dc880111523114178893e80eb01d40238089158e0fb44008ace8113011c1f783f7011101d601183330922011c362807518222b1c61d84ad0113200461e4075808e008c6f78cbb005201d4558812312ea1194454891280eb008c1998cbf00460ccc7f88491008e1064016837506d9011e023807b008e02247e28db703520f4c0548d1f0922011c0448fc503f636dc0d485df0b4630cc2cd8023090a0e543c282470666025c03a83ed1c8e364429340a9808e02247e28485072a36dc0fd8d1f092212540b281a90bbe168c62580a903fe1fac03a416580f6011e02383fd008e2f42044c0711a3e00440b280891aa624ec0e282d51662060461841c5802212440e58dcf0046003c0738765034a0ada0c0c1c5072a02a4004840503ce06020e5c1f91c8a0bb20e2c0710022347c24881c509f23a72031c2390ec2018a0e2c165011224ec03880110152008c2488c33038a06a461681cb158a06ac61882ed0ec1072e011808900e200440b2893b038a06a46168333034606940c88c33001e2fc43b087651862395435d874501cd071661980a900461244854818d05da30b40e2825d00c50716562826b035608e461841ab866612b2044c0a900e200440b284951282347c011800f09221f3c3f58365189201d462581ab072a0adc8da81a521f60bb404f808922360b1438441ab892a0e3c68884cb084609643b882f715950596011807100220adc700832f069d011e68f80130006090a014c0130395008e014802301ba00a40118013008d050e3b58d9681bb000c00981cb01c22e3a026d1070361008e014801301ba01340118d1f01fa436c260805321fe050c20783850f9a0f1418b819f03320f3c26980ff104a01ac61a41438356004c07e8d1f092e050c01682bd125a2b146078707045e0b5c1094143892e004c07e8d1f1ee206fc34786d104260f5411b816520d1013606e8029009a236446784dd0926232c4698377075a1c4443581f510e903fe11b869b1d5e157c7c3404d8026124426e804d04da1dd40a1807f038a01144b6806101fe124c88383ef23121bdc2e38c491cca0b3a07fc4dd092230a41f791890dee171c6288e6501fd07160269011038a00d601a80311ef21c5c0e641c5809a050c248875b1ef2023c72b81cc8287004c026826d03321ef422f408f902e18b4009826d0e2620bc523822f0161013626e837707260eb48b98d61035a03cc197801300420c5c1e780050d1e01340d88c1f011e243a026c317079e12440268a43186e1a3460840dd8052004c0a180231a3e03f4260815d0126037400680b9213a06541e287bb1049037606e81ab986a029c41240dd9a3e0574049801301fa125c0d5840f070a30b418b8e27079e037461841ab892e004c07e893b0b56335c1808824828700240148143092606ac00e88d28357124c00984910f4220c40e28a47172a31244a082370356404401887d9105e0f3c0cc8e371881050e014801309222e6c3d08831149a10f411b81c5039a31343108143167a1e9c7bc41c586f210ac7a840298052071409180110dfe08140f7843e840b082c10287eb119d08160e284dd0416232c2488029040a004436288a9210a21d446a886b11ae00bc39c888c841700a410286ff002108160e28123005107be0e2802903de07ce091801083df071401484dd06ee0c220f2c4dd0039071601481c5092206e401188c9111a01ec86f88cf03662344283915111aa235c1ea86e3029e22620d9ce9d09f206ca0f1c1d104c202320e2cd1f098e1bfc3f5806e837b1bfc03741b98dfe01ea0a7cbf1056e06941c0858f011a1312075cd9f0f0a07ec0a781f101d609d20d9ce9d035213d42458f31083900a6461802917a606cc5e8847b092a13f43c88bd6836700a45e987a117ae124c3f38bdc8053)) (q (ReplayFast.packedGroup 6 0x45446194097809601140058023015a0cbc1998097185902b60408559005e04347b1866d0dae17fc1fb804b0016303c259825900a208a406f8527055a119c230813500e21952040d0ff104a01fc050808107ee3d8c12c80510cda1b5c2b18c348143012c022800b00460cbc19983c5012f06a424640818016024c0ae90db07de3f543368cfb033e134c70984c080ff005c562404b80f60112017c02f0016012c3d8800b008a005c01190ff104a05740b4807b012605b426983c503562b12025c02f002e012c87f90db0b6a001465d868f0eba2b12025c02f1856011400591ab005e01bc00b849100960f3c2838315065e06cc03e8ae318aa320c6138c2104b20fc40a1407d808a002c8d5801703823ef2025c045001646ac0178017183a070420a4049808a002c1898317065e0f3c02491ab183a30ac00b81c11bcd012600b90ff21b634345624045808a00bc024804509ba007400b8bcd15622f3c58e8f990b6a00143258cbb0d1e012c00e80171562002c5ee877d03a6396c5e9806182ba2f6a025c01d0016197c3ae8bd2809300745e8801d09ba00b400b800b15622f3c0258b1d00c2044402489a280c3007400584911d0e0dfc7a483871d7e10647838bd2809700740058031227e0204498404597a2007600e804500061304025801d00160e4c4b0404b803a005c4fe80450006008c00e800b149a01841d78a3d0676406c50990312092012a030c01d09ba28fc521807d14790076009801d00c203f403cc0dd171501860108393001501261cc8e82803b007400b8079000601240118197158e2b440308acd10422b3c0818ac080f301e401180fb003a065c2488c110e023f8460c838d182d01e680e802280c30f5407f40498006007486d8023032e005c24880ed0e0203ec0498fe1071a134a00ec01d0046065c001801709223a4480f811504aa18ac66b8ad1159e03b418080f5151500760058009181a008c0cb8003002e057400e8061092e2b8463d8d55015a0122030c0170016008c56a8c651aaa02b4631401d80160024011800f0039017e0d88bce802f002c1c08317002e017c03f807900f6018203cc01700be01fc005807900c1005e02f83cf00fe005c04b80b1014201ec006841317a50286058800b012e017c1e7807900161cac2918017163a02845e940b18016017c03f80b100f22f42058c07f00be029e03d8bd08143108c41b40978f62002a02fc3db00be000c022c01300fe01145c5405f802601fc00b800d079e002c248805f0ef6025c009807f002e008c005849101fa436c269819709d634f441b85b5105e0f1431b86bb00ba32ec11b85290442299204bc01300fe00e486d84c109a630d45fb80b080bf1244005801300fe005c00683cf0046105c26281c7012e017c70480390c5a33fc16990da812f03f403fc00b0046003c0f24079807a432c0ec8338807b373c5f8830504ba00f2039c177066d01364c8898d13261c6c4ca403d97e2027c0c64017802e00be0d6800a802f00f405a80170f72008200bc07f0006008c0cb802f038e38243138cb3030607a42e9862d0016003c2e0802d009a01cc00b8fc880e701fc0118197005e071c70486271966060c0f48cbb1d26091c0018149090601e487f401780e61e5400b404d826a010402682171bb501fe01e807b16f200f403d8061007a01ec5e8807f007a01ec04b83650135025e24887eb179e2f4c0ff880317b501fe01e807e808b03f406e807b16f100be01e802f0e420082017c097008a0374017803d00f60d945e8809b17b62f3c0ff80838fd62f4a022c00b005e025c01e802300f601840538197098230d411781150d721d3c05980930426159c7e4815d0d3619aa017c097007a043c03d802101e2008c26e8045001612441bb83ad1d7e020c26184e3005e26dc4d989b901421aec3b3402f824a132449c8c21005e1a32092c00b1d060e1c011812506b600bc050893f2102241a092c00b004605641088c3681e31374022800b00462f3c4d18e8306ee0eb41c38083022208445ea4097807a03c4087802100f62f340118197001626c404b83ad126d025e0178345053a002c24883770986020c27180971825043e0058023001e02040cd410b80de2f32078c03d016102ce02081490046065c80c8b2b02e2091c0f4862700f232ec24190fe816320945c5800300ff01ec5e6403d925a01fc01e8023001e02cc8da822b045202c2059c013008a01fc518806100162f34059823301df141c5ec40b38026011403f8bcd00460184016800b001e207c123836501621e3c10a84030c1102c6009804500fe2f34011802d07660a4440f824700c200f400580b5001e042c07781250296162c0468189038605e2047d151001501fe0058491056e01fc13081e3011d025e0118333000a054a03fc2b7007a002c05a849100fe03bc0a5808d011f027c0be8089858e0e04262407f807a043c011403d807a0694710403d925a02d401e81d10e3a071c0208045005a004c4d18bd11262008c05285b50b72174c1b8834908c60c4c09f832f068d01d6152800a80c311ec5e8404d8166376a024cc73022a32a2023c333069d002e02384dd001601240268bce8093002c023802300c201d40098f2d04da07340cb807f009200bc047407f8eb6011a030c00b008e12440148f2d12621fac4018bd317b606fc08880310406) (ReplayFast.packedGroup 6 0x167203bc00b00ed036600580d882d3002c0f04165801625420acc00b09310486005812082a7002c2cc4001801600020a6c00b0ead052e00582ba8293002c39d414380161cfa09ac00b105104ce00585d4825f002c15140878016021a092c00b043d047e005880a8223002c84b410f8016186a081c00b0fe903fe00587e481fb002c2f740f580163a32079c00b1df903c600586c081db002c3c940eb80161cd206fc00b0f5d034e0058de881a3002c2dd40c180161b7a059c00b0d5102c60058296815b14e402440ab80160832054c00b1115029600582d88143002c355409d8062005a04bc00b02a2110a049c00b0b3d0236005831e8117002c37740898016077a03fc00b08d500b63958134802301fc4d9800b005a26f40448011012606a40c886ff093602340ae84e9011621bc43e86e910e1022e274808b12d6279c4be812d04662722045c00b0115023600580890022024c0d481910dfe126c04689eb1106022e199808a811b002c0168011012606a44de81910dfe023443f8679043d0236005802d137a024c0c880ab0022024c0d489b8805b05a400880930352064403f86ff03262fc44dc897510ea26dc4d9802d12c1022e15183871b5a022a044c011012606940fc808d02fa004404981a503f2023424d8089013d024e15b8010811f002c23a408b80160b6a03fc011056e0644700832f2152126c045838100fe0c5c041877b0d4e3922045c009136d01fe00584dd13ba004403f89ed0e560ffc3d6408189fe0e042ca81d9011a098c1778fb50b4e07e417a407f8fd626dc24d801103661bfc03f914109ba45444de8e010e560adc0a7832f032204d404186a70102273472a89c88107002c31240818ba61a9c040888312de3c840da40819caa21fc4b583fb12f901fe3f5800b00fe004437f849d0366454404089cd1392086443b4081802201fc37f87cf137a00448a8849d036626fc4dc800b07da1f7c2ce886e80ff002c008849d0366274c4e189d50f9e29ec4de859d12c901f6005848e804b0f54012407580161a9202ec00b0b2501260058468808b01244de89b10016011401087eb07162702025c00b061501263f589c1001626c414c829712c1011600989a3001242a421680130dfe268a01bc3f704b21f02017c2590bf500b6199823c8047002c238401d8016027200cc00b0d05005e221800b805e00641a2800b002e00243d890fe802f008c00b802d003a00bc00c84970016003c0378c3f183e30448a09151187630f40758259214e10a45214017805a00bc00b8ac300122b1a016c02d003a0ebc037802f0032005c0058023001e43e4561914122a22b345678ac101d627f44ba83d50466106a016c019001600b401b81af059900de01787d1003a002c1d7806f22a20064011800f2282313c0758c1707e226f412c8a49006e1d2a016c501003a0ebc037802f00320d14005804521fe1cac700802d120a0d7c1978093078a00cc1f88ed70b69011600e800b075e01bc8a8802f0046003c02283f1184e380415b80eb065e064439580a8808b00741d7806f00320124022868707720d5c2da4049892200741d7806f001606cc8a88c13188a09646da8a44808b1b4c0059151005e01146138d4118190116005801d22a2008c0078e01056e03ac19781910e563b5c054401d803a006400b8ab1005e2f3c0048bd3001611ec2838bd9116224145ed8bd5179a0fc43868a30805f00bc03d802f008a002c86f84910366006400b87cf06ca01245608ac703fe2b3a024c019009204bc4098c188093008c6088c37187606ac61e4045808a00bc0248019068a002c01190db02d205741668093104a01ec0d5816d0789012600c801721f1011600c801721f2006440980d1003100be00c801d08f6020c00e8019002e2ac423d8365025e2f6a00cc049008a002c00c802f228200240379151002e008c5628c0f186630ac618825907e21e34520404980160064045802f8032137400c849100160114004806f1d3a00b40d784fe805b3804197800900de002c01182b70e5606440d2835f070209e42ca8fc92232023200cc00b005e0064598802d21fe209403f80a100860144049815d21b63fc402e8c3480870a6461a402d80161ec400580450086141c2488019009606cc0178017004601241c282bd00ea00b463e8af11922323c0d58c8a80eb0ca462a402d803200bc15e800b008a124402581b3005a010c60e8017004601f41978333062a2bcc64c83cf21d900b600c804b008a002c114817d005a1fac02484bd1a59010e047804a805b05ec0be81d9013d00660178045003200b43f3806e805b002c152800b22a2076c016804300ea008c00b89b3158630345978939184e050412c846309e203041c383e31e3a307a03ac081008600b4005915103b6008c3f582b7032202a41ce893d04f226da00cc045005e005c0918019158630345978c291366047c1e48c1f09a2309a00cc045005e048c00581f303b6008c00780191242262405284650ba642a415b844b1e1d0066022802f0246002c0f990cb0016076c03a8023056e06440408019126e09e44d84019802e00644a38587122623f41eb8051127a13ec4a24019802e008c7cc85b50c96174c7de8279003227044ba829901a6089a040c00b065e45ca03ac12301e500be0178081005a01d2040c07f183a0204025800b012e))) (q (q (ReplayFast.packedGroup 6 0x16456185b50df232ec33d80c11589016686582b7034a373c00481af0101007e023801f00b20c64038872b03061e140fd824704360c2425e817d0452055423b8ac082ab11f4325407180821fac05d4059803e004c5588ac303f61e1437f872b03e1007e54f8ac1094e007c03d8ab1015201c40238059236a2b1408ac16f1591016605d8041021a011c5718ae514022bbc10e842115ce055402c8197022a1a6c57687c715d5055620781690066245a054c3af0012003c23684ab03aa2bac12b80a8803f01ec5588a9f003e005a056c06b1589007e02380ad003e15d456a40ad808e280c01c825a803f011c00f8ac48127011c562401f8126011c01c800d0172087400f90e48127244c03d8ab1008e024c0198ac4810f10843944047800e0a94023808709461cc426e8161160a2b6c574891b02ee2aa400b8a07006208bc16b8afc808f021c251873109ba001c00982a515722ba448d90a90246173457f82b712fe011c44f408789461cc426e8161000e129c043815500f642a40e58123056e069404f8ac30aaa056448e80ad137905662518e1b047611341f0851a82ab060c04384dd02c2055456f8ad315ba003c03e8ad682ab2ac40b08159001e02ec08690f302b2003c25384a30e62137412b8155122e2a8c1cf8a0082ab0284317804909461cc41388a0502aa2a9a0acc087094e128c3988aab02ce0562043c1850306129c2808087030a058c03a8ce309461cc40c38257015203fc4fc418792222a7412f8dfc82c7058455e801300522ab40b38162830b128c39884dd02460fd400e8ac2810f1374569808709461cc448a84dd15a6058456f827110322a320b9c17300dd060e0098ab0830308bc07840b18efa02c20b0c161158202e43e987e7075e2b44566906515160a64058417386f20c220b0c16102e6060455884a30e6242a409186ff056e2b24222891312ea011c44c418180de2a720b9c16102d605cc1d7807b211905de03d8ab882e705ac0378ab082c3004c0b08a9e82c702ec0868ac702c6400a0b3c029075e02e4050864d151641941808ad082c300a42518821040e1cc405d8613021a056456b89ff20862b840128ada82b3028431780bb021a055450e8a09206a240a0aac22f02e6414c489414f814a0c020a3c5d3010504b60a58bd0824f00e409340ef8f920282068c2fb060607f408b409780262e2a03cc0090ea60cb2020c24100d201ec458804100f22f4404b80d101362f3a068c06900f601e45e6409780f2010445887b100d201ec5bd80bf16fa2e1c51287cf120a2f640058b808083010403cc069000601e2020c06900f603bc020806900f609045e888b10f62025c5f08bf5010e02cc66b8e0f156a034405a8275028d025e034807b1162090404b40ed84b202a204bcbdb07da005c244815080831274034807b0f6222c41208bd100820c645bd8021017e1f3c201819517b205545128215117204b42d88a9c80831f145ec807500821a845bd8021017e2e045c381dd01c6025a020c7c517b201045f98be317fa034407680a902b20a4412c84190d9501063e78bd9016604e466b89a3008205840a7807d17cd053e444814e82c32f845fa8e0f125a2ad20a7c10d012e05840f64097821a40e43dc406980d2004c04b4069893a46ac3c88069056e053c6e781a51a8a0a84224857b078216942678dd4826b0be417582ee813301040fb8098812f0904395809681eb0fbc06940e387ee04d2068c1391345029e2a1801680cf116415e400f80120f7c033800f00260c541838bcc801f019c3e98c0f00ce389c1b887d3001e072400690870755019e71383710fa61a4400784f707be00240338e37213a0c5405b80b9065e034400680f5014e0f8c00480e30c8e32ec659832115c631fc7ff8ba881c713dc186822902d9034618a837100260c1c5e880f51639019e71383710fa61a441f1800f09ee0f7c00480d10026427418a80b701720cbc183834317a2038c07a80671641034622c80d081eb109c07a40d1801e389c1b887d30d220f8c27b83df00f620fc068815105060da412a8167171e409446641678cea407412240d182ce03445e88ac514821364466416788320f2c05c800d084e0a645e88541158904461ac8c0e81eb0b7c088867c801f003c1ef8009062a0c1c03d400f801e1fac5ee4067963e2a242b28a110f82229201fd11900c5003e3e7817f0012017c1ef800f007e05dc07a8067194623c45388e3719361eec63340f580ce05dc01f800f07be03d44788e3702cd05de27b83df053e20c40bb86711b8e0d8c7134167993629c43188c6681eb0f7c77a816715f1019e0358c1a807f003c00983df11820084517909d0f4e389c18a8ba7016e016c58d8371065e2abc5dc8255007203d41c39099030e019c0f48cd5125d003e0078009007d05de009862f0c9a05dc0c08c1b03062e6c2e3862f032e399c4ad857f0ede32b401985eb1945060e009889711f2172c46041818a5e0f7c77a80050fae18bc0bb85db030a060c0c08a5a830b25645b680330c7a326a0c1c0130306225c46086311141060e2e3862f002638b412a8a0d21062aba0c0c3df1dea237c570906b18e505de009909d01720f7c71b8f710faa288c58d8b4b211e2db2088c299022105c6018851082db111c22685188263180c05040238452008a063c131089e380c063400b8016) (ReplayFast.packedGroup 6 0x1ea00cc0431461002e14c811e800b0064002800b17c2004c5d0400b800a017c00c800b17a5001600c804d1822000412a814d0056060400280948057000406780bb021a00ac539405f8002033c05d80191466004c51640059822290c000805f04aa06040028b9080bf001405f8019009b00ac51940058032004c519800517c1006600c804d183d015e00080cf1ac6041c75b404d80de05fc60880051485006602583650031012e0378059090a01bc15b81a51a8a1bfc00080cf0176055c02a804b025204d4038404b856e068c084845700ad011e03782b7034606946a286ff2152000406787ed017606bc242828f02ae0ba405e8055057204ac0944019987a01bc37f8001019e380415b8d45065e064405d8c11119e290c000825901f63c842eb85f30bfe335c06b8e5b018e04fc7114017800208cc057400d82ea0634334818a800b0014006824717a6373c11c8785031e07e4031830500fe08e48548007104215540ac400d800a2f4c37f90a9000230dc467828d187a2084615801700921e64853803f12790016006824717a6373c37f8785031a063c0d281f90eca02840a28004801b03fc61d400b8026010c5c8800b0466004c05c802100b6003400780191769010e015803d0022003c0b58001008601ec5ec80ed00c1010e05c816b00f62c74007816b00f62f6400080ed17ae2f6c103836517a20efc5ee403d807a00aa01ccbd10072007201ec16b00f62f3401e80430172011607280168087016c0818044807b05ac05c876d001900ae608801102d601bc5e9402584aa060200fc3411c6e04f40154011845e002e000825501e100060088001016a02dc5998011000202dc5218011000202dc608800b0026004400080b71722002c0598cd70022000405b8003060230fa005c001016e00440058bd28023007c00590bf0016004400f812c80231374008401f802213740098011000202d400f810f0019007e6078011236a014c00b8013000202d400680dd00720c3c520804301ee1ae2008c011001628c400f802517a2108c01c810501e62f5c0d78bd8804b002c008801f1e5a02744984011803e0094008814b181d004600880250052000c00f803d1482053c61a403d80d60042014c013171e04dc5c540258026007c0148025144e2e2c0108b9b0e2e1e6a012c011003e00a402580b3004a24dc67d865318350096014804b014202cc3268cfb004a0c0408189c10e2e251a012ca4d0ca6241a00fc011000202d400f8013165a284c85c80dd001a184c1178b3d166e0b5c01290f310422ce200fc00b217d004688e800b00222e34606800b00be109400f8a3f053208bc1808e950c960f3c3088d071a0a24e200fc00b007a052c5d48bd118aa2974001822f003e321a01ec00b0023004c5e7400b800202dc05a80111666002c00080b5002202dc60880a10f923cdc4db400b8022002c00080b7183d00460058011007a048c0238c0d01de26ca023c0110016447201ec01100164474008800b02963072008c00700a6011c0088001097600f2023c001016a3cdc00080b5011d00f600080b700de446c0318007056e027c35182c5070601b2008d0c31b99002e00080b70632002c0b980b50246023a005c00b002200f400c8c34807b000405b803d185600440a18011007a109407585f1016630cc6078c3109e6036201ec0190023000405b806f016a2cc437f8001016a229c00080b700de42a48728001016a02dc0058b3d06662ccc295810113120fb475890f280170004008800106ca002c01e8047186601f401e4047800e082425280b5000e05940ad8016807b000405b800b016a2ccc0038017006230ac104893c8017000405b800b016a0064599400b86ca002c0a590f28017011c42c8365000202dc03790a9016a43ac0a5803d110a22bc00588b2807b02dc037803d1e5606445f88319215202d4003804d1bb21e1412380e908ee01cc114911a808f0d94061807d1831004605b81bc80032b0400880010172003c00483af008e2ac4562905f13fa2b0c54580ff0272091c3c28044802300445658001008e02e4009800d1582003c1d78ac520be037454f83bf15a10006023800100262b045628a9f13fa01ac561821d236a2b22000cac7008e2b140088001159500ee6a282b700aa1fe403c8129013200ec6ea4001958200040408ab1159e01bc8548ac9024e400c00587cf159900065638081008e2b14568801115962b3c09381eb00024472040c365156202040528093158d0296008806f056e0644700832f0dfe011c44e848512f209e448c81570175024e040801115a21084242815312e90206049801115862b2c0378ac7026633ec09c8047029601941b4900312ea2b4415f803f159901c602a906e800302cc0008cfb10bd007e052830c802301c400f8011004201ec2538ac101022ac40548093022a02048da8ac28103011c56280470022007c03d80c10102057456080ad157e25cc85d8ab5071e08042f24081802201ec060801f004202040688195083a06ec08e82fd022d0306007905d09360e340088ac1003e00840608047223a026c56240c18936003c280801f02aa030442a4155802201ec24d838d001e011c0aa8ab3157e2ad41d88abc82ab011c05640c1803e011c03e8017214e2bc2040c047158a04e44d1897d130638ac0a64011803e011c01681830022)) (q (ReplayFast.packedGroup 6 0x540098011000e0adc0c8800900060ebc7008047065e310c52280050006000407d8f2101921eca00ac01300221bfc00e4011801e0042009c00f00060ebc037801180122f52006c007001e00240018005075e1474006806f1702026c26e8bd0801b003c0048bd50dfe0024468800d00122912006c001056e0644002825900060fc433c8452800f00240038c210022000c00380050002004c00a801722260064614801f184a28fc07d8021184e0fc412c800c8043000c0038821183a15dc49c8fbb00c5007e0038c29147e006e0028003000208cc1ea80850c7500660018007000a00041b287cf184e03f461240118022004e0038003075e05ac037800f179d004600982470021004e00a80170006001c3c2818f1846184c0098091005a30746148a3f010e309200bc00f000e2f3a00ac00f000e000c1d7806f16f9004e00183af0002033c02080ba8023003c0038005171a308c5e7849b056e444c0c88011184a005c51f4011800e000c3098c1d000a00048a18a3f0e56309c88b83fa801f00540008005002218c4003800f036d00460028015000e0024007801300222eaa007c0150036003c00c8053003b0024468401b8032004c0048b928033014c00a80050002004c318813b0002001400980150c62014c12a82951175005600a8005000209540454015802605fc003800901aa00540cc805314c10056009800700a628a2006c13101b500260018001015646d40068009179d003e002822f20360002006c00d000a0004012800e801b46d40028003001a00040078649036d003e00691b5002600540078a28802b000c00083ef0119003e00783cf1c6e00048da800504aa0524447400fa36a003c51f400d800246d4002825500260cbc18a83cf001e003423b83e102bd0036001832f062a0f3c00791b5001a45743258cff0b820edc20c801509ce242200ac013065e00340018005062a0f3c3258cff076e106400c8001076a0f941d780cf0176003c2e085f5021a0954239822f064a033419a86731a4200546d4401989ce008200ac04f201500360008315079e003c8da800504aa004c0068a5d175220d4117864b0c8a0c942fa8ce311c2434400f400d862a0f3c00791b5001a28fa007c00101ea000a006c315079e46d40008003001a03d400280e1062a0f3c8da8013171a00140008255000620d4117864b103e33fc0198781129d003600280e1079e004c0068b8d000a000412a8003106a08bc3258617064a17d467f80cb0f0203e4472802713b100361e78003000a000413f822f005100160018001000a304c8da80ab1819002600183af0069001e00080ab000500160018007001200145e68b8b181a0adc7008191065e003460a800b183204940d78c16801b129c14e8345000a2f346068485014e26c2005c003075e0d940254009800a000c1d7816b0215001e0558000800b000c00080ab000a000c1d780130036303460d8c0f10d23e1408883cf1b9900160098b8b181a0664309811900ea30541d489368007001c0018097007a28f2001c00700260014001802100b6000c0038013000a00245c68137171d000e003800104aa06040038003000200340058a4c801b001c0008255000a02e428180f0800f001400c800d005600e40218015003a01ec85480b90372003c4688c45005e07ec88c82b7032242a400080cf000e063c8b4824701460a6c2eb85d319ae16d46e88031188600fc49f402f80f60adc0c8800101f642a44dc91470a1a0504387831b04ee2042007c1b900f642a400083f711a203ec0178233001e310a00ec07b003a011419780570092235c00080e3006d0126022832f00f642a437f82b7034a012427d80370a02155c1dd8314809301ec12380ff0091011603d804509f60adc0c8804d00931bfc02480a111aa206443587e1007e21d2026c0ff0106091c65d86a708220c82022c001024201ec37f88d6806f003c46a401d80f600dc114801c806f00040bd819100a1007600080fb003a02842fb864d0226031200ac043000a0064006803900f600ac00080b9008a017c0bd822900c2019402680fb066600dc08d88410142012407885db0bee1934337824b04a23c8400a80c5044a37bc6c781a107460ac41f983e70cc5019602f807b02f608a405c8b3b00020fdc259904d005d018603d90a900022dac1fb84b3005e0cbc07c80fb1d6e22ba02fc07b2152000405c81a700be22bc5b580fb07ee00bc119800f16d1017e03d81a70322000405c804d00a3051c791404d916a038c00788b2808b001427d80b9049a0574598905700ce0192021c0050172284c01580050032003401c80450532010c03d90a900021bfc5228a41111a109c19980511496057452387dd0b6e091c8814043808601163f58a4c80870a6403d90a90002001c126820709461bfc1e1836f070e0f7444a812f14f900e6518802b000a006400680430072412a021d04b001e1f9c0588bd88057001400c800d179a01ec37f8005000202e401588c90112306427d824d008900ae03d90a9182500360048c0d001228fc0048bcf171a1bfc00790a900123094119802b1f9630844658043032200340bc40438012003c6128233000201dc0578c27048e13ec29b818f09aa11ba015c009001e30948548c2101722cbc000817b1ac60644465807702e2309c49c84fb080e446a00cc01902d6) (q (ReplayFast.packedGroup 3 0x1c0298b790016002400780030002230c7f18a308023002c0078b79001e002c0d784f307c20c5c1c1816d205a008a002c00f001600240028003000203f45ec825907e2037c07880d30a7a08a41e7874d0a35002e00080cf001600446ea818f05c20bac6a28003075e02ec02a81288023004c003848500060ebc00080cf017601bc6a282b70022083c0fc80708027000c1d7806f000e000406780bb00d20162008c003075e01bc15b801103f2027a008c003075e01bc15b81a502fa0b8c00080cf05f2075c16480bb000e35140058003075e01bc37f8001019e00ec837400b8016001a006c4dd000d00260068009188a) (ReplayFast.packedGroup 2 0xba039c007800b001a2f44002800106ca2f72000c00700a6003c00588c300022f5c0018577126228c4165801b17b1000600380050002002c00780031b061cac309815117a221a45ee4005800a002c0078bda80030014005800f17b6002c007801117b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30123 : (runProg 6 (evenMask 217) (s30123,get4 s30123 0) p30123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h85 h89 h98 h110 h114 h115 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30123 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4953,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1206 32),(R Z7179 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2235,Z7624,Z2235,Z2235⟩,Z3428⟩,⟨⟨Z316,Z6745,Z316,Z316⟩,⟨(R u96 Z1445 96),(R Z7284 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7771,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3670⟩,⟨⟨Z590,Z6895,Z590,Z590⟩,⟨(R u96 Z1649 96),Z7386,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2946,Z3975⟩,⟨⟨Z941,Z7065,Z941,Z941⟩,⟨(R u110 (R u98 Z1967 98) 110),Z7495,(R u110 (R u98 Z1967 98) 110),(R u110 (R u98 Z1967 98) 110)⟩,Z3158,Z4353⟩⟩,⟨⟨⟨Z186,Z5438,Z186,Z186⟩,⟨Z1255,(R Z7200 u74 74),Z1255,Z1255⟩,⟨Z2312,(R (R Z7654 u21 21) u85 85),Z2312,Z2312⟩,Z3465⟩,⟨⟨(R Z352 u67 67),Z6778,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1508,(R Z7309 u89 89),Z1508,Z1508⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7815,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3761⟩,⟨⟨Z646,(R (R Z6934 u21 21) u85 85),Z646,Z646⟩,⟨(R (R Z1789 u3 3) u51 51),Z7414,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z3020 u51 51) u57 57),Z4051⟩,⟨⟨Z1008,Z7094,Z1008,Z1008⟩,⟨(R u48 Z2035 48),(R Z7515 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3236 u55 55),Z4470⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6343,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z7230 u21 21) u74 74) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2376 110) 112),(R (R Z7673 u21 21) u85 85),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,Z3540⟩,⟨⟨Z475,Z6805,Z475,Z475⟩,⟨(R u96 Z1549 96),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R Z2782 u114 114),Z3813⟩,⟨⟨Z735,(R (R Z6977 u21 21) u85 85),Z735,Z735⟩,⟨(R u98 Z1860 98),(R Z7437 u89 89),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z3060,Z4130⟩,⟨⟨Z1039,(R (R Z7117 u21 21) u85 85),Z1039,Z1039⟩,⟨Z2125,Z7551,Z2125,Z2125⟩,Z3325,Z4615⟩⟩,⟨⟨⟨Z277,(R (R Z6487 u21 21) u85 85),Z277,Z277⟩,⟨Z1403,(R Z7259 u74 74),Z1403,Z1403⟩,⟨(R u48 Z2411 48),(R Z7705 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3618⟩,⟨⟨Z541,Z6848,Z541,Z541⟩,⟨(R u96 Z1599 96),(R Z7352 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u119 (R Z2839 u115 115) 119),Z3863⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1897,Z7469,Z1897,Z1897⟩,Z3115,Z4234⟩,⟨⟨(R Z1143 u85 85),Z7149,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u110 (R u98 Z2179 98) 110),(R Z7581 u89 89),(R u110 (R u98 Z2179 98) 110),(R u110 (R u98 Z2179 98) 110)⟩,Z3375,Z4715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5174,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1219 32),(R Z7185 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7631,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3437⟩,⟨⟨(R Z323 u3 3),(R Z6750 u74 74),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1452 96),Z7294,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7794,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3701⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z6908 u74 74),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7396,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2970 u50 50) u57 57),Z3989⟩,⟨⟨Z967,(R (R Z7070 u21 21) u85 85),Z967,Z967⟩,⟨Z1978,Z7500,Z1978,Z1978⟩,(R Z3184 u46 46),Z4363⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5442,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1307,(R Z7206 u74 74),Z1307,Z1307⟩,⟨(R Z2319 u46 46),(R (R Z7659 u21 21) u85 85),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3491⟩,⟨⟨Z380,(R Z6782 u89 89),Z380,Z380⟩,⟨(R (R Z1518 u85 85) u89 89),Z7315,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2738,Z7842,Z2738,Z2738⟩,Z3765⟩,⟨⟨Z667,Z6951,Z667,Z667⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7421,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3026,Z4078⟩,⟨⟨Z1019,Z7102,Z1019,Z1019⟩,⟨(R u48 Z2045 48),Z7531,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3260 u111 111) u128 128),Z4530⟩⟩,⟨⟨⟨Z247,(R (R (R Z6449 u21 21) u85 85) u89 89),Z247,Z247⟩,⟨Z1362,(R (R (R Z7235 u21 21) u74 74) u85 85),Z1362,Z1362⟩,⟨(R u112 (R u110 Z2386 110) 112),(R (R Z7679 u21 21) u85 85),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3559⟩,⟨⟨(R Z482 u9 9),(R (R (R Z6818 u21 21) u85 85) u89 89),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z7337 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u119 Z2815 119),Z3831⟩,⟨⟨Z761,(R Z6984 u89 89),Z761,Z761⟩,⟨Z1874,(R Z7442 u89 89),Z1874,Z1874⟩,Z3077,Z4170⟩,⟨⟨Z1107,(R Z7122 u89 89),Z1107,Z1107⟩,⟨(R Z2133 u97 97),Z7565,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3333,Z4663⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6603,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1408 u89 89),(R Z7266 u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7713 u89 89),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3644⟩,⟨⟨Z550,Z6857,Z550,Z550⟩,⟨(R u96 Z1603 96),Z7365,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2865 u55 55),Z3872⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7046 u74 74),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1919 u97 97),Z7476,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R Z3127 u57 57),Z4270⟩,⟨⟨Z1148,Z7160,Z1148,Z1148⟩,⟨Z2200,(R Z7587 u89 89),Z2200,Z2200⟩,Z3385,Z4734⟩⟩⟩,⟨⟨⟨⟨Z161,Z5368,Z161,Z161⟩,⟨(R u96 Z1235 96),(R Z7189 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3447⟩,⟨⟨Z329,(R Z6756 u74 74),Z329,Z329⟩,⟨Z1466,Z7299,Z1466,Z1466⟩,⟨Z2681,Z7801,Z2681,Z2681⟩,Z3708⟩,⟨⟨Z622,Z6919,Z622,Z622⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z7402,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,Z2978,Z4009⟩,⟨⟨Z989,Z7076,Z989,Z989⟩,⟨Z1995,(R (R Z7505 u21 21) u85 85),Z1995,Z1995⟩,Z3193,Z4442⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z6121 u21 21) u85 85),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1316,(R (R (R Z7215 u21 21) u74 74) u85 85),Z1316,Z1316⟩,⟨(R u110 Z2329 110),(R (R Z7664 u21 21) u85 85),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3498⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6788,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1522 32),(R (R Z7320 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2750,Z3773⟩,⟨⟨Z671,(R (R Z6959 u21 21) u85 85),Z671,Z671⟩,⟨Z1827,(R (R Z7426 u21 21) u85 85),Z1827,Z1827⟩,Z3038,Z4102⟩,⟨⟨Z1024,(R (R (R Z7107 u21 21) u85 85) u89 89),Z1024,Z1024⟩,⟨Z2084,Z7540,Z2084,Z2084⟩,(R u48 (R u32 Z3284 32) 48),Z4546⟩⟩,⟨⟨⟨Z261,(R (R Z6463 u21 21) u85 85),Z261,Z261⟩,⟨Z1372,(R (R Z7240 u74 74) u89 89),Z1372,Z1372⟩,⟨(R u112 (R u110 Z2390 110) 112),(R (R Z7686 u21 21) u85 85),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3591⟩,⟨⟨Z519,(R (R Z6823 u21 21) u85 85),Z519,Z519⟩,⟨(R u32 Z1573 32),(R (R Z7342 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u119 Z2823 119),Z3849⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7009,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1885,Z7456,Z1885,Z1885⟩,(R (R Z3099 u108 108) u128 128),Z4182⟩,⟨⟨Z1133,Z7137,Z1133,Z1133⟩,⟨Z2139,(R (R Z7570 u21 21) u85 85),Z2139,Z2139⟩,Z3351,Z4683⟩⟩,⟨⟨⟨Z300,Z6732,Z300,Z300⟩,⟨(R u32 Z1414 32),(R Z7271 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R Z7721 u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,Z3651⟩,⟨⟨(R Z560 u67 67),Z6862,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1607 96),Z7370,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2892 u104 104) u128 128),Z3877⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z7054,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1924,Z7482,Z1924,Z1924⟩,Z3133,Z4307⟩,⟨⟨Z1180,Z7170,Z1180,Z1180⟩,⟨Z2205,Z7611,Z2205,Z2205⟩,Z3415,Z4800⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5434,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),(R Z7195 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2295,(R (R (R Z7641 u21 21) u85 85) u89 89),Z2295,Z2295⟩,Z3455⟩,⟨⟨(R Z347 u67 67),(R (R Z6767 u21 21) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1485,Z7304,Z1485,Z1485⟩,⟨(R (R Z2705 u21 21) u55 55),Z7806,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩,Z3756⟩,⟨⟨(R Z640 u9 9),Z6924,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1765,Z7409,Z1765,Z1765⟩,(R Z2997 u114 114),Z4033⟩,⟨⟨Z993,(R (R Z7083 u21 21) u85 85),Z993,Z993⟩,⟨(R u119 Z2019 119),(R (R Z7510 u21 21) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3206 u128 128),Z4458⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6247 u21 21) u85 85),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1348,(R Z7224 u74 74),Z1348,Z1348⟩,⟨Z2340,(R (R Z7668 u21 21) u85 85),Z2340,Z2340⟩,Z3506⟩,⟨⟨(R u65 Z450 65),Z6793,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1535 32),Z7327,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2759 u50 50),Z3797⟩,⟨⟨(R Z697 u46 46),(R (R Z6973 u21 21) u85 85),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1844 u34 34),(R (R Z7431 u21 21) u85 85),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R Z3049 u115 115),Z4114⟩,⟨⟨Z1035,(R (R Z7112 u21 21) u85 85),Z1035,Z1035⟩,⟨(R (R Z2109 u9 9) u57 57),Z7545,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3321,Z4583⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z6473 u21 21) u85 85),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1376,(R (R Z7246 u74 74) u89 89),Z1376,Z1376⟩,⟨(R u48 Z2406 48),(R Z7699 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3613⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6828 u21 21) u85 85),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R Z7347 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u119 (R Z2834 u115 115) 119),Z3856⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7026,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1892,Z7463,Z1892,Z1892⟩,Z3105,Z4197⟩,⟨⟨Z1139,Z7144,Z1139,Z1139⟩,⟨(R (R Z2158 u34 34) u46 46),(R (R Z7575 u21 21) u85 85),(R (R Z2158 u34 34) u46 46),(R (R Z2158 u34 34) u46 46)⟩,Z3357,Z4703⟩⟩,⟨⟨⟨Z309,Z6739,Z309,Z309⟩,⟨(R u32 Z1430 32),(R Z7278 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2648,(R Z7731 u89 89),Z2648,Z2648⟩,Z3663⟩,⟨⟨Z565,Z6883,Z565,Z565⟩,⟨(R u96 Z1643 96),Z7376,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2930 113),Z3881⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z7060,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u98 Z1957 98),(R (R Z7489 u21 21) u85 85),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3153,Z4334⟩,⟨⟨(R u119 Z1192 119),(R Z7174 u74 74),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2212,Z7618,Z2212,Z2212⟩,Z3422,Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4959,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1210 32),(R Z7180 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7625,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3430⟩,⟨⟨Z320,Z6746,Z320,Z320⟩,⟨(R u96 Z1446 96),(R Z7291 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2672,Z7773,Z2672,Z2672⟩,Z3680⟩,⟨⟨Z591,(R Z6901 u74 74),Z591,Z591⟩,⟨(R u96 Z1652 96),Z7387,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2958,Z3979⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z7066,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u110 (R u98 Z1968 98) 110),Z7496,(R u110 (R u98 Z1968 98) 110),(R u110 (R u98 Z1968 98) 110)⟩,Z3163,Z4359⟩⟩,⟨⟨⟨Z187,Z5439,Z187,Z187⟩,⟨(R (R Z1278 u9 9) u57 57),(R Z7201 u74 74),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2313,(R (R Z7655 u21 21) u85 85),Z2313,Z2313⟩,Z3467⟩,⟨⟨Z353,Z6779,Z353,Z353⟩,⟨(R (R Z1513 u85 85) u89 89),Z7311,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7817,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3762⟩,⟨⟨Z657,(R Z6935 u89 89),Z657,Z657⟩,⟨(R (R Z1791 u3 3) u51 51),Z7415,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R Z3021 u51 51) u57 57),Z4054⟩,⟨⟨Z1016,(R (R Z7095 u21 21) u85 85),Z1016,Z1016⟩,⟨(R u48 Z2039 48),(R Z7519 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u119 Z3248 119),Z4494⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6353 u21 21) u85 85),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R Z7231 u21 21) u74 74) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2377 110) 112),(R (R Z7675 u21 21) u85 85),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3542⟩,⟨⟨Z478,(R (R Z6806 u21 21) u85 85),Z478,Z478⟩,⟨(R u96 Z1556 96),(R (R Z7334 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2783 u114 114),Z3823⟩,⟨⟨Z747,(R (R Z6979 u21 21) u85 85),Z747,Z747⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7438 u89 89),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3061,Z4138⟩,⟨⟨Z1040,(R Z7119 u89 89),Z1040,Z1040⟩,⟨Z2128,Z7556,Z2128,Z2128⟩,Z3326,Z4643⟩⟩,⟨⟨⟨Z281,(R (R Z6489 u21 21) u85 85),Z281,Z281⟩,⟨Z1404,(R Z7262 u74 74),Z1404,Z1404⟩,⟨(R u48 (R Z2471 u46 46) 48),(R Z7706 u89 89),(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,Z3619⟩,⟨⟨Z544,Z6853,Z544,Z544⟩,⟨(R u96 Z1600 96),Z7362,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2840,Z3866⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7042 u74 74) u89 89),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1905,Z7471,Z1905,Z1905⟩,Z3120,Z4243⟩,⟨⟨(R Z1144 u85 85),Z7150,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2189,(R Z7582 u89 89),Z2189,Z2189⟩,Z3380,Z4723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5209,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1221 32),(R Z7186 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2243 48),Z7632,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3443⟩,⟨⟨(R Z325 u3 3),(R Z6751 u74 74),(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u96 Z1456 96),(R (R Z7295 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7797,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3703⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z6909 u74 74),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7397,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2971 u50 50) u57 57),Z3993⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7071 u89 89),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1984,(R (R (R Z7501 u21 21) u85 85) u89 89),Z1984,Z1984⟩,Z3189,Z4389⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z5981 u21 21) u85 85),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1309,(R Z7207 u74 74),Z1309,Z1309⟩,⟨(R u110 Z2326 110),(R (R Z7660 u21 21) u85 85),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3493⟩,⟨⟨(R Z400 u80 80),Z6784,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1519,Z7317,Z1519,Z1519⟩,⟨Z2743,Z7847,Z2743,Z2743⟩,Z3767⟩,⟨⟨Z668,Z6952,Z668,Z668⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7422,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3028,Z4079⟩,⟨⟨Z1021,Z7104,Z1021,Z1021⟩,⟨(R u48 Z2047 48),Z7533,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4534⟩⟩,⟨⟨⟨Z249,(R (R (R Z6451 u21 21) u85 85) u89 89),Z249,Z249⟩,⟨Z1363,(R (R (R Z7236 u21 21) u74 74) u85 85),Z1363,Z1363⟩,⟨(R u112 (R u110 Z2387 110) 112),(R (R Z7680 u21 21) u85 85),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3560⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6820 u21 21) u85 85),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),(R (R Z7338 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u119 Z2816 119),Z3842⟩,⟨⟨Z762,(R Z6985 u89 89),Z762,Z762⟩,⟨Z1875,(R Z7443 u89 89),Z1875,Z1875⟩,Z3078,Z4171⟩,⟨⟨Z1112,(R Z7125 u89 89),Z1112,Z1112⟩,⟨(R Z2134 u97 97),Z7566,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3335,Z4666⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z6719 u21 21) u85 85),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1409 u89 89),(R Z7267 u74 74),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u113 Z2515 113),(R Z7715 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩,⟨⟨Z554,Z6858,Z554,Z554⟩,⟨(R u96 Z1604 96),Z7367,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u119 Z2867 119),Z3873⟩,⟨⟨Z883,(R Z7047 u74 74),Z883,Z883⟩,⟨(R Z1920 u97 97),Z7477,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R Z3130 u57 57),Z4287⟩,⟨⟨Z1154,Z7161,Z1154,Z1154⟩,⟨Z2201,Z7605,Z2201,Z2201⟩,Z3395,Z4739⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5418,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3451⟩,⟨⟨Z335,(R Z6758 u74 74),Z335,Z335⟩,⟨Z1473,Z7300,Z1473,Z1473⟩,⟨(R u49 Z2686 49),Z7802,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3710⟩,⟨⟨Z626,(R (R Z6920 u21 21) u85 85),Z626,Z626⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7403,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R Z2993 u114 114),Z4017⟩,⟨⟨Z990,Z7079,Z990,Z990⟩,⟨(R Z2002 u55 55),(R (R Z7506 u21 21) u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u110 Z3194 110),Z4450⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6151,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1317,(R Z7220 u74 74),Z1317,Z1317⟩,⟨(R u110 Z2330 110),(R (R Z7665 u21 21) u85 85),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3500⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6790,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1523 32),Z7324,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2754,Z3774⟩,⟨⟨Z676,Z6964,Z676,Z676⟩,⟨Z1828,(R (R Z7427 u21 21) u85 85),Z1828,Z1828⟩,Z3044,Z4103⟩,⟨⟨Z1025,(R (R Z7109 u21 21) u85 85),Z1025,Z1025⟩,⟨(R Z2105 u9 9),Z7541,(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3317,Z4547⟩⟩,⟨⟨⟨Z262,(R (R Z6465 u21 21) u85 85),Z262,Z262⟩,⟨Z1373,(R (R Z7241 u74 74) u89 89),Z1373,Z1373⟩,⟨(R u48 Z2403 48),(R (R Z7687 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3594⟩,⟨⟨Z522,(R (R Z6824 u21 21) u85 85),Z522,Z522⟩,⟨(R u32 Z1574 32),(R Z7344 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u119 Z2827 119),Z3852⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7013,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1886,Z7458,Z1886,Z1886⟩,(R (R Z3101 u108 108) u128 128),Z4183⟩,⟨⟨Z1134,Z7138,Z1134,Z1134⟩,⟨Z2140,(R (R Z7571 u21 21) u85 85),Z2140,Z2140⟩,Z3352,Z4686⟩⟩,⟨⟨⟨Z303,Z6735,Z303,Z303⟩,⟨(R u32 Z1418 32),(R Z7272 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2628,(R Z7722 u89 89),Z2628,Z2628⟩,Z3653⟩,⟨⟨(R Z562 u67 67),Z6872,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1608 96),Z7371,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2921 113),Z3878⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z7055,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1934,Z7486,Z1934,Z1934⟩,Z3143,Z4318⟩,⟨⟨(R u119 Z1181 119),Z7171,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2207,Z7612,Z2207,Z2207⟩,Z3417,Z4811⟩⟩⟩,⟨⟨⟨⟨(R Z166 u3 3),Z5435,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u96 Z1244 96),(R Z7196 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2307,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2307,Z2307⟩,Z3456⟩,⟨⟨(R Z348 u67 67),Z6770,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1488 u21 21),Z7305,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7807,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3758⟩,⟨⟨(R Z641 u9 9),Z6927,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1770,Z7410,Z1770,Z1770⟩,(R Z2998 u114 114),Z4039⟩,⟨⟨Z995,(R Z7084 u89 89),Z995,Z995⟩,⟨(R u119 Z2022 119),(R (R Z7511 u21 21) u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3211,Z4459⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6301 u21 21) u85 85),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1351,(R Z7226 u74 74),Z1351,Z1351⟩,⟨Z2341,(R (R Z7670 u21 21) u85 85),Z2341,Z2341⟩,Z3531⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z6794 u21 21) u85 85),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1546 96),Z7329,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2774,Z3799⟩,⟨⟨(R u110 Z706 110),(R (R Z6974 u21 21) u85 85),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u98 Z1847 98),(R (R Z7432 u21 21) u85 85),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R Z3051 u115 115),Z4115⟩,⟨⟨Z1036,(R (R Z7113 u21 21) u85 85),Z1036,Z1036⟩,⟨Z2113,Z7546,Z2113,Z2113⟩,Z3322,Z4605⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z6481 u21 21) u85 85),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1380,(R (R Z7247 u74 74) u89 89),Z1380,Z1380⟩,⟨(R u48 Z2408 48),(R Z7700 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3614⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6831 u89 89),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R Z7348 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u119 (R Z2835 u115 115) 119),Z3857⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7036,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1893,Z7465,Z1893,Z1893⟩,Z3108,Z4206⟩,⟨⟨Z1140,Z7145,Z1140,Z1140⟩,⟨(R u110 (R u98 Z2167 98) 110),(R (R Z7576 u21 21) u85 85),(R u110 (R u98 Z2167 98) 110),(R u110 (R u98 Z2167 98) 110)⟩,Z3359,Z4706⟩⟩,⟨⟨⟨Z310,Z6740,Z310,Z310⟩,⟨(R u32 Z1432 32),(R Z7280 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7732 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3665⟩,⟨⟨Z567,Z6887,Z567,Z567⟩,⟨(R u96 Z1644 96),Z7377,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2933 113),Z3882⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z7061,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u110 Z1958 110),(R Z7490 u89 89),(R u110 Z1958 110),(R u110 Z1958 110)⟩,Z3154,Z4342⟩,⟨⟨(R u119 Z1193 119),(R Z7175 u74 74),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2229,Z7620,Z2229,Z2229⟩,Z3424,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z5063,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1212 32),(R Z7181 u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7626,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3433⟩,⟨⟨(R Z321 u3 3),(R Z6748 u74 74),(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1450 96),(R Z7292 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2673,Z7774,Z2673,Z2673⟩,Z3697⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z6902 u74 74),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7390,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2962,Z3981⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z7067,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u98 Z1969 98),Z7498,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R Z3181 u46 46),Z4361⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5440,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1279 u9 9) u57 57),(R Z7202 u74 74),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2314,(R (R Z7657 u21 21) u85 85),Z2314,Z2314⟩,Z3488⟩,⟨⟨Z354,Z6780,Z354,Z354⟩,⟨(R (R Z1514 u85 85) u89 89),Z7312,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u113 Z2724 113),Z7836,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3763⟩,⟨⟨Z659,Z6943,Z659,Z659⟩,⟨Z1796,Z7416,Z1796,Z1796⟩,(R (R Z3023 u51 51) u57 57),Z4055⟩,⟨⟨Z1017,(R Z7096 u89 89),Z1017,Z1017⟩,⟨(R u48 Z2041 48),(R Z7520 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u119 Z3252 119),Z4503⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6355 u21 21) u85 85),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R (R Z7232 u21 21) u74 74) u85 85),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2378 110) 112),(R (R Z7676 u21 21) u85 85),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3553⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6816,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z7335 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2785 u114 114),Z3829⟩,⟨⟨Z748,(R (R Z6980 u21 21) u85 85),Z748,Z748⟩,⟨Z1871,(R Z7439 u89 89),Z1871,Z1871⟩,Z3066,Z4146⟩,⟨⟨Z1041,(R Z7120 u89 89),Z1041,Z1041⟩,⟨(R Z2130 u97 97),Z7559,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3327,Z4654⟩⟩,⟨⟨⟨Z287,(R (R Z6491 u21 21) u85 85),Z287,Z287⟩,⟨Z1406,(R Z7264 u74 74),Z1406,Z1406⟩,⟨(R u49 Z2500 49),(R Z7710 u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3620⟩,⟨⟨Z545,Z6855,Z545,Z545⟩,⟨(R u96 Z1601 96),Z7363,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2852,Z3868⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7044 u74 74),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1911,Z7472,Z1911,Z1911⟩,Z3121,Z4246⟩,⟨⟨(R Z1145 u85 85),Z7151,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2193,(R Z7583 u89 89),Z2193,Z2193⟩,Z3382,Z4730⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z5265,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R u96 Z1229 96),(R Z7187 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3445⟩,⟨⟨(R Z326 u3 3),(R (R (R Z6752 u21 21) u74 74) u85 85),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1457 96),(R Z7296 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7798,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3704⟩,⟨⟨Z618,(R Z6910 u74 74),Z618,Z618⟩,⟨(R u98 Z1749 98),(R (R Z7399 u21 21) u85 85),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2973,Z3999⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z7073,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1988,(R (R Z7503 u21 21) u85 85),Z1988,Z1988⟩,(R u110 Z3190 110),Z4426⟩⟩,⟨⟨⟨Z194,(R Z6035 u74 74),Z194,Z194⟩,⟨Z1312,(R Z7208 u74 74),Z1312,Z1312⟩,⟨(R u110 Z2327 110),(R (R Z7661 u21 21) u85 85),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3495⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6786,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1520 32),Z7318,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2748,Z7848,Z2748,Z2748⟩,Z3769⟩,⟨⟨Z669,Z6954,Z669,Z669⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z7423 u21 21) u85 85) u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3031,Z4094⟩,⟨⟨Z1022,Z7105,Z1022,Z1022⟩,⟨(R u48 Z2050 48),Z7536,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4538⟩⟩,⟨⟨⟨Z251,(R (R Z6457 u21 21) u85 85),Z251,Z251⟩,⟨Z1364,(R (R (R Z7237 u21 21) u74 74) u85 85),Z1364,Z1364⟩,⟨(R u112 (R u110 Z2388 110) 112),(R (R Z7681 u21 21) u85 85),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3561⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6821 u21 21) u85 85),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z7340 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u119 Z2821 119),Z3847⟩,⟨⟨Z764,Z7001,Z764,Z764⟩,⟨Z1879,Z7453,Z1879,Z1879⟩,Z3080,Z4177⟩,⟨⟨Z1114,(R Z7126 u89 89),Z1114,Z1114⟩,⟨(R Z2135 u97 97),(R (R (R Z7567 u21 21) u85 85) u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3337,Z4667⟩⟩,⟨⟨⟨(R Z298 u66 66),Z6726,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1410 u89 89),(R Z7269 u74 74),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u113 Z2517 113),(R Z7717 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3647⟩,⟨⟨Z557,Z6860,Z557,Z557⟩,⟨(R u96 Z1605 96),Z7368,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u119 Z2870 119),Z3875⟩,⟨⟨Z894,(R Z7050 u74 74),Z894,Z894⟩,⟨(R Z1922 u97 97),Z7478,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R Z3131 u57 57),Z4294⟩,⟨⟨Z1165,Z7162,Z1165,Z1165⟩,⟨Z2203,Z7609,Z2203,Z2203⟩,Z3412,Z4751⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5432,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),(R (R Z7191 u74 74) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3452⟩,⟨⟨Z336,(R Z6762 u74 74),Z336,Z336⟩,⟨Z1478,Z7301,Z1478,Z1478⟩,⟨(R u49 Z2687 49),Z7803,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3716⟩,⟨⟨Z628,(R Z6921 u89 89),Z628,Z628⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z7404,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R Z2994 u114 114),Z4023⟩,⟨⟨Z991,Z7080,Z991,Z991⟩,⟨(R u119 Z2015 119),(R (R Z7507 u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u110 Z3201 110),Z4454⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1324,(R Z7221 u74 74),Z1324,Z1324⟩,⟨Z2338,(R (R Z7666 u21 21) u85 85),Z2338,Z2338⟩,Z3503⟩,⟨⟨(R u65 Z443 65),Z6791,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1533 32),Z7325,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2755 u50 50),Z3793⟩,⟨⟨(R Z694 u46 46),Z6968,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1842 u34 34),(R (R Z7428 u21 21) u85 85),(R Z1842 u34 34),(R Z1842 u34 34)⟩,(R Z3046 u115 115),Z4109⟩,⟨⟨Z1028,(R (R Z7110 u21 21) u85 85),Z1028,Z1028⟩,⟨(R (R Z2107 u9 9) u57 57),Z7543,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3319,Z4550⟩⟩,⟨⟨⟨Z267,(R (R Z6469 u21 21) u85 85),Z267,Z267⟩,⟨Z1374,(R (R Z7242 u74 74) u89 89),Z1374,Z1374⟩,⟨(R u48 Z2404 48),(R Z7697 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3595⟩,⟨⟨Z531,(R (R Z6826 u21 21) u85 85),Z531,Z531⟩,⟨(R u32 Z1575 32),(R Z7345 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u119 Z2828 119),Z3854⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7014,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1887,Z7460,Z1887,Z1887⟩,(R (R Z3103 u108 108) u128 128),Z4186⟩,⟨⟨Z1137,Z7139,Z1137,Z1137⟩,⟨Z2146,(R (R Z7572 u21 21) u85 85),Z2146,Z2146⟩,Z3353,Z4701⟩⟩,⟨⟨⟨Z304,(R (R Z6736 u21 21) u85 85),Z304,Z304⟩,⟨(R u32 Z1420 32),(R Z7275 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2645,(R Z7724 u89 89),Z2645,Z2645⟩,Z3654⟩,⟨⟨(R Z563 u67 67),Z6873,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1624,Z7374,Z1624,Z1624⟩,(R u113 Z2924 113),Z3879⟩,⟨⟨Z920,(R (R Z7056 u21 21) u85 85),Z920,Z920⟩,⟨(R u110 (R u98 Z1955 98) 110),Z7487,(R u110 (R u98 Z1955 98) 110),(R u110 (R u98 Z1955 98) 110)⟩,Z3145,Z4326⟩,⟨⟨(R u119 Z1184 119),Z7172,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2208,Z7616,Z2208,Z2208⟩,Z3418,Z4904⟩⟩⟩,⟨⟨⟨⟨Z184,Z5436,Z184,Z184⟩,⟨(R u96 Z1245 96),(R Z7197 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2308,(R (R Z7652 u21 21) u85 85),Z2308,Z2308⟩,Z3458⟩,⟨⟨(R Z349 u67 67),Z6771,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1490 u21 21),Z7307,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u113 Z2712 113),Z7809,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3759⟩,⟨⟨(R Z643 u9 9),Z6929,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1787 u3 3),(R (R Z7411 u21 21) u85 85),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2999,Z4041⟩,⟨⟨Z999,Z7092,Z999,Z999⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7513 u89 89),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3234,Z4462⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6325,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2347 u111 111),(R (R Z7671 u21 21) u85 85),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3536⟩,⟨⟨Z471,Z6798,Z471,Z471⟩,⟨(R u96 Z1547 96),Z7330,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2776,Z3800⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z6975 u21 21) u85 85),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u98 Z1848 98),(R (R Z7433 u21 21) u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3052,Z4123⟩,⟨⟨Z1037,(R (R Z7115 u21 21) u85 85),Z1037,Z1037⟩,⟨Z2116,Z7547,Z2116,Z2116⟩,Z3323,Z4611⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z6483 u21 21) u85 85),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1394,(R Z7257 u74 74),Z1394,Z1394⟩,⟨(R u48 Z2409 48),(R Z7702 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3615⟩,⟨⟨(R Z537 u3 3),(R Z6832 u89 89),(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1580 32),(R Z7350 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u119 (R Z2836 u115 115) 119),Z3860⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7039 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1894,Z7466,Z1894,Z1894⟩,Z3109,Z4210⟩,⟨⟨Z1141,Z7146,Z1141,Z1141⟩,⟨(R u110 Z2168 110),(R (R Z7577 u21 21) u85 85),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3372,Z4711⟩⟩,⟨⟨⟨Z314,Z6741,Z314,Z314⟩,⟨(R u96 Z1440 96),(R Z7281 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7769,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3666⟩,⟨⟨Z587,(R (R Z6889 u21 21) u85 85),Z587,Z587⟩,⟨(R u96 Z1645 96),Z7378,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2936 113),Z3885⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z7062,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u110 Z1959 110),Z7492,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3155,Z4346⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z7176 u21 21) u74 74) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2230,Z7621,Z2230,Z2230⟩,Z3425,Z4930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5089,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1218 32),(R Z7183 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7630,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3434⟩,⟨⟨(R Z322 u3 3),(R Z6749 u74 74),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1451 96),Z7293,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2674,Z7775,Z2674,Z2674⟩,Z3699⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7391,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2968 u50 50) u57 57),Z3985⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z7068,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1977,Z7499,Z1977,Z1977⟩,(R Z3182 u46 46),Z4362⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5441,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R (R Z7203 u21 21) u74 74) u85 85),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2315,(R (R Z7658 u21 21) u85 85),Z2315,Z2315⟩,Z3489⟩,⟨⟨Z379,(R (R Z6781 u21 21) u85 85),Z379,Z379⟩,⟨(R (R Z1517 u85 85) u89 89),Z7313,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2734,Z7841,Z2734,Z2734⟩,Z3764⟩,⟨⟨Z666,(R (R Z6947 u21 21) u85 85),Z666,Z666⟩,⟨(R (R Z1812 u97 97) u115 115),Z7417,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R Z3025 u51 51) u57 57),Z4059⟩,⟨⟨Z1018,Z7101,Z1018,Z1018⟩,⟨(R u48 Z2044 48),(R Z7521 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u119 Z3255 119),Z4526⟩⟩,⟨⟨⟨(R Z244 u85 85),(R (R Z6401 u21 21) u85 85),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1360,(R (R (R Z7233 u21 21) u74 74) u85 85),Z1360,Z1360⟩,⟨(R u112 (R u110 Z2385 110) 112),(R (R Z7677 u21 21) u85 85),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3555⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6817,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),(R (R Z7336 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2786 u114 114),Z3830⟩,⟨⟨Z749,(R (R Z6981 u21 21) u85 85),Z749,Z749⟩,⟨Z1873,(R Z7441 u89 89),Z1873,Z1873⟩,Z3075,Z4162⟩,⟨⟨Z1095,(R Z7121 u89 89),Z1095,Z1095⟩,⟨(R Z2131 u97 97),Z7560,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3328,Z4659⟩⟩,⟨⟨⟨Z289,Z6601,Z289,Z289⟩,⟨(R Z1407 u89 89),(R Z7265 u74 74),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u49 Z2501 49),(R Z7711 u89 89),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3642⟩,⟨⟨Z548,Z6856,Z548,Z548⟩,⟨(R u96 Z1602 96),Z7364,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2864 u55 55),Z3870⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7045 u74 74),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1918 u97 97),Z7473,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3125,Z4262⟩,⟨⟨(R Z1146 u85 85),Z7152,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2198,(R Z7586 u89 89),Z2198,Z2198⟩,Z3384,Z4733⟩⟩⟩,⟨⟨⟨⟨Z141,Z5314,Z141,Z141⟩,⟨(R u96 Z1232 96),(R Z7188 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3446⟩,⟨⟨Z328,(R Z6755 u74 74),Z328,Z328⟩,⟨(R u96 Z1458 96),Z7298,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7800,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3706⟩,⟨⟨Z621,(R Z6916 u74 74),Z621,Z621⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7400 u89 89),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,Z2976,Z4006⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z7075,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1990,(R (R Z7504 u21 21) u85 85),Z1990,Z1990⟩,(R u110 Z3192 110),Z4434⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6053 u21 21) u85 85),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,(R Z7214 u74 74),Z1315,Z1315⟩,⟨(R u110 Z2328 110),(R (R Z7662 u21 21) u85 85),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3496⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z6787,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1521 32),Z7319,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2749,Z7852,Z2749,Z2749⟩,Z3771⟩,⟨⟨Z670,Z6958,Z670,Z670⟩,⟨Z1818,(R (R Z7425 u21 21) u85 85),Z1818,Z1818⟩,Z3032,Z4095⟩,⟨⟨Z1023,Z7106,Z1023,Z1023⟩,⟨Z2083,Z7539,Z2083,Z2083⟩,(R u48 (R u32 Z3283 32) 48),Z4543⟩⟩,⟨⟨⟨Z255,(R (R Z6461 u21 21) u85 85),Z255,Z255⟩,⟨Z1371,(R (R Z7239 u74 74) u89 89),Z1371,Z1371⟩,⟨(R u112 (R u110 Z2389 110) 112),(R (R Z7685 u21 21) u85 85),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3589⟩,⟨⟨Z512,(R (R Z6822 u21 21) u85 85),Z512,Z512⟩,⟨Z1572,(R (R Z7341 u21 21) u85 85),Z1572,Z1572⟩,(R u119 Z2822 119),Z3848⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7008,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1881,Z7455,Z1881,Z1881⟩,Z3093,Z4181⟩,⟨⟨(R Z1119 u21 21),(R Z7127 u89 89),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2136,(R (R Z7569 u21 21) u85 85),Z2136,Z2136⟩,Z3339,Z4674⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6731 u74 74),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1412 u89 89),(R Z7270 u74 74),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u113 Z2519 113),(R Z7720 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3649⟩,⟨⟨(R Z559 u67 67),Z6861,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1606 96),Z7369,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u119 Z2873 119),Z3876⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z7051 u74 74),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1923 u97 97),Z7480,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3132,Z4303⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z7166,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2204,Z7610,Z2204,Z2204⟩,Z3413,Z4752⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5433,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),(R Z7193 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3454⟩,⟨⟨Z346,(R Z6763 u74 74),Z346,Z346⟩,⟨Z1479,Z7302,Z1479,Z1479⟩,⟨(R u49 Z2698 49),Z7805,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3735⟩,⟨⟨(R Z639 u9 9),Z6923,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7408,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R Z2996 u114 114),Z4030⟩,⟨⟨Z992,Z7082,Z992,Z992⟩,⟨Z2016,(R (R Z7509 u21 21) u85 85),Z2016,Z2016⟩,(R u110 Z3203 110),Z4457⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6245 u21 21) u85 85),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1327,(R Z7222 u74 74),Z1327,Z1327⟩,⟨Z2339,(R (R Z7667 u21 21) u85 85),Z2339,Z2339⟩,Z3505⟩,⟨⟨(R u65 Z447 65),Z6792,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1534 32),Z7326,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R Z2756 u50 50),Z3794⟩,⟨⟨(R Z695 u46 46),(R (R (R Z6971 u21 21) u85 85) u89 89),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1843,(R (R Z7429 u21 21) u85 85),Z1843,Z1843⟩,(R Z3047 u115 115),Z4111⟩,⟨⟨Z1031,(R (R Z7111 u21 21) u85 85),Z1031,Z1031⟩,⟨(R (R Z2108 u9 9) u57 57),Z7544,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3320,Z4563⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R Z6471 u21 21) u85 85),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1375,(R (R Z7243 u74 74) u89 89),Z1375,Z1375⟩,⟨(R u48 Z2405 48),(R Z7698 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3596⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z6827 u21 21) u85 85),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),(R Z7346 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u119 Z2833 119),Z3855⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7025,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1891,Z7462,Z1891,Z1891⟩,(R (R Z3104 u108 108) u128 128),Z4187⟩,⟨⟨Z1138,Z7143,Z1138,Z1138⟩,⟨(R (R Z2157 u34 34) u46 46),(R (R Z7573 u21 21) u85 85),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,Z3355,Z4702⟩⟩,⟨⟨⟨Z308,(R Z6737 u89 89),Z308,Z308⟩,⟨(R u32 Z1424 32),(R Z7277 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2647,(R Z7726 u89 89),Z2647,Z2647⟩,Z3658⟩,⟨⟨(R Z564 u67 67),Z6877,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1642 32),Z7375,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2927 113),Z3880⟩,⟨⟨(R Z931 u114 114),(R Z7057 u89 89),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u98 Z1956 98),Z7488,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z3152,Z4333⟩,⟨⟨Z1191,(R Z7173 u74 74),Z1191,Z1191⟩,⟨Z2209,Z7617,Z2209,Z2209⟩,Z3420,Z4909⟩⟩⟩,⟨⟨⟨⟨Z185,Z5437,Z185,Z185⟩,⟨(R u96 Z1247 96),(R Z7199 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2309,(R (R Z7653 u21 21) u85 85),Z2309,Z2309⟩,Z3460⟩,⟨⟨(R Z351 u67 67),Z6774,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1502,(R (R Z7308 u21 21) u85 85),Z1502,Z1502⟩,⟨(R u113 Z2713 113),Z7810,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3760⟩,⟨⟨(R Z644 u9 9),Z6932,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z7412 u89 89),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z3009,Z4043⟩,⟨⟨Z1005,Z7093,Z1005,Z1005⟩,⟨(R u48 Z2032 48),(R Z7514 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3235 u55 55),Z4463⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6327,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1355 u89 89),(R (R (R Z7229 u21 21) u74 74) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 (R u110 Z2375 110) 112),(R (R Z7672 u21 21) u85 85),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,Z3538⟩,⟨⟨Z472,Z6799,Z472,Z472⟩,⟨(R u96 Z1548 96),Z7331,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2781 u114 114),Z3806⟩,⟨⟨Z724,(R (R Z6976 u21 21) u85 85),Z724,Z724⟩,⟨Z1854,(R Z7435 u89 89),Z1854,Z1854⟩,Z3054,Z4126⟩,⟨⟨Z1038,(R (R Z7116 u21 21) u85 85),Z1038,Z1038⟩,⟨Z2122,Z7550,Z2122,Z2122⟩,Z3324,Z4613⟩⟩,⟨⟨⟨Z276,(R (R Z6485 u21 21) u85 85),Z276,Z276⟩,⟨Z1395,(R Z7258 u74 74),Z1395,Z1395⟩,⟨(R u48 Z2410 48),(R Z7704 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3617⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6838 u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),(R Z7351 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u119 (R Z2838 u115 115) 119),Z3861⟩,⟨⟨Z830,(R Z7040 u74 74),Z830,Z830⟩,⟨Z1896,Z7468,Z1896,Z1896⟩,Z3113,Z4221⟩,⟨⟨(R Z1142 u85 85),Z7147,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z2170 98),(R Z7580 u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3373,Z4713⟩⟩,⟨⟨⟨Z315,Z6742,Z315,Z315⟩,⟨(R u96 Z1444 96),(R Z7282 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7770,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3668⟩,⟨⟨Z588,(R Z6890 u89 89),Z588,Z588⟩,⟨(R u96 Z1648 96),Z7383,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2942 u89 89),Z3973⟩,⟨⟨Z936,Z7063,Z936,Z936⟩,⟨Z1960,Z7494,Z1960,Z1960⟩,Z3156,Z4350⟩,⟨⟨(R u32 Z1203 32),(R (R Z7177 u74 74) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2231,Z7622,Z2231,Z2231⟩,Z3427,Z4940⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30123 ok30123)
