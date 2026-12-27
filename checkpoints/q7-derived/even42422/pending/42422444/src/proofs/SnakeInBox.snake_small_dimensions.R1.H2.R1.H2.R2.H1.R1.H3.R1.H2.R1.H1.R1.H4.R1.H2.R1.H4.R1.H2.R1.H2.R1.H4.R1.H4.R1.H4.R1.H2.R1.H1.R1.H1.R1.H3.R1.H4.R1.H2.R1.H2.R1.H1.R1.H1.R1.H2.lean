import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s19231 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 7305712378589747757082) (lf 1335435) (lf 1335435)) (lf 16980091067) (lf 132507192090831) (lf 1135020366734786638)) (node (node (lf 32437673631771) (lf 1071965570347876388) (lf 32437673631771) (lf 32437673631771)) (lf 57729796874309) (lf 136905708339384) (lf 945832893064790028)) (node (node (lf 3020201997) (lf 8781541989675883348018) (lf 3020201997) (lf 3020201997)) (lf 48933972369477) (lf 3408193) (lf 891794094777597966)) (node (lf 1098981675520925874) (lf 1794253) (lf 900809546141335580) (lf 9076491719979493965844))) (node (node (node (lf 1155085) (lf 8560181047596826542106) (lf 1155085) (lf 1155085)) (lf 12819325087) (lf 16175186152) (lf 7527109346167288709164)) (node (node (lf 10478020867438799912972) (lf 1126027458379579428) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 8634004080183119200394) (lf 1135045110511911098) (lf 7453178237092054122508)) (node (node (lf 7449468943) (lf 7748542345840383574084) (lf 7449468943) (lf 7449468943)) (lf 134704470319253) (lf 3440987) (lf 115454224138254)) (node (lf 12819292327) (lf 778273) (lf 774711505823563816) (lf 7453232284685629177876))) (node (node (node (lf 5301985295) (lf 9224443978236673507354) (lf 5301985295) (lf 5301985295)) (lf 1614019) (lf 139104664461493) (lf 91262015537185)) (node (node (lf 1368227) (lf 9002893904764476096550) (lf 1368227) (lf 1368227)) (lf 44535523139655) (lf 140204578824383) (lf 7305658327697637818380)) (node (node (lf 11879702673) (lf 9224471024023693590598) (lf 11879702673) (lf 11879702673)) (lf 16577650887) (lf 3506553) (lf 882803388063301646)) (node (lf 12416524441) (lf 61579698176040) (lf 1144008874291871788) (lf 8781541973183208931348))) (node (node (node (lf 116558702772373) (lf 909824986230177828) (lf 116558702772373) (lf 116558702772373)) (lf 1026937276696404162) (lf 139654621749462) (lf 801731996492808225)) (node (node (lf 57727112241189) (lf 8781596026274342125606) (lf 57727112241189) (lf 57727112241189)) (lf 5436465229) (lf 3490073) (lf 8781532961585907662860)) (node (lf 102266662445218) (lf 67626072694811) (lf 981874338628845584) (lf 1098987168514752526)) (node (lf 1126004373065261234) (lf 8389533741) (lf 981884785264377910) (lf 1044919782924910618)))) (node (node (node (node (lf 581647) (lf 9002812833374113513498) (lf 581647) (lf 581647)) (lf 12684992669) (lf 140203773485263) (lf 1135023665269669972)) (node (node (lf 49481915793435) (lf 945866977925742628) (lf 49481915793435) (lf 49481915793435)) (lf 13490512069) (lf 69827377979451) (lf 5682263784414951669772)) (node (node (lf 3020201997) (lf 8560199075189475590194) (lf 3020201997) (lf 3020201997)) (lf 46734814781461) (lf 3522881) (lf 882790193923571726)) (node (lf 1499191) (lf 2072789) (lf 963859940924637212) (lf 882786895388770324))) (node (node (node (lf 41784394776589) (lf 9224263834251578359834) (lf 41784394776589) (lf 41784394776589)) (lf 17114325175) (lf 68727597867093) (lf 9372081028500401651824)) (node (node (lf 10537361549) (lf 1126034055449444388) (lf 10537361549) (lf 10537361549)) (lf 5436448843) (lf 14020102025499227619388) (lf 747674506507878412)) (node (node (lf 131404458746023) (lf 9076743947946906239044) (lf 131404458746023) (lf 131404458746023)) (lf 134704470204565) (lf 3473761) (lf 135247849357326)) (node (lf 1515577) (lf 1876131) (lf 810742501865848876) (lf 9224119715764967358484))) (node (node (node (lf 11879456909) (lf 801731996492808228) (lf 11879456909) (lf 11879456909)) (lf 1613893) (lf 1135041811574325428) (lf 107756703219745)) (node (node (lf 2953117733) (lf 7748524314949199642662) (lf 2953117733) (lf 2953117733)) (lf 61028197556295) (lf 1056895) (lf 8781397853597086302220)) (node (node (lf 16174686381) (lf 9224444009022999085138) (lf 16174686381) (lf 16174686381)) (lf 8120901719) (lf 3441021) (lf 1071954575231434766)) (node (lf 4094124083) (lf 136905372803273) (lf 981880387217866798) (lf 7748542319452104507412))) (node (node (node (lf 14429708441) (lf 1125997771565187108) (lf 14429708441) (lf 14429708441)) (lf 5302198343) (lf 2039929) (lf 1071947978161569825)) (node (node (lf 11879653543) (lf 9224443984833743274022) (lf 11879653543) (lf 11879653543)) (lf 7583965201) (lf 3473693) (lf 7453376395475658784780)) (node (lf 33538661834789) (lf 14698569931) (lf 810737553325326360) (lf 1071972167417741326)) (node (lf 1548349) (lf 8322416684) (lf 981886984287633466) (lf 1125984577425539098)))) (node (node (node (node (lf 11275534480) (lf 7453367395972985421850) (lf 11275534480) (lf 11275534480)) (lf 4228341807) (lf 1080995317913600174) (lf 1117012565295038554)) (node (node (lf 102815008776331) (lf 1126010965704917028) (lf 102815008776331) (lf 102815008776331)) (lf 1663051) (lf 68177976049722) (lf 7453151215494289850380)) (node (node (lf 12617883788) (lf 9002956961756329164850) (lf 12617883788) (lf 12617883788)) (lf 12544182333624451366932) (lf 3457353) (lf 1071941381091704846)) (node (lf 65424633258023) (lf 2072733) (lf 1134996726765027356) (lf 1044916484390027284))) (node (node (node (lf 774704907479523466) (lf 9002956948562189631514) (lf 774704907479523466) (lf 774704907479523466)) (lf 96718788214909369626001440) (lf 68177774944308) (lf 91268122460174)) (node (node (lf 10551960982613844549658) (lf 7748434242956652068902) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 5436448837) (lf 139105000128700) (lf 909804095509135372)) (node (node (lf 1450033) (lf 9224471022924181962820) (lf 1450033) (lf 1450033)) (lf 65427317907539) (lf 3375473) (lf 891803990382395406)) (node (lf 8120639529) (lf 15638241477) (lf 927836092177694764) (lf 7748434233061047418900))) (node (node (node (lf 46732801155093) (lf 945847186716147748) (lf 46732801155093) (lf 46732801155093)) (lf 5637734469) (lf 69826975031351) (lf 115454224138273)) (node (node (lf 30239724216359) (lf 9224263840848648126502) (lf 30239724216359) (lf 30239724216359)) (lf 61028197556239) (lf 3416479) (lf 7305712370893166362636)) (node (lf 1466419) (lf 5973385241) (lf 3383707) (lf 1071964470836232206)) (node (lf 67623924949019) (lf 1080992018976014504) (lf 918833290969448500) (lf 9224443974938138624020))) (node (node (node (lf 14362787992) (lf 1044942872669356068) (lf 14362787992) (lf 14362787992)) (lf 118211393167559) (lf 66528440295481) (lf 909835985037639750)) (node (node (lf 15637749927) (lf 7453367409167124955186) (lf 15637749927) (lf 15637749927)) (lf 5772050515) (lf 3522857) (lf 9224263826554996965388)) (node (lf 31339638464533) (lf 14698504347) (lf 981874339165716504) (lf 6125012668180596998164)) (node (lf 8389107771) (lf 69826572574799) (lf 1144016570873266234) (lf 7453232287984164061210)))) (node (node (node (node (lf 10403029131) (lf 9076680874462378754074) (lf 10403029131) (lf 10403029131)) (lf 4228243487) (lf 7584211049) (lf 1135043456478969976)) (node (node (lf 1286173) (lf 1108000964973576228) (lf 1286173) (lf 1286173)) (lf 6040420427) (lf 1144052860663447770) (lf 693631310845132812)) (node (node (lf 4228243495) (lf 7453376426261984362564) (lf 4228243495) (lf 4228243495)) (lf 16443416787) (lf 3391829) (lf 97859890610190)) (node (lf 12819292339) (lf 6376087583) (lf 878304192522305566) (lf 1125981278890655764))) (node (node (node (lf 25840603766799) (lf 9003056027753991962650) (lf 25840603766799) (lf 25840603766799)) (lf 1548473) (lf 136905641205973) (lf 84671052677146)) (node (node (lf 270367) (lf 7305793449980110340134) (lf 270367) (lf 270367)) (lf 112713566560397) (lf 69826975227967) (lf 1098955282677268492)) (node (node (lf 7583703081) (lf 9224281872839343685702) (lf 7583703081) (lf 7583703081)) (lf 12618104422856315822162) (lf 3539313) (lf 1071947978161569806)) (node (lf 16711622839) (lf 66528037642313) (lf 981891932693938220) (lf 9002893894868871446548))) (node (node (node (lf 46182978256917) (lf 1107976775717404708) (lf 46182978256917) (lf 46182978256917)) (lf 125908377215173) (lf 69277219209270) (lf 130849265975329)) (node (node (lf 95668787273890) (lf 9002920926362240368678) (lf 95668787273890) (lf 95668787273890)) (lf 130855776895174) (lf 3547567) (lf 9002812825677532119052)) (node (lf 3892740147) (lf 67626341195859) (lf 810737552788455440) (lf 909835981346619406)) (node (lf 138001394393243) (lf 16040943819) (lf 1080962877555081268) (lf 882790193923653658))) (node (node (node (lf 1261056277933719577) (lf 1126007667169984548) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 117661570228418) (lf 113643749955257345633878072) (lf 747674506507698188)) (node (node (lf 475180) (lf 9076680887656518287410) (lf 475180) (lf 475180)) (lf 117661972979906) (lf 3359035) (lf 9224281840953506480140)) (node (lf 134702322573461) (lf 138003407855771) (lf 783715955829489692) (lf 7453178241490100633620)) (node (lf 8389107741) (lf 69276749652046) (lf 1080976071694614604) (lf 9002758790178584969242))))) (node (node (node (node (node (lf 1597579) (lf 7453286331179692605466) (lf 1597579) (lf 1597579)) (lf 12685058221) (lf 140203907735759) (lf 981901277938794580)) (node (node (lf 50029859676187) (lf 1098987168514752548) (lf 50029859676187) (lf 50029859676187)) (lf 12101460473106039095364) (lf 136905574121656) (lf 1044912086343335948)) (node (node (lf 368677) (lf 9002902918560800620594) (lf 368677) (lf 368677)) (lf 64327403610195) (lf 3440961) (lf 84664811470862)) (node (lf 1098979476296319124) (lf 2072795) (lf 918823944650850332) (lf 9224065672569438814228))) (node (node (node (lf 24740957921293) (lf 8781541976481743814682) (lf 24740957921293) (lf 24740957921293)) (lf 17114325179) (lf 16175186096) (lf 8043618184630142189620)) (node (node (lf 86322065875085) (lf 1099009158747635748) (lf 86322065875085) (lf 86322065875085)) (lf 8634058123378647646346) (lf 1144052309766652090) (lf 7748326142271943819276)) (node (node (lf 61026049777679) (lf 9002920942854914785348) (lf 61026049777679) (lf 61026049777679)) (lf 16443416773) (lf 3375457) (lf 127550328438798)) (node (lf 135802505322663) (lf 12987084340326780502048) (lf 954855490918711336) (lf 7748380189865518874644))) (node (node (node (lf 43433863667727) (lf 9076897047244492931098) (lf 43433863667727) (lf 43433863667727)) (lf 1630403) (lf 139104664330421) (lf 91268122460196)) (node (node (lf 1466531) (lf 9076680881059448520742) (lf 1466531) (lf 1466531)) (lf 61028331806795) (lf 140204511772862) (lf 7453232280287582666764)) (node (node (lf 16174686383) (lf 8560235117180634153034) (lf 16174686383) (lf 16174686383)) (lf 135254360342726) (lf 3375485) (lf 891810587452260366)) (node (lf 16711622825) (lf 65977744687144) (lf 810743601377476654) (lf 9002902902068126203924))) (node (node (node (lf 116560313385109) (lf 945853783786012708) (lf 116560313385109) (lf 116560313385109)) (lf 1026937276964839618) (lf 139654621749430) (lf 882796790993436705)) (node (node (lf 57727649128485) (lf 9002956955159259398182) (lf 57727649128485) (lf 57727649128485)) (lf 5436465225) (lf 3375389) (lf 9002893890470824935436)) (node (lf 102266796662946) (lf 67626072629275) (lf 1134996725959720976) (lf 1107994367903711246)) (node (lf 1126004373065261210) (lf 7583932461) (lf 918836589504331834) (lf 1071941381091786778)))) (node (node (node (node (lf 581671) (lf 9076599809669085937690) (lf 581671) (lf 581671)) (lf 16980091053) (lf 140203773255855) (lf 981902377450422358)) (node (node (lf 49481915809819) (lf 1044946171204288548) (lf 49481915809819) (lf 49481915809819)) (lf 15638012103) (lf 68727731871803) (lf 666609713080860684)) (node (node (lf 103365905588364) (lf 9002920932959310135346) (lf 103365905588364) (lf 103365905588364)) (lf 64327135158293) (lf 3547567) (lf 909811792090447886)) (node (lf 65424767508531) (lf 1745053) (lf 981874339434151964) (lf 891794094777729044))) (node (node (node (lf 41784394874893) (lf 9002920919765170602010) (lf 41784394874893) (lf 41784394874893)) (lf 12819226783) (lf 68727597867061) (lf 76968230133772)) (node (node (lf 103914386137229) (lf 7231925408891845099558) (lf 103914386137229) (lf 103914386137229)) (lf 5167996997) (lf 16980599029) (lf 801717702841630732)) (node (node (lf 130853696299174) (lf 9224317900536851087428) (lf 130853696299174) (lf 130853696299174)) (lf 1761367) (lf 3490145) (lf 137447141048334)) (node (lf 3825655861) (lf 1925283) (lf 837764099630121004) (lf 7231925398996240449556))) (node (node (node (lf 11812348044) (lf 882796790993436708) (lf 11812348044) (lf 11812348044)) (lf 46734412161093) (lf 2023543) (lf 107760797122596)) (node (node (lf 3489988645) (lf 8781541983078813581350) (lf 3489988645) (lf 3489988645)) (lf 43435743043599) (lf 1056893) (lf 9002758782482003574796)) (node (node (lf 11879653521) (lf 9076897078030818508882) (lf 11879653521) (lf 11879653521)) (lf 5973401625) (lf 3506557) (lf 1125997771565187086)) (node (lf 4228341811) (lf 136905372803241) (lf 1135002774548742190) (lf 9002920916466635718676))) (node (node (node (lf 14429905049) (lf 891820483057057828) (lf 14429905049) (lf 14429905049)) (lf 5839069255) (lf 66528440393833) (lf 1071947979437228070)) (node (node (lf 128104984289447) (lf 9076897053841562697766) (lf 128104984289447) (lf 128104984289447)) (lf 1728595) (lf 3490077) (lf 8560181039900245147660)) (node (lf 29140480991253) (lf 16846119123) (lf 837759151089598488) (lf 1108000964973576206)) (node (lf 4094124085) (lf 7516815404) (lf 981891933633462330) (lf 6567788572444494970906)))) (node (node (node (node (lf 13423018128) (lf 7748515301152875118618) (lf 13423018128) (lf 13423018128)) (lf 4228341791) (lf 1144046262788145326) (lf 1135026963804553306)) (node (node (lf 120409073901723) (lf 1044950569250865188) (lf 120409073901723) (lf 120409073901723)) (lf 50033081294923) (lf 69277487677498) (lf 7748299120674179547148)) (node (node (lf 1433647) (lf 9076743938051301589042) (lf 1433647) (lf 1433647)) (lf 12544308436063486623764) (lf 3359055) (lf 1107970178647539726)) (node (lf 65425170161703) (lf 1135026967093543068) (lf 774708756708950046) (lf 1071938082556903444))) (node (node (node (lf 918820095555379338) (lf 9076743924857162055706) (lf 918820095555379338) (lf 918820095555379338)) (lf 1564861) (lf 65978550091828) (lf 81366276644884)) (node (node (lf 86441664369572614550798350) (lf 8560090982201348735014) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 44535388872717) (lf 2089087) (lf 945832893064970252)) (node (node (lf 3288719401) (lf 7748542346939895201862) (lf 3288719401) (lf 3288719401)) (lf 65426781003847) (lf 3408241) (lf 909818389160312846)) (node (lf 8120639513) (lf 16443547845) (lf 954857689941966892) (lf 9002812830075578630164))) (node (node (node (lf 46732801187861) (lf 1044926379994693668) (lf 46732801187861) (lf 46732801187861)) (lf 5637767237) (lf 69277286588502) (lf 115457378631716)) (node (node (lf 3154452519) (lf 7748542329347709157414) (lf 3154452519) (lf 3154452519)) (lf 61028197523471) (lf 3449251) (lf 7453286323483111211020)) (node (lf 32439284441139) (lf 8120901657) (lf 3408255) (lf 1098986069003108366)) (node (lf 8254873627) (lf 1117020815994978472) (lf 954862087988478004) (lf 9224470996535902896148))) (node (node (node (lf 117659959279768) (lf 1071964470836232228) (lf 117659959279768) (lf 117659959279768)) (lf 963883583378350274) (lf 66528306077785) (lf 1071972167417741345)) (node (node (lf 1044936280432255142) (lf 7748515314347014651954) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 6040485971) (lf 3359023) (lf 7748542315054057996300)) (node (lf 64324987297813) (lf 16846119067) (lf 1134996726496591896) (lf 6567734525950431543316)) (node (lf 8389107765) (lf 69826572574767) (lf 981894680869027912) (lf 7748380193164053757978)))) (node (node (node (node (lf 13624254603) (lf 9224254827052323602458) (lf 13624254603) (lf 13624254603)) (lf 8523341855) (lf 7584161873) (lf 1144052854756982908)) (node (node (lf 15944730714125) (lf 1126015363751493668) (lf 15944730714125) (lf 15944730714125)) (lf 6040436811) (lf 1144052860663447738) (lf 6125012663782550487052)) (node (node (lf 3154436111) (lf 7748524331441874059332) (lf 3154436111) (lf 3154436111)) (lf 14295916693) (lf 3424597) (lf 107756703219726)) (node (lf 12282388647) (lf 6376054815) (lf 918823944785068062) (lf 6567788569145960087572))) (node (node (node (lf 43433863553039) (lf 9076843004048964386842) (lf 43433863553039) (lf 43433863553039)) (lf 1548465) (lf 136905641205941) (lf 747682203089248282)) (node (node (lf 270365) (lf 7453367402570055188518) (lf 270365) (lf 270365)) (lf 13758980237) (lf 115457138711704186097745982) (lf 1125976880844144652)) (node (node (lf 7583703057) (lf 9076743949046417866822) (lf 7583703057) (lf 7583703057)) (lf 135804116164807) (lf 3408249) (lf 1098969576328445966)) (node (lf 12416622761) (lf 62129453998121) (lf 1080958479508570156) (lf 9224254823753788719124))) (node (node (node (lf 99516339658901) (lf 1125991174495322148) (lf 99516339658901) (lf 99516339658901)) (lf 8412670172896167502018) (lf 140204444672215) (lf 130850541649956)) (node (node (lf 100066833784994) (lf 9076707902657212792870) (lf 100066833784994) (lf 100066833784994)) (lf 13893189830) (lf 3457297) (lf 9224173754562449391628)) (node (lf 3892756531) (lf 67626341195803) (lf 837759150552727568) (lf 945864778902454286)) (node (lf 138001528610971) (lf 16846250187) (lf 1116991674574110772) (lf 891797393312612378))) (node (node (node (lf 10330573028833030774804) (lf 909835981346619428) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 1646665) (lf 136905775554793) (lf 801717702841450508)) (node (node (lf 475182) (lf 9224254840246463135794) (lf 475182) (lf 475182)) (lf 119860996235458) (lf 3391803) (lf 9224443970540092112908)) (node (lf 134702591025301) (lf 138003407790235) (lf 810737553593761820) (lf 7748326146669990330388)) (node (lf 12685107381) (lf 69276749652014) (lf 1117004868713644108) (lf 9076545766473557393434))))) (node (node (node (node (node (lf 13020446858) (lf 7748434236359582302234) (lf 13020446858) (lf 13020446858)) (lf 12685058205) (lf 140203907735727) (lf 1080980469741125716)) (node (node (lf 50031738724379) (lf 1107994367903711268) (lf 50031738724379) (lf 50031738724379)) (lf 12101532535098593321028) (lf 2056315) (lf 1098955282677088268)) (node (node (lf 499757) (lf 9224263847445717893170) (lf 499757) (lf 499757)) (lf 48933972369429) (lf 3473729) (lf 747682203089190926)) (node (lf 1098981675319574676) (lf 1794205) (lf 927831143905607708) (lf 747678904554389524))) (node (node (node (lf 42333143965709) (lf 9002902905366661087258) (lf 42333143965709) (lf 42333143965709)) (lf 12819292335) (lf 16175136944) (lf 9150422829054728552500)) (node (node (lf 10537361557) (lf 1126030756914511908) (lf 10537361557) (lf 10537361557)) (lf 8634058124478159274122) (lf 2072701) (lf 8781343810401557757964)) (node (node (lf 91277957943850287122137102) (lf 9224281871739832057924) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14295802005) (lf 3408225) (lf 130849265975310)) (node (lf 16577388711) (lf 1925349) (lf 981877088682983464) (lf 8781397857995132813332))) (node (node (node (lf 82209907429036952849072140) (lf 9224470999834437779482) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1663171) (lf 1135043461982748884) (lf 97859890610209)) (node (node (lf 29140078370853) (lf 9224254833649393369126) (lf 29140078370853) (lf 29140078370853)) (lf 44535523139599) (lf 140204511707326) (lf 7748380185467472363532)) (node (node (lf 11879686313) (lf 9002956974950468698186) (lf 11879686313) (lf 11879686313)) (lf 5973401685) (lf 3391869) (lf 909824986230177806)) (node (lf 16711622809) (lf 136904835899593) (lf 918829992434565166) (lf 9076689878363098628116))) (node (node (node (lf 116560313417877) (lf 1044932977064558628) (lf 116560313417877) (lf 116560313417877)) (lf 1630279) (lf 136356019486902) (lf 891803990382395425)) (node (node (lf 10920940896786848227366) (lf 9224317884044176670758) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 5436448841) (lf 3391773) (lf 9076680866765797359628)) (node (lf 1482805) (lf 12765696389844703002650) (lf 734172511369134104) (lf 945866977925742606)) (node (lf 1126003273486450842) (lf 8389238829) (lf 954865386523361338) (lf 1098962979258662938)))) (node (node (node (node (lf 13490135185) (lf 9224173762259030786074) (lf 13490135185) (lf 13490135185)) (lf 1564735) (lf 1144046262788374734) (lf 1135024764781297750)) (node (node (lf 87421711769739) (lf 1098989367538040868) (lf 87421711769739) (lf 87421711769739)) (lf 15638012101) (lf 69827243499579) (lf 6567707499954620760076)) (node (node (lf 12617908397) (lf 9224281861844227407922) (lf 12617908397) (lf 12617908397)) (lf 48933972254741) (lf 3375433) (lf 945840589646282766)) (node (lf 65424767508519) (lf 2072781) (lf 1080953531236483100) (lf 909808493555646484))) (node (node (node (lf 112709673787531) (lf 9224281848650087874586) (lf 112709673787531) (lf 112709673787531)) (lf 17114325167) (lf 68727329169461) (lf 2416189454)) (node (node (lf 10537312397) (lf 7305712385186817523750) (lf 10537312397) (lf 10537312397)) (lf 42336231399437) (lf 139105067245757) (lf 882782497342259212)) (node (node (lf 130854635831471) (lf 8781695121958818873412) (lf 130854635831471) (lf 130854635831471)) (lf 65426915254355) (lf 3514795) (lf 801731996492808206)) (node (lf 8120639543) (lf 128658162860194) (lf 900814494413422636) (lf 7305712375291212873748))) (node (node (node (lf 1220629) (lf 891803990382395428) (lf 1220629) (lf 1220629)) (lf 46184589230149) (lf 69827109511255) (lf 108856349065249)) (node (node (lf 3490021413) (lf 9002902911963730853926) (lf 3490021413) (lf 3490021413)) (lf 61029271330891) (lf 1056889) (lf 9224119711366920847372)) (node (node (lf 16174686377) (lf 9224471046013926146158) (lf 16174686377) (lf 16174686377)) (lf 5973385289) (lf 3539325) (lf 891820483057057806)) (node (lf 3959840795) (lf 1117024664621449416) (lf 837768497676632116) (lf 9224281845351552991252))) (node (node (node (lf 12215107736) (lf 909834881834975268) (lf 12215107736) (lf 12215107736)) (lf 5839118407) (lf 66528440393785) (lf 1098969576328445985)) (node (node (lf 12416524455) (lf 9224471006431507546150) (lf 12416524455) (lf 12416524455)) (lf 50033618231379) (lf 3359007) (lf 8781541968785162420236)) (node (lf 64324987412517) (lf 14698569883) (lf 878304192119652376) (lf 1126015363751493646)) (node (lf 4094124077) (lf 8322121772) (lf 1080966176089964602) (lf 7231871359099246788634)))) (node (node (node (node (lf 13423149200) (lf 8560172040397571784730) (lf 13423149200) (lf 13423149200)) (lf 8523341883) (lf 1144045712696787118) (lf 1144034163059310682)) (node (node (lf 981871590655615114) (lf 1071972167417741348) (lf 981871590655615114) (lf 981871590655615114)) (lf 49483258363979) (lf 140204578791611) (lf 9002677717688710758412)) (node (node (lf 3288719375) (lf 9224317890641246437426) (lf 3288719375) (lf 3288719375)) (lf 12544308436063486509076) (lf 3457359) (lf 1125984577425457166)) (node (lf 12416639143) (lf 6376087639) (lf 810737553727979550) (lf 1098959680723779604))) (node (node (node (lf 918828892453707914) (lf 9224317877447106904090) (lf 918828892453707914) (lf 918828892453707914)) (lf 1564857) (lf 68177573347380) (lf 747678904554364948)) (node (node (lf 10551960982613844549646) (lf 8781451911086266007590) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 5167947789) (lf 69827243729007) (lf 1044912086343516172)) (node (node (lf 7583703087) (lf 8781560015069509140550) (lf 7583703087) (lf 7583703087)) (lf 65427317907527) (lf 3457393) (lf 945847186716147726)) (node (lf 12416639157) (lf 134155989721284) (lf 963864889196724268) (lf 9224173758960495902740))) (node (node (node (lf 28589181566997) (lf 1071947978161569828) (lf 28589181566997) (lf 28589181566997)) (lf 117111747322053) (lf 69277286588470) (lf 127550328438817)) (node (node (lf 3691372583) (lf 8560199068592405823526) (lf 3691372583) (lf 3691372583)) (lf 100949364644900102929432590) (lf 3482023) (lf 7748434228663000907788)) (node (lf 31889461510195) (lf 1794139) (lf 734172510832263184) (lf 1107993268392067086)) (node (lf 94905178124558541550665754) (lf 1117024664621220008) (lf 963869287243235380) (lf 747682203089272858))) (node (node (node (lf 14362787998) (lf 1098986069003108388) (lf 14362787998) (lf 14362787998)) (lf 113263121064130) (lf 113643749955258445950812216) (lf 693631310173945868)) (node (node (lf 3959808045) (lf 8781532982476628590642) (lf 3959808045) (lf 3959808045)) (lf 6040502355) (lf 3522863) (lf 9002920912068589207564)) (node (lf 93091568025198314593222676) (lf 138003407855819) (lf 756694358065217564) (lf 7231817312605183361044)) (node (lf 4094009373) (lf 62129856700463) (lf 954875282128011340) (lf 8560036932408750424090)))) (node (node (node (node (lf 13624369291) (lf 7453376403172240179226) (lf 13624369291) (lf 13624369291)) (lf 12819325111) (lf 7584161841) (lf 8043483061248158040088)) (node (node (lf 10478020867438799962132) (lf 1071984262045827108) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 113813212455051) (lf 1144052860663316666) (lf 6567734521552385032204)) (node (node (lf 7449468967) (lf 8781541999571487998020) (lf 7449468967) (lf 7449468967)) (lf 134704470319301) (lf 3359063) (lf 108856349065230)) (node (lf 135801968418983) (lf 6375989279) (lf 981874339568369694) (lf 7231871355800711905300))) (node (node (node (lf 3154370575) (lf 9224416956638909235226) (lf 3154370575) (lf 3154370575)) (lf 1515697) (lf 136905641074869) (lf 891797393312587802)) (node (node (lf 270361) (lf 7748515307749944885286) (lf 270361) (lf 270361)) (lf 13758931085) (lf 115457138711701987074490430) (lf 6567788564747913576460)) (node (node (lf 11879702701) (lf 9224317901636362715206) (lf 11879702701) (lf 11879702701)) (lf 14430134471) (lf 3424633) (lf 1107976775717404686)) (node (lf 12416622745) (lf 65978214719560) (lf 1116987276527599660) (lf 7453376399873705295892))) (node (node (node (lf 117110136316053) (lf 882803388063301668) (lf 117110136316053) (lf 117110136316053)) (lf 954875284611965122) (lf 136905775308983) (lf 134148203511841)) (node (node (lf 100067236438178) (lf 9224281855247157641254) (lf 100067236438178) (lf 100067236438178)) (lf 15973605578) (lf 3408153) (lf 7453367388276404027404)) (node (lf 837769598330101922) (lf 67626072694859) (lf 918823943845543952) (lf 1044943972181000206)) (node (lf 138001260109979) (lf 137454927306954) (lf 1135006073083625524) (lf 909811792090529818))) (node (node (node (lf 1253525) (lf 945864778902454308) (lf 1253525) (lf 1253525)) (lf 57729259987013) (lf 136905708437736) (lf 882782497342078988)) (node (node (lf 1417261) (lf 7453376416366379712562) (lf 1417261) (lf 1417261)) (lf 119861130453186) (lf 3522875) (lf 81366276538382)) (node (lf 134702859460757) (lf 1126020317460381850) (lf 819744752848519196) (lf 8559982885914686996500)) (node (lf 12685107373) (lf 61580100878382) (lf 1135019267223158860) (lf 9224119719063502241818))))) (node (node (node (node (node (lf 319503) (lf 8560090975604278968346) (lf 319503) (lf 319503)) (lf 16980091061) (lf 132507191861423) (lf 1117009266760155220)) (node (node (lf 31887850700827) (lf 1126008766681628708) (lf 31887850700827) (lf 31887850700827)) (lf 128106595147973) (lf 69827377979483) (lf 1125976880843964428)) (node (node (lf 368653) (lf 7748542335944778924082) (lf 368653) (lf 368653)) (lf 64327135158341) (lf 3506497) (lf 801725399422943246)) (node (lf 1098981675520925844) (lf 1745101) (lf 954852741669879836) (lf 801722100888141844))) (node (node (node (lf 42334217805837) (lf 9076689881661633511450) (lf 42334217805837) (lf 42334217805837)) (lf 12819292319) (lf 2007157) (lf 9372026969911710318676)) (node (node (lf 103914386186381) (lf 1108019656671526948) (lf 103914386186381) (lf 103914386186381)) (lf 1679437) (lf 8389615733) (lf 9224065668171392303116)) (node (node (lf 131403519221927) (lf 8560235113882099269700) (lf 131403519221927) (lf 131403519221927)) (lf 16443416725) (lf 3440993) (lf 134148203511822)) (node (lf 9076653869361651925158) (lf 1876163) (lf 783720904101576748) (lf 9002758786880050085908))) (node (node (node (lf 10035389090458612408332) (lf 9224480007033692536858) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 1728707) (lf 1117027413064843444) (lf 97865192325156)) (node (node (lf 28590255439909) (lf 7453376409769309945894) (lf 28590255439909) (lf 28590255439909)) (lf 52232104534087) (lf 140204243271870) (lf 8560036924712169029644)) (node (node (lf 11879686289) (lf 8781695129655400267858) (lf 11879686289) (lf 11879686289)) (lf 5973401673) (lf 3416479) (lf 945853783786012686)) (node (lf 1531963) (lf 136904835899561) (lf 954858789453594670) (lf 9224263830953043476500))) (node (node (node (lf 12282224793) (lf 1071954575231434788) (lf 12282224793) (lf 12282224793)) (lf 47834058006599) (lf 139654554370230) (lf 945847186716147745)) (node (node (lf 10920940896786848227364) (lf 9003083055948826001446) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 7583965257) (lf 3440925) (lf 9224254819355742208012)) (node (lf 31339638579237) (lf 12765696389844702937114) (lf 774708756306296856) (lf 1044950569250865166)) (node (lf 1126004372998078618) (lf 8322416716) (lf 963872585778118714) (lf 1107970178647621658)))) (node (node (node (node (lf 13490266265) (lf 7305793443383040573466) (lf 13490266265) (lf 13490266265)) (lf 4228341815) (lf 1144046262788374702) (lf 1080983768276009050)) (node (node (lf 120407060603019) (lf 1107996566926999588) (lf 120407060603019) (lf 120407060603019)) (lf 127556839325892) (lf 69277555056730) (lf 7231790286609372577804)) (node (node (lf 11812577420) (lf 8560235103986494619698) (lf 11812577420) (lf 11812577420)) (lf 64327135043605) (lf 3424585) (lf 1044919782924828686)) (node (lf 65425170161715) (lf 1679517) (lf 1116982328255512604) (lf 945837291111481364))) (node (node (node (lf 112711552868493) (lf 8560235090792355086362) (lf 112711552868493) (lf 112711552868493)) (lf 17114325151) (lf 68177774944340) (lf 8657338382)) (node (node (lf 12684861589) (lf 7453286337776762372134) (lf 12684861589) (lf 12684861589)) (lf 5167996941) (lf 16980549821) (lf 891789696731217932)) (node (node (lf 130854635823270) (lf 9224444001326417690692) (lf 130854635823270) (lf 130854635823270)) (lf 65426915254343) (lf 3539297) (lf 882796790993436686)) (node (lf 3825639465) (lf 16443580645) (lf 918828892922937388) (lf 7453286327881157722132))) (node (node (node (lf 46731190542357) (lf 909818389160312868) (lf 46731190542357) (lf 46731190542357)) (lf 5100863557) (lf 66528440148023) (lf 108860308766756)) (node (node (lf 1368103) (lf 9076689888258703278118) (lf 1368103) (lf 1368103)) (lf 52232104534031) (lf 1056881) (lf 7231925394598193938444)) (node (lf 16174686353) (lf 8120901717) (lf 3359103) (lf 945863679390810126)) (node (lf 8254873651) (lf 1117024664621449384) (lf 900818892459933748) (lf 9002956945263654748180))) (node (node (node (lf 14362591384) (lf 945863679390810148) (lf 14362591384) (lf 14362591384)) (lf 47284235075655) (lf 66528440295513) (lf 909835981346619425)) (node (node (lf 128105521160359) (lf 7305793456577180106802) (lf 128105521160359) (lf 128105521160359)) (lf 49483795300435) (lf 3424553) (lf 9076689873965052117004)) (node (lf 64324987412501) (lf 16846119115) (lf 918823944382414872) (lf 693635708891643924)) (node (lf 4094124061) (lf 1957999) (lf 1135009371618508858) (lf 7305658335394219212826)))) (node (node (node (node (lf 13423149208) (lf 9002893898167406329882) (lf 13423149208) (lf 13423149208)) (lf 4228309039) (lf 1974385) (lf 1135039058432458864)) (node (node (lf 981886983818403978) (lf 1098993765584617508) (lf 981886983818403978) (lf 981886983818403978)) (lf 5235114059) (lf 140204578660539) (lf 9224038646573628030988)) (node (node (lf 7449485359) (lf 9224471013028577312818) (lf 7449485359) (lf 7449485359)) (lf 14295916741) (lf 3375445) (lf 91262015537166)) (node (lf 135802102669479) (lf 6376087631) (lf 837759151492251678) (lf 1107966880112738324))) (node (node (node (lf 5301739535) (lf 8781695098869074690074) (lf 5301739535) (lf 5301739535)) (lf 1564849) (lf 139104933028021) (lf 84664811528218)) (node (node (lf 12751986842) (lf 9002812839971183280166) (lf 12751986842) (lf 12751986842)) (lf 13758980293) (lf 69826975227999) (lf 1071933684510392332)) (node (node (lf 3288703017) (lf 9002920943954426413126) (lf 3288703017) (lf 3288703017)) (lf 12617996333166656897094) (lf 3482023) (lf 1044926379994693646)) (node (lf 12416639145) (lf 1908841) (lf 981879287706239020) (lf 7453367392674450538516))) (node (node (node (lf 46182978224149) (lf 1098969576328445988) (lf 46182978224149) (lf 46182978224149)) (lf 125907840344261) (lf 65978684325942) (lf 127552006717476)) (node (node (lf 29689901285415) (lf 8781559997477323096102) (lf 29689901285415) (lf 29689901285415)) (lf 131405532717255) (lf 3514795) (lf 8781451896792614846476)) (node (lf 3624304691) (lf 52232909905995) (lf 774708755769425936) (lf 1126007667169984526)) (node (lf 138001394393267) (lf 16846282987) (lf 981883685752750132) (lf 801725399423025178))) (node (node (node (lf 1253401) (lf 1107993268392067108) (lf 1253401) (lf 1253401)) (lf 117661167575234) (lf 113643749955258445145505848) (lf 76968229978124)) (node (node (lf 376876) (lf 9002893911361545863218) (lf 376876) (lf 376876)) (lf 981902380739748034) (lf 3391797) (lf 9076707888363561631756)) (node (lf 134702859460787) (lf 120410684874907) (lf 774708756574732316) (lf 7305604288900155785236)) (node (lf 8389107757) (lf 69826438094895) (lf 981896879892283468) (lf 8781397861293667696666)))) (node (node (node (node (lf 111061010317451) (lf 7748524308352129875994) (lf 111061010317451) (lf 111061010317451)) (lf 12819325103) (lf 111225898279995991730552880) (lf 8855220876281263800364)) (node (node (lf 10478020867438799962124) (lf 1099005860212703268) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 8634058124478226456770) (lf 9372081034554964132026) (lf 7305604284502109274124)) (node (node (lf 7449600047) (lf 9076689904751377694788) (lf 7449600047) (lf 7449600047)) (lf 117112149942421) (lf 3391835) (lf 111055640756238)) (node (lf 16577388723) (lf 8523603999) (lf 1134996726899245086) (lf 7305658332095684329492))) (node (node (node (lf 5301854223) (lf 9076870025646728658970) (lf 5301854223) (lf 5301854223)) (lf 104466222612656) (lf 139104664461525) (lf 891797397272313882)) (node (node (lf 270353) (lf 8781532975879558823974) (lf 270353) (lf 270353)) (lf 1695823) (lf 140204578889967) (lf 7231871351402665394188)) (node (node (lf 11879702697) (lf 9003083073541012045894) (lf 11879702697) (lf 11879702697)) (lf 16577650899) (lf 3449251) (lf 1125991174495322126)) (node (lf 16711622837) (lf 65978214719528) (lf 1135001675037114412) (lf 8560181044298291658772))) (node (node (node (lf 98966516727957) (lf 891810587452260388) (lf 98966516727957) (lf 98966516727957)) (lf 1026932878649893058) (lf 140204310192311) (lf 134149076582436)) (node (node (lf 1384489) (lf 8560235097389424853030) (lf 1384489) (lf 1384489)) (lf 15973605574) (lf 3424537) (lf 7748515293456293724172)) (node (lf 100067639189666) (lf 50033349713947) (lf 954852740864573456) (lf 1071965570347876366)) (node (lf 855787295844221082) (lf 8389533773) (lf 1144013272338382900) (lf 945840589646364698))) (node (node (node (lf 1269787) (lf 1044943972181000228) (lf 1269787) (lf 1269787)) (lf 57729796874311) (lf 136905708437688) (lf 891789696731037708)) (node (node (lf 401453) (lf 7748524321546269409330) (lf 401453) (lf 401453)) (lf 1744981) (lf 3375425) (lf 747678904554258446)) (node (lf 846777897163571348) (lf 1794261) (lf 837759151358033948) (lf 9002704743684521541652)) (node (lf 12685107357) (lf 69276682272814) (lf 1144026466477916236) (lf 7231925402294775332890))))))
set_option maxRecDepth 524288 in
private def p19231 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112272c24109c91426120899689ff09044c944ef8482262212fc24104bd0a8612282a084bb090412e42638482098a17cc24705f10bde12382f689b7133c4a7425b8482096a13bc24304ed09d6121827485f7091c17d42fd848e0bf214fc245053d0a9612282a481b3030406c42a3848a0a8a0b1c0c302c5036e06080da81bb030406e415f8186057a0aec0c302b905860618160889f090426d43498a7e13ba0b3c4a509410456081815b0392072c0ab816702da05ac1a4815702ca056c0e581c9038e239c08a82f108b2115c17a82ff096611a41aa8447074a128a08ac66b0cd20cc4199832d1196090c39c81150462143428483ed0a1615342544349838e044c08183d709f20cc4199832d089e0d544f884b308aa133427f81150692090c286854f87d60a5c29ec417057e1042286c2a705520aac286851784620e8c29e85088a1b198c33689a10c690d2626683550cca08c42508509094a142c1f6852f05520d2227fc3d70e7613ce25584a0889f0a6c020851681a7190c42988510c82212442a83d7089e03ec07b81c70392072c0e680ff020e1f54354801901a60bc417a835506ae14340c582310a12025c38b850b014614bc3c2830512f20e8a069c01906560ccc4268279057e0a6c1aa80d2889f215432086431212063c0c5896701fe041411884ff0a121544285854f09e614bc092844f05e20bd41ab84bb08a626fc4bcc2c505520a5a4b3c18b031e190432180f903921c5c08a823109fe14242a8850b0a9e14bc2a6844f05e20bd41ab84bb08a611ac4df84a905520fb2227c6410c860cac1988333065a113c426824304ee09ec4b383a29213044c0ad81c7039a03d43ea84f90c8f0cac199884d04f20afc14d829706aa0abc354862d8032034e0548096818b034c062890913c62182062c1910c5a0314322c0070e3d18b64bc811b0e3d13e622c82f509660d544f840d381a613e448789e310c513e631684f90a27040c07b44f990ca219c322864701ee03ec07f810505aa064c0c6823109fe14242a8850b09f214bc0ea835f05ea0a64198832d05520e8a16ac0fb038e03dc00580070a260b52316c9790c5927a606880c892f3040c4bc462d82361c6206bc4ff0461031606b80f7018a055a069c9e513d2034c29bc0070e41145608d872081a706444f2895d038e034c005800705aa1c94289c35507ae27b4286c4590966128a16ac2f505e60a6414d8331065a0aa415583e305aa145428985370aa214a42868283077a18b44df40d392ba071c0c889e501ee046c39280f70236044c1eb80d306aa27c42598459066627b24f8c3d7093e12941f489ef882e103a4f6c32b05da1c74121827704f60a24128871a81a7046c17a829905360cc4199832d05c20aac15f82d50a261544286811301a60a0c1e089eb882e10424f4c9e513cf001c39149e5820603dc4bcc0d30191145e14c82f505362794170833106660b544bc851693cb0a6417a82f305560cb418a49e381c2040c06449e186ba0a6a097c11d0e6d04ae0958237025d14c6298855109e5277e1af829a818f05b406349dd88d6115a4edc10301f127660b580cc93af0d5417a49d5894e12424e9c4b5092527461b1829a939f040407c49cd822603ea4e5c18902b5272625a83fe938f071c07d49c583a603ea4e1c11b01ed270613e824e8a8b0d8c14c443f887e0eb20ccc0c30332058c110806c883f133c20f44db87621512021c0b905c2010c05ac3a309b602d24dfc4cd069e0e8a4dec34d04960a0a4ddc0bb03de021404e49b982da05cc3d6413b848e0c8417d404582760ba402249b7875e0eb24d9c243136514b62a584eb8a5a13aa4dac3b3075926ce144825e9363090c1d649538486254a4d7c1d301f1140e144801280f70d3c05d81b3009e01ea26fc23100f2140c29f84de8a830ec41e644e18a8214b4270452383f2028226dc4ed0a45135626a84da89db154427649ad831211624d5c32b05e126a606081790336057a4d3c07d00e109ae1358250934b09044d049a386ba0bd24d0c32909c91516146825e8a6b071c07c451189aa14d2278c5370a21136626c84f089cb0ecc13144dd80360012023c0bf05d2011a268c5470a8901ee04e84e509a2137403d497d92fa14ea4cfc07d00d9267606181dd02c5266e19e8278933305cc06640918442024405b43cb8796120a295c3950a550d262668349072a0e8a13cc24304f114ae29580a0932f0ec413144bd874612f44c68522932b0064002499386fe0e0413145018a0208c24c8c41907f909861208260931f090c002453d89b214ba269c4d30a7914ae1d184e50a8e149228cc395068a0bb41d183110a4a151c28c44d789ae14ac1d1498d8aa2153a4c5c89b06be224227bc54709ed26261d88260930f080c0c04985839a22aa4c1c4bf08cd26062a884f892ff0f5c1d64273848609ca25ec4c9097925f62a384e48a0b133c20f82310a6a14dc282497b8996133c1f4451d8aa214724bcc5510a2525de08d80fa92eb0afc14d497385960a6a4b8c16d019925be0e3895092db091415c826292d70c1c1794089813602224b4c32b05e9259e20d83bc92cb047407b4963860e094a4b0c0e10195257e157829892bb06440ad495b82da05624acc16f02b1255e155829892ab0b241fe4953867a0bf24a8c11d01f5253e17381390776107a147c271051d) (ReplayFast.packedGroup 6 0x332177c2ff05dd14ee07c83ed038e059a295c2ab09f30a5c15f84c184ea09ec0d5440b88ae102c0c480df01b511560cd815e883b11ac219428183b60a0220dc2ab12c50ee617f82f083af075c0b042cf85560b161af829883b707640ed428187ae128c25084c1095a08fa13fc16f02ad076e0ed823e831f14ec26884a883170af4131417582ea03040c58a13031e2204199852f0fc60bc417a82ff06aa09fc08386b705021e4c2a880a3038e0774032886702ca0562140c309137a21ca13fca13031e220407c80f7038e044c19980c101ba062413f418f94260304121818f020e1adc162852f05010b16121832b04f20afc14d835f050326543f1418f9426030407c80f7038e044c10880dd01b2062406f818f04ff116422b84b308d211ac451827f074a0a040cd886685030bc40ab82ff02ca111a13fc997094621cc1aa8956831f196432d832b065a0cc413b827b03360f0c1e0886708e2107420d81c90a2d062e509889c82eb063c50983d7018205d4297818b058a03fc082854f022603ec4c48189041e036c06f840b08d611bc23882810fca1c0c3ed899704fe25ca140c47108de036c06f8105020e03fc16782f504ff13341ab827f05560ee41e0827d0502193428b43b98772093a13fc86b0c921c6c28b82cb04fe09ba205c453077e12cc20b83e311661032167c2410cad0b160ba84f88317063c0ba852f14260f5c060845501fe04142a7811301f6071c0c587030c6e18e41d0846b08de11c43f289970fb20aac14b8299059e0b141aa84a30a2e12cc10784588743115c0c480db01be0f0c1df827b07c622cc13a418b820a041c07f82430a5e0f5c06084850cae062c1d08189133a265435543a188b2115c264821508e207544c084fb01ae154c1d084ba8317071c08280ff03960bd41ab82f506aa0f5c29581890316036c06f84a30966102c2298275099a11bc13d83c108360f8c28b824f0c91195e06089bd10ca11ac22b8189133a036c35580df02a60efc1f084308a9f037406c818908b212cc207814d829a109222ac0f901ee071c089865682eb284c060833308aa153c08386af02ea044c07d81c709ee1f6c4d6c1cd13ee217a27bc9bd142a21aa0baca13066611542a7810501fe193432783d70182037406c81890336037c42f849f02ae056c23584710396220c280899709ee21ac0ba86298556189e18482528a9f0f5c06080f70226037406c818901be127c2358883132e21ac155854e88ab0cc4196832b142609dc13c827b057e0a6c14b835f05da0abc15582a908aa0f8c1f283bd0782113406f80d90816101c31383890c51115612183d7018203e407b897b038e044c10880dd01b219ac0c480df096611541e0846b08e210744d687e5132e1f624d6c0c1135a21940cd885c935b072443286490a2d21964cb89950d71195e33580dd09af12cc4d6449f88aa0efc25989ee831f284c0c787e106be14bc14d832b06660afc13c887e831f0f5c5098a1710fe0ccc0c7811510c9063e0608a13142e21fc19982f506ae0d5417886570caa13e407f8107020a1ad44de887105560c0414b82bf0582127c26b818f031608c227cc0f901ee071c08984f91433062406e4a178182284c50b81071341285e0608a1301f203dc0e381130cd60374259818908b20cac48482af13412856155825305da0a62509c10313d928462978a0f8536253e195894e92eb0d7c4ba8274941b03340e3853e8a7b03dc14b83eb022614f2505c16b02ad282618582f0940f0624502c0dd022603da501c18901f6044c06e49eb81ee0fac08989ea94030bfc12e49ff86120bc24fec16d02ad27ee0cd80dc93f3071c4fbc19b02c527ce4f9886493eb0aac14b49f3833626724f6c0c901ee26fe06f811301b126f600c89b5848200124d0c4fd0d69265e12089b484330c1c17840438432010a4c9c07d00c126260e3852a893f0f5c0ad8459038e12cc24f840d12f3129420b83e692cf114c1de84b3082e10324a7c2bf04f1191e155825281c711ac21783df0779034e07182eb090a215406986470faa0d7c297829b06560ccc15f82791099191e1eb81dd133a0624323852a921309e4459c2bf052d19b60ee81608c6b0a9c12f45518032028c04b44fd8486265210bc2af052d06ae155824e822b07744ce81890a55038e08a8485020615440c480f701f225ec10b84fd0a5e18d433080cd042e06ac07146618cc2267431d40e383d607544c080d701c6032231ac8b3133a1fd227ec1c706660cb41988635065613f22a8c103022a03dc07c8113038e154427c8547116919ae1eb89f1082a19961aa89748aa3040c07c81c70666154431ac54711591546198832d0656040c07b80f9042225ec27ec0cd038e12140b281eb02c2198413c82bf05360a5c1af82a903aa13f41d1454d82ca03322a3c0cd0a7f05940b0452f86be0bd2295c45905ea12cc1aa84a2822b045408180f90a53054c06641158206121408a80f68a4f02ec295452385ca26f2285c0bb0a4511e6266847888ef133423b409f8176027a04ec0bb0139028605d80a08977132425d4475899a11d203cc0bd00f112a626584a889fb142c27e44f58a1613d228dc53f0a35143e29f850e8a3f151c28f44fb8a8e13ea1d1c52f0745149629483a28a1b149c1d145078a4a0e8a118c507046102c605c80b0816702e40594045817e)) (q (ReplayFast.packedGroup 6 0x93625283e883ab10641e040eb824e03ac06c4193851a13ba0c6ca1301a5054e1af82f2822b098c06bc2ff05e5034e139815301a60b9c2428115049a0474182852f05320a5c07b80fb06aa03fc0838105038e195c26783f108b206440c9818d03aa260451780d713fe18dc31585510c650c161958909147d09ce069811502a60b9c126864105561924325832b06660cb4198886b09e2287c438424d90e60aac4fa82bf05320d541af800b0fc6220412689ff0f2609cc07b80fb020e071c2a886b684e7046c392424d85560a6419582ed04e609ec12642e781a6040c07b80f9038e0b9c14c83ed06aa129424e84b313d2034c173829702060afc07b811d02a604541958333142a09e448e42e78206034c07b811d0236054c08a82ab0ea1034e0a9811501a6215442582ab147505c61f583e7020a12a2069c153022a040c06980f7144e0aac0b881eb91720b243304171820603dc1558663055e1afc15480f9038e045c08f897b14820b9c29787ed02e21e744eb855082e30bc4066830502e207ac28b42e794820cac196844104f1034e08180d30cd222fc1db82ab13b603dc10880cd0192093c1f581eb035e04cc173850485870cac4844153822a054c16185330c6a285c3208a3f852e0b2451e4a178c6a0ccc50b8a3d852e28de168871c87f710641fd829901f60f9c2598355038e129424e4a178666193c3268331065a092415384f1089e21fa31ac635023a03ec0e38641052e0a6415f82d106aa195c20c872313cf0a1c13a465787ce0fec252864389661272320c11d01ee0f8c50b83fc8c6b0cac08e825b0c6a10644f3463586560ff415f828904e514ce16180070e490b0e17582c30a5e27ac29942c382060b0c07b811d02360ccc3af42c385d60b0c29785330a630ec41438275057e14c414b4533820603dc08e8291090a03144f18657106d0b0e08180f9038e03dc08e82eb05221214195825b0a8e0312141c12101ed054e08a815310aa0a0c4268333059228cc14b852f04f60abc3ea86350d520ea44de4283822a054c42a8a3d04ca0924141853310a50a0e08a88551482190c3208419097228fc51b84f101fe041414b82c3050529061ab82cd053528fe23783bd069a0bc251ec2650c861904124832b065a0cc412d8853147613c620c8a37097203fc08284f094770a5c16887168973047c25c83fa946f106407c80f707d20fac108811703e213c615482838a2e149423884f105060ef2510c509144d14c615389b282a7054c0818a2101f203dc1088a37076e0ec42988a2714730a9c27dc4fb05e114c646582f514720a5c1f58009058204d420f8531024928e631a829304f609ba51bc10301ee034c513810301ee034c09082a705e20bfc12e827b0e6228ce164826e9443054c510853387620a1c13a82bf0a65288608180f701a62884513c29707ea0faa510c2a705120ee412e453b820614ea0a9c33312c6232c08180f702421cc208ac11502a6289c5108007146628d6005871c946728a4518c28b04e928be325864901ad28b606183ac94570aac38d4a29857e27d438d4a27822a054c4f78a210016288a512c0c310c927be14389ee9447001c38e4a21820603e407b81c71442044c33584b313d327a422c4a21820603dc08d832b0666285450e874d143f0a2c13b4a1d87ae040c29e8509854e113a12dc28704ed054e08a850902a6096c4268a1b80121c5a4f5c28d077213ba12dc3d70206096c50d866193ea22e4004872e84b7198408183d7076214cc15f89eb054e0a4c177825a8cc3040c1eb827b051a198450dc2bf13d6285e14982f48cc309bc4fa88b889f70bfc13141538a1204540a984fb04ea0afc4fa884b09f609d415f83b10a6513ee13d82870356212a0a9c1030a5e03e407b897b038e044c33584b308b2114c0d681890422121406680c903d6054c09981d50cc213ea4f7c3b109de26261c3825e8a670a5c280c2a70772096a27dc4fb0a0114a626d84a909a214ca284c11507ae0ccc19683311312213450a88b9020603e443280c3115a14a42844989865609dc13c828708830afc2208103052e285407c80f712f6033406482a90cc607ac1088133035e145a432c24107620eb22a9c07d002d1426505879f0762055c0b2816d119a0ca4284838d089111064fa884a85ab12841c88096822b0fbc06983ef05220bac24280c507ae154c32d89e305aa21942978441022a2622220c55307de0a441758485018a0f5c32d89e305aa219429780c304860eb41da84410fb227fc3b7817913de0582220c99d0cda07740c4844108b212cc24d486581860cac19988650d5e21ac155829906be13dc3ed486581860f5c1218279075a0afc1da829b052e0d541af82ab0fb219b40ee844109410b564f183d70cb60b5429788649313002c4c448658186265c43287e508d6115c0c4816313df1c0c0e3897690cb0904061899d0312277443242d593c60fbc19989630e3a046c4bb82d5038e06240b1498993c61f6a4b1c32b113b0a2413b45538aa60fbc14882eb090a03141eb889d0a5e0454451c00b10412276199887f020603dc08d875c8caf1534336455387ae0fbc14882eb090a03142a9852f0cad196e08382af0a7714ec32cc3550531195e08a86568aa70cac13c82bf05360a5c1af82af0aa6195e3f0870f0206270a2a9c0c30cda26840b2854f8206) (ReplayFast.packedGroup 6 0x2612099c103076205d409982fb06aa076e14c82a704c505d61d883d70a760a9c18b8262824b049445e800b1235049608180f7143a238408d8768822b034c08a812502ea076c1b5810305f60c7c18e800b0f82266449f4175820603dc07c81c702e9093638481cd0e8105d61b58171822627c425982fd0656035422c4125822a034c08181251196076c09982fb06aa25cc39c4133863e0c74140412581a604541eb810301f203dc08981c7024a104420b824c824b0a4416d411581a6029c08a892713c622f208ac103014e03dc0b882c11192040c07c80f7042225ec1eb853d054e0aa408a825f04ba0ecc4718999064a1e8a08ac66704f604941378335065e045427a83a2824b0b2c39a411580120324099812481a7045406980a702ea096429889e5117d096619e810301f203dc0e381130cd612cc2298469051609d4201854104b105d60ba817103b60bde1448275057e0a5c15382d5862e0972140c8e713321e920bac11501a605d413a83d7020603e407b81c70226104420a841709660a04126c36b049a1282140c0a70522121422c818902c6031414488bc82eb09c415f833d020603dc08980f9038e029c12c82970cd60a9c25984530582237c23588e30766097a08ac277051609dc13c82bf01a60a6c1aa8175057e0a6c1aa810301ee044c07c81c713e212cc22982fd07ae0afc14d8355038e029c1488281022a11ac3b3811b11bd0a060e384850186000406288b105aa07343f940d38656287c0694259917a046c3a740d38656034c48441db917e278c496418d863a0be2069c291014e0cac13c82bf05360d5413b810301f21214069818d01860bf406287f3039a22c20c6c2bf05360d5413d82a9020625ec19580a7031a266412c82fd128e19cc0ed4259884e0d5413d832b04860f5c14082f7075a09641da42818206266415480f7014e0a04160c11b13c61d9a140c8df0cce076e28c80e2831b0afc14d8355020603e40e380f7014e04540bac2fd02e3029c47089e3128d045615f829b06aa090c1eb8171023604541448752822b265c25081150e9d05c60b888e311820c5c17b4171932e128445e8115887e0bda069c32b04f20afc14d8355020603e40e380d30756000416a40d3890a029c1958279057e0a6c1ca810301ee01fc1b285210a3609dc13d82af022a034c4cc84fd02e2038c1a2831082e31a0c08d86c6822b0a4416e40d3865609e415f829b06aa040c07b80f9038e0f5c279862d0d96046c34240a7822a029c4fa82d105920afc0c684c10e39029e08a80a703b614bc0c680d3018212140ba83b713ea0fc407f829906ae0bc4180830705021f8c31b86390fca0f5c4db82430fb60b04283852509a2144420f81708503076c08a829906aa034c0ba80a7031a13e4178830708da0f9c004872505021c9a1f3c88111060a06075828085870f5c4db4115831a04540ed82c310d60f9c14b42c3822a063406980a703b614bc3ec82c309ee1ab2236c0ef032a036a1f3c2cb0e35076e0c681150556076c1d0c86b0663002438d41db814e14bc08a82ab031a1f640c6811505560abc356824303b6034a196c46f09e10b0e12181db81822652053c18d06560ccc19680a7121228f2053c32d066604540c680d302ea0b0c44082c501d60f5c43580c10fb6029c0108107021e094c43582ed060e220c4db83730b71029e3ed80eb0d5e006414c835501e2036406d8129032a08fc0ed80a7012d0b0e161832d86620cb4199832b022a0634155864b0c9221ac13b83a109e20a2c43843a181a6063408a8333055621ac1958277051605d208ac3e7022a0e841e0c2c9052d0e861f3846d0a5e034c0c683a1078212e427bc10707e112e6060844c88db0f9c0c6811507420f041998a3c88a3071c4d643e787ce0e8415383b109f5113612086af132a1f6a1f3c2af054e034c0c683a107820ec412080c106661abc4ca82630fb60bfc0a943c1850e096c13a82bf052e0ec4195850087430634124811507420f04226852f01a603041f8810707ce0a5c1fd83f70226286422c444d855e0634124811507420f0406980c104e60f8c29783e7054e0bc417a82ff05260ff408980d901be075413d825c87cf09043f089950d690f06199832d066221fc326864f09e228f21d0c3e7020e11341d0852f01a604540c680c1052e0afc13a827b08a210641fd89bf07810f9e22683a107e2034a1d0c44d01a60454124818d04e603fc08283e3148212e41f383a1076628e21f3ca4107c60aa41f3445193421f821f3c2f105ea0c0c14983f907fa132408980dd0312115c236846b0caa145a1d0c26507ce227c23783a084e703dc07c8113038e03740c4845909660fdc1f98273053511361958279057e0a5c069832b04ee09ec13c82bf022a063427b83e305360ff41fc835f01ea1144226815b077a27cc3f044f7865609dc13d80f70226048406c872301be07521f3c89f0cba197c2784115822a034c4f5817485cf0a341f3411581a606340ba82e7020e14c41d8824101820ccc35789950fb60d7c14c835f054e045226bc509052d0f9e17f84ee85cf0b9c06983e707e1110607880d887e30a6407b80f907da0d5408981c7094a037426b849c87cf034c2848174860b0f5c4cb42e781a605d40c680c106560ccc12d888107ae289442f80f90a7a073415787db09ee1aba139c355093a))) (q (q (ReplayFast.packedGroup 6 0xa6a299c27108c114c625f8460829b103c0a680d88a530dd415142f788ba0bda292c33f05f11486055805e83cf0e041c382fa81df03bc0cb80da83cb073c0e98772830b079411981e68307061411c8182818f040c06345198212033226ec24509b9145e0e781588a2b0c2c1794511843612ea284c09f008a1354274450585360afc4b482788a0303e41f2849089f7040c50244f7857e26421f8c3a907e113d61dd80c889e3028c03244e5824203ea26bc01b05720a82238c01d08e1134619982f08983271c4fb44b981820eb2229c4b508a512de0e780fa893f05cc0654471848a00121e1c4d10a0d031606283c288df0d0413c446d868209da22bc10113d9114608080c8889b073c0ad443f8096052c00b44318286108a20fc12b025a04fc06d4417845602da205c41907d50fee1bc82fa87f30b2439843f7822628621f8c3a700090fa613d827687cf0b441dfc121022f045c07b43bd80121c421d1c9cb01b50e8608380f886cb0de417e4357801222e2197c1fb03bd05c60b889f4826b04d414c432d848e2652188c2cb13e90b5623583c2859b110c25042c18322055a154c46b08610a0608380f684e70abc15586ce849b0c1c3d34211855e0aac35f41eb80fa018a0eac00b104504be1af8a10820b0bfc1aa82f281c70bc4062c27b065609da053c1d5014e038c0628105025e03dc0f582ab07c62554435412f820a03140ea80a701c604bc0f5c29705320b241aa821110d504be0628121020a038c5154105818a0754071810503d5045e14b83e307f9041606281d501c604840828117052d041615380c502420754071844f0e46041408bc2c90e39041605380c505360d5417d831d05fa0cac097841907f2132425b80c508320aa408b811f0226038c06c827301be04141df847108d611bc32e8516825f03140ea80e3025e07ae07b8a3f07c60ff41648a3683ab0c44053412f818a038c08e81210e2d029e07180c5014e04bc43e82c913ea21bc26b889308320ff40908720825f038c05381eb018a038c05382650ca2194c124812f0a62224c20c83fb07fa0afc166827509e209ec23783bc825f092406280e3014e04bc42882650ca2194c08980d901ba037c0c481d50656115c22c83f7096e0a5c298832d1125075612d8277112609ec0ea41eb8a5621ba097c0e3014e14da071c0c50502038c509812f020603dc51382ab023a07aa097c10301ee289c1558121023a093439740e3818a038c08180f701f2071c4f68103144e0a9c227810302420474097841907d2129439882c905360fe41aa864281c70a04062810301ee048408e80e3049b09cc195824d04f1038e08180e3063e0c7437f89990e750a06062810301ee048408e80a713da1cd2108c2fb02eb0bfc32340c585aa0314197888101a7002439240c5865e0b0416a80c501a60bfc0ba80090c8e1c6a0bac64710d5034e17d835505320aac1d040c5818a0b541eb82c1018221944cb832f042205d418f835705fe0d94004872301a61c9c1408433022605bc07d89f90e310d961eb80c1132e220c43f844d08d611444e6828086af1e2c19ac0090df905d60ba82c0865f0b04188c33d06d60bf217bc1b908fd0b5650980c4858303140538a13112a0b0443789f5057e130416a887c835709f40d542c187ae03040538997112e0b04449853110fa135c16ac2cb0e410b062358281022603dc390840b06560b04004887c858309e413b82bf04f60a5c1f183bc8503036406e80df0312127a137c18902ad038e1448275057e0a5c153825c81a71c8c2358726818b038c00580e3018a034c5114259839a2562108c3d7020e0abc29e40e3818a034c053885110aa2134071884b024b0aac08ac29906aa0bec17f825281c7029c42883d701c60454429812506aa0bf417d832b05fe0c7442b846b085e114c25284b3093104964b98716822b0c5c27740e387ae029c428827b051a214c08a82bf01c60cac4b3846b0422215a071c27b014e214417e835505320be417f831d01c6215a08ac27b04de045414d40c58a56049406980c484ab0c74130424d8cca0bf2108c31d02eb0dac17d40c582ea03120e4c289067a09da0bac2f71336001c5144171857e266a09ac35505f90316053886f014e22541eb8291090a04d414b82bf04ea09e413d82870656224c0628967018611ac4cb8896826b0a9c09a83b1050e097a09ac0a7054e22541eb8291090a224c06280c3132e225c235813507c60f941de842f04f6280209ac51501ed04960698855024a14ac425413386360bea092c0a710a20f5c09288530cb61aa40998135052e0afc13a827904f60cac4b3846b062e0af42728856826b0a9c1f182d504f60ef4235885707660c741314133814e21441eb812510a603e429e81c7054e0b5413d836b09e60bf442b832b04e211ac4b3412587620a1c18b826081a7121408180d305560fb41f5824f04a6033406481f3085a14a208ac35506560bf2069c0a701a60454092844b026604d40b8800b123905c608180f901ee046c0e3817106f2151c126413582060ec422782a705320fac1aa841705f6095418e83d1079a070c23f4133814e034c08a8125076e040c09988bf0cc60f5c07c80f70a76071c0898211055205d417e89f109420cac25984a508a611641f481ad031204d40b18505039222aa0bac10301f2071c1bc87ed0a8e) (ReplayFast.packedGroup 6 0x7842f14a91818608ec11e817e951f16441f28582951b0ea41918263071a1112197c0c3137602742d5807f04420cba53fc31f14fd000e001800112fd01be03e806e951703a4076823e89470f5c2514a89863a29fa4a9c835039e201221cc1d3039a24544ef890c878f254c19e81c386fe0be206dc1a501b611941e381c30872120a543c19f02c5272608089e2935f0c24508498b82060fb24c1c101135d194e1d88652927b037c24f464f855e041c32749398242272240ec22303c50f4e1d883d2833301f40cc4621827e0374115823e896312c41b5838905f504fe06d813f01b90fe639983f90e71089e0e981cf0fad0896112821f046a08cc0b1817e80e3089c03841ef83ea07bc310456d88ca130a28fc51f103a24e4499451f8a0e24f41b1881e8a0f0d7c1ae882886cf141c28f8366811b023405b456b8ad615b400245998b2e1664002495586320bea46ec01b05762552409c1290c6d1e8e3d1881306be0d84492481392560d8c49047a39036204c1ae88108f3b1e743f487df06ba1f723cec98b06c60d844444431886223943f9836311a510c6218836106ba1fc2218c8dd0ff9101e20384308a63093445e88c106161e72126c531049a1e8a298c30f0612238a0dcc53112fe260c0dc83b1090522fe1eb88be950b0c242d94a83815a0e4a247c35d091d2a060c281e10442025253fc26307020bea4c4c98904c129f60608004873b006c00e869880870e740214a6b875e29aa196c0c1065928ee00e8a3a854b00741524a7b80360a8253cc28b07a526de12280c107b626da53bc85b14eb001c3954a3385920bc4519824b052d29ce199821894770f6c51d42a587b60a92538c2ff089129be179835d10f529b6004872a94d711ec2224a5182b229442484a698592277a49cc3611271299e3b4844894cb1264250822303bd283e1ae8a0f1345298e1ae896a91bb0d7c46e4a6180fe01ca484c1cf121122d60a3899a8e9322d4003874894bf001c3a24a2f82062592230ca2f08c12976252844891af235c1eb88dc8e1711ec2234533800e1c2a200c40108120f3423d853294b711ec2304a598446131a52bc0070e8d29562248445037e1202529c3db137d01ce03984170cd50a861ec82a094a312940b28448949f05bc4414a4d800e1d62525c121138929261a08464832b065443f4a47860e0fa2522c1cd02b6035407d4073834a0d0423680db001e01ca521c0070e05290613c82bf13e926460908990947f282c3bb4a3d855a094a51dc37b054528e61b784f287fb0b441fe49bf86de26fa0a1c143143d26fe15d82a281c70c2407189be946f0a9c2054a35856a04242054a2f88ca08a42624a0b820613865038a0a83671f841d787e480f306cc2708078945709a412743138a360c4a514c30702a5289e004871e944b002c4274a1d87661f6250cc0090e41128e25f84a289eb040415a84f4942f06945024a15839a0e82508c2b504a5280e184826b84d60bc229cc14b0095136e1b081d113a91366025801081cb136c07284d90a7127e615a89c093e70c1c29e43a381e20e8a152c37b054927c60b580ca93db0024005872e82cf0d540b3843493d7002c42549e9820626ba4f1c1cd01f113ee0d284fa93b3059406544f589ea093a4ebc1a501b5272e08189d8938f05cc1858056937f0c2412844f589ea0faa4d6c30b02a526ae03e89a1882e01b20a1ca3101e2036406d82f70285266e101810c930b06041028060930306fc241452f86be14bc136829a92f706f40304973815a01824b4c19f1339259e51a871692ab02b401a4947834604a406e493f839a040c496c9cb1409249e0e689da91970874465491b839a2426501815a91c307344ad43c185560f0246fc995016d07060ca81c101b5232e10f80dc917f12fc24c487f81da036a312c46b0c4921ce07880da87ab02b4032414384e2050c13883d5080e108a0a1c14307a9208e0b6826f84de032a3d3c19d02bd1e4e0d284bf01b6118c1e381c309050f161e284648ee7074c4a8476986fe0e1c15143e993560fa2294c1e70a511d9e13d82508ea7279439d4751857e11ba1f4c3e904a118ce145846c852b0d7415582950c66093a388c35d12ad1b1e0e789da8a9f0b5c237451782da153a26fc16d0a2d0a8616b82a107020a9205ec0bd09bd06ce1a981b28d6f0ecc19482608a530f6c29443cb83860f2a23bc22308ed08be11784c28d0b07142414683848612e2137c0df04de036a339c1070ced024603e809100d919ae0d280dc8cd3067c0af4477892e13120d9c1b308ed137e1a981b309bd12d600d82a288b312d422c4667839e03e21e6c3af08f60f321e7c3af08f60f3a332c35d0531198e16882968a230e7c288418f831e11e222fc16308be0bf2330c3331411197e1c084f28cbb19743ca830910e91976183830b0f11196e09083fc8caf043c2d7465586120bca329c0df07a519460b581588c9f129c1f6421b813a02c427684e281670e7c10d80b28c9b07e4254464b892a1312324c1bb036a036a088c15f03f6058a087c10f04760442321c64302c6088405b4643844e02da320c36105e518e6114845f098d18de0d080dc8c6b08bc05b41418282012a319c26705e918b6206841502861092315c4a708690f0e1e184a88b730d741794547868201c22a0c2730da507060e0806c8a7b09f4128453b85a2)) (q (ReplayFast.packedGroup 6 0x86a0c7c1fb008a011c02e80d10726016c21380c3090a125c1b981df046e088410f818f0b7e15dc2e085930b4e19342a1898d0a220fbc1f984230b75063e08380c303f6011c02e80d107260dcc0ef8221046e083424b84850752016c22281bf02fe01342138a8f03ea028427184eb131a152c0c7864d0bf9063e1f183e50c2e186c2cf8423073e0fbc25d40d1808e01741d4805b088a06fc02281650756030c102838f070a05fc05280ad01a2077c0c28223093103461d584a101a206f42d540d185f60ea413180d10b7e080c0f740d187520bec13180d103da07ba068c3ab00020a8c17d85b7019a1e7202dc047008a017406080010756030c0c180d1040a0e3c1c280a5015a016c0c082fb054608d40d481bf0376077c250820f0b7e16dc2b385b30b5616f42d084310f3a122c1a881f1085203840c7420f8756128417d83a904c606f40f781ed04070eac00082a30c2604243ce41ef8756000415181a703de17f4309879d0f460aac15841ef87ca122c2fb41ed87560004151810907ca1e742fb41bd8bde0f942f141b18206073c35541a782061aea0bdc5af004a012c2ab40bd810a02f41838130828b002c28f41318186254a085c1030fd10346061805d1326060a05ec0c3010a21140e78808808f017406182070722011c0c1897b0301011e1c183ab00020e34151805d05f60e44103804502ca030c21384370956011c0bf804d00c202f408580d1012a088404b40d18182030c0c2879d01a210c2085c05d07060bec1c684ab008a081c1c88427086e011c061817f009a018405e83ab00020a8c0f08097018210c43ce816501a30344081857681a3040c2d985bd0b560d3c4dd84e709a6032c0d880e108f102f606185b70c22180c2fb858b03ea0d3c01380bb0142139c27584d30a360c5412585f301a2078405e85e881a31334106800f0b4a04dc0d88230817b08fc09880bd0362003c2d240bd899a0304061823108ea083c22581a70bc1011e000803507560a8c1d4826305f6030c11a81bb037a06d40bd81e1012e011c2db85710c0617dc2c5804f004e1a4403dc2ab0d1d011e0008035008e15dc2c785750aca15f42bf84cd026e083c0f680bc808f0ea413187a3008e034415a85fb0ade07bc2f1808500f503462d980270be9011e02380d10bca021435086a30e221a9a068c001009e0c242b580850d4502fe01180250b5d011e348869706c61a22022c047008a0e341c88572808f080c02e80c30306261c11e81bd12e6042a022c20300ba0ea40618445037e05fc0228355008e2a0c0874047933602fc05d834b00ba030c10183a9088a06fc0bf8045009a109c28680fd02ca0eac11b8131028e04f40a2810f05760a3c13883d1090211b402386090c2e034426782e905b20c4c207845b0c19011e0618046851f030c2b1850b09d6152c3268485091607842ad427180ba14340618203075211140df817f009a01141a580bf027a05140878131046e02ec21380fd04e2011e28584e909d613542a5864d090a122c0f080470bd909c61d4805d03160d5417d842702ca182430b84cf05d20c4c30680d1051e09c41e7834281a3172c30b83ab0822180401d83f5019a1c9205fc38f069616342c884cb00ba161c0618203075211140df817f00c201141aa804d084e0304000810f1336062c01782bb046e04f40a285550a4e15e42ba80bf05d20c4c2c485610b0211741e781a70afa01a406880950c3111762bc855501820eac240828f08ba116c2c2857d093200ec068873e8ac309ec00a434b8292266a022c04506960e3c1c0858a8697030c101805d075211140df817f021e02b41a540458186080c02e83a9088a06fc0bf804d084e02640228613070215ca022c0990a1a080c00080c30a1613a4275810f133613542a5834b046e051c09e81490c9a0e042b085c90c1e121402281e10072025c36fc0b70b391436010810e86270e5417683450626143230cc1e701820eac06181df0cbe10c202ec38b070e01742b9c34b021d149e0618485091607842bf434b800200cc45a803480bb0e2c2b98577071216fc1c385af0756000401a837f0ed2030c1ef85bb00ba060c548843d151a0c64211834b056a0abc3db886d0136276c40881c7012d0d2e1a582b10d610d2e2df83df0b7616dc1d582ab05261b7c2d8835d0806126437342b18756030c36986c713b61be40e384a080bb0e2c2b98577071216fc0fc84cb06fe16dc1c385af000200d41d58769009a0c9c192831b00ba159c30c82b10b7e0f7c2dd85b701820eac10882ab05261b8c2d884a712ca1b9c370840309310ac637a86dd0de60864158834b0a4d18661d582b5055e21b449189db094e071c25089248ae700041c58387006a0dfc1d5876902ca030c2b98183064a0c6c08380010186040c35986ad0d721ac43558a290d32025c0e381588ae70c9c548843d151a109c1c4838700020e2c01a80c3151e07d454985fd0c32009c1f18617084a0edc54a81fb02fe08d40d481bd03be15cc03f8353013e25f423c4a9586fe0e2430983870bfa0c641c583ab00021da427980970bde1e8c04282ab0d412a4e1c3838907162a3c0fa832715220c6421e84270756000401a837f0ed20f941f085f70bf617e421283b7152607ec27980970bc61e74245808502121a9a549c0c302fe08d40d481bd0ade0d4c0c784850916) (q (ReplayFast.packedGroup 6 0x206058800107560114040810b009a05cc17f837f071600d40198147021a07f404b84a102620c8c18c83ab0942030c0bd86470ffd05ee06180d111f60b3c48a4131818602f448b80d186c60342022c001072200d4019820b0089042e05883a904c600940618081089205cc47b82ab0bea0c2402989110b060e1417d40b1804a0ea406182a703ce0e341c78387010211240b98911020602b408782bd0c4e23da056c5b300a615da02dc08102e600941d480c300b60e1c0f384491222242c08182b7057623dc0878a8480b702040b98025075200041d580c3015a02c40198035028e04340fe805b08920c64533837f120e128404b890d10060d84068c1d30bd1016e0b9804d075200041d580c312161da44b680f5054623dc48b836906e2244405e830900b502c601283a90756030c1c58385089212d448540ad810205cc01283a900020eac06180ad08920c8c53388f10da6040c15a8656815b0ea400083ab0186242c36c81030ed2195c13182b511ed020601283a900020eac06180b101020194056838f070a043c13182a301a209cc47882b50da5034608185ae810300941d480b10892030c3d9810301a2129c21680810b66043c0c587ab01ea1ebc09882ab070217d207ac001075626fa068c0250752112406187b30c1216fc087818b0f560c1c3d881e705f617f41b482ab0f5d02c600083ab01860bfc3b4837f01a202c43d786470f560c5c08587b1094e0d7430940b1890a0dfc1c58387075600043b480c3064e0c9418d80f5094e17f4309817b120e040c1b085bf100602c404b417b85560d7447940f5818623dc485891105560d742fb40d181a2030c1bf83ab02620c9c07a891682630eac06187b501eb040c07a410b86460c943d940d186fe0eac06184270206034407a808081a30dfc1d580010ed20bfc19281030756030c068890d01eb14d425040d1820603040618647115623ec4b280a711ea22fc47c40bd8efe05ac40440b38bae00041d585cd0942025c05e87a2816307f401c409382920432040c7b502da1f4a02ec0c303ca17a41b183610f91016e0e985e4808f00040fe810f006601160a3810c807300040618a80804b034401283ab00b600e432f80c303f6011c02e83a9088a06fc4c9817e807300e4083800101a200941c08093012e00e40f3804700ba0ea402d8445008a164430485ef0c2607d4042809f02620204271835905da1234276860d0c36116c261822f041a02c42cf404581a200941c0809300ba02cc02285e50c06021424580808167000406880250702024c04b803903ce15fc2c580b3057606f2059c0c3034d020600080d1004a0e040498097021600e2022c03903ee00941c0804700ba0ea402d8445037e030c0bd81b1008a05fc11980b3091612242ce861504260204261809f08b6138c30584ed073602c2059c0c3008e01741d4805b088a06fc0bd81b1008a05fc119803903ee03440128381012617a42cb84870732020c2f8809f0986138c225845b0a3a179c17683450671011600080d1004a0e0404980970072079c023805d0752016c22281bf008a05f41f080f50bd2165c04180b311ba06f6081879c81eb000424584890c1e167430a8081016600c40a7823f045a03d42e441b182f6000406880250702024c04b81b10916122431a86148363000406880250702024c04b85e9090e18d42f8417b807207dc00080d1004a0e04049809703ce011c02e83a900b611140df8427018619342a1854b0a3a13ac04f80a1009a013c0bf823302f617a404086de82f703040008085010615ac2cc80690bce0e541768345066e002c4724039804a0e040f380d100b6109c023804500ba16fc2d9817b0071024e00080c3012505ee02280470b7e03442bb81f9004a0e042db805d0752016c22281bf084e00041d580c3090a197c24c864d03f6088c2a5817f03be13ac026832f012900e600080c3007216ac049c1fb150100e62db85770002030c0e380850916025c326880d106a150c2a581cb05da13b427585b51376013c2b380690b260e64058402581a2011c0228001006a024c2d785bf0aee00e4012855707be16ec0a7817a8073011402380930b7e03442bb81f9007216ac02e85b30b5e0eac1d48001006a0e4c131805b088a109c0d88485093619342a4854b0a1e13ac04f80a101020134027859307be2a442b385bb084a108c03483c9080616d42d685b104ce148a0d8c1f90186069c03f8371013e13ac2a584a9039e15020d3c1a70db6073435341a783a6073c34e409380720ea402280470002034401a805d0726098c04985910bfa17bc01381a906e20dbc05981d3034d06a6081818f8d5a0aac35840b382061a62049c09300720f940688001008a00d408385e3018606c40d3409380720f942f180d10b06011c02d84270002011401a809303ee1214326854b09d60f842fc8107014201345488423080a03d42e240938756126c1f285e30bfe122408381a68073011c06881a9151e06a406181fb031e078410f8223046e011c02e80d107260614049807f0752016c22281bf02fe01340008045006a07d404e84e309da06f41f2861b0b3e172c05980390096158a0dec5ff0b3617140598039009615720d4c0c303f6063c0f08223041a011c02e80d107260614049807f0752016c22281bf02fe013402285bf0aee17042c981f9073e) (ReplayFast.packedGroup 6 0xe4c15d805b004a01941d48449031602a4304842b0c0e0eac061879d0932088c0ef823b047207f423f85b3117e108c056c3e10c090286012804f00ca00cc04a83a9089201740c580a9001a030c1aa80a10bca02b4057886312d62172057c16f039a1dba056c033012a009402780650752112402e818b015202842f283810bea00341b98371015a05bc0e78798815b030c43082ab10b90286000805d009e0e040238034813b003401980c1018621240b78784812b003401980c305f60db41b58185010617bc21685e48107030c050405d804a013c0328083004a013c032805d021e041c2d94083801a00cc216859100a6043c01185be8103184c2168602809f00941d48449001a00cc00083ab01860e3c1c2826305460bec027886f10ba21d4436816f0f12020405286ad0fb20d7c4af40678d720176006803301861a2c0b786aa809f0e1417d83ab00020e3c15183a904c60094224800d0066030c0278861111a22240b783070f1a17d404082b5031d013e1c282fb07520e3c13180250892003401982ab0bfa17dc2fa842d0152225c052835f0fc900360068033004a0ea400083ab071a0e0c1c4839104c60a8c2eb82fb0ba6019405484ab095e1e7401c8096801b00cc01283a900020eac061805d0892174c006838f070a098c15185d705f602a405280af14ca1e72006c02500ba174c1d484490066019404e8067001a13fc1b580a8801b017401280650af6174c1d48449006600042eb82fb072602a415e8261021e16a4011804f0ad2003404a8595010601a608386988047041c345400d80660094034800d0baa156417680230d65019e01280650ba60ea422485dd006600040618185015a175c17d8039012a02a4119823900ce1e64454830b1135019e01280650af6174c01984870bbe019c2b4804f094e1e52033c06700d2064c241856c815b00cc1d484ff06da02a204ec02500ba01942e983a9089200cc06185cd013a13fc054836b06da028611380a0815319744378897061e1e3a050c0c310d207343f4409d804a17342bd85dd006600041d585d7012e1284042848b0fd10176019802500020eac1bf838b00ba17340588097094207340e787e880bb00942ee802507160e1c2e8804707ca16a202dc0010756025c250879c806700941d480c100020eac02d805d013a177408185a9021e02841bf838707161da42eb85d100660f7c0a385d9021a10940fe85cd012e12840e681cf105a1ff4155881b04be0c5c143814481430174012809d020616a408780210bba0ea406080c30892174c040818b014217441c081e7071e00bc15d85310af615640fc80b303fa043411b813d0292077c2e185d900fe046c28440a180ba009404e81030b52043c2e980210bba016c1ef85d90292109408683b703d208240fe857b0b9a07340e7809f09ce13ac287854b0c9a10a42ed83c90b9e092c1a682e50509027602e8025075200041d5838d07060e2402285d10546098c08785a9021206a203dc52d0139017602d805d071a00941d4838708920e3c0328381020605b400080c3124e02f429a809680bb016c0b5816d004a0ea403d804501420174131844901021ee4155865900b605b4022802507521124131816b01021ee415580c307260bec2fb80a90f9e0d7c05e405d814201ec022800107560bfc1bf838b006a00cc0a3810d03fa1284323800107160dfc04b829100b605ac0568323064e0c643dd805d0ee902b6000838b06fe025c148805b02d605b406180ad064a0c5c3e9805d017902b649880d1102d028603d804500b605ac0b68001075602841bf838b0ed200d40198147021a07f404b84a1015a00041c5837f012e0eac3b4832706321de402e87cc815b249c41540a180f6011402d816b02da00941d483ab0186112404087cb096a0dc449380bc810300941ea407b8206016c0b5816d004a0ea400083ab021e195c03d85bf07be16ec050808104c6112405f82b5124602b43dc40bf804a00041d586f50d2a02b6151838500c9020632b800107561da40568249056a020419386f4815b043c1c58577075600043b48657015a02fc2ab814f084a113c0408327124502b637a86dd06521a42050c10f0206195c02d816b00f616fc1ef85bb02d205b4012810b055602b41bf838b0b6e15dc14980a10b6213ac2a5864d090a073c24385ab0b82088c20184c4815b0ea413184490dc501ee01283a900020eac1c1838907220a8c13180650102042c03d40818d220ad43db405b804a00041d580c3010203d402d838d07060e241c880450546019408787af020602b207ac081004a0ea406180f5071a0e3c1c384490ba6019408185a9021e0aec15e88f10f5e0c3c48540f5804a03d4022810f020616a207ac0250ba202041d48001018617741ef83e50bb216a40a4810f021a08240fe857b006602c41bf84ff0892174c032817f0f5e1eac3d980f506d2129c183891482ff009406080c3009e15a400685cf049605ee4558131800e1d02040c081004a040c2d4813107020e341c78535016104c608780250752030c2e88045055617741ef85d90292043410481fd01620dfc27f84490ba601943d588f70616129c479836b11f502c62e6857b0bba00041d580c30bae025c250808509162032040c3a9018602c4040810b0206195c139826306460c9436c81730d19042e08482af0cad))))) (q (q (q (ReplayFast.packedGroup 6 0x3a40084239801608c2009c9b3051222741d4806b002508d619e823280730da401c40bf800202fa119c31f05f108c611881cd03a62412118c801039e20a20e1c107038508be1d98a55070604f2114c287021504fe1d9813e826b0d7417982ff04c60a9c332406380fa018a027c33f0269011614486b680070f6416b80030a9e013c5188425008a18b20d3c76d000e2392040c00710a1013e00182d707b21044027840c800708bc16b8a7b04ea000c11481a70102008c11840818ece0c2413d8081020608c2040c0810d6508c61ec80f9038e28e20d3c2d700ce0e1c0d342298002000c1ec8a7b015e0dbc27981c7045203e2001c2d714620b5c13a83d9000608cc12b823084670ed4001422f85ae08bc1ec823186de0a7a02fc05f0d5108be1c3822d871e264a115c8bd000e1d3a114c10702061ab2111c54d039508860bc8160843723141ae88bc8427260423141bb8aa614e40af408d833e084a02fc0070ced005e03e815f002e052c07982350376023402f42138a8e1a14524420f82f207aa103c163094212741eb863883af12c410381d6815305e4054420d803a14a2105c00112fd0826183826a840b0bfc0f54203855a13e20ecc3a9074e19a40cf81d8806b087c01a4201951603620ecc4bf12fe076423141fd80161f6a0fcc1d313a907de05387dc8253266409483e5058907d600388b083e707cc48a8363120d07ce1af8361121907c6144897483df0af412e41ed92c628220b3c3a502ce0bca0f4c3411139079e08182828343041c0d0419d875e050a062c2ab0c8e093c17f827b033901be23580c513b900361a0806f00fa0032091c12307f901d60d2807483c30c7c27741df851226220ecc43b130106e612081b880f707e403d40a9865202a2050c3b10141072e1d7870a802709140028013003610fa0c8c1030ce501e60c88078838b06fc48189b910bd051e25681468387040c35940238206008a03dc07b0c9906fe0df816b02da1f0a0dfca4f0f1506f6116821f093506d6005880e8363002c40f41a385a624e20ceca6b12f20f3208dc19f150e0cfc23b846681871e9c0ce811a8167090c061819f150e02cc1d641978346065c11f41a986f20fec33681dd133a110c166849d04520f5c22f84c680c705e41908062834f0f6c1ba829e83430abc205418f824212da0c5c32504c506061568a2b052d03961dd80e4818303044c7417f891a0ffa0afc07d0025053e1d98a8882931e4c4bf414783b2126a0a2c4c9097905060e28480826f066c09b413f864625b209ec31d05f504de0af811b8236058a096c16502bd046e0fd88cb027e046a094c30b02e610d208dc649047d046615b8a3a821b119421d815e82170ecc12a40ff8656269a07ec2cb13c103d60bc815e81cf04a40a6822901b9036e1958a3281a30b2c1df40bf848e25fa00ac0f1002902ee12e829d04e902de19d8068816709e423382230812192a058c01b14a502be1ed8996802b0364120828d089e005453e802d028102b615a810707d9028614380a081530ecc224839100c902861928260813f018c0da8092813b0f6c34140838c6e0684115806c80c301f403180610c92020a04ac07d05f60e140304093930a018a041c2050301020615a824e80e30cfc06d852480bb0e941bb801d00b901a60e182fc80cf0dd417d405d8ed20bea02dc233047604b2027c22d0985011e0b5816f0fc9011611b84c280730c5c17d400380060a8201ac201047d00ce08180688063040c08386ae805f0564179842d0921009e24580f8804b001c3b1400d80e202da000c0390062009c01783ab000200943b48387001a00cc0618107006a16bc19282af008900e60128031064600d6013802f075600040128769070e00cc08385af056a0abc4364031875600941c38027005e00041c580350ed20bfc01986b10062191c3564031800200941c3838b004e00bc01a803306460c940334027804a0dfc013803100720344012837f12aa0c6c1d580010ed2003401980c3008b21843c6816f111900e6012837f004e255418d83ab071212840068033018621a43cc816f115100c6012837f004e255418d80010716025c006803301861f5c3f2816f0edd00be012838b070e011a013c3ab000200943b4838b07120dfc01980970942016c04185e8804b00cc01283a9005e0e341c1839104c60bec03280310152009c2d98045021d009e017838d00660ea41318025072201941c182fb006202a42fa8587000203f4013803500cd00c6017838305f60eac000838d05460ea41318391006612ac25780450072043c04b879d0b1617dc2db8027035100be01283a9089200cc01780c110ae001c393402f804a013c03283a908920034019809500ba062c054860901420e4c04082bb00b600bc01c81fd0b6602b401283a9089200cc04a804f00ca01740c580a9001a18242158607014202041c982bb00b600bc01c823909060edc0fe85b303e6161c01080af00fe027c27383490796168c0d7813701cd00be0068033012a009402780650752112402e818b015218240f98587004202bc03f809f09d6028404083930576016c04e842b0c0e02ec2658001075612640ec802f0c0a0f2c2d181af012600c42d9814f01fe108c11884050232171a017c02107c216cc017810d0abe04f4284811b0b8d02be0198095009e0034050808100ba) (ReplayFast.packedGroup 6 0x71c4ed81e0842709045168a87092a02520bbc079001a009c02981b703d206dc12083b3145a0f7412083b3145a19a4543819f02ee20740f18267046e087c21e8263054e1094459841283d3064c4f281e18fb61f8c0eac11d022f0b2408b41b58fc228bc41b41b185e20a5c1538a00815f02bc086c00d03d2009a057c1b1011b01a40134079804e014c02bc0af0119014e02b800d004e06dc029814b04e60b12029c3b10482082c03c827300a501e63f1811d022e002c15f89e70fb5015e013800d04e601a40d8400d83c2075401380570fb220543ff80e113e21dd400681b480af009c02b807903aa06dc109824904460432124c1b70a560b12109c2eb036e1e744ab41e183aa009c0f087d9102a03844ec866883c3009c0ea805700f206dc0f0821306ba2a1c04a81c70966124a109c83d108a0c1c046853d105107860ea8057004e01e40db81e104260d7432a866902ca05e44b0877c842702bc16241e185d61fa43ce80210caa1dbc0bc8221038e12442528a7105e5075603c805705d6009c0db81d50fb21e8c40d82490ffe078440b816d0a2a055c3ba818901fe268a0f0c1e1103507f623d821303f9092605981b484471d444f041e18b72268c17f832b14d6296c25284b3091d075602b8079004e06dc062863303aa298c0f040c5818a06da109c25f080211ba0fec34108c1078614a882483ab106c42240b3833e0d0423683c5016506e63ed824913e901e6013805713ca01e2086c8a30356191c314877705fe09c44b040af8682067c08680b28003000405741ad800226d20a4c0010291064e000830482eb00040dc415f800211c20a0c00110c904d600089bc824700044cb410b800213f2065c001132900160008004816f00041d640518206014203cc1b70fb201e43f082ab08361f9405b89c10fb502de0008021048625fc3f1841902461c0a03cc1b7083603143f2405780ae01e204ac669033e084a03cc0070e19015e02b81b5036e009c155804e80d30cfc0344057816e009a029c10312ca0752028c1750445009e0db802700a61fcc02887fd08621fec28282d90fdd014e01380530faa0a7c0db8057045e1fe43fa87fb0ffa02543b88173094e0aa202bc0a70ff5014e01387fb053e27bc0c987ef05fe014c26887f280a7009c14f819305fe0a343ea81e102161dc43fc8173086611a449e83d280a3009c15087fa804f0a7c0db8293004e211c3f380511016014c41d80e113e21e0402b883306ba0bcc4d182ff065601f4116809f134d015e3f3883b01c2202c4f88781046a0aea029c847101606dc06583b704c2210c0b6828d0326078417f8781086609fc0d6805706a601e2028c1b70526009c42387e7053e014442180531076038424f8781012a20cc16b82ba80a706dc02980cb829620ca029c3b114fe1e040b9828d03260bfc21984690ca6032a028c1b7108e0ecc09a883306fa0d740a580a910761e0407085b905fe032c0b2805300a2111c22481410722187209ac31d032608ba013c293004e07f414f81b7054604d40af82c506ba0a1417380e10cca0a9c15b851505aa1ddc13d833305de0972173c77d1042198441c428585ce032c14285b885cf038416c8820802f03cc00b415f854606dc14f8293004e04d40af82d7108a07b43c142d785120be209ac3b3058604d416242a3853e009c14981b713de0b140a5c2e70b71009e0fe829f0526009c15182d7105e20c407082d504f6127c3bd814b03610b5e1e38095114603840058777093e2092151c29f07660a8c00581df103d0a8e149829f03fa08bc013c1b70546113c153802705310a8e4f782c483fb0a4c0db87e90546283c0fe42c38766077a160c2c913c108ce4ee827f065608cc3b742a385861f7a149c2a10525098618e8192831b09840c6429f853e1fb40038708804f040c01383ec853f0a7c14987fa853f0a8c16b81b7053e1ff416c8a0f0fdd0a7e17482a305ae06dc143829f058a0d7416c882112c219540b28777040a0bca14fc1b7058a0d7432a82d90eee0a7c40082f3050a0b0214fc35d0caa0b643bb829f075e08840bc8647038e0bfc52e849085f309dc19589a285d3290c3ea42d98666268a0bfc11d01f605fc14d42d7836e0b344f28a42859b04943f942c5801620a2161c3c703f90a8e15182bd857a06da151c2a3036e0a8441d82ab138213e44134115855a0452158c1ab0fdd0a8e0db82b105460af60538818854706dc15087e70546106c42142a38ff60a8c12182bb8016209a15bc00b10490ac60db82a11032049441942a380021fec1618a2f107d0a8605381b6853f106c4124293800e1c4a147c41b0ff10a1e29581b6850b0bfc1384279800201f404188df00d906de3ee8a13036d08b61d98329045a098a139c28708d9057e144814a805b00b40af40f382be03cc2a941b78a661fc20a5c15f0aa609cc079c14b036e03ca139c001131e005e00b899e84bf000412f427182ca07aa04ac31f0129099e23184951039098619d822f863a08ba12fc3af1361095e000898e84ab0694439424985961c0a11ec33313b906ce00487028043109c0d980210fb628744fc8699143a03a438183110fb9008611e802104921f741ce83f084970b444fa42498a56287211ec699143a0ad421381b3047a1f8c019840a847b0004001801f131d03a600084dc80930e3415140118092)) (q (ReplayFast.packedGroup 6 0x77409783c711e60f1c484892a83bb04bc0ee83c714c208ac109c3411481081e103871883bb04bc0ee40838106004411f41dd8a560f1c0538928833b07744274079833a01e2105c94f08a501be4e6806e840f001c424420182be292c3ea41fd844e13920fdc4570cf507e6484872a83ef115c34341eb83ca1fa20f4c4570d4d07960e684e483c304045028189089907760b587a083b7115c36941d98e66279438f411586c607e206fc23f024e080206cc1150cf101be06e80d90312037c0374139814e1d52072c0a70e5102e609c80e4816b02e405a41d7814e22120e4c9e50a6d06e60538898836b073400640af815e0bca0d9c0a7123d06c605387c48353126452c84a082eb249c00641719232042c36e416d84a60944178816d05e5041627881050aa105b61ca834705ca0d9a0b4c28b0375055e1b28379035207740eb820682470f5c0918174805b113c146802c81ff090454380ff0009005e00b800482ab0914002414b94221aba0a4c0070e35051638e80030e4902f607480bc8287041c4e140bd801627945118003000e02f43924133800e19ea07fc19f012103f62a68668817b06444b240af85fe076a029c16d0a31011e1848a3c804f0a2444e827506560afc0d8400d808e009c120800d036e19ac0348113015e02f407e84b7018619ac08989d701be0694029845104f21a9a07ec0c3015e01cc07e80c3100902f603987e90fbe055c3ed40af80e619ac08980930a261f6c08b87e2812709040c9814880a7282c0998168808f03fc0db8053008e202c42381cf01260d740d9409381fe011c40587e7001a20cc0a18027029608ba023c047001a03fc0db8053028a02bc0b880fd012602f40aa8168812703f4049835d039e06ce28086648127024c41440fd901a200407e870682e30bac3eb87e90fca089c3ce802e815f051402980ff008e00340138171036605a40578155017902be0578808836705c40d980c7106a055441841b3818e2012057c169015e05560b681cf096e0fdc0aa40af815e20020c6c0df08a105c63eb87e90fca1f7c11380150fc203ec08980dd031208ca0a2c05301fe011c00681b7004e05140b8822d02d2268c1998a3f100105c60a2805301fe009c0a5822d045e20144a986510ef5052e0068015004d05160238053036e1f6c3f482d9004e00343ef8015045d011e07f8027008e1f9c40582c3108605b40a2800c808f003407f81b700a6009c023814b02e2018416b816882e30bac02980ff0fd21e743f2822713a9052e01383b3029505a63c18a0b1019052e0ef8026808f014c07f8027001a052c02381c912a620144ad8830808f0034013805301fe052c0c287df0fae1fa43f2833d046a089c12d847d03061dbc3f080470c49052e0a58835121220120abc0fd0e05052e114818c80a7009c00681b701fe014c05387e7104e202c0a5883f0326050a0a5c0d10e2502f605e826e8127065403e84d105fe024a029c0ff001a0a843f3880b0206014c3f3880b001a009c022814280c30c94030414584de1f9a0a1c823108503fe09b800c818f0c7c030405389c21e02013c0270fb2014c27d800c804f03fc063802700a600340618a03034a19ac4d0811300fa1e0c099c1e501f503fe0638053004e00340db825501fe12fc1eb814d140604cc0d289aa826706ac3be40ff821a0ef2063c027036e031c07f8132818f031c0138053001a06dc061807310020aac081863d0c7e121450281890c8e093c4fa829913fa055c180839705c605a41e183ec81ff00340398052818f014c00680730fb5014e01382eb01fe031c02988190666050c3d182f48287009c07f80c7057a014e0db800d00a6050c42381b706ba0a6c13689a282870ccc0a182d9101a134413789ff05fe05940f5878282870ccc26882190612268c3c189a91089014e0db80a700a504361648a3304d60bb414d40ff804e06dc07f880f021a04ce2838956821b0a8441340ff804e06dc1438819014e283c40d40f185a22782070c0f10882050c1458a31075e101c1e840c7804e0bac0db87d90fce255c0fb879c818b0dac09940af80121c1a04ac103011b283407c4027804e284c006407981e229e2029c0090e25009e0db87d90fbe06e43ec8171036d00360db8027001a014c3fe808d00f2025405787f90fea1ff41ae863b0896129c06287ef0582275433289e105c20b1c2478215028a11cc181842e818b088c3fe40af85861fbc4f082cb0e0902560a587fc811b06dc006808d0fda0ac429587ec811b00340db8053004e01e43f6808d0fde0a543fe408d8ffa1fd40fe8a630ff101e6006808d0fe5014e006802700a61f5408180950ff203e40e38a8700f1025608181930fee0a0c3824053801a014c3f681b705620a1c3f6407992e21faa029c00d0fea009c3ea81b700a61fb412083b104161fdc0818a210a25014e0db82cd018a0a3a006c0af00a606dc03c800d012a04340d980c70fc220e441e880702da0d740ab851503121df407f82f4812b01e4006810d012a06cc063c0e1001620040638824812b009c03c800d00a61f8441c880712b6071c0da83d7097e128c1c1849a801b02bc03c81b7001a02540f483b302ee0b141ae85b905fe08e45284177800e1c1a04ac2c3001901e6029800d004e06dc03c817703b219a4543809503f620720d9c1b30fb507661098a8703b2) (ReplayFast.packedGroup 6 0x3b40d2806100b6188406d807481230004198407380020184164810d10ee2784039406180020184048886d144a066c439888b13e6280c44680f50f190246000806106620384122819b018e29f404889f6818f280c19a406180c2031c430800d00160772063c0c7034d034648d8702818f002407487030322278a030c00902be1c7a011c0bd14350006069802300c204dc00081a680370d0c4d340158e2e03c442d40018002006c01180e1059205440638135002a002433b81a10e45031e0a7800d00d2274406880c70f32029c3cb40d1829e034412c80a7114d034612c88a8804700040118a248037006c068806180120182068c01b00022892030c1d50e2d006e00d8001004603440538117022619ac3944023802a222c20c81390e3d006e00083dd002a006c4448893059203440d0829b00c21e7200dc023002a090409981cf0742006a099c89111420b240d0829b0d76032c3ce402384820ecc25c401b8482006c160888d09b6017a00dc2c10d6100060ce80e10002219c0af891b0fc500060708015003606dc09f80010265006e0708015036e008c0b3801b0572062a0b3c16702de1c8c35a8177820e0a0a0b7c4190272064420589e3054e28ec38141678266006c0d6413382ee073c0c7819101f1008e01c81b701c2090413281db07b604cc0f981f1038e073410181670f22008c0fa876e82cf0f6c0b7830b02ce12e2101c7df0386224c0faca37147507ce44f86b9020e102c4f182a714761f920edc1db036d07c64ac802301f1076e0ed8177039e063c4ac86fc82ef22840bb872a83b722a40c787268393041c333418b87e2062a0dbc19d034f002438c419d826e03820bbc2d3132105c612280ca82730b4c32d413385be135a098c0090e51046e122801d14f9039e511884c81c3002c50d40ad867e046c17e408b876602ba035c10103e1010e021808a80c304d4340403f839a00fa025c91b001900de1488151006d00f601e804d002e297a01ec04d002e21844578017048600f40db80cb009a076c00bc3c7009a005c025802714ad012e00b804d048604c402580cb040604ca025c017009a00f40bb4017807a003403589ef051201341e38243009622c40ef83b3116e07b400b879a809704d44f78289009a0f1c0ef8275074a0ecc15f80ad05ba039c030819501be08ec025850300ee085c35586d9138e1a32056c2170da901ae121803d001a032c026806b1156080c35e406b8486032c295806a80f70ab4331406b90ba115c367404d806e013432289e5009b01344f78037078e01ac444884f1116077c1d9888d00c21e34185816f001e1074447406183be0ecc030406b809a00f401b81b700f602b412180cb01c2077c1d9806b0f4207b446c406b913a0a2413a82dd03be0e9408089ef01ce065406f823b0096140c0358a0481c31a440ef81ed07661bd2056c037007a06dc02682890486032c0dd4099851206ea03dc3c70486234c0ef83b3019625140e181f0809b00dc03d8645009901ee4f2804d807a00dc0db8243009a026403d884f016e090c06586c302021ccc14186c711ad01ee03d82430196003c22b86f6813300f401b81b70486026445d884f01961b0c08080ad033a0332056c24301961b0c0b481a68133013409c803d006e06dc04c824310da032c358844b01c206542408a47111a0fa417f8445094a02b203dc00f111d013601b8243007a06dc0658139009a22ec42786c3148e23641d781a6809b00dc121803d036e032c09c809910da1ac402689af0f19013612181b701961ac4436804d148e242408382b507da00ae03d802a813300dc121803d036e032c09c809908ae072204cc139006e00f40db809904ca115c0b841c98dba038c3484139806e0f1c49088d3006e0f1c01e81b7111203844a1824301960f1c27a86f2806f00dc09c83c70391078614482dd04e904e609c8037804e00da09cc1e1006e0a2409c827483e3281c4fe41e1807a00dc00683c70486032c35986c503be0ecc0e184e100c21a4a01bc03709f20aac01b405f81960032023c05f008e1bf209cc2bf042d00de01b89e5029104261578664814b0ab4332409984de01fe0b2820507d100de01e8037001e003412180cb042222cc237406f814a019201bc03d006e00342958243019608441e388c3014e086c14c403780de00dc2958877121201ce0538878806f090c065852b00e60abc08481e10052085c01b81390ead01ce37280a712121b9a007c46d13ae0694007854680df003401ec03d00e60a2403f824304ee0cac002801f07720a240f7403d80de00f404c88af007a01bc52f4099807a01bc5098860807b29140f8803d00de246c399403d80de01cc0e6891b01f605641f4803d033a0bfc0438099132507c6037891b1175077648d884e834f13d446a4073878e01bc03988d3120e0f1c0e689770ec901ce03783c71236241a037c06f03e2069a037c3c703ba1d1c0fa83c7034e0a2413a81dd03be01fc1d989ef121e0afc03983c71222244c03780a7087107760d3828903be0ecc1e381dd039a2574236889912b6252a0eec1a703be0ecc1e3891b10a2238447140d5896e035422641a783ba08540d383c703e6255a0d3c21503ba246c0978213078e069c0e8821f0e6a25743b5421f83a208661b1803e834f0f1c0d3403f853600fc0454215842a04bc1e3822a842b))) (q (q (ReplayFast.packedGroup 6 0x3a448d81e90043007412b400f801e284c42f8719007a03a4355800302ee219a00cc2910079003e007802100321c7443d8033004621f401a80bf00e2075a01ac88100e6015409d402390f6008c0c983d703ae12fc03687db028e00d44a380ef01d608fa01ac4bf10d60aac1eb829906aa05340ca88bf0946049c01a402380461c72019c019001e008448d87db10f6075c019809310d60aac14c8355117e128c0e3815902ca06fc1c4806e80670064007871d0042008e43d83e711010066010800f006600fc00c875b0eb2249c006837907f604f417f874d147a0cb433f40198eb2249c0068019014e040c3b180510e9a03340b2816b03960ca438040198eba040c00c875f03261d3432382ab0c4e033417f870102ca13c422b867e8033040c0d0840b0cfe0aac00c8022807f003c01988230ec1008e011874c806700cc22081130a2500ce0248021001e00cc01f804b065a029c0818a17127500fe01980490042003c499832d02e900ce010800f009201dc02f8061007e003408180cd02ca05ac50281890066056c15581c7053204141aa84a3036100fe1af803e80c3021c49380610019021e1f3891c80bf0084024892700bd01de03b89190ce219bc2428103019a24fc0b2816b001a1ef427882ff02d901de0818283126a064c49b88e100bf04d400640498042003c22b86e90206029c50b86ee806706940d94021801e008407486af048a29f400e8a150fb5008600780e9020624fc49681c7010a017a007c04d0042003c009c15f01a1003e0018021002601dc0748033001e012448d870f146a19d2019c4570cf90086009804d078e000c0108033010e2252010c03301120274007891b0041022612b801d0112246c52387d88113246c3f24033800603a40078033009324fc22b86a48067246c019400f80060f6c1bd801d010a01244658499001e131a042c37b147600741c78096802700f40018012810705f4290407980fa06540414073802a2202036c2cf10d5018608189cb0556115c50281890532056c1aa81c700c2102c3e085510dd9018637585510f7d017e22b869e80b3040404640478e2223ba00ac3ef002a0f1c000871d00da01d2018ca0f10b50056023805911120fbc018801500c2015c0dc404787de018402c80730c8a033c1218079000e1bf418482f3008e0d7c02f407980f20524039c3ef00c2016403c8085048601b442580730e2e0b444ef8a3d001a032c354408587de00c409b884e80f30fbc03081e100b30fbc018815f017a01e4036871710a21f543c2807302420bcc07d8085038e14fc02c406d87de01b203cc3ef002a0f6c0a080b1017a01e438b812b0242214c35483ef0842043c20c81070c3d01e61f7806100260052019c0330505005600a872100da020200ac08900da005403c8007023a2714381408980da005453a807990b61f545258716802b01b403c8089002a29d400387110e350226013806080f301b403c815f0c8901e60af884e80af02cc02b406d8062066c4fd841f119608940ae40618002039c036803100c2000443d80c303ad01b600080310e3a048405e84c110990186000887d110e1e2c030886b061229bc000878b10fa01844358309110e01b432087da80db000443e806110d609143c583090196052a030c00110fa221c3c5806110f60d7428a808b1105018600088870e3a04840af89c50fb500c601883c7000201b4435871d10be018403c824b10f501e61e3871d041a07943ed406d80620f1c000871d10be1e2c0308001078e01b41f3887a80db0f1c1ba8119027a1f6c12c8882806300c401e8061017a01b403c884b10a201cc0748a110d5101e601e80790e42021e07481c3050501e601e80790f0e217418480e914221aaa03cc07700f203a407186fd02ee1a2a03cc71b10e2048448d87d909ee0a9203bc079143e26dc17b887280db0184018803d02be00f407480bd002621243548a150fa9004e14483db04ea030414e80bb00260e2406e81bd083d00c6000887d006221ac03680010c521e2a036c78b10fa21ac184887b01d2052a018c001006221ec1f3871c80630004030885f0e3a07943ed828314760ae40184061800201b40304075800e2132036c3c700d9018603a886900c21f5c525871880eb01d401e8077010e026c07480910112063c39040918dfa1e140a1868a81130d840e880890121026e48d80768123292c33b408780ee0794395407780c21fa40fe870280eb018400088870fb6292c38e4061800201841488017110e21f41ae853b0e3901ce3c283091095018600080610236081c53b81cf031e254438b406d90be221c0c7871c80c300f443d4023848229f2000c0d30002008c1e0833080ab0d5429d4023944e024403080e9022e01cc321802301c2190c0cd8455018e002403681650cee1bf4381807701360152011c0ad07b60dd403380230352066c22a81c1088604444cf818680e70384030811700e601d40628a6c80eb089c27280d10e3101ce08b807501d203b45368073026101d619f866b082e01d2039c22709ca01cc38c862f0cee1c0c1d1809b0e4609f44e080fb13a60944159811f06b60c3405a808681db03b4033411781d20ddc17d80ed85fe0024508867681b70bfc50840c78336058c088819903c501ce27286fc80c3034c50c800100c201cc1e089ea80e70244039866b13ae) (ReplayFast.packedGroup 6 0x235400d88bb00621e84185841d0065011e00d88bb00621e8412d832b005a282446c404382e6010601688d88037006c01283e9060e236417f8309041e1e8201fc283001d00e600b80ca8067015c46d40238046234a018c031109e006c08180f9038e0a2407981628063028400d402d801e0ecc00481df118d008e1e3801b8026231a00bc0010486091400a800f0062000400a800f0482090c1ab8001002a003c003810313ea010407b40138012003e007872f00261ccc1558297049e0afc13d826904ea1cc2007c02d0e6a004c39980170e7e0d7400783b30035005e0098017001e064c398824100261ccc01687350e720fe4534802301961c12007c0130072003c3988017805a1cd40138732802703a433c80130e5a001c0aa801d13921c12009c03300b2001a007c733005a1cd400786ff002e1cfc1ae8013007e1c12009c265002600b439a842705ea054c19582ff134e01f407f809e807f00b439a82410212032c33c401784ca003c37f8013007e0f5c00b81130a26001a01fc265005a1cd4399873907f229a401f8704801f00b439a82650e66282433089ad001e0cac39e87050e7e048c1fc803f8482032c011401b805a02bc39a4013805a1cd439e873100261cdc11e8189005a006a009c73d005a1cd4009872f007e1cc4121828b02d2032c074870512ea1cca01fc02d14e61cd2009c28d002606ea01cc0010ea6001a016c02d000d00ce0748678805b00cc39f802d13d21c12016c0690e7a00cc39f8039048e0ddc02e80b705fa0f641958739020611640c480430e7604ec016803f0199010e01c837705fa0cac019873f00d21cf402e8247016e0f6439c845903120bec17f84df0c5600fe096872c807300e4382803f0e5e04d433c80430e761ccc019864f0e7d010e01f814f0e5d00fe01c87050e66091c06580d880731ccc01c872d007e018c37f80470e5e00cc39f8363078e1cc43188545053609a412881d301f60c340214047829e00fe019873f0e66045439d403980661cfc363800680670054000803300d21cf2019c001002a0f1c398803313da00e405387328067000400a81250e6603a403380db0cf1009601987328017002c0124033807a00c600488c6805f057c3fc402d93961bfa011c2170cf1008627880650156078a00fc0210079005e25f82db082900564f2800680270904016800480230a2419281ee800f000400380110e420f1c4b340118002001c4b3800700021c5c05e803d0022001c0008717017a076402b80e480230994003872b00221c6c0098015028a1c4438f4013800e0044395826500021c5c00b80130e3e051408e801f096e1c6200fc001000e1c5c132814512de0882009c0070022005c39580010e2e0d7400980d50e31004e003895f002619da00bc0070e5609940008717002e1c7c0a2877300421c0a00bc0070e560d74003871b12d61c9a008c0070e56099400880150dfa051438f835d0a2a0b0c3934011800e004438c8045000e1cac39380170e3e136c0af8702802f001c39381cf06ba00ba008c0070e56000438b80a900221c9408e80170e3e1dcc140870302e219da00bc001000e1c5c00887250e4e1cac02b80a10e521c8c235820b02fd004600387270e56000c38f800706ba090c4af89d50cee074c0658702800f00040088081003e00240008007109a005c427800310aa05dc07486a8802f21341488017109a029c02b88588027042c009401f800e000442d8009109a007c42780030402215200fc0090002001c018884c8027088407a8179043a078c0ff832700c9004600083c7001201d2007c35d0a29000609b800f1426069c509801103f2284c000801100261c7c01182ab014e013c3944001942600440fc8a1300221c84509801100261c7c011800f000203940d582090e461c9c1d1801f0369008e50980110e36284c00881f914260044009871f001e000404980e4802700445098012803f12fc1eb847b028e118c075819680230024007c011001e007c42f8909110d007e01e800f0022007c43487190006219c01081fc803f007c01e8023000611340c480dd10fe016c310899e804700f40018011001e1cac452815f03d5007e008800f002a00f400189091149004600f80230066012c3a18011001e0cb447e8905100208c410c401f8066008c0244011801e008c01988ff007e012c47e80110066008c007890506ba007c47780a50da2028c026401f8e8604d436880f1120201f4409819501be08ec0234011920a23fc47e835d06fa08c40c285eb120a23f41ae87430a762404002807d1026065400f8011047e02ac026c0d71325012e0af800f004600cc11880e9139e1b42023c18d09b100fe0078023006623fc48287ad007e012c47e804706ba090402680cb0da1013608089990116240a025c0e90093115c368403f804600cc3d6800f11fe241440083610462061401f88fd06fa012432a808b11dd01260c181c50c4500fe4c180e90da100ce484800f0046282c3e384570de201f403c808310462502011c0230066003c01f874b0e8a0f1c5078746807f03a40fd4033806600d6074803c806700f4011800308ae079c36b40239212008c007824312361c5406581f6804701340078023006624241e380031292038c3e8815f1082073403f815880672424001892f01d21bec03589cb129a01143e84023831e)) (q (ReplayFast.packedGroup 5 0x16000800b007600540148101000a22e400b82ad00460a5a002c005002a000400980211192005c1ae800b12be00ea009c015000200c4242801500520004005803b0202109c009879f134a02a415388ad124e00ac4c54013802600544e5802880270004009400b802a005c1488001001600e445c400b8002005c0148291026a003401e879f124e002c07f801c807b001400088c906be00a4094808b002100ee00086c113ca1aba00bc017017a293400bc0170002006a00bc001109a057c3f78017124e22b200bc0e900b21b02009c03b0039002e009800b119d004e00a88ad000e016436080a7002e008400980cb0fdd00e600288c9003600e416787ee802727a40034005802a004c002800700020f1c4e58095003900160008013078e001c01d88ad0f3e00f400289270fdd00f61e38001002600c601d88ad0062001a01dc095000d004e0008012801300240194037820600fc3a4402f924e014c01787f68067284c00740318a2e0042002c247000a0c8409d808f132500be01c86c8805b00e435f4021805e216c0168033004200c404c87a8806700cc0104031804223940f682c30021008647280210f5223140188a0311a100c646288e500421ea418480368043231442d803b004200f40188181003500f6018803d11a100ee02088e50ffa00ec010c0210d9900ee018801b0a5e00ea020c031003600e43668181007500c6009803111a10086010802c807700ec008817902c2071c4e74037878e00da01dc8d1078e2394183803a80430f1c47283e9006a0f1c47283090f520c1c00882ff02f2088407a821d004100ee468803787d22392018c85b0062057c3fe4033806204d43fe4031801e0f1c472812f0036000c0f388e8805f0f1c016c01311a100a6000884c804f025449388aa804b00dc00d4023805203dc01d800e803b00544564011803a239c00988cd078e000c471801b0022008c01388c080470f1c1268646802300744738013119a000c00d80110a562302008c013119a0a2400881ba803b004c466802311c60074012812f003500763fc8857003a00b4466810b0d96040401f402d805a00e4365402d805a22dc476800f10ae04040d180fd11d500b647686c710ad00763fc800f003a0544004801f1199007600e88c1001e1fe445b802f02ae006c471807b021a1b2c08588cc803b1fe400e88b7005e25a400d80a711d5007600781ad003a006c0048037119900960078283020e03a43654023878e004c466401b80460094427801b117600b401988c7003622ec01887a111b20c2c0b984d111b610cc17884690656067c2324033803622ec01887a10086006c45d8041008e) (q (ReplayFast.packedGroup 2 0x21401240038006006c04a800900320012001c009000a000c08180171396003c141802f0f4a01140084017812a00240028003006d003604a800d003e002a006c01d124e005c34d80e9001900760058017006a1af200bc107002e0ad4066824f07d603240d780b8802f040c14180328027009c3f6400b8012) (ReplayFast.packedGroup 0 0x150002001c04a8003001a004c005817b005a273c0e481c70042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19231 : (runProg 6 (evenMask 217) (s19231,get4 s19231 0) p19231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h71 h73 h75 h82 h85 h110 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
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
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s19231 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z7435,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1549 96),Z2816,Z4642⟩,⟨⟨Z621,(R Z7535 u82 82),Z621,Z621⟩,Z1830,(R (R Z3103 u108 108) u128 128),(R Z6894 u71 71)⟩,⟨⟨(R u21 Z1101 21),Z7701,(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2138,Z3615,(R Z7044 u71 71)⟩,⟨(R Z1355 u82 82),(R u112 (R u110 Z2376 110) 112),Z4150,Z7200⟩⟩,⟨⟨⟨Z247,Z7455,Z247,Z247⟩,(R u96 Z1601 96),(R (R (R Z2887 u104 104) u118 118) u128 128),Z5455⟩,⟨⟨(R Z697 u46 46),(R Z7556 u82 82),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1920,(R Z3156 u121 121),Z6938⟩,⟨⟨(R u21 Z1164 21),Z7741,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2172,Z3737,(R (R Z7088 u71 71) u82 82)⟩,⟨(R u75 Z1403 75),(R u48 Z2460 48),Z4254,Z7219⟩⟩,⟨⟨⟨(R u3 Z319 3),Z7485,(R u3 Z319 3),(R u3 Z319 3)⟩,(R u113 (R u65 Z1695 65) 113),Z2990,(R Z6349 u82 82)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7594,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1978,Z3252,Z6962⟩,⟨⟨(R u96 Z1235 96),Z7795,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u75 Z2235 75),Z3863,(R Z7118 u71 71)⟩,⟨(R u96 Z1456 96),(R (R (R Z2651 u50 50) u51 51) u180 180),Z4366,Z7261⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),(R Z7514 u82 82),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R Z1762 u66 66),(R (R Z3046 u115 115) u121 121),Z6405⟩,⟨⟨Z993,Z7614,Z993,Z993⟩,(R u48 Z2032 48),Z3437,Z6997⟩,⟨(R (R Z1305 u73 73) u121 121),Z2314,Z4030,(R Z7142 u71 71)⟩,⟨(R Z1514 u85 85),(R u54 Z2749 54),Z4494,(R Z7405 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z7441,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,(R u96 Z1559 96),Z2827,Z4666⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z7539 u82 82),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,(R u68 Z1848 68),Z3109,Z6902⟩,⟨⟨(R u54 Z1114 54),Z7706,(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2145,Z3619,(R Z7072 u71 71)⟩,⟨Z1360,(R u112 (R u110 Z2386 110) 112),Z4166,(R Z7205 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z7460,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,(R u96 Z1605 96),Z2958,Z5871⟩,⟨⟨(R u110 Z706 110),(R Z7565 u82 82),(R u110 Z706 110),(R u110 Z706 110)⟩,(R u54 Z1927 54),(R Z3181 u46 46),(R Z6946 u82 82)⟩,⟨⟨Z1192,Z7752,Z1192,Z1192⟩,Z2182,Z3761,(R (R Z7093 u71 71) u82 82)⟩,⟨Z1413,(R u113 Z2510 113),Z4318,Z7226⟩⟩,⟨⟨⟨(R u68 Z391 68),(R Z7490 u82 82),(R u68 Z391 68),(R u68 Z391 68)⟩,Z1712,(R Z2997 u121 121),(R Z6361 u82 82)⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z7598,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,Z1989,(R u48 (R u32 Z3274 32) 48),Z6967⟩,⟨⟨(R u96 Z1242 96),Z7829,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2248 48),Z3876,(R Z7124 u71 71)⟩,⟨(R u21 Z1471 21),Z2671,Z4402,Z7265⟩⟩,⟨⟨⟨(R u75 Z545 75),(R Z7521 u82 82),(R u75 Z545 75),(R u75 Z545 75)⟩,(R u3 Z1772 3),Z3052,Z6433⟩,⟨⟨(R u68 Z1021 68),Z7629,(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R u48 Z2050 48),Z3455,Z7001⟩,⟨Z1312,(R u110 Z2326 110),Z4070,(R Z7154 u71 71)⟩,⟨Z1519,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z4534,(R Z7410 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z7445,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,(R u32 Z1574 32),(R Z2836 u115 115),Z4698⟩,⟨⟨Z658,(R Z7545 u82 82),Z658,Z658⟩,Z1871,(R (R (R Z3130 u53 53) u57 57) u189 189),Z6909⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z7715,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,(R Z2158 u46 46),Z3656,(R Z7078 u71 71)⟩,⟨Z1375,(R u112 (R u110 Z2390 110) 112),Z4182,(R Z7209 u82 82)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z7471,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u32 Z1642 32),(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z6119 u71 71)⟩,⟨⟨(R Z747 u11 11),Z7581,(R Z747 u11 11),(R Z747 u11 11)⟩,(R u54 Z1936 54),(R (R Z3206 u118 118) u128 128),(R Z6951 u82 82)⟩,⟨⟨Z1201,Z7767,Z1201,Z1201⟩,Z2201,Z3826,(R Z7098 u71 71)⟩,⟨(R u32 Z1431 32),(R u113 Z2551 113),Z4338,Z7241⟩⟩,⟨⟨⟨Z475,(R Z7494 u82 82),Z475,Z475⟩,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z3018,(R Z6373 u82 82)⟩,⟨⟨Z941,Z7604,Z941,Z941⟩,Z1993,Z3331,Z6983⟩,⟨Z1254,(R u48 Z2255 48),Z3881,(R Z7133 u71 71)⟩,⟨Z1485,(R Z2677 u115 115),Z4434,Z7289⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z7525 u82 82),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,Z1796,Z3061,Z6571⟩,⟨⟨(R u68 Z1025 68),Z7689,(R u68 Z1025 68),(R u68 Z1025 68)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3515,Z7008⟩,⟨Z1321,(R u110 Z2330 110),Z4102,Z7189⟩,⟨(R u32 Z1523 32),Z2795,Z4550,Z7415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z7451,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1580 32),(R u54 Z2841 54),Z4722⟩,⟨⟨Z671,(R Z7550 u82 82),Z671,Z671⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z3152 u121 121),(R Z6932 u82 82)⟩,⟨⟨(R u21 Z1159 21),Z7733,(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u110 Z2168 110),Z3708,(R (R Z7084 u71 71) u82 82)⟩,⟨(R u75 Z1398 75),(R u48 Z2405 48),Z4212,(R Z7214 u82 82)⟩⟩,⟨⟨⟨Z308,Z7476,Z308,Z308⟩,(R u96 Z1648 96),Z2986,(R Z6295 u82 82)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7588,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1957,Z3229,(R Z6956 u82 82)⟩,⟨⟨(R u32 Z1219 32),Z7775,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R Z2212 u11 11),Z3832,(R Z7103 u71 71)⟩,⟨(R u96 Z1446 96),Z2645,Z4352,Z7254⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z7499 u82 82),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,Z1752,(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6385 u82 82)⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z7609,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R (R Z2024 u104 104) u111 111),Z3339,Z6989⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z2307,Z3998,(R Z7137 u71 71)⟩,⟨Z1502,(R u113 Z2719 113),Z4454,(R Z7401 u82 82)⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u11 11),(R Z7530 u82 82),(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,(R (R Z1817 u67 67) u115 115),Z3078,(R Z6888 u71 71)⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z7695,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R (R Z2133 u73 73) u121 121),Z3589,Z7015⟩,⟨Z1343,Z2340,Z4134,Z7194⟩,⟨(R u32 Z1535 32),(R (R (R Z2808 u51 51) u53 53) u183 183),Z4606,Z7420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z7436,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1556 96),Z2821,Z4654⟩,⟨⟨Z622,(R Z7536 u82 82),Z622,Z622⟩,(R Z1840 u4 4),(R (R Z3104 u108 108) u128 128),(R Z6895 u71 71)⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z7702,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,Z2139,Z3616,(R (R Z7068 u71 71) u82 82)⟩,⟨(R Z1357 u82 82),(R u112 (R u110 Z2377 110) 112),Z4154,Z7201⟩⟩,⟨⟨⟨Z261,Z7457,Z261,Z261⟩,(R u96 Z1602 96),(R (R (R Z2890 u104 104) u118 118) u128 128),Z5603⟩,⟨⟨Z702,(R Z7561 u82 82),Z702,Z702⟩,Z1922,(R Z3157 u121 121),Z6939⟩,⟨⟨Z1167,Z7745,Z1167,Z1167⟩,(R u110 Z2179 110),Z3758,(R (R Z7089 u71 71) u82 82)⟩,⟨Z1404,(R u48 (R Z2471 u46 46) 48),Z4286,Z7220⟩⟩,⟨⟨⟨Z320,Z7486,Z320,Z320⟩,(R u113 (R u65 Z1701 65) 113),Z2991,(R Z6351 u82 82)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7595,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1980,(R (R Z3260 u111 111) u128 128),Z6963⟩,⟨⟨(R u96 Z1236 96),Z7797,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R (R Z2236 u108 108) u111 111),Z3873,(R Z7119 u71 71)⟩,⟨(R u96 Z1457 96),(R (R (R Z2652 u50 50) u51 51) u180 180),Z4370,Z7262⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),(R Z7515 u82 82),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R Z1763 u66 66),(R (R Z3047 u115 115) u121 121),Z6409⟩,⟨⟨Z1002,Z7615,Z1002,Z1002⟩,(R u48 Z2035 48),Z3451,Z6998⟩,⟨(R (R Z1306 u73 73) u121 121),Z2315,Z4042,(R Z7143 u71 71)⟩,⟨(R Z1516 u85 85),(R u54 Z2750 54),Z4518,(R Z7407 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z7442,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,(R u96 Z1560 96),Z2833,Z4674⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z7540 u82 82),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,(R u68 Z1854 68),Z3115,(R Z6903 u82 82)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z7709,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2146,Z3620,(R Z7074 u71 71)⟩,⟨Z1364,(R u112 (R u110 Z2387 110) 112),Z4170,(R Z7206 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z7465,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,(R u96 Z1606 96),Z2959,(R Z6045 u82 82)⟩,⟨⟨Z714,Z7578,Z714,Z714⟩,(R u54 Z1930 54),(R u110 Z3190 110),(R Z6948 u82 82)⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z7753,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,Z2189,Z3762,(R (R Z7094 u71 71) u82 82)⟩,⟨(R u32 Z1414 32),(R u113 Z2517 113),Z4326,Z7238⟩⟩,⟨⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),(R Z7491 u82 82),(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,Z1723,Z2999,(R Z6363 u82 82)⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z7601,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,Z1990,(R u48 (R u32 Z3280 32) 48),Z6968⟩,⟨⟨(R u96 Z1244 96),Z7830,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2249 48),Z3878,(R Z7127 u71 71)⟩,⟨(R u21 Z1477 21),Z2672,Z4414,Z7269⟩⟩,⟨⟨⟨(R u75 Z548 75),(R Z7522 u82 82),(R u75 Z548 75),(R u75 Z548 75)⟩,(R u3 Z1774 3),Z3054,Z6435⟩,⟨⟨Z1022,Z7630,Z1022,Z1022⟩,Z2083,Z3456,Z7003⟩,⟨Z1315,(R u110 Z2327 110),Z4078,(R Z7156 u71 71)⟩,⟨(R u32 Z1520 32),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z4536,Z7412⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z7446,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,(R u32 Z1575 32),(R Z2838 u115 115),Z4702⟩,⟨⟨Z660,(R Z7546 u82 82),Z660,Z660⟩,Z1873,(R (R (R Z3131 u53 53) u57 57) u189 189),Z6910⟩,⟨⟨Z1148,Z7716,Z1148,Z1148⟩,(R Z2159 u46 46),Z3680,(R Z7080 u71 71)⟩,⟨Z1378,(R u110 Z2399 110),Z4194,(R Z7211 u82 82)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z7472,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1643 96),(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6177 u82 82)⟩,⟨⟨Z748,Z7582,Z748,Z748⟩,Z1937,Z3211,(R Z6952 u82 82)⟩,⟨⟨(R u32 Z1206 32),Z7769,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2203,Z3827,(R Z7099 u71 71)⟩,⟨(R u32 Z1432 32),(R u113 Z2556 113),Z4342,Z7245⟩⟩,⟨⟨⟨Z478,(R Z7495 u82 82),Z478,Z478⟩,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z6375 u82 82)⟩,⟨⟨(R u3 Z942 3),Z7605,(R u3 Z942 3),(R u3 Z942 3)⟩,Z1996,Z3333,Z6984⟩,⟨Z1255,(R u48 Z2261 48),Z3882,(R Z7134 u71 71)⟩,⟨(R u21 Z1486 21),(R Z2678 u115 115),Z4442,Z7291⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),(R Z7527 u82 82),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,(R Z1812 u115 115),Z3066,Z6637⟩,⟨⟨(R Z1037 u82 82),Z7690,(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3536,Z7009⟩,⟨Z1327,(R u110 Z2331 110),Z4114,Z7191⟩,⟨(R u32 Z1532 32),Z2796,Z4570,Z7416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z7452,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1582 32),(R u54 Z2852 54),Z4730⟩,⟨⟨Z676,(R Z7551 u82 82),Z676,Z676⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z3153 u121 121),Z6933⟩,⟨⟨(R u21 Z1160 21),Z7734,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u110 Z2169 110),Z3710,(R (R Z7085 u71 71) u82 82)⟩,⟨(R u75 Z1400 75),(R u48 Z2408 48),Z4218,Z7216⟩⟩,⟨⟨⟨Z310,Z7477,Z310,Z310⟩,(R u96 Z1649 96),Z2987,Z6297⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7589,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u110 Z1959 110),Z3235,(R Z6958 u82 82)⟩,⟨⟨(R u32 Z1221 32),Z7780,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2229,Z3859,(R Z7104 u71 71)⟩,⟨(R u96 Z1450 96),Z2647,Z4354,Z7256⟩⟩,⟨⟨⟨Z497,(R Z7500 u82 82),Z497,Z497⟩,Z1759,Z3031,(R Z6387 u82 82)⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z7610,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R (R (R Z2025 u71 71) u104 104) u111 111),Z3395,Z6991⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z2311,Z4006,(R Z7138 u71 71)⟩,⟨Z1508,(R u113 Z2724 113),Z4458,(R Z7402 u82 82)⟩⟩,⟨⟨⟨(R Z591 u4 4),(R Z7531 u82 82),(R Z591 u4 4),(R Z591 u4 4)⟩,Z1818,Z3080,(R Z6890 u71 71)⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z7696,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R (R Z2134 u73 73) u121 121),Z3591,Z7033⟩,⟨Z1349,Z2341,Z4138,Z7195⟩,⟨(R u96 Z1546 96),(R (R (R Z2809 u51 51) u53 53) u183 183),Z4610,Z7421⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z7437,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,(R u96 Z1557 96),Z2822,Z4658⟩,⟨⟨Z628,(R Z7537 u82 82),Z628,Z628⟩,(R Z1844 u4 4),Z3105,(R Z6898 u71 71)⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z7704,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,Z2140,Z3617,(R Z7069 u71 71)⟩,⟨(R Z1358 u82 82),(R u112 (R u110 Z2378 110) 112),Z4158,(R Z7202 u82 82)⟩⟩,⟨⟨⟨Z262,Z7458,Z262,Z262⟩,(R u96 Z1603 96),(R (R (R Z2892 u104 104) u118 118) u128 128),Z5605⟩,⟨⟨(R u110 Z704 110),(R Z7563 u82 82),(R u110 Z704 110),(R u110 Z704 110)⟩,Z1923,Z3158,Z6942⟩,⟨⟨Z1173,Z7747,Z1173,Z1173⟩,(R u110 Z2180 110),Z3759,(R (R Z7091 u71 71) u82 82)⟩,⟨(R u75 Z1406 75),(R u113 Z2507 113),Z4294,Z7223⟩⟩,⟨⟨⟨Z377,Z7487,Z377,Z377⟩,(R u113 (R u65 Z1704 65) 113),(R Z2993 u121 121),(R Z6357 u82 82)⟩,⟨⟨Z894,Z7596,Z894,Z894⟩,Z1981,(R (R Z3261 u111 111) u128 128),Z6964⟩,⟨⟨(R u96 Z1238 96),Z7800,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2243 48),Z3874,(R Z7120 u71 71)⟩,⟨(R u96 Z1458 96),Z2668,Z4386,Z7263⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),(R Z7516 u82 82),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1765,(R (R Z3049 u115 115) u121 121),Z6413⟩,⟨⟨(R Z1014 u4 4),Z7617,(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R u48 Z2041 48),Z3452,Z6999⟩,⟨Z1307,(R Z2318 u46 46),Z4050,(R Z7145 u71 71)⟩,⟨(R Z1517 u85 85),(R u54 Z2754 54),Z4526,(R Z7408 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z7443,(R u68 Z185 68),(R u68 Z185 68)⟩,Z1572,(R Z2834 u115 115),Z4686⟩,⟨⟨Z646,(R Z7543 u82 82),Z646,Z646⟩,(R u68 Z1860 68),Z3121,Z6906⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z7711,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2151,Z3652,(R Z7075 u71 71)⟩,⟨Z1369,(R u112 (R u110 Z2388 110) 112),Z4174,(R Z7207 u82 82)⟩⟩,⟨⟨⟨Z277,Z7467,Z277,Z277⟩,(R u96 Z1607 96),Z2965,(R (R Z6113 u71 71) u82 82)⟩,⟨⟨(R u110 Z715 110),Z7579,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1931,Z3191,(R Z6949 u82 82)⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z7755,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,Z2192,Z3763,(R Z7096 u71 71)⟩,⟨(R u32 Z1420 32),(R (R (R u113 Z2521 113) u115 115) u121 121),Z4330,Z7239⟩⟩,⟨⟨⟨Z459,(R Z7492 u82 82),Z459,Z459⟩,(R (R (R Z1733 u33 33) u50 50) u162 162),Z3005,(R Z6365 u82 82)⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z7602,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,Z1991,(R u48 (R u32 Z3283 32) 48),Z6970⟩,⟨⟨(R u96 Z1245 96),Z7850,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2253 48),Z3879,(R Z7128 u71 71)⟩,⟨(R u21 Z1483 21),(R Z2675 u115 115),Z4426,Z7271⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z7523 u82 82),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R u3 Z1783 3),Z3056,Z6437⟩,⟨⟨(R u68 Z1023 68),Z7631,(R u68 Z1023 68),(R u68 Z1023 68)⟩,Z2084,Z3460,Z7005⟩,⟨Z1316,(R u110 Z2328 110),Z4080,(R Z7157 u71 71)⟩,⟨(R u32 Z1521 32),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z4538,Z7413⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z7447,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,(R u32 Z1576 32),(R Z2839 u115 115),Z4706⟩,⟨⟨(R Z666 u73 73),(R Z7548 u82 82),(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R (R Z1892 u33 33) u53 53) u165 165),Z3146,Z6914⟩,⟨⟨(R u21 Z1151 21),Z7717,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R Z2162 u46 46),Z3684,(R Z7081 u71 71)⟩,⟨(R u75 Z1394 75),(R u48 Z2402 48),Z4202,(R Z7212 u82 82)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z7473,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1644 96),(R (R (R Z2971 u50 50) u57 57) u186 186),Z6181⟩,⟨⟨(R Z749 u11 11),Z7584,(R Z749 u11 11),(R Z749 u11 11)⟩,(R u54 Z1943 54),Z3222,(R Z6953 u82 82)⟩,⟨⟨(R u32 Z1210 32),Z7772,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2206,Z3829,(R Z7100 u71 71)⟩,⟨(R u96 Z1440 96),(R (R Z2574 u82 82) u118 118),Z4346,Z7247⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R Z7497 u82 82),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,Z1749,(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6377 u82 82)⟩,⟨⟨(R u3 Z953 3),Z7606,(R u3 Z953 3),(R u3 Z953 3)⟩,Z2002,Z3335,Z6985⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z2295,Z3978,(R Z7135 u71 71)⟩,⟨Z1489,(R Z2679 u115 115),Z4446,(R Z7398 u82 82)⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z7528 u82 82),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R (R Z1814 u67 67) u115 115),Z3075,(R Z6886 u71 71)⟩,⟨⟨(R u21 Z1044 21),Z7693,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3543,Z7013⟩,⟨Z1333,Z2338,Z4126,Z7192⟩,⟨(R u32 Z1533 32),Z2797,Z4594,Z7417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z238 65),Z7453,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1599 96),(R u54 Z2853 54),Z4916⟩,⟨⟨(R Z694 u46 46),(R Z7553 u82 82),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1901,(R Z3154 u121 121),Z6935⟩,⟨⟨(R u21 Z1161 21),Z7737,(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2170,Z3716,(R (R Z7086 u71 71) u82 82)⟩,⟨Z1401,(R u48 Z2410 48),Z4234,Z7217⟩⟩,⟨⟨⟨(R u3 Z317 3),Z7478,(R u3 Z317 3),(R u3 Z317 3)⟩,(R u96 Z1652 96),Z2988,Z6313⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7590,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u110 Z1968 110),Z3236,Z6960⟩,⟨⟨(R u96 Z1229 96),Z7781,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u75 Z2230 75),Z3860,(R Z7105 u71 71)⟩,⟨(R u96 Z1451 96),(R (R (R Z2649 u50 50) u51 51) u180 180),Z4358,Z7257⟩⟩,⟨⟨⟨Z501,(R Z7512 u82 82),Z501,Z501⟩,(R Z1760 u66 66),Z3035,(R Z6389 u82 82)⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z7611,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R (R (R Z2027 u71 71) u104 104) u111 111),Z3433,Z6993⟩,⟨(R Z1301 u73 73),Z2312,Z4014,(R Z7139 u71 71)⟩,⟨Z1511,(R (R Z2731 u85 85) u118 118),Z4462,(R Z7403 u82 82)⟩⟩,⟨⟨⟨(R u75 (R u68 Z593 68) 75),(R Z7532 u82 82),(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,Z1821,(R (R Z3099 u108 108) u128 128),(R Z6891 u71 71)⟩,⟨⟨Z1095,Z7697,Z1095,Z1095⟩,(R (R Z2135 u73 73) u121 121),Z3596,(R (R Z7039 u71 71) u82 82)⟩,⟨Z1352,(R Z2347 u111 111),Z4142,Z7196⟩,⟨(R u96 Z1547 96),(R (R (R Z2810 u51 51) u53 53) u183 183),Z4614,Z7422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z7438,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,(R u96 Z1558 96),Z2823,Z4662⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R Z7538 u82 82),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,Z1847,Z3108,(R Z6900 u71 71)⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z7705,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,Z2144,Z3618,(R Z7071 u71 71)⟩,⟨(R Z1359 u82 82),(R u112 (R u110 Z2385 110) 112),Z4162,(R Z7204 u82 82)⟩⟩,⟨⟨⟨Z267,Z7459,Z267,Z267⟩,(R u96 Z1604 96),Z2946,Z5849⟩,⟨⟨Z705,(R Z7564 u82 82),Z705,Z705⟩,Z1924,(R u54 Z3163 54),Z6945⟩,⟨⟨Z1181,Z7748,Z1181,Z1181⟩,(R u110 Z2181 110),Z3760,(R (R Z7092 u71 71) u82 82)⟩,⟨Z1408,(R u113 Z2509 113),Z4314,Z7224⟩⟩,⟨⟨⟨(R Z379 u4 4),Z7488,(R Z379 u4 4),(R Z379 u4 4)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2996 u121 121),(R Z6359 u82 82)⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z7597,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,Z1988,(R (R Z3262 u111 111) u128 128),Z6965⟩,⟨⟨(R u96 Z1241 96),Z7819,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2247 48),Z3875,(R Z7121 u71 71)⟩,⟨Z1466,Z2669,Z4394,Z7264⟩⟩,⟨⟨⟨(R u75 Z544 75),(R Z7518 u82 82),(R u75 Z544 75),(R u75 Z544 75)⟩,Z1770,(R (R Z3051 u115 115) u121 121),Z6421⟩,⟨⟨(R Z1015 u4 4),Z7627,(R Z1015 u4 4),(R Z1015 u4 4)⟩,(R u48 Z2047 48),Z3454,Z7000⟩,⟨Z1309,(R Z2319 u46 46),Z4062,(R Z7152 u71 71)⟩,⟨(R Z1518 u85 85),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z4530,(R Z7409 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z7444,(R u68 Z187 68),(R u68 Z187 68)⟩,(R u32 Z1573 32),(R Z2835 u115 115),Z4694⟩,⟨⟨Z653,(R Z7544 u82 82),Z653,Z653⟩,(R (R Z1865 u104 104) u108 108),(R (R (R Z3126 u53 53) u57 57) u189 189),Z6907⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z7712,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2156,Z3654,(R Z7076 u71 71)⟩,⟨Z1373,(R u112 (R u110 Z2389 110) 112),Z4178,(R Z7208 u82 82)⟩⟩,⟨⟨⟨Z289,Z7468,Z289,Z289⟩,(R u96 Z1608 96),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z6115 u71 71) u82 82)⟩,⟨⟨(R u110 Z716 110),Z7580,(R u110 Z716 110),(R u110 Z716 110)⟩,(R u54 Z1934 54),(R u110 Z3203 110),(R Z6950 u82 82)⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z7765,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,Z2197,Z3764,(R Z7097 u71 71)⟩,⟨(R u32 Z1424 32),(R u113 Z2550 113),Z4334,Z7240⟩⟩,⟨⟨⟨Z472,(R Z7493 u82 82),Z472,Z472⟩,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z3009,(R Z6367 u82 82)⟩,⟨⟨Z936,Z7603,Z936,Z936⟩,Z1992,(R u48 (R u32 Z3284 32) 48),Z6982⟩,⟨(R u96 Z1247 96),(R u48 Z2254 48),Z3880,(R Z7130 u71 71)⟩,⟨(R u21 Z1484 21),(R Z2676 u115 115),Z4430,Z7275⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z7524 u82 82),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R (R (R Z1786 u33 33) u51 51) u163 163),Z3060,Z6569⟩,⟨⟨Z1024,Z7688,Z1024,Z1024⟩,(R (R (R Z2105 u9 9) u33 33) u169 169),Z3510,Z7007⟩,⟨Z1317,(R u110 Z2329 110),Z4086,(R Z7188 u82 82)⟩,⟨(R u32 Z1522 32),Z2787,Z4546,Z7414⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z7450,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,(R u32 Z1577 32),Z2840,Z4714⟩,⟨⟨(R Z669 u73 73),(R Z7549 u82 82),(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z3147,Z6916⟩,⟨⟨(R u21 Z1152 21),Z7731,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u110 Z2167 110),Z3707,(R (R Z7082 u71 71) u82 82)⟩,⟨Z1395,(R u48 Z2403 48),Z4210,(R Z7213 u82 82)⟩⟩,⟨⟨⟨(R u3 Z307 3),Z7475,(R u3 Z307 3),(R u3 Z307 3)⟩,(R u96 Z1645 96),Z2985,(R Z6293 u82 82)⟩,⟨⟨(R (R (R Z774 u71 71) u80 80) u111 111),Z7585,(R (R (R Z774 u71 71) u80 80) u111 111),(R (R (R Z774 u71 71) u80 80) u111 111)⟩,(R u110 Z1955 110),Z3228,(R Z6955 u82 82)⟩,⟨⟨(R u32 Z1212 32),Z7773,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R Z2211 u11 11),Z3830,(R Z7101 u71 71)⟩,⟨(R u96 Z1444 96),Z2628,Z4350,Z7249⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z7498 u82 82),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,Z1750,(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z6379 u82 82)⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z7608,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,Z2015,Z3337,Z6988⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z2306,Z3990,(R Z7136 u71 71)⟩,⟨Z1499,(R u113 Z2718 113),Z4450,(R Z7400 u82 82)⟩⟩,⟨⟨⟨Z565,(R Z7529 u82 82),Z565,Z565⟩,(R (R Z1815 u67 67) u115 115),Z3077,(R (R Z6887 u71 71) u82 82)⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z7694,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R Z2130 u121 121),Z3564,Z7014⟩,⟨Z1340,Z2339,Z4130,Z7193⟩,⟨(R u32 Z1534 32),Z2807,Z4602,Z7419⟩⟩⟩,⟨⟨⟨⟨(R (R Z244 u71 71) u85 85),Z7454,(R (R Z244 u71 71) u85 85),(R (R Z244 u71 71) u85 85)⟩,(R u96 Z1600 96),Z2865,Z5427⟩,⟨⟨(R Z695 u46 46),(R Z7554 u82 82),(R Z695 u46 46),(R Z695 u46 46)⟩,Z1918,Z3155,Z6937⟩,⟨⟨(R u21 Z1163 21),Z7739,(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2171,Z3735,(R (R Z7087 u71 71) u82 82)⟩,⟨(R u75 Z1402 75),(R u48 Z2411 48),Z4246,Z7218⟩⟩,⟨⟨⟨(R u3 Z318 3),Z7484,(R u3 Z318 3),(R u3 Z318 3)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2989,Z6315⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7593,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1977,Z3248,Z6961⟩,⟨⟨(R u96 Z1232 96),Z7791,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u75 Z2231 75),Z3861,(R Z7106 u71 71)⟩,⟨(R u96 Z1452 96),(R (R (R Z2650 u50 50) u51 51) u180 180),Z4362,Z7259⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),(R Z7513 u82 82),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R Z1761 u66 66),Z3044,(R Z6391 u82 82)⟩,⟨⟨Z989,Z7612,Z989,Z989⟩,(R (R (R Z2028 u71 71) u104 104) u111 111),Z3434,Z6994⟩,⟨(R (R Z1304 u73 73) u121 121),Z2313,Z4022,(R Z7141 u71 71)⟩,⟨(R Z1513 u85 85),(R u54 Z2748 54),Z4466,(R Z7404 u82 82)⟩⟩,⟨⟨⟨Z618,(R Z7533 u82 82),Z618,Z618⟩,Z1824,(R (R Z3101 u108 108) u128 128),(R Z6892 u71 71)⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z7698,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,Z2136,Z3614,(R Z7040 u71 71)⟩,⟨(R Z1354 u82 82),(R u112 (R u110 Z2375 110) 112),Z4146,Z7199⟩,⟨(R u96 Z1548 96),(R (R (R Z2813 u51 51) u53 53) u183 183),Z4618,Z7434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19231 ok19231)
