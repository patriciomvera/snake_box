import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s41592 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440941) (lf 6125057700878335901710) (lf 90117)) (node (lf 128105521160359) (lf 6715326495137909162008) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713432342661) (lf 9297933724652820332584) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621361844068098088) (lf 725157614727577612) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 918828891648401540) (lf 3514795) (lf 9003056027753991962650) (lf 918828891648401540)) (node (lf 11879653521) (lf 7896044216647034552344) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 9371756731943835041836) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576213) (lf 1107974029354909722) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087250788484) (lf 837748699420712976) (lf 9076897060438632464434) (lf 954862087250788484)) (node (lf 1107989974287311026) (lf 6862972507520915324956) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804653068499) (lf 9150485880549023481910) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702429936701104218) (lf 1157562557281550418) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 122608365592731) (lf 7526956208386795044880) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980091067) (lf 8855220868584682405918) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 9150566957436944203852) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 1044950569250865160) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3424567) (lf 7748434229762512535566) (lf 1155205)) (node (lf 3288703013) (lf 6862945483724127797272) (lf 3288703013) (lf 3288703013)) (node (lf 13826064518) (lf 7379517376979811090472) (lf 13826064518) (lf 13826064518)) (node (lf 1117024664621220008) (lf 1157540562351046668) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113809185431687) (lf 3309933) (lf 9002812838871671652388) (lf 113809185431687)) (node (lf 1089971177462849682) (lf 7822347312344609701912) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728595) (lf 9371873825534146887724) (lf 1728595) (lf 1728595)) (node (lf 9298262528114529304756) (lf 1044925284308811812) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 50029859676187) (lf 1134992876326117404) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639145) (lf 9150422815860589019164) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 9150666024534118629430) (lf 16711885015) (lf 16711885015)) (node (lf 8389615709) (lf 1098955282677071880) (lf 8389615709) (lf 8389615709))) (node (node (lf 319523) (lf 7600770206279531741200) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 8043600158137004769310) (lf 8523341871) (lf 8523341871)) (node (lf 14967070927) (lf 9372081013107238862932) (lf 14967070927) (lf 14967070927)) (node (lf 3375377) (lf 8559928838321111941132) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926016521) (lf 3195205) (lf 9076897040647423164430) (lf 40134926016521)) (node (lf 1360121175547961358) (lf 9371720692151699734552) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 6107553869) (lf 9297996775047603634216) (lf 6107553869) (lf 6107553869)) (node (lf 139654084542638) (lf 1157516373229092878) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 9224480012531250675748) (lf 82209907429036952849055752)) (node (lf 134702591025331) (lf 6198817663272125448220) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610195) (lf 7527172397661583638574) (lf 64327403610195) (lf 64327403610195)) (node (lf 135805995245751) (lf 1044926383820439590) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120409073885339) (lf 1135001672419213347) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751533025091634) (lf 8043744272225569259548) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6107586587) (lf 8855392020763685584954) (lf 6107586587) (lf 6107586587)) (node (lf 14093889002893577273406) (lf 882790193923571720) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1026915284316102788) (lf 7896026197850478526480) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1056831) (lf 7600959365160463040542) (lf 1056831) (lf 1056831)) (node (lf 106390194915959185433296928) (lf 88520216551438) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522841) (lf 8560027917512914272268) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42333143965709) (lf 3195219) (lf 9224119719063502241818) (lf 42333143965709)) (node (lf 3288719405) (lf 7896017195049270280216) (lf 3288719405) (lf 3288719405)) (node (lf 120960239378628) (lf 9150512894450206359592) (lf 120960239378628) (lf 120960239378628)) (node (lf 16577880275) (lf 738678859909857306) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295441555) (lf 3506557) (lf 9003056034351061729318) (lf 14295441555)) (node (lf 34638307680295) (lf 6346436651858344083484) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368581) (lf 8043681235024925491252) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955257345633878072) (lf 1107983375673507890) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361549) (lf 1080977167783411747) (lf 10537361549) (lf 10537361549)) (node (lf 16845856923) (lf 7600815249972386922526) (lf 16845856923) (lf 16845856923)) (node (lf 1810525) (lf 9150548940839411433544) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 945847186716147720) (lf 2105585) (lf 2105585))) (node (node (lf 100066833784966) (lf 9372080975723843518480) (lf 100066833784966) (lf 100066833784966)) (node (lf 1515681) (lf 9371900839435329765406) (lf 1515681) (lf 1515681)) (node (lf 2900002) (lf 91270269943816) (lf 2900002) (lf 2900002)) (node (lf 3227941) (lf 9224173754562449391628) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 8560027918612425900046) (lf 1106053)) (node (lf 8560118009301034123428) (lf 7600770210677578252312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111747289221) (lf 7600842277067709333544) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789388489) (lf 1157509776025010188) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3228003) (lf 9224470999834437779482) (lf 1171471)) (node (lf 32439284441139) (lf 7822320290746845429784) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 7527109346167288709164) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 747687700647411745) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838725145) (lf 963849490866135056) (lf 9002956971651933814852) (lf 5838725145)) (node (lf 1515577) (lf 9297969746852769595420) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9150503894947532996662) (lf 1777753) (lf 1777753)) (node (lf 140204713140467) (lf 1157562558757945448) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8191210140627843104910) (lf 6715317483540607893520) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12684992669) (lf 6862999530218191224862) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 9298239989218691383372) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 1099005860212703240) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3473723) (lf 9224173755661961019406) (lf 1613957)) (node (lf 11879686285) (lf 7822176175558769311768) (lf 11879686285) (lf 11879686285)) (node (lf 57729259970569) (lf 8043600163634562908200) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389238829) (lf 1157559254048997388) (lf 8389238829) (lf 8389238829))) (node (node (lf 927828394321764486) (lf 3457393) (lf 9002893903664964468772) (lf 927828394321764486)) (node (lf 31339638579237) (lf 9298086838244058185752) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823505580115) (lf 8855419034664868462636) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 1157560355171254308) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50029859659787) (lf 963857187447529502) (lf 50029859659787) (lf 50029859659787)) (node (lf 12416622745) (lf 7896107269240841109532) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 9372080996614564446262) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 738668406630367240) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29139809902597) (lf 9150296708473952649232) (lf 29139809902597) (lf 29139809902597)) (node (lf 12819325087) (lf 9371765731446508404766) (lf 12819325087) (lf 12819325087)) (node (lf 17114587351) (lf 9372026971011221946454) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 6051225687487578062860) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205152083657170948) (lf 3342661) (lf 7231862351899992031258) (lf 9740205152083657170948)) (node (lf 11879702671) (lf 7379481339386699038744) (lf 11879702671) (lf 11879702671)) (node (lf 181424653697034) (lf 7896107275837910876200) (lf 181424653697034) (lf 181424653697034)) (node (lf 7584161841) (lf 1157532865903755278) (lf 7584161841) (lf 7584161841))) (node (node (lf 936836693155233932) (lf 3539321) (lf 9002812839971183280166) (lf 936836693155233932)) (node (lf 12148170917) (lf 6715326497336932417564) (lf 12148170917) (lf 12148170917)) (node (lf 12544308438262711230546) (lf 8043681231726390607918) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1117028513516011702) (lf 1157560355305472038) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 837756402579759250) (lf 981884780365135907) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916399648923) (lf 9298140883638609985564) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139091) (lf 9150566947541339553850) (lf 138003542139091) (lf 138003542139091)) (node (lf 17114816703) (lf 1107970178647539720) (lf 17114816703) (lf 17114816703))) (node (node (lf 10846928735012546469922) (lf 8043618164838932889616) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 466993) (lf 9150485867354883948574) (lf 466993) (lf 466993)) (node (lf 2105567) (lf 141302814277665) (lf 2105567) (lf 2105567)) (node (lf 3277083) (lf 6567788564747913576460) (lf 3277083) (lf 3277083)))) (node (node (node (lf 81000833945388945089052676) (lf 3342675) (lf 9002812833374113513498) (lf 81000833945388945089052676)) (node (lf 3288702993) (lf 7527091320773662916632) (lf 3288702993) (lf 3288702993)) (node (lf 120960037978252) (lf 9150548923247225389096) (lf 120960037978252) (lf 120960037978252)) (node (lf 16309182643) (lf 1157516374034399258) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147990681) (lf 3408255) (lf 9224471006431507546150) (lf 12147990681)) (node (lf 7986405427) (lf 6862945485923151052828) (lf 7986405427) (lf 7986405427)) (node (lf 9003002018649834406084) (lf 9298086853637220974644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456473) (lf 945863684692525124) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14832345229) (lf 1135024762163740707) (lf 14832345229) (lf 14832345229)) (node (lf 4094124077) (lf 9150341752166807830558) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 9372026963314640552008) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 1125991174495322120) (lf 3219847) (lf 3219847))) (node (node (lf 22542605918217) (lf 6715317487938654404632) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105505) (lf 8855419026968287068190) (lf 2105505) (lf 2105505)) (node (lf 15638241477) (lf 107762944606216) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 9076680866765797359628) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1089541) (lf 3162419) (lf 6567788565847425204238) (lf 1089541)) (node (lf 1044936280432255140) (lf 8855148807692109463576) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1026932878649892996) (lf 7379508369780556333096) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803273) (lf 1157515273583230988) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43433863553039) (lf 3178857) (lf 7748380198661611896868) (lf 43433863553039)) (node (lf 1378133375436873762) (lf 9150485864056349065240) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16174948559) (lf 7896107278036934131756) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461525) (lf 801730904430362660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 152837887868952) (lf 1134986279256350736) (lf 9076843027138708570180) (lf 152837887868952)) (node (lf 8120639543) (lf 7896026204447548293148) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 9371900852629469298742) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663513306) (lf 639588113840177160) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 270365) (lf 9371648630159615164432) (lf 270365) (lf 270365)) (node (lf 4228341815) (lf 7896017198347805163550) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 9372081008709192351820) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 1126034055449444360) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3375425) (lf 9076680867865308987406) (lf 1368199)) (node (lf 103915460010125) (lf 9150341748868272947224) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754527527676485861384) (lf 9371765736944066543656) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 200119438377004) (lf 1157562552583929868) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 1187857) (lf 3178869) (lf 9002956954059747770404) (lf 1187857)) (node (lf 64324987412517) (lf 9150548914451132366872) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605361361107) (lf 9298239971626505338924) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684415537923153974) (lf 801731996492808225) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10404368998033204142090) (lf 918826688060915747) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16711622809) (lf 8043699236229295472668) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 9150485882748046737466) (lf 1794139) (lf 1794139)) (node (lf 1153060609606779068) (lf 945833992576417800) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10773132750418740527108) (lf 7527028265980833103888) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325175) (lf 7822257243650597011486) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 9298239996915272777818) (lf 17114587295) (lf 17114587295)) (node (lf 3227927) (lf 7748326142271943819276) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1812062219) (lf 3195211) (lf 9076536759274302636058) (lf 1812062219)) (node (lf 11745419407) (lf 7895990173451506008088) (lf 11745419407) (lf 11745419407)) (node (lf 663629) (lf 9371846801737359360040) (lf 663629) (lf 663629)) (node (lf 16175145137) (lf 1157552657113350158) (lf 16175145137) (lf 16175145137))) (node (node (lf 1269907) (lf 3244411) (lf 8560172046994641551398) (lf 1269907)) (node (lf 134702591025317) (lf 7600770212876601507868) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368595) (lf 9372080992216517935150) (lf 14564368595) (lf 14564368595)) (node (lf 66528440393833) (lf 1157562554328760358) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 981886983952621714) (lf 981894675969933347) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325107) (lf 9372080982320913285148) (lf 12819325107) (lf 12819325107)) (node (lf 138003676356763) (lf 9372026955618059157562) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105473) (lf 882795691481792520) (lf 2105473) (lf 2105473))) (node (node (lf 1324087980348203042) (lf 8043699229632225706000) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1564849) (lf 7896125284738862252062) (lf 1564849) (lf 1564849)) (node (lf 2105565) (lf 137449759055994) (lf 2105565) (lf 2105565)) (node (lf 3391773) (lf 9002758782482003574796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 95118293082253) (lf 3359063) (lf 8560172040397571784730) (lf 95118293082253)) (node (lf 7583703057) (lf 8043600154838469885976) (lf 7583703057) (lf 7583703057)) (node (lf 6375989263) (lf 9298140890235679752232) (lf 6375989263) (lf 6375989263)) (node (lf 68727597867061) (lf 1157532866709061658) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295670937) (lf 3539327) (lf 9002893911361545863218) (lf 14295670937)) (node (lf 93696104730989123407855654) (lf 8043537106642709839900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907539) (lf 9372080995515052818484) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302812229816) (lf 1157559257807093828) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228112411) (lf 1135026961187029027) (lf 4228112411) (lf 4228112411)) (node (lf 4094074909) (lf 7379472335485979164702) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 7896161338824648720460) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 1098976173398310920) (lf 3285391) (lf 3285391))) (node (node (lf 57727112241161) (lf 7600761203478323494936) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412128261) (lf 9150666011339979096094) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 127554154201096) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 6051225688587089690638) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 2483134469) (lf 3309875) (lf 9002758783581515202574) (lf 2483134469)) (node (lf 1425580) (lf 6346436649659320827928) (lf 1425580) (lf 1425580)) (node (lf 13893181575) (lf 8043591156435308150824) (lf 13893181575) (lf 13893181575)) (node (lf 1117024664621449416) (lf 882782497342234636) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9961593105863934074890) (lf 3178861) (lf 9224119724561060380708) (lf 9961593105863934074890)) (node (lf 133602945163411) (lf 8043699234030272217112) (lf 133602945163411) (lf 133602945163411)) (node (lf 14027432081) (lf 8043699245025388494892) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513108) (lf 882795697723179044) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330573028833030774792) (lf 981868287690563608) (lf 9076843034835289964626) (lf 10330573028833030774792)) (node (lf 3825541145) (lf 7600896313666168111132) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 9371909859828724056118) (lf 5973286937) (lf 5973286937)) (node (lf 1144052310303523002) (lf 801717702841434120) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1319069) (lf 6715326490739862650896) (lf 1319069) (lf 1319069)) (node (lf 4228309039) (lf 7379517371482252951582) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 9298140914424935563348) (lf 8523604047) (lf 8523604047)) (node (lf 3326221) (lf 6124958620587021942796) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541666164741) (lf 3506497) (lf 9076743918260092289038) (lf 22541666164741)) (node (lf 34637770711055) (lf 7379472332187444281368) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638077641) (lf 7896044225443127574568) (lf 15638077641) (lf 15638077641)) (node (lf 17114456239) (lf 738668412871671822) (lf 17114456239) (lf 17114456239))) (node (node (lf 26939175854089) (lf 3277175) (lf 9076843009546522525732) (lf 26939175854089)) (node (lf 11363716797751741530148) (lf 9371927857734559154200) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1089988771796639890) (lf 7379508373079091216430) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204444672215) (lf 882796797234806822) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 102815008792731) (lf 918828887084204067) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624193450035) (lf 9371864809538799108124) (lf 67624193450035) (lf 67624193450035)) (node (lf 6376087635) (lf 9298077849736501100602) (lf 6376087635) (lf 6376087635)) (node (lf 69827243728959) (lf 1125977980355592200) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 125906229469349) (lf 7527082309176361648144) (lf 125906229469349) (lf 125906229469349)) (node (lf 9371806279240076607646) (lf 9150422816960100646942) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056863) (lf 9298276037806919712880) (lf 1056863) (lf 1056863)) (node (lf 3408153) (lf 6125057699778824273932) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42332338626571) (lf 3342667) (lf 7748380193164053757978) (lf 42332338626571)) (node (lf 1433743) (lf 9371729699350954491928) (lf 1433743) (lf 1433743)) (node (lf 630797) (lf 9298077839840896450600) (lf 630797) (lf 630797)) (node (lf 16846332147) (lf 1157560353694859278) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 3391869) (lf 8560235097389424853030) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 8855148809891132719132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 8043618184630142189620) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950943320) (lf 1157540564901183538) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10478164982626875817996) (lf 1117004865827602467) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16845889723) (lf 6715371534432717832222) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029675162) (lf 8855365006862502707272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 1107975676205760520) (lf 1056881) (lf 1056881))) (node (node (lf 100617059360903) (lf 9371909838938003128336) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548465) (lf 8855364983772758523934) (lf 1548465) (lf 1548465)) (node (lf 1777825) (lf 88520215609352) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 7748434228663000907788) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112711552835717) (lf 3408225) (lf 8560235090792355086362) (lf 112711552835717)) (node (lf 16174686383) (lf 9371765728147973521432) (lf 16174686383) (lf 16174686383)) (node (lf 1695887) (lf 9298275998224501112872) (lf 1695887) (lf 1695887)) (node (lf 1675407239156768820) (lf 1044923634571608090) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14295670917) (lf 756683904920084496) (lf 9002956961756329164850) (lf 14295670917)) (node (lf 135801968418983) (lf 7527046286976412385308) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856315822162) (lf 7822320307239519846454) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827377979483) (lf 1157552661676752978) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6375596047) (lf 1144052852273938467) (lf 6375596047) (lf 6375596047)) (node (lf 8389107741) (lf 6862972508620426952734) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 9371900864724097204300) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 1044942872669356040) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678565896) (lf 6198817661073102192664) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1459212463588810756) (lf 9372080983420424912926) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 66528037642281) (lf 135250735710216) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506473) (lf 7748326143371455447054) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 6567779558648170446862) (lf 286725)) (node (lf 128104984289445) (lf 6862900447727854010392) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377215173) (lf 6641611585233067819048) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621357445551554600) (lf 1157503178955145228) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 918828892453732493) (lf 3539297) (lf 9076843004048964386842) (lf 918828892453732493)) (node (lf 16174686377) (lf 8043618169236979400728) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 9150404810258172526636) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 1157560354500165658) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087519223940) (lf 900799095143424016) (lf 9224471013028577312818) (lf 954862087519223940)) (node (lf 1107986675685277862) (lf 8043564128240474112028) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16577650899) (lf 9371846809433940754486) (lf 16577650899) (lf 16577650899)) (node (lf 1702429936701104186) (lf 1157559260223012968) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 855771900802187406) (lf 7895891089861657165840) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12685058221) (lf 9150368773764572102686) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 9298140910026889052236) (lf 14832803997) (lf 14832803997)) (node (lf 3522821) (lf 1098993765584617480) (lf 3522821) (lf 3522821)))) (node (node (node (lf 11074117765) (lf 3473719) (lf 8560090969007209201678) (lf 11074117765)) (node (lf 3020201997) (lf 7379454317788934766616) (lf 3020201997) (lf 3020201997)) (node (lf 14362935430) (lf 7600878305864728363048) (lf 14362935430) (lf 14362935430)) (node (lf 8389533773) (lf 1044923633632083980) (lf 8389533773) (lf 8389533773))) (node (node (lf 113811198713999) (lf 3342701) (lf 9076599815166644076580) (lf 113811198713999)) (node (lf 1089973376486105234) (lf 7896134288639582126104) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 50033618231379) (lf 8043735273822407524396) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040562678857908) (lf 1157552658589745188) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437539397643) (lf 1144000075715076124) (lf 32437539397643) (lf 32437539397643)) (node (lf 12416639129) (lf 9297996768450533867548) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 9372026953419035902006) (lf 14564384921) (lf 14564384921)) (node (lf 8389615677) (lf 1107962482066030600) (lf 8389615677) (lf 8389615677))) (node (node (lf 417827) (lf 7895918111459421437968) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 8855256897381701435422) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 8855419057754612645974) (lf 17114587355) (lf 17114587355)) (node (lf 3408145) (lf 9002650696090946486284) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 9224470993237368012814) (lf 40134926082057)) (node (lf 11142112670088899641358) (lf 6641611576436974796824) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6107537419) (lf 9371783751342576058408) (lf 6107537419) (lf 6107537419)) (node (lf 17047339182) (lf 801729253887852558) (lf 17047339182) (lf 17047339182))) (node (node (lf 97316511015053) (lf 3449251) (lf 7231925408891845099558) (lf 97316511015053)) (node (lf 103915996995749) (lf 6346391615862070296604) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327672045651) (lf 7600959373956556062766) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204310192311) (lf 1157552658723962918) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102815008776339) (lf 981880382318559267) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 8855401011470265925660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694811) (lf 8043744288718243676218) (lf 67626072694811) (lf 67626072694811)) (node (lf 14093889002893308837950) (lf 945840589646282760) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1026919682362613892) (lf 9297978747454954586128) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 499769) (lf 7822320294045380313118) (lf 499769) (lf 499769)) (node (lf 1827037) (lf 88521021857818) (lf 1827037) (lf 1827037)) (node (lf 3162395) (lf 9002749775282748817420) (lf 3162395) (lf 3162395)))) (node (node (node (lf 42334217707533) (lf 3227987) (lf 7231925402294775332890) (lf 42334217707533)) (node (lf 3288719401) (lf 9297969744653746339864) (lf 3288719401) (lf 3288719401)) (node (lf 990906280989720716) (lf 7896161319033439420456) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577880243) (lf 738675009941438490) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147990675) (lf 3539325) (lf 9076843010646034153510) (lf 12147990675)) (node (lf 4228309043) (lf 6420223628153316507676) (lf 4228309043) (lf 4228309043)) (node (lf 134705007206597) (lf 7822338320538517733428) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554793) (lf 1157560356110778418) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12684861595) (lf 1117005965339246627) (lf 12684861595) (lf 12684861595)) (node (lf 9224227824150620029082) (lf 7822176178857304195102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869909) (lf 8855419050058031251528) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 1044926379994693640) (lf 3162371) (lf 3162371))) (node (node (lf 100067236438150) (lf 5829873772398985314328) (lf 100067236438150) (lf 100067236438150)) (node (lf 2105529) (lf 8043744273325080887326) (lf 2105529) (lf 2105529)) (node (lf 1990885) (lf 141298384551944) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 7748515293456293724172) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 9002749776382260445198) (lf 1204357)) (node (lf 1044931881915957412) (lf 7822131139562495524888) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 125907840311429) (lf 7895990182247599030312) (lf 125907840311429) (lf 125907840311429)) (node (lf 132506789388457) (lf 738667307118895116) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 17043571204107) (lf 3260771) (lf 9224480007033692536858) (lf 17043571204107)) (node (lf 11289668611578937106466) (lf 7896107267041817853976) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7583965201) (lf 8043618180232095678508) (lf 7583965201) (lf 7583965201)) (node (lf 136905641205973) (lf 747687708901818404) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5838921753) (lf 981863889644052496) (lf 9076743947946906239044) (lf 5838921753)) (node (lf 3825655861) (lf 6863008536317934354460) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 9298077847537477845046) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 1157560360539963508) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 999903581619609742) (lf 6862891436130552741904) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 16980091053) (lf 7379508364282998194206) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 9372026965513663807564) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 1108013059601661960) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 7748515294555805351950) (lf 13221798021)) (node (lf 12684992677) (lf 7895963151853741735960) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874249) (lf 8855256902879259574312) (lf 57729796874249) (lf 57729796874249)) (node (lf 200119438671948) (lf 1107974028415385612) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 927837190414786694) (lf 3482023) (lf 9076680879959936892964) (lf 927837190414786694)) (node (lf 64325255864371) (lf 9371873814539030609944) (lf 64325255864371) (lf 64325255864371)) (node (lf 185823505596499) (lf 9298140892434703007788) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 1125990074983677985) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738740763) (lf 981871586225446942) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 8043681221830785957916) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 7822320309438543102010) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606975708) (lf 747675606019325960) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10773132750418941878306) (lf 9297870661063897497616) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 17114325179) (lf 7379535385880762466334) (lf 17114325179) (lf 17114325179)) (node (lf 14967038111) (lf 9298276023513268551766) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 6125012663782550487052) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006739467) (lf 3457353) (lf 7748371185964799000602) (lf 1006739467)) (node (lf 1450159) (lf 7527055291976643887128) (lf 1450159) (lf 1450159)) (node (lf 181425459003402) (lf 8043681228427855724584) (lf 181425459003402) (lf 181425459003402)) (node (lf 7583965233) (lf 945844441963970574) (lf 7583965233) (lf 7583965233))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 9076599816266155704358) (lf 7674638256168252850316)) (node (lf 134702322573477) (lf 6862900449926877265948) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879364) (lf 9150485876150976970798) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1144050661371592886) (lf 1125991174495322145) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 981871590655615122) (lf 963872580610506787) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001394393267) (lf 9371927859933582409756) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439131) (lf 9298140900131284402234) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114783967) (lf 1125984577425457160) (lf 17114783967) (lf 17114783967))) (node (node (lf 10846928735012546469922) (lf 7527172381168909221904) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 96718788214909369626001440) (lf 9298059819944828796958) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826977) (lf 141303619682337) (lf 1826977) (lf 1826977)) (node (lf 3293467) (lf 7231871351402665394188) (lf 3293467) (lf 3293467)))) (node (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 9076599809669085937690) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 7600878297068635340824) (lf 7583703085) (lf 7583703085)) (node (lf 990906280989720716) (lf 9298122875837170237480) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9224480056519836713138) (lf 801729254693158938) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295474329) (lf 3441023) (lf 9224480013630762303526) (lf 14295474329)) (node (lf 4228309031) (lf 7379454319987958022172) (lf 4228309031) (lf 4228309031)) (node (lf 1761367) (lf 8855419039062914973748) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 1157540566109143108) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8117414157133615939724) (lf 1144031961552699427) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094124061) (lf 9297915704756752678942) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 9298276015816687157320) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 882803388063301640) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241189) (lf 6862891440528599253016) (lf 57727112241189) (lf 57727112241189)) (node (lf 9445588753034933305504) (lf 9150566932148176764958) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15638241445) (lf 141300398063624) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 9224254819355742208012) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 872488965) (lf 3195187) (lf 7231871352502177021966) (lf 872488965)) (node (lf 12550791341) (lf 9150296712871999160344) (lf 12550791341) (lf 12550791341)) (node (lf 1026937276696404100) (lf 7600869298665473605672) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136905372803241) (lf 747686058225090572) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 25840603750411) (lf 3211625) (lf 8560036937906308562980) (lf 25840603750411)) (node (lf 102816619602099) (lf 9298059816646293913624) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448465) (lf 9150485875051465343020) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461493) (lf 801730902282879012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 152837888065560) (lf 900803493189935128) (lf 9076897070334237114436) (lf 152837888065560)) (node (lf 3825639465) (lf 8043600157037493141532) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 8043744286519220420662) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513274) (lf 693631310173929480) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 270361) (lf 6198817656675055681552) (lf 270361) (lf 270361)) (node (lf 4228341807) (lf 8043591150937750011934) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 9150666037728258162766) (lf 6376087583) (lf 6376087583)) (node (lf 3195149) (lf 1126035154961088520) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13745036271621) (lf 3408193) (lf 9224254820455253835790) (lf 13745036271621)) (node (lf 846773498580074636) (lf 9297915701458217795608) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399365) (lf 7379535391378320605224) (lf 14027399365) (lf 14027399365)) (node (lf 17114734799) (lf 725164211931660302) (lf 17114734799) (lf 17114734799))) (node (node (lf 9346855575561) (lf 3277173) (lf 9076743930354720194596) (lf 9346855575561)) (node (lf 11363464596172608782372) (lf 9371909843336049639448) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 133605361377491) (lf 9372026947921477763116) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684412239320891446) (lf 801732003941990438) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10404369013426366930954) (lf 927833887449874467) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1531963) (lf 8855355975473992138780) (lf 1531963) (lf 1531963)) (node (lf 6241869907) (lf 9298059835337991585850) (lf 6241869907) (lf 6241869907)) (node (lf 1153060609204125884) (lf 1044913185854963720) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 99517413531813) (lf 7895963147455695224848) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 7896044219945569435678) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 9298276025712291807322) (lf 778333) (lf 778333)) (node (lf 3277079) (lf 8559982881516640485388) (lf 3277079) (lf 3277079)))) (node (node (node (lf 122891) (lf 3244363) (lf 9224110711864247484442) (lf 122891)) (node (lf 1433767) (lf 8043564126041450856472) (lf 1433767) (lf 1433767)) (node (lf 630853) (lf 7896125290236420390952) (lf 630853) (lf 630853)) (node (lf 16174948529) (lf 1098966829294845966) (lf 16174948529) (lf 16174948529))) (node (node (lf 1466515) (lf 3277179) (lf 9002893904764476096550) (lf 1466515)) (node (lf 16443187381) (lf 7822131141761518780444) (lf 16443187381) (lf 16443187381)) (node (lf 121510330785989) (lf 7379517383576880857140) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440393817) (lf 882803394304573490) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1286173) (lf 927853678659469347) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 6346436652957855711262) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003407855771) (lf 9298276008120105762874) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056895) (lf 945846087204503560) (lf 1056895) (lf 1056895))) (node (node (lf 100617059377319) (lf 9150503874056812068880) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564833) (lf 8043699237328807100446) (lf 1564833) (lf 1564833)) (node (lf 1810593) (lf 76968028635144) (lf 1810593) (lf 1810593)) (node (lf 3440925) (lf 9076545758776975998988) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112710479126669) (lf 3359067) (lf 9002893898167406329882) (lf 112710479126669)) (node (lf 11879702701) (lf 8855256894083166552088) (lf 11879702701) (lf 11879702701)) (node (lf 1504253957957607438) (lf 9371927866530652176424) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 66528305913909) (lf 945844442769276954) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147990661) (lf 684626310546522128) (lf 9076680887656518287410) (lf 12147990661)) (node (lf 101717107957927) (lf 9150341751067296202780) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054867) (lf 7379535399074901999670) (lf 6376054867) (lf 6376054867)) (node (lf 9445854497302006923448) (lf 1157560357318737988) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6375596059) (lf 1144034160575987747) (lf 6375596059) (lf 6375596059)) (node (lf 8389107765) (lf 7527046288075924013086) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 8043735291414593568844) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 1107983372787269640) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 7895909108658213191704) (lf 57727112224777) (lf 57727112224777)) (node (lf 1459212463857270853) (lf 9298239963929923944478) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1099005867796758692) (lf 141302814277640) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3326247) (lf 6125012664882062114830) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 4630618117) (lf 3326259) (lf 9076545759876487626766) (lf 4630618117)) (node (lf 1523884) (lf 6420223625954293252120) (lf 1523884) (lf 1523884)) (node (lf 14430052487) (lf 8855247895680004816936) (lf 14430052487) (lf 14430052487)) (node (lf 1117024664621449384) (lf 882794047046451212) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9961593105864873598986) (lf 3195245) (lf 7231925407792333471780) (lf 9961593105864873598986)) (node (lf 133603213598867) (lf 9150503878454858579992) (lf 133603213598867) (lf 133603213598867)) (node (lf 16174948553) (lf 9150503889449974857772) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513076) (lf 882795695575695396) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118759605141657) (lf 774704900767768604) (lf 9224480037820018114642) (lf 118759605141657)) (node (lf 8120639529) (lf 7822257242551085383708) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 8855419040162426601526) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 882782497342062600) (lf 2072701) (lf 2072701))) (node (node (lf 1319065) (lf 6862900443329807499280) (lf 1319065) (lf 1319065)) (node (lf 4228309023) (lf 7527091324072197799966) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 9371927890719907987540) (lf 6375989279) (lf 6375989279)) (node (lf 3162383) (lf 6567680478356856487948) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40133852209157) (lf 3522881) (lf 9003056021156922195982) (lf 40133852209157)) (node (lf 11142112670088899641358) (lf 7527046284777389129752) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15638143177) (lf 8043618178033072422952) (lf 15638143177) (lf 15638143177)) (node (lf 17047617742) (lf 1157515273717448718) (lf 17047617742) (lf 17047617742))) (node (node (lf 44531361898505) (lf 3309943) (lf 9224416962136467374116) (lf 44531361898505)) (node (lf 11363716799950966136868) (lf 9372026936926361485336) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970819895442) (lf 8043618181331607306286) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672183) (lf 1157532867514368038) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120407194837147) (lf 927836086473162787) (lf 120407194837147) (lf 120407194837147)) (node (lf 67624193450011) (lf 8043708243428550230044) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195859) (lf 9371864826031473524794) (lf 67626341195859) (lf 67626341195859)) (node (lf 14093889002893577470046) (lf 738675003700232200) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 125906229502117) (lf 9297969740255699828752) (lf 125906229502117) (lf 125906229502117)) (node (lf 516157) (lf 9297996769550045495326) (lf 516157) (lf 516157)) (node (lf 761945) (lf 9372063014101892137072) (lf 761945) (lf 761945)) (node (lf 3424537) (lf 6567779557548658819084) (lf 3424537) (lf 3424537)))) (node (node (node (lf 15944059559941) (lf 3359055) (lf 8560036932408750424090) (lf 15944059559941)) (node (lf 12819226791) (lf 6715425574329711493144) (lf 12819226791) (lf 12819226791)) (node (lf 5167947789) (lf 9371864816135868874792) (lf 5167947789) (lf 5167947789)) (node (lf 16443662547) (lf 1125988427059118094) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 3416479) (lf 9002956955159259398182) (lf 14161436819)) (node (lf 1499191) (lf 9150296715071022415900) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 9297996781644673400884) (lf 14295916741) (lf 14295916741)) (node (lf 113643749955258445950943288) (lf 1044932980890206258) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10478164998020239958042) (lf 1135019264605519907) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12550824091) (lf 6862945487022662680606) (lf 12550824091) (lf 12550824091)) (node (lf 1126021967399051418) (lf 9150512912042392404040) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 2105599) (lf 1125990074983677960) (lf 2105599) (lf 2105599))) (node (node (lf 819750800968704134) (lf 9298140877041540218896) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1548449) (lf 9150512888952648220702) (lf 1548449) (lf 1548449)) (node (lf 2105553) (lf 141296773742600) (lf 2105553) (lf 2105553)) (node (lf 3490079) (lf 8560090967907697573900) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552966797) (lf 3440993) (lf 9002956948562189631514) (lf 112711552966797)) (node (lf 11879686313) (lf 7379535382582227583000) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 9372062974519473537064) (lf 1712209) (lf 1712209)) (node (lf 1675405039931916340) (lf 1157552657918656538) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 810733705035399300) (lf 774698303698001936) (lf 9076743938051301589042) (lf 810733705035399300)) (node (lf 135802505322663) (lf 8043555121041219354652) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384979) (lf 7896107283534492270646) (lf 14564384979) (lf 14564384979)) (node (lf 69827377979451) (lf 1157559258746617938) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6375858207) (lf 5829855753602429288464) (lf 6375858207) (lf 6375858207)) (node (lf 12685107381) (lf 7379481342685233922078) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 9298122895628379537484) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 1098986069003108360) (lf 3416479) (lf 3416479))) (node (node (lf 97318121824421) (lf 6346391613663047041048) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459212463857246212) (lf 7379472340983537303592) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 62129453998121) (lf 141303753916424) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522857) (lf 8559982882616152113166) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 286731) (lf 3359023) (lf 7231862345302922264590) (lf 286731)) (node (lf 128105521160357) (lf 7379409281792660979736) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111478853765) (lf 6715398561528040243240) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361843598065704) (lf 725164211797442572) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 918828892453707908) (lf 3162467) (lf 9224416956638909235226) (lf 918828892453707908)) (node (lf 16174686353) (lf 7527172385566955733016) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 9371765739143089799212) (lf 5436448785) (lf 5436448785)) (node (lf 134706483601589) (lf 1125988427864424474) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954862087519273092) (lf 918813493921341456) (lf 9224480020227832070194) (lf 954862087519273092)) (node (lf 1107989974287311014) (lf 6862999529118679597084) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577716439) (lf 7822338321638029361206) (lf 16577716439) (lf 16577716439)) (node (lf 1702428837122097210) (lf 1157560359734657128) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 999887088878043278) (lf 9371630615761105649680) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12685058205) (lf 9297942726354516951070) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 9371927886321861476428) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 1108000964973576200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 9002812826777043746830) (lf 13221601413)) (node (lf 11068316686594672459788) (lf 7527028270378879615000) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14362984582) (lf 7822239234749645635624) (lf 14362984582) (lf 14362984582)) (node (lf 8389533741) (lf 1157552656979132428) (lf 8389533741) (lf 8389533741))) (node (node (lf 96217938911367) (lf 3285391) (lf 7748515306650433257508) (lf 96217938911367)) (node (lf 1089973376620322962) (lf 8043708241229526974488) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1522266157846528083) (lf 9371900847131911159852) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2023543) (lf 1157559255659610148) (lf 2023543) (lf 2023543))) (node (node (lf 50029725442059) (lf 819741997224189982) (lf 50029725442059) (lf 50029725442059)) (node (lf 16711622839) (lf 9371783744745506291740) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 9298276005921082507318) (lf 14564368585) (lf 14564368585)) (node (lf 8389566557) (lf 1125976880843948040) (lf 8389566557) (lf 8389566557))) (node (node (lf 1351717) (lf 8043492064049366286352) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 9150404802561591132190) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 9150666042126304673878) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 9076437672385918910476) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9740061028098951421956) (lf 3260741) (lf 6125057707475405668378) (lf 9740061028098951421956)) (node (lf 1360121175480778766) (lf 6715398552731947221016) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 181425459019852) (lf 7600959370658021179432) (lf 181425459019852) (lf 181425459019852)) (node (lf 1974385) (lf 1157522970298957838) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559501) (lf 3473785) (lf 7748434242956652068902) (lf 114910844559501)) (node (lf 12685058227) (lf 6420178592157042720796) (lf 12685058227) (lf 12685058227)) (node (lf 64327135158341) (lf 7822320302841473335342) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822294) (lf 1098969579348983846) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 120407194820755) (lf 927840484519739427) (lf 120407194820755) (lf 120407194820755)) (node (lf 11585104751533025091610) (lf 8855419025868775440412) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8255135771) (lf 8855401027962940342330) (lf 8255135771) (lf 8255135771)) (node (lf 17114816759) (lf 1044919782924828680) (lf 17114816759) (lf 17114816759))) (node (node (lf 1026919682631049348) (lf 9371765723749927010320) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 499761) (lf 7896107270340352737310) (lf 499761) (lf 499761)) (node (lf 1827033) (lf 141300398063649) (lf 1827033) (lf 1827033)) (node (lf 3195163) (lf 9076536751577721241612) (lf 3195163) (lf 3195163)))) (node (node (node (lf 42333143932933) (lf 3277139) (lf 7748434236359582302234) (lf 42333143932933)) (node (lf 3288719377) (lf 6863008534118911098904) (lf 3288719377) (lf 3288719377)) (node (lf 114362968211596) (lf 8043744278822639026216) (lf 114362968211596) (lf 114362968211596)) (node (lf 16846315731) (lf 1157515274522755098) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295474323) (lf 3359103) (lf 9224416963235979001894) (lf 14295474323)) (node (lf 3691405351) (lf 6641584557038233780252) (lf 3691405351) (lf 3691405351)) (node (lf 14832804037) (lf 8855355988668131672116) (lf 14832804037) (lf 14832804037)) (node (lf 136905775554777) (lf 1125997774183022642) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14832345243) (lf 1135020364117164067) (lf 14832345243) (lf 14832345243)) (node (lf 1548349) (lf 7895963155152276619294) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 9150566955237920948296) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 1098969576328445960) (lf 3187075) (lf 3187075))) (node (node (lf 1384489) (lf 6198808653873847435288) (lf 1384489) (lf 1384489)) (node (lf 1450145) (lf 9150548917749667250206) (lf 1450145) (lf 1450145)) (node (lf 1982692) (lf 97867339808776) (lf 1982692) (lf 1982692)) (node (lf 3309861) (lf 8560172032700990390284) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 9076536752677232869390) (lf 1204359)) (node (lf 1044936279962468516) (lf 7895918115857467949080) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1026937276964864197) (lf 9150368779262130241576) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 136904835899593) (lf 738678858970333196) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 25840603766799) (lf 3309923) (lf 6567788577942053109796) (lf 25840603766799)) (node (lf 1378131176279400482) (lf 8043681219631762702360) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027448525) (lf 9371783753541599313964) (lf 14027448525) (lf 14027448525)) (node (lf 136905641205941) (lf 747687706754334756) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838921759) (lf 1080943082922598416) (lf 9224317900536851087428) (lf 5838921759)) (node (lf 3825655849) (lf 7379517370382741323804) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 9371864823832450269238) (lf 5973401673) (lf 5973401673)) (node (lf 140204578857147) (lf 1157562559563251828) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1318945) (lf 7526974222785304559632) (lf 1318945) (lf 1318945)) (node (lf 16980091037) (lf 7527082316872943042590) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 9298276018015710412876) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 1126027458379579400) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 8560172033800502018062) (lf 11208351879)) (node (lf 11611185293) (lf 8043537104443686584344) (lf 11611185293) (lf 11611185293)) (node (lf 57730333745161) (lf 9150404808059149271080) (lf 57730333745161) (lf 57730333745161)) (node (lf 200119438671916) (lf 1157560353560641548) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 927837191354318991) (lf 3506545) (lf 9224254832549881741348) (lf 927837191354318991)) (node (lf 33538661834789) (lf 7896161310237346398232) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410953392339) (lf 9371927868729675431980) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 1125990077601628196) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738707979) (lf 1116979577059827742) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416524441) (lf 9150485866255372320796) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 7896107285733515526202) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975676) (lf 801718802353078280) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10773096719422698307588) (lf 9371657637358869921808) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12819292335) (lf 7527109338470707314718) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 9372081014206750490710) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 6567734521552385032204) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1812045835) (lf 3539273) (lf 8560027925209495666714) (lf 1812045835)) (node (lf 11879702695) (lf 7600842268271616311320) (lf 11879702695) (lf 11879702695)) (node (lf 181425459019786) (lf 9150485872852442087464) (lf 181425459019786) (lf 181425459019786)) (node (lf 13577380161131920359472) (lf 1157540562485264398) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 936845490254913678) (lf 3195259) (lf 9224173768856100552742) (lf 936845490254913678)) (node (lf 16443154611) (lf 7379409283991684235292) (lf 16443154611) (lf 16443154611)) (node (lf 12544308438262711230532) (lf 9371864819434403758126) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144050111280234678) (lf 1125991177113255974) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 981886983952629915) (lf 981886979388424227) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107355) (lf 9298239962830412316700) (lf 12685107355) (lf 12685107355)) (node (lf 138003676356819) (lf 9371927876426256826426) (lf 138003676356819) (lf 138003676356819)) (node (lf 17114783935) (lf 747687700647411720) (lf 17114783935) (lf 17114783935))) (node (node (lf 1324083581899038754) (lf 9150485859658302554128) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1564861) (lf 9371846796239801221150) (lf 1564861) (lf 1564861)) (node (lf 1810649) (lf 141303753916449) (lf 1810649) (lf 1810649)) (node (lf 3326235) (lf 7748380185467472363532) (lf 3326235) (lf 3326235)))) (node (node (node (lf 81000834017453136196747268) (lf 3424597) (lf 9224173762259030786074) (lf 81000834017453136196747268)) (node (lf 3288670225) (lf 7822239225953552613400) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 8855419032465845207080) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1157522971104264218) (lf 2007157) (lf 2007157))) (node (node (lf 12147957893) (lf 3473791) (lf 7748515314347014651954) (lf 12147957893)) (node (lf 7986470967) (lf 7600815248872875294748) (lf 7986470967) (lf 7986470967)) (node (lf 5973401683) (lf 9298140896832749518900) (lf 5973401683) (lf 5973401683)) (node (lf 9445854497302812360920) (lf 1044942876494856260) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302559) (lf 1080983764853276707) (lf 1302559) (lf 1302559)) (node (lf 8389107771) (lf 6715389548831227346974) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 9372062992111659581512) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 945853783786012680) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663433) (lf 7379400274593406222360) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 9298140884738121613342) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 115459526115336) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 9224317869750525509644) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 2483101701) (lf 3227955) (lf 7748380186566983991310) (lf 2483101701)) (node (lf 12483674284) (lf 9297870665461944008728) (lf 12483674284) (lf 12483674284)) (node (lf 1026937276964839556) (lf 7822230227550390878248) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132506789159081) (lf 801729253753634828) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961448981879765196810) (lf 3309929) (lf 9002758795676143108132) (lf 9961448981879765196810)) (node (lf 133603213615283) (lf 9371846792941266337816) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027432137) (lf 9371846803936382615596) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 1157522971775352868) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 152837888065566) (lf 918817891967852568) (lf 9224480030123436720196) (lf 152837888065566)) (node (lf 3825639449) (lf 9371765730346996776988) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 9150548930943806783542) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663316666) (lf 738667307118723080) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270353) (lf 6346391609265000529936) (lf 270353) (lf 270353)) (node (lf 4228341791) (lf 9297969747952281223198) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 9372026966613175435342) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 5682236762817187397644) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541129293829) (lf 3440961) (lf 8560235084195285319694) (lf 22541129293829)) (node (lf 1433647) (lf 9371702677753190219800) (lf 1433647) (lf 1433647)) (node (lf 14564270277) (lf 7600896320263237877800) (lf 14564270277) (lf 14564270277)) (node (lf 17114734767) (lf 738668406630522894) (lf 17114734767) (lf 17114734767))) (node (node (lf 26939175854093) (lf 3211639) (lf 9224317882944665042980) (lf 26939175854093)) (node (lf 93091568025198314593337380) (lf 8855419023669752184856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089990970954121427) (lf 9298276000423524368428) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1684415537855774774) (lf 801732001794506790) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10404369013426501148682) (lf 981877083783626787) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 67624059232283) (lf 9150503880653881835548) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398278171) (lf 8043699252721969889338) (lf 51133398278171) (lf 51133398278171)) (node (lf 2089087) (lf 1098956382188716040) (lf 2089087) (lf 2089087))) (node (node (lf 95119098552453) (lf 8043555114444149587984) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 8043618172535514284062) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 9372063002007264231514) (lf 778329) (lf 778329)) (node (lf 3293463) (lf 9002704739286475030540) (lf 3293463) (lf 3293463)))) (node (node (node (lf 221195) (lf 3260747) (lf 6567788572444494970906) (lf 221195)) (node (lf 12819226767) (lf 9150368770466037219352) (lf 12819226767) (lf 12819226767)) (node (lf 5167947789) (lf 8855355982071061905448) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011328954544) (lf 1157559254183215118) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1728659) (lf 3309947) (lf 9076680881059448520742) (lf 1728659)) (node (lf 12685058213) (lf 7895918118056491204636) (lf 12685058213) (lf 12685058213)) (node (lf 134705007206611) (lf 7896026217641687826484) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393785) (lf 1157532868319674418) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51129237069837) (lf 981896874993221667) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001528610995) (lf 6420223629252828135454) (lf 138001528610995) (lf 138001528610995)) (node (lf 1126021967399051474) (lf 9372062984415078187066) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056893) (lf 1044925280483049480) (lf 1056893) (lf 1056893))) (node (node (lf 96218610196615) (lf 9298077826646756917264) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105535) (lf 9371864810638310735902) (lf 2105535) (lf 2105535)) (node (lf 1777873) (lf 88520081375240) (lf 1777873) (lf 1777873)) (node (lf 3473693) (lf 9224119711366920847372) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112711552868493) (lf 3318163) (lf 9076680874462378754074) (lf 112711552868493)) (node (lf 11879702697) (lf 9150404799263056248856) (lf 11879702697) (lf 11879702697)) (node (lf 1712335) (lf 9298239969427482083368) (lf 1712335) (lf 1712335)) (node (lf 68727329169461) (lf 945840592800858138) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295474309) (lf 702640709056036880) (lf 9224254840246463135794) (lf 14295474309)) (node (lf 135802102669491) (lf 9297915703657241051164) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667603) (lf 8043618185729653817398) (lf 7986667603) (lf 7986667603)) (node (lf 9445854496202495295672) (lf 1126007669787672644) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52228882915343) (lf 1135039055815114787) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094009373) (lf 8043555122140730982430) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 8855392030659290234956) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 1125997771565187080) (lf 3318163) (lf 3318163))) (node (node (lf 89462576903014139050622984) (lf 8043483061248158040088) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 11953868503918762827780) (lf 9372026940224896368670) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1908841) (lf 134151224066056) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 6567734522651896659982) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 4630814725) (lf 3391797) (lf 9224119712466432475150) (lf 4630814725)) (node (lf 1523886) (lf 6641584554839210524696) (lf 1523886) (lf 1523886)) (node (lf 14430101639) (lf 9150395800859894513704) (lf 14430101639) (lf 14430101639)) (node (lf 1080992018976014504) (lf 1157532865769537548) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 87420906365063) (lf 3244397) (lf 7748434241857140441124) (lf 87420906365063)) (node (lf 837769598330101906) (lf 9298077831044803428376) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027399313) (lf 9298077842039919706156) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618382004) (lf 1157532867380150308) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1269787) (lf 918820090991108124) (lf 9076897090125446414440) (lf 1269787)) (node (lf 8120639513) (lf 8043618171436002656284) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 9298140897932261146678) (lf 14564384981) (lf 14564384981)) (node (lf 8389615733) (lf 945832893064773640) (lf 8389615733) (lf 8389615733))) (node (node (lf 1319057) (lf 7379409277394614468624) (lf 1319057) (lf 1319057)) (node (lf 8523341879) (lf 7822239229252087496734) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 9150666041026793046100) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 7231763265011608305676) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541666230281) (lf 3547567) (lf 9076842997451894620174) (lf 22541666230281)) (node (lf 1360121175547961382) (lf 7600833261072361553944) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 128107132035269) (lf 8855274917277769089064) (lf 128107132035269) (lf 128107132035269)) (node (lf 17047617710) (lf 747686058359308302) (lf 17047617710) (lf 17047617710))) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 9076897052742051069988) (lf 82209907429036952849072140)) (node (lf 101716973740197) (lf 9372062965723380514840) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089990970954113170) (lf 9297996778346138517550) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775308983) (lf 945847192018108454) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102814874558611) (lf 981879282806915107) (lf 102814874558611) (lf 102814874558611)) (node (lf 67623924949019) (lf 8043735265026314502172) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195803) (lf 8043708259921224646714) (lf 67626341195803) (lf 67626341195803)) (node (lf 14093889002893577470014) (lf 747682203089190920) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 810742502202318980) (lf 7379517363785671557136) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 516153) (lf 9371783745845017919518) (lf 516153) (lf 516153)) (node (lf 1056861) (lf 9372081028500401651824) (lf 1056861) (lf 1056861)) (node (lf 3473689) (lf 7231862344203410636812) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42332338626565) (lf 3490127) (lf 9002758790178584969242) (lf 42332338626565)) (node (lf 11745419407) (lf 7379508360984463310872) (lf 11745419407) (lf 11745419407)) (node (lf 114912724033677) (lf 7822347321140702724136) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662515) (lf 1157562552718147598) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537345171) (lf 3441021) (lf 9076743931454231822374) (lf 10537345171)) (node (lf 3825655859) (lf 9297870667660967264284) (lf 3825655859) (lf 3825655859)) (node (lf 16443416787) (lf 7822320306140008218676) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950812216) (lf 1157552659529269298) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 1144026463994478627) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16845856947) (lf 7379454321087469649950) (lf 16845856947) (lf 16845856947)) (node (lf 1126020867820241050) (lf 9150539933640156676168) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105597) (lf 801731996492808200) (lf 2105597) (lf 2105597))) (node (node (lf 100067236446375) (lf 9372026932528314974224) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105533) (lf 9298086841542593069086) (lf 2105533) (lf 2105533)) (node (lf 1712289) (lf 88521021014024) (lf 1712289) (lf 1712289)) (node (lf 3178789) (lf 9002812825677532119052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 774704907479523460) (lf 3473761) (lf 9076743924857162055706) (lf 774704907479523460)) (node (lf 11879686289) (lf 7527109335172172431384) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 9372080988917983051816) (lf 5436465229) (lf 5436465229)) (node (lf 1675407238955171892) (lf 1098966830100152346) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 954848893111255172) (lf 810727101253836816) (lf 9076843017243103920178) (lf 954848893111255172)) (node (lf 855785096552530086) (lf 8855211860285916020764) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16577667287) (lf 8043681236124437119030) (lf 16577667287) (lf 16577667287)) (node (lf 68727731871803) (lf 1157560358258262098) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550798350) (lf 6198790635077291409424) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685107373) (lf 7600842271570151194654) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 9371909871923351961676) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 1107993268392067080) (lf 3449251) (lf 3449251))) (node (node (lf 101716168335525) (lf 6420178589958019465240) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747322053) (lf 7600833269868454576168) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500509225) (lf 137449758998536) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375405) (lf 9002704740385986658318) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 141839281766404) (lf 3408175) (lf 7748371179367729233934) (lf 141839281766404)) (node (lf 828759099802173604) (lf 7526983234382605828120) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 125908377247941) (lf 7379481348182792060968) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803301) (lf 693631317086257164) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7527046286980976582788) (lf 3195235) (lf 9076897047244492931098) (lf 7527046286980976582788)) (node (lf 1466419) (lf 7600959361861928157208) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 7379535393577343860780) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 1157562553523453978) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3691241497) (lf 927820693310300176) (lf 8560235113882099269700) (lf 3691241497)) (node (lf 1107989974220161190) (lf 8043591149838238384156) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568621101266) (lf 7896125297933001785398) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1702429936633724986) (lf 1126027460996972648) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 999903581619609754) (lf 5829873768000938803216) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 16980091061) (lf 6715425577628246376478) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 9150666036628746534988) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 1126015363751493640) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3391803) (lf 9076599803072016171022) (lf 1351813)) (node (lf 11879686309) (lf 7600815246673852039192) (lf 11879686309) (lf 11879686309)) (node (lf 1646665) (lf 7896026211044618059816) (lf 1646665) (lf 1646665)) (node (lf 7583932461) (lf 1098966829160628236) (lf 7583932461) (lf 7583932461))) (node (node (lf 783713206245908614) (lf 3375473) (lf 8560172045895129923620) (lf 783713206245908614)) (node (lf 1482805) (lf 9150512885654113337368) (lf 1482805) (lf 1482805)) (node (lf 185823237144659) (lf 9371909854331165917228) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 1107975679092113444) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738724379) (lf 918821190502735902) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622761) (lf 7527172387765978988572) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 9372062982216054931510) (lf 16711885013) (lf 16711885013)) (node (lf 8389566525) (lf 693632409685573640) (lf 8389566525) (lf 8389566525))) (node (node (lf 29140078370853) (lf 8855148803294062952464) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 9297978755151535980574) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 9298239994716249522262) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 9224011624975863758860) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205152083120300036) (lf 3293509) (lf 6567779565245240213530) (lf 9740205152083120300036)) (node (lf 11879702695) (lf 6862972505321892069400) (lf 11879702695) (lf 11879702695)) (node (lf 1486237360290627594) (lf 7822320299542938452008) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 7584161873) (lf 882794047180668942) (lf 7584161873) (lf 7584161873))) (node (node (lf 792721505079378060) (lf 3506553) (lf 8560090982201348735014) (lf 792721505079378060)) (node (lf 134702859460787) (lf 6641539521041959993372) (lf 134702859460787) (lf 134702859460787)) (node (lf 12544200349672429731908) (lf 7896107279136445759534) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144050661371822262) (lf 1157559255793827878) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120409073901723) (lf 981883680853491747) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107379) (lf 9150566931048665137180) (lf 12685107379) (lf 12685107379)) (node (lf 104576584825608357357961242) (lf 8855419042361449857082) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816735) (lf 1098962979258581000) (lf 17114816735) (lf 17114816735))) (node (node (lf 1368103) (lf 7527109330774125920272) (lf 1368103) (lf 1368103)) (node (lf 1056829) (lf 8043681222930297585694) (lf 1056829) (lf 1056829)) (node (lf 1827025) (lf 141301337702433) (lf 1827025) (lf 1827025)) (node (lf 3244315) (lf 9224110704167666089996) (lf 3244315) (lf 3244315)))) (node (node (node (lf 42334217805837) (lf 3293523) (lf 8560090975604278968346) (lf 42334217805837)) (node (lf 7583703087) (lf 7379517368183718068248) (lf 7583703087) (lf 7583703087)) (node (lf 120960239378572) (lf 8855401018067335692328) (lf 120960239378572) (lf 120960239378572)) (node (lf 16846315699) (lf 747686059164614682) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295670931) (lf 3383707) (lf 9076897053841562697766) (lf 14295670931)) (node (lf 65424633258023) (lf 6715371533333206204444) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416773) (lf 9371864822732938641460) (lf 16443416773) (lf 16443416773)) (node (lf 136905775554745) (lf 1157562555134066738) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12684861581) (lf 981902372551442467) (lf 12684861581) (lf 12684861581)) (node (lf 4094124085) (lf 8043537107742221467678) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 9298239987019668127816) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 1107976775717404680) (lf 3195139) (lf 3195139))) (node (node (lf 26940786663461) (lf 6420169582758764707864) (lf 26940786663461) (lf 26940786663461)) (node (lf 2105521) (lf 9371909846634584522782) (lf 2105521) (lf 2105521)) (node (lf 16443580645) (lf 107756703195144) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 9002893890470824935436) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 9798992004) (lf 3522863) (lf 9224110705267177717774) (lf 9798992004)) (node (lf 1044936280432255142) (lf 8043492068447412797464) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 954875284611965060) (lf 6715425583125804515368) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 128108474212521) (lf 738667313360044044) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43432789811215) (lf 3342691) (lf 7231871364596804927524) (lf 43432789811215)) (node (lf 1378133375302656034) (lf 8855337958876459368472) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027448521) (lf 7822320301741961707564) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 801730896981164065) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 152835740385304) (lf 1116971880478433296) (lf 9003056050843736145988) (lf 152835740385304)) (node (lf 3825655833) (lf 7527091322972686172188) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 9298086854736732602422) (lf 8120901719) (lf 8120901719)) (node (lf 140204578660539) (lf 1157562559697469558) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270367) (lf 8043483056850111528976) (lf 270367) (lf 270367)) (node (lf 1564735) (lf 7822230222052832739358) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 9372062994310682837068) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 1108019656671526920) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3350935) (lf 9002893891570336563214) (lf 1171591)) (node (lf 12684992653) (lf 8855193843688383250456) (lf 12684992653) (lf 12684992653)) (node (lf 12101532535098593320968) (lf 9297978760649094119464) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 200118633070636) (lf 1125988426924900364) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 927837191354310790) (lf 3539313) (lf 8560235096289913225252) (lf 927837191354310790)) (node (lf 64325524299827) (lf 8043744270026546003992) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605092925651) (lf 9150666019036560490540) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684415537923154006) (lf 1157562554194542628) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10404224882845128286218) (lf 1144001175226703902) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16711622825) (lf 9371846795140289593372) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 8043681238323460374586) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345000124) (lf 882783596853706760) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773132748219717271556) (lf 6715371526736136437776) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819292319) (lf 7600896314765679738910) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 9150666044325327929434) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 7231817308207136849932) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106507) (lf 3162443) (lf 9002749782979330211866) (lf 106507)) (node (lf 12819226791) (lf 7822203197156533583896) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 9298059825442386935848) (lf 1679437) (lf 1679437)) (node (lf 16175145169) (lf 1044923633766301710) (lf 16175145169) (lf 16175145169))) (node (node (lf 936845490254913676) (lf 3219847) (lf 7748515307749944885286) (lf 936845490254913676)) (node (lf 12416622757) (lf 7526983236581629083676) (lf 12416622757) (lf 12416622757)) (node (lf 119311307530437) (lf 9372026949020989390894) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 1125991174965772326) (lf 2039929) (lf 2039929))) (node (node (lf 981886983818403986) (lf 927851479636181027) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845873339) (lf 9372026939125384740892) (lf 16845873339) (lf 16845873339)) (node (lf 122610245066907) (lf 9298239979323086733370) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099733975230) (lf 801730896981164040) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1324087979945549858) (lf 7896125277042280857616) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1564857) (lf 7822338308443889827870) (lf 1564857) (lf 1564857)) (node (lf 1810641) (lf 141304022384673) (lf 1810641) (lf 1810641)) (node (lf 3375389) (lf 8560036924712169029644) (lf 3375389) (lf 3375389)))) (node (node (node (lf 95117487743109) (lf 3539285) (lf 7748515301152875118618) (lf 95117487743109)) (node (lf 7583703081) (lf 7896026202248525037592) (lf 7583703081) (lf 7583703081)) (node (lf 5436465167) (lf 9150566937645734903848) (lf 5436465167) (lf 5436465167)) (node (lf 68727597867093) (lf 882794047985975322) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295441541) (lf 3506559) (lf 8560172053591711318066) (lf 14295441541)) (node (lf 7986405415) (lf 7895963154052764991516) (lf 7986405415) (lf 7986405415)) (node (lf 7986683991) (lf 9372026952319524274228) (lf 7986683991) (lf 7986683991)) (node (lf 9445854497302812360888) (lf 1157552660737228868) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2080595983) (lf 1117012562409111587) (lf 2080595983) (lf 2080595983)) (node (lf 4094074925) (lf 6862963501421172195358) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 9372081006510169096264) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 1044932977064558600) (lf 3260675) (lf 3260675))) (node (node (lf 57727649128487) (lf 7526974227183351070744) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412161093) (lf 9371927861033094037534) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 141301337702408) (lf 16443547813) (lf 16443547813)) (node (lf 3260711) (lf 9224479999337111142412) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 4630585349) (lf 3277107) (lf 8560036925811680657422) (lf 4630585349)) (node (lf 12483674284) (lf 9371657641756916432920) (lf 12483674284) (lf 12483674284)) (node (lf 14430101705) (lf 7896017203845363302440) (lf 14430101705) (lf 14430101705)) (node (lf 136904835670185) (lf 1157522970164740108) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961593097067841052682) (lf 3342697) (lf 9076545771971115532324) (lf 9961593097067841052682)) (node (lf 133602810945683) (lf 7600977376260437671960) (lf 133602810945683) (lf 133602810945683)) (node (lf 16174948557) (lf 7822338316140471222316) (lf 16174948557) (lf 16174948557)) (node (lf 134705544077493) (lf 882795691481792545) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1253401) (lf 954846689523687448) (lf 9003056058540317540434) (lf 1253401)) (node (lf 8120639541) (lf 7379535384781250838556) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 9298122883533751631926) (lf 8120901705) (lf 8120901705)) (node (lf 1135045111048782010) (lf 747674506507681800) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1319071) (lf 6420178585559972954128) (lf 1319071) (lf 1319071)) (node (lf 8523341883) (lf 6863008537417445982238) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 9372081009808703979598) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 6051171644292049518604) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133315338245) (lf 3473729) (lf 9002956941965119864846) (lf 40133315338245)) (node (lf 26941189316623) (lf 6420241640352802766872) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012101) (lf 7822257249148155150376) (lf 15638012101) (lf 15638012101)) (node (lf 16174932143) (lf 738678859104550926) (lf 16174932143) (lf 16174932143))) (node (node (lf 44531361898509) (lf 3252619) (lf 9003056033251550101540) (lf 44531361898509)) (node (lf 11363716799950966136882) (lf 9298140881439586730008) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 981902380739747986) (lf 9372080991117006307372) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775538391) (lf 1157522971909570598) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 87421711769747) (lf 1080956277062172707) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576115739) (lf 9298077833243826683932) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626206978075) (lf 9150503897146556252218) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243728991) (lf 1107963581577674760) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 125905692598437) (lf 9371720687753653223440) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 8855274911780210950174) (lf 17114325151) (lf 17114325151)) (node (lf 778321) (lf 9372081016405773746266) (lf 778321) (lf 778321)) (node (lf 3326231) (lf 9076491715581447454732) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155085) (lf 3293515) (lf 7231871359099246788634) (lf 1155085)) (node (lf 1564847) (lf 9297942723055982067736) (lf 1564847) (lf 1564847)) (node (lf 761933) (lf 9150503887250951602216) (lf 761933) (lf 761933)) (node (lf 16577896691) (lf 1107974028549603342) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 3375485) (lf 9224254833649393369126) (lf 12013756563)) (node (lf 16443154597) (lf 8043492070646436053020) (lf 16443154597) (lf 16443154597)) (node (lf 14832804051) (lf 9371765743541136310324) (lf 14832804051) (lf 14832804051)) (node (lf 66528305946681) (lf 945853789087875122) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10478020867438799962124) (lf 1080976068271767587) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819325083) (lf 6641584558137745408030) (lf 12819325083) (lf 12819325083)) (node (lf 999920078253867162) (lf 9372080998813587701818) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1056889) (lf 1098968476816801800) (lf 1056889) (lf 1056889))) (node (node (lf 100616656707719) (lf 9371864802941729341456) (lf 100616656707719) (lf 100616656707719)) (node (lf 1548473) (lf 8043708244528061857822) (lf 1548473) (lf 1548473)) (node (lf 2105561) (lf 141296639508488) (lf 2105561) (lf 2105561)) (node (lf 3490077) (lf 7231925394598193938444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 95118293049477) (lf 3375457) (lf 9224254827052323602458) (lf 95118293049477)) (node (lf 11879702673) (lf 9297978751853001097240) (lf 11879702673) (lf 11879702673)) (node (lf 1827023) (lf 9372026945722454507560) (lf 1827023) (lf 1827023)) (node (lf 1675407239156768852) (lf 1157540563290570778) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14295670941) (lf 711647908310794256) (lf 8560235103986494619698) (lf 14295670941)) (node (lf 105015642841255) (lf 7379472334386467536924) (lf 105015642841255) (lf 105015642841255)) (node (lf 7986733143) (lf 9297996782744185028662) (lf 7986733143) (lf 7986733143)) (node (lf 2056315) (lf 1157562556342026308) (lf 2056315) (lf 2056315))) (node (node (lf 4228112399) (lf 1135043453861691427) (lf 4228112399) (lf 4228112399)) (node (lf 8389107757) (lf 9371720695450234617886) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 9298113888429124780108) (lf 14832853205) (lf 14832853205)) (node (lf 3326211) (lf 945863679390810120) (lf 3326211) (lf 3326211))) (node (node (lf 89464347826477860678582308) (lf 9371648634557661675544) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1459208065542299652) (lf 9298275992726942973982) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 66528037642313) (lf 141303619682312) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457321) (lf 7231817309306648477710) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 9592613182895642705925) (lf 3424565) (lf 7231925395697705566222) (lf 9592613182895642705925)) (node (lf 1417261) (lf 6715371531134182948888) (lf 1417261) (lf 1417261)) (node (lf 14362984648) (lf 9371756729744811786280) (lf 14362984648) (lf 14362984648)) (node (lf 1117020815994978472) (lf 945844441829752844) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 96216999387271) (lf 3260781) (lf 8560090981101837107236) (lf 96216999387271)) (node (lf 1089973376620331187) (lf 9371864807339775852568) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948497) (lf 9371864818334892130348) (lf 16174948497) (lf 16174948497)) (node (lf 9150688575524852891828) (lf 945846092506480676) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 32437673631771) (lf 981870486713819164) (lf 9224480056511715786868) (lf 32437673631771)) (node (lf 12416639157) (lf 8855274910680699322396) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 9371927874227233570870) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084797) (lf 1044912086343319560) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 303139) (lf 7526983229984559317008) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 7896026205547059920926) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 9372026969911710318676) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 7748272099076415275020) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852274697) (lf 3178821) (lf 9224416950041839468558) (lf 40133852274697)) (node (lf 1360113478899384334) (lf 7895981166252251250712) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1044953874766045380) (lf 9150422822457658785832) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16107815086) (lf 747675612126429198) (lf 16107815086) (lf 16107815086))) (node (node (lf 82209907429036952849072136) (lf 3408249) (lf 9224471005331995918372) (lf 82209907429036952849072136)) (node (lf 12416622771) (lf 9372080980121890029592) (lf 12416622771) (lf 12416622771)) (node (lf 1744981) (lf 9371783754641110941742) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 1157540564095877158) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 120407060603027) (lf 1080958476085461027) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584834534455804051482) (lf 9371900838335818137628) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8255135827) (lf 8043735281518988918842) (lf 8255135827) (lf 8255135827)) (node (lf 115457138711704186634616894) (lf 801725399422943240) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1026919682631073957) (lf 7527091316375616405520) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 516145) (lf 7527172388865490616350) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 9372081032898448162936) (lf 1056857) (lf 1056857)) (node (lf 3490073) (lf 7748371178268217606156) (lf 3490073) (lf 3490073)))) (node (node (node (lf 24740957921293) (lf 3162451) (lf 9076545766473557393434) (lf 24740957921293)) (node (lf 1450033) (lf 7600869289869380583448) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 8855364989270316662824) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846348531) (lf 738675003700289562) (lf 16846348531) (lf 16846348531))) (node (node (lf 12147957907) (lf 3473789) (lf 9224317884044176670758) (lf 12147957907)) (node (lf 3825655847) (lf 9371657643955939688476) (lf 3825655847) (lf 3825655847)) (node (lf 134704738771141) (lf 7896107282434980642868) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445145505848) (lf 1157559256599134258) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164998020239958028) (lf 981897974504865827) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 138001260109979) (lf 7527028273677414498334) (lf 138001260109979) (lf 138001260109979)) (node (lf 1126021967331868826) (lf 8855401035659521736776) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105593) (lf 882796790993436680) (lf 2105593) (lf 2105593))) (node (node (lf 95668787273862) (lf 9298275985030361579536) (lf 95668787273862) (lf 95668787273862)) (node (lf 1515697) (lf 8043735266125826129950) (lf 1515697) (lf 1515697)) (node (lf 9445732885817342951584) (lf 90170758299656) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195173) (lf 9076599801972504543244) (lf 3195173) (lf 3195173)))) (node (node (node (lf 918820095555379332) (lf 3490145) (lf 9224317877447106904090) (lf 918820095555379332)) (node (lf 16174686381) (lf 7600896311467144855576) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 7527082324569524437036) (lf 7583965263) (lf 7583965263)) (node (lf 136905641320629) (lf 1157559254988521498) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 954862087519273106) (lf 819734300642795536) (lf 9224416969833048768562) (lf 954862087519273106)) (node (lf 9076653869361651925158) (lf 9371720694350722990108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038163) (lf 8855337975369133785142) (lf 14967038163) (lf 14967038163)) (node (lf 69827243499579) (lf 1126015366369067090) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 122606218076303) (lf 6715299469142098378768) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107357) (lf 8043564129339985739806) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 8855419052257054507084) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 1126007667169984520) (lf 3482023) (lf 3482023))) (node (node (lf 128104447402149) (lf 6641539518842936737816) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907840344261) (lf 8855211866882985787432) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621361844068098120) (lf 141304022384648) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391789) (lf 9076491716680959082510) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p41592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54c3d68fed239b178c3318e2b1f8a0b248b680fb038614a47f7c32d02353fb6001800123720b6c152833323ad23361bc91de8b7b15142de47ed8fda1d0e45b879e8b7b14c4223816f0a82004c069803500661eb400a85bd06ba16e48e3823505b646e22decfef237a3fb22d9c66309f317c42f24447806a00cc0b787ad02a602e40ca85b309f208d411c8091239a111c00980010f6611341b5885110aa1da43b887af11a6044408782df0b7a477c3c3870111ca1d4c2ca8742888f0a1c0198153032a02c40088001119a111c227807e89e713cc27685c0919b004c000885110aa1da43b887af0f9223328e6c5310a82151401a80330f5a02c400a801100fa08b406985b9216a43048dec6610a0612f289fc0d5001d233609a810f06d60d042de889991ce20923d6c00305de1eb22dcc35d043913e601a800309f222643b2913e89f313e41bc816f0b7121c63a286cc8b7300540098195017200d401991b9239e054c058801123a913e646685690026065405c8035006605bc8dc85bd02be1e1c3e888710ef620cc8e685bf0b7200d4019816f23720bbc00184f9237a044227cc54109f144fe3f481cc919b00d40b780030002233404d879f0eda1fb40e648cd806a05bc0018001119a0dac8eb48cd806a05bc2d980030002475c0098195017200d401991b90b7a1e1c472882505be0bac8ef8287068246e417582ef0006478c380913f1199478e3a985990e85475e8eb8134a3c31d4c3a145bd8f9e20c42de51df8eaa15d41e5815f1066477646d87d0a3a31d6432683cb115222ac41b51cf86ea08943ff88030ef61dfc41987d50b7b16f48e645b382de00cc01a80b90006473c8e88239012216cc8e2c2e50f5946fe3aa87590c5916ce0a98033006a065405885b306f20044058800100fe113c22491c5109d3a4e26d84ba8f67000409a87c90ee2215422645b3802200540a98e93000616cc3d6c10f0f661dc43f781ce8b67004c17791cd106220cc3c3877b104a21c447287d102be16cc2dd85690ade15cc2ba874300021eb41a081350f8a46fc3e347ada3ba13e43d651dd89521c048edc86311a322dc46851d182de473c0a98033006a02c400a801123720b9474991d106f200d400181cd002202c43f48765113247568ea807ea3b310dc20f51d7a27e1f128eac44f0c613a4e74991d3845a01f28e8c035006605bc8dc80b9032a004c00191cd10661dec3e8815f0ad215cc8e881cca37f1da43b687af10c646fc08847ad8c62044444c88cb0f59474600087eb0ed2214422551cf82a602c4008821f00f9473616f82eb0795472e2f785e4a393198c2f2485b91ce216a8e3c29d054a198c33382c921811b9e46588988dcb3f7c70a8fdd1f763f5c32b84e70be20b5c34f81050dca1b9c08d51c58eca226431851c385ae07128e0d1830399221e44385e0a37f12a427c51bd8f661dc43f781cca377207440f877b0efa20cc3e983cb0b7b16f40af51b98006072408791b78fde46d645287b2a3671d843ae875b19a2333c3118ccc987f0f9c1ee802b004a08ca61ec7610ebe30fc61985f71879214e3ae875b2326214a3b5c76b000d46be8ae87e8a357452c3e3517388da45128b4c7610ebe46aa722c0d3001d1fce00387738eea1dca3bcc7790fe5214e0e388530cbe45ca429c7610eba1d6c42985e30c7618f4388871308da08d4298833304b246bc8b48e6d1c8a46c6028816f026a026c3e2879d919e1e728d7c8531dc61d743ad85e30e260ccc3b0863d233308d48b748538ec21d6c429863aa2df0b94754c1a122de0742429d19903421d843ae875b08da46bc38a871106661964332863d046a084c12c91691dfa3a0c72c8f0b00a2150422688530eda1dac40a8007051e456400882a7038a3aa28b4c1a105ce45a48b151af8ba217248d48556a35b1d843af85fb0bfa34828d5c5fb0bfa36928ccd1991db246a633285e4a34f1d843ad863aa34b233c43051999cda06843b0875b0c7618f423682591c8a01448cc9144a34722dc42951a187f6467e41f87650ec71d8c003519d845a07128cdc01d0361458e0d09162a33315047365197830e2ea28cac77122c11f9e3bc87e6a327199c1ae8712a32344e442f5131800e44c40d8486790ea219a8c5d18b0bc1463e33a918d8bc212a48c5c88b231322944325187804e07128c2c4370c31460e2f087eb119e221a8c0c4ab052245fe4338875103145f678584c51de545ee4678812a2f307ac0e7517783420b9c8a9c5e122a60a428bac025001d45ce3af875b07c60f548b8c2fd0d8d45be3f5876910260a428b6c027020545960d082e522c945ae013800e85170684145916983a2459e8948812a2cb0a2c40987690fd6073a8b1c2e70521458644585e0a2bf20448aec8cb0fb9456e8ac91530bc14566158828e8f23232c3c8512ba256214a8abc75f0eba137434c5155851e454e4459151914a205a8a7c44b229b001c429914b916e1daa8a4c4db0829451e3af875d05961a6a8a2d12f0899215e43a8856a287114c2255141a25e112a89fc7690fd6073289ec02f001d44be8978852a277213c89cc8cb107d44de3af875b0a061b1289ac0db054944ce166869aa2631f744658762a25f1db4444c8890bc144b631386291b6144ae45b8888a253233c3f551278ec21d6c129863ca24b06840e8512383460a2a890c1a30519) (q (ReplayFast.packedGroup 6 0x93c10e523f87aa0f441e6815301aa041429292391fd63f2c7de81ff036e10fc2e785e50cb213a291cc4e507fa139c5038733142a188c508849b246f185432a5227802200540098017032a02ec05c8035006600dc17591d523fa488c1ea83d1079a054c0b791eb13f2281491b80fb2472054c07d80fd244e3ef491ec4e705b1489e29289fb05ae489c0ff86f5142648ec7f3843f1fca00c42e7848f0da213a421285031fd148ee27283fd140e18a43998a14a44f27ec7e59227041d48e61648fc7246a3ee291bc03323fa05bc01a8011002a004c00b8195017600dc8ea80b905d6488c8f589f902a648dc0d98fbd1f8e3ee407e923509ce483291bc03323fa05bc00880150026005c0ca80bb006a00dc8ea80b905d6488c8f5815301f548d61aa82f70cce0a928f5c15309f21424294852d0a5e148c0818b5d178a2f0c5e4856f0eae48d45b8837523d548d61e883cd245306cc119522382a605bc911921913f2281491489fb06ea1b941ec9231070e28542ba815f24671f543bf8803044948c64fd922f1f7a0844082922787fa1854913522f838a17c42f585ef01aa0414292843f0b9e13a2372c375140a0894401877f0faa057c2b785730aea282c5038a1507fa1d747de8e1b0dca3f2a914d219140a054c90789ff06e248a4915838b142a1d542ba815f0fae1e0447087290cda19d43388a0b14261494916c6170de948ae907922913fe09ec1f585d30bb2384c7068e1b03fe041427387331c4e1bd450a8671142548a64ff875d0ebe387450a8a13020a19c42738e28a447054c90189f9244627ec1ba8a0502a603f4292822510061dfc3ea815f0ae6281c24a83fd1f7a10fc0ff8fcaa44f281c3138a10a44b17c40e2522381f6483e13d8383036638467088e0d07d5480e0a984f924061424294852d0a5e148c5b88bc517862f241ba856f0eae47ae0af87d10fa61dec3be887910da13cc26351d582a605bc08e8037006600d405c819501620224009801500224754907807d00fe47ac18483cf07ae0f8c8fd922313f20c9c19089ff14020dc490291f3042627f41cc88cd2376285415d866d23dd48161b89204a4470c24194832d06460cc49038b5b16d22d645ab821306e22d541cc80e123762d8c33982baa3d702c40a9807f00fa00340ca808923fa47ac1e8921913f208b4103824f03c648861d2821ca43f1254082852507fa10fc30785e4a43313e490c80df0a5a0dc45c551eb82a60474114822f045a47ac108921b140a183c75685e50cca196490681050a4a15fc90ec3fd09d13ab67568eaf07d5486e0cd84f90bae0faa90cc4f901be0384296852f17162f0c5e483170ade19cc0af82bb0fa6484e461881ea41f47540a9816f023a00dc0198035017202c4044801700260054008807d241e0f3c8fd92132415485632f85e4a4270654196920716b62d74109800f16aa024420c8b60a41f054c058807d045a08bc114807f023a065404491fd242a0e3c1e983d5241e27e4502800f040e0844307861703ae284c5008311119a484c50a520f82a601f4116822909f2483c294852d02062d749068211242f179c2f2521582a647ac103821124062814007860f0c2e075c0ea8a131402475c1888399119a28543ae92138b0a47bc39892118cb217928fec11d0112065c0c1811d23ee049c8fe520f8bc6054c27c85c50a5214b40c2810316ba104c03e81b3241a1964856520d83660e0c16c520b93f2482619380faa40f0dac1848329065a0c8c5ab8b59240b0a241c891bb0565480e0cd84f90bae14a4296810316ba48061c1827b07d547fe2f88460a3fb0f4c0448185076617142d285af09f2294c0488aa4a3f7065c0c151f98a4a12541fe843ea3ef0f4c044818507520ecc2e285af09f247d653f8091148d47ce5ad832d140547c63eb83cb0f0220e28f7c5850e6547b651985bd189d47ae8f4818307d627e42eb84f8a3d3065c0cd89f8a3cf00c400751e581f6385c8b651d796f616f44fe51d582a605bc01980b1002201f403f8229045e08b4069844f002a000c00091d50cce19a485a8541228147562278017002a00048ea82db021e1ebc3b48851089614c42a091d7215a3a4c85a51d786ba1c5c151875d0b0a0b3439951d5854a0a841a8835d1d5a3abc8ea51a5a34a1eba8eac2bf07d5473e16482a29c2f14a427c47c3859203ea3d6c6670bc91b960fd83ea8b7b066c296811a89f3066c08d4447832e0ea40c142eb82a605bc01980350172065404480170026005400887ad088e16f427c87c31fbe3eec7eb86e50be217943308fd90a860bac11a821d06662e5638e8fec85d7004c3e187ad1fbe005c7eb80151f7617c42f286611fb2150c00881530dca19b470a8e170dee04748dc82df05d623345ca51cda34a1faa8e2d1a310c52e567f6833306d6086c10e91bb0456089c12b82b30e5a0fac0c182cf17293fb600081350e0a1f2c43a88d489f316f422380350066004c27c816f0f5a1f0c7ef865f1fc113e622385bd006a00cc0b780170026005427c87c38006471227ccfbb09f23f5a2dec0d3002200540098153006a00cc0b787ad088e16f400b91cd1fda1f0c7f484f91f891f0e0098017046a00dc0198035002a00042f2821d04320ccc09a87c30f8a1d943b488910f5e044408784eb05b60a8436481bb0d9e3ef430285e91f813fb600880150026) (ReplayFast.packedGroup 6 0x1d4c90f5261802a004c00b8195017602e401a8033006e04740b782eb16e2060c502924124bf280c1d3925ba3ae4966048924b88322822920c16f006600540098017032a02ec05c8035006e04741758b710306278c9258a0513f2004407b925913f6490492d525d8832003a92dc033006e00d44fc89e3070a06641f58275002200540098017140a03dc92c8218a4831d743b09240a4b30e1413d920f036601ec74e82110c1e1052925c16f006600540098017032a02ec05c8035006e04741758b71030627fc50289f913c6004492583d907120e340b389fb142a18a4503849524ae49641fe83ff1416071433a82111f86185c35152599f7a10fc30781c4a4af142428f852b0a4a28345098a0b062e19cc2b684f6a497065405c803302de0bac00a8013002e02ec01a8037023a2dc40c189ff2496278c0cc8a0513f200441f5827b050609d44fd8a1123ae024450487fd8ffa49340b585870b12281c3148a14a49b06640b4924c8ffb1d641b78013002a00042c585a10b5a169c5078a17141a0e8492a810f0f5e1da43e2812f0dfe08943a0924f0ff9495618586ad24a70f2c8f092519062493e47388e4a49b123c4ff85df0a12147c2958525141a284c0808a0b062e035433984f70ac6155c507524b802a00043a8875b0eba1d7c50b8a1514260dcc3388317057620743bd883307960e5c1ce812f021e49263e29247919e1eba922c7510eb61d743af8a17142a284c1d0923f86e60c5c8fbc6712375060e00a8013002e065405d80b9006a00cc01b811d02de0bac5b88089032e060c0c283a9075e0ecc1db91f7071e16bc8fe92030ea6487c4f8923f14360244513524394920244543523f87a2489c91cd219040d48c635486ad156148be2a090b4a44f06cc10a521f86ce0c2c144880187962004159520791b62072901ca5901222aaa8feca45012229aa5e5c00f086e2efe018820e93e3290c0488a5e93cf279c04889f096e302240cd84f90a1217142e685d70a5214b42978523030a2d745e28bc317922b343ab80e9171619cc18b86e509ee15ac2b68bbf17960e341f5816b071e01ec5b8836f23770aec5b5c3cb1003207446d883289ef1d5c266886b0ef621e445f85c109ee1b72372c27b16e20dbc15d881f0efa200411242eb82de04740198035017206540448013002a2dac37b82eb06120f3c1eb91fb0dca27e4193832113fe28041b8920523e60d8c14382b3103e46ec3be8399100227f411291eb842627ea372c3d7079e0c24194832d0646481c5ad8b5916ae0d8c1b882870566207c8dd877d073220045aa82250db3084c5a942eb96d60bac0b78037006600d405c80bb032a02c400b8013002a00448fe86d913f247ac3724e0f8a561bca372ca0502a6005c009801500221b941e683d1240648bc7078fbd0422487c2fa861701fa282c50980d3244e19b416c522fa4060f541e883cd02a606cc16489fb248603f490f8fd71f960cf450183a5074e486601881e2a4070f541e883cd0dee054c08e80fb020a48c406a8525243e3ef47f181ff0a8610fc50785c70b9e1562372c0170026005490186e5058a0dec16a8a03067a3eea372d20f0dc9480e5028153002e004c00a8011000203ec08280d301aa12fc90192191f763efc19e8543095248ae09a88630f8f22dc3e35219845648ba901c15324561b9637289faa3d700cc8fe816f006e004400a8013002e02c40ca80bb006a2dac36c8a0513f202e48f583d507a20f341c781532432480c10382110bea185430b8a1114261d648f380d301ce282c913807d0cda4832913c5130ade1334435886d0ef61df445f87d30dc20f0c0af521f87aa0f441e69238a433054c4ff80fb020a0dc406a8525247201fc90f84950afe10fc27486170d02284c50a831723bd47ae01991fd006e281401a89f902a602c400b8015002247ac901815324320e0c03e52198dee054c90c827b00f948660a9811d0422183c74e922701fa105406980d508be0d8c90c4e9d9d3a3a641f5522782a6488e1fe807ea43315745018127141d480e0a991d2a3d700cc01b8a05006a27e40588017002a00448e980fb020a034c03e807f04f60ff474e8e9921360fac19e837d14051b6637b815309f2486428485cd0bae14a4296852f0a46480c0818b5d178a2f0c5e483cd07a247ac2b7875723aa08442fa920b244619b4266886b0ef621e445f85c109ee1b62911c72f215219bc5e5520b8bd2104a8eac1b300f92dae175815302de047401b8033006a02e40ca8089002e004c00a801123aa488c1e783d707be0f8c8fd8b6b241627e45028327246207f49138fbca463054c7e59227a4720412905c00d06520cb4191920716b6489c0de81e11f712dae0a9920b07c60f5c0a98329065a0c8c198920716b62da45ab8103244e06f47de84e509ce3f0c338873316d5489e91892271f7148c60e185f11f96489e10981dca4474754175815302de00dc0198035017202ec0ca80170026005400891fd24460f341e883d5244e48644fc8a05247e27ec918924386ea034c06a80e7141615bc0af87d30efa21b4921821105b2185c3368a130a261332921c1b905ae490c0ff9245140e10543148fe30a822854507857b0e65491624a91ef0caa4902921cfcb041e105430a91ef248328443128a14a47f48fc0d98fc724823ee291fc16f243248fc502524186b2))) (q (ReplayFast.packedGroup 6 0x614648c011191f034407d4b0d83c6083a55bc19523fa47d44f389f1061648120ebc2eb032e00dc0198035017202ec0ca8089002e005400891fb031617142e485a50b5616bc2d88b0d026e04e40eb8ab7146a28b451587530ffe03dc5144ab7870a0fac90082750429076615291c70cba199c37f86fb0e5e2ada0ebc19503ae287451a8a271442003c3a9809111ba286c50f81d905fa321e1828c198cc60a8a0ebc1d70ea62cb460c8a9483af0654643827513e247d446e91fd191e0bf40eb800e991f0a8c331800f03ae0c12643c16307d5306630b922d0de6195c366842500620a8c17e4b0d8112065c0c585b10b5616942e485c30b160bac0c18033006a02ec0ca801700262c3460c89e5146a28b451587530ad21ffc0ac8a290f9e1f443c3877b10e621e42e084f30a1e151c51886f70dfe1be43478a2114660dec3974c19802a004c05c803303060bac5868c19011247ec0cb818b0b4a30da61cc1b9082930de068814e983f185c91686f30cfe1b3260cc089032e062c2d785c9032a0dec1f5827b04ea279c5a98c1586ea48cc0ab4b5f8cbe1b125a9ca37012228f2586c08923f603445864b2d8ea61d5c55e4b298f0a220a586c01105d603ea57ac6870e5d2bce3a983c295c3074c17e43c394ce297446e8a7a85d7065c0b68183006e00d405c80bb032a022400b8013002a00441758309079e0f5c1f18329065a0c8c19891fb0316162c2e185a50b5616bc2d880d115c20f0c09c80eb15ca2b9c46e8c29184e1ffc6124ae7987230ec3ff8c3695cb306460a87ff182d0f0e01a8ae10786053a570c7530eae31ea1e1c333030600cc01a80b901760654009801507862b84586815715de2b945738af30a1e0bb4338866d15ea0d843974b0d802a000c3e887d30ef61df4419881f07962c3415982e3021e0a448bd87ae961b307c1ce8c0e95c32c34572836f04262b8258bc77d11812c361b88c19183a305c2b4850f15ef0564401c5c10fa2236c43c43c3832a0f0c401837102ae1f443e9877b0efa20cc40f83cb05660b8c61883a11809200e576809115c50f0e601809118250bae0cb84f90a1217142e685d70a5214b42978523030a062c068838f07520ebc1d983b7078604ec074880310da0bac3a987571ad90bae57b856305d6337c90f8cfa95ef338490f8cfc90db357466e8cf90eae487a401cd310eae34ac6968d2f0fff158c17543c3871e0f0c6198c4d18422bac1b587570622131e8f881568787040c1e8838f07862c345978b29165a2c5c35587530622131c0d98af706d21ff61e5822510661f1646d87fe898f084490586cb21550f0e1e883c302ae1f443e987d50ef61df43bf887910da200c91c81b30f8a15bc26382251922324c3ab84f28f8b089464743c387a20f341e1836b06f20dd46958d2d1a6234cc643856f09ee06cc336820705b248d439743b98ac215f42c18a0f14160bae2c6926e8307065405d80b9006a00cc0b782eb0306022408e83cf23f60ee44fc832f1426000400a832713fe0c84500875711ba04bc3e287690f5e044428789e307c60f5c18487fd05da19b43398671141628542c1873291bb0e4490f47fd832a02ec05c8035006600dc0b782eb0306022408e83cf23f60ee44fc832f14260c9c4ff8a0513c60f5c1848017002200041b7836713f647cc09783c70f8a281c3b487af0222143c2658a0b0ce615ac27b44cb81ca003c109925913f90ee61eb8309023a005c00a800106520cb4191833115822d645ab8b6901d62d8c339851305da0dbc1b38b53025e0f1c3e28b5f0ed215ac3d784f702210bb63ab82bb103a1dec41988bf07960bb436e418382de00cc00a8013002e065405d80b9006a00dc08e82eb16e2060c00889e313f249041dc80e3140a003c265924b07a20e3c50281950122475c1d681d51402083c2fa86150c2e2844509831123a1132e00a8013002e065405d80b9006a00cc01b811d02de0bac5b8818313c60ee407180112482003c4fc83d1099627ec502836924bd132e07181b323ce081a1e3c1990b0e01ec0b543b9802a004c00b8195017602e401a8033006e04740b782eb16e2060c502924113fe49948eb80911412123c1ea83d1079a278c0cc89f900220ee44fd92370ffa28421dcd241079a05bc01980150026005c0ca80bb017200d401b811d05d62dc40c189e30332496c50583b902d615842be85870b12283c5038a15078e1d5433a92670dfa1ca446e877d10da150426543b982de00cc0c180150026005c0ca80bb017200d401b811d05d62dc492d8a0b140a490493291d70122282424783d513c60664000816900f6281c2b583c724ce0ccc9348a1707721d4c16d810f0f5e1da43e281310b2249bc506851f0b4e177a937c50b09461704263926d90f249ae46d886aa4d3123c1ea838f076216b450085df243e14ac3ab8a12a4cf0e3c0008a03025e0e941d587c51402285c3b4830b0ea61ebc1e581111072142c2ca887f8f0221fc2e05265874e499450143c78ad649041c78183002a004c00b8195017602e401a8033006e04740b782eb16e200041e38367140604bc1d283ab0f8a280450b87690f5e044428585950d5a49862e088770f0e23948f0525ba48205bc01980150026005c0ca80bb017200d401b811d05d62dc40c189e3140a0044072800f24c2496c932c38f075a0ed45008a1724c7) (q (ReplayFast.packedGroup 6 0x2c40c18b7a8a8f021c0dc8137030600cc0588013002a00443d78a950a8e01f47d48e0501a63eb416a8a4507d52a5673291d51c111ebe00a8013002e060c00880b103ae09ec1a981b9020a0ff403f8e051c123ea411583ea86a739c48248faf1cde0d4a043c1b9026e060c01b8033017206540098015010e0e3c1e683d50f5e28140468a49076a0e9c1d68cfd15e51fae17291b9011e29aa3d7cb0d054e021c1ea83d30372060c01980350162005c0098015002203f42928a95091e2f047d48faf05ae0b2427284db245a3eb42ef8fb10b5a169c0e482fb8d9634ac7db41c980060b6c14688130ed21ebc3f58113021e13d40468fb703920bec7d54bc181fa2dee9118b7a952b06e400880fd161a021c1e88137030600cc00b8013002a2f047d48faf03660b5c54a8b53886e003c0ea820e952b0f541e68b532476023454a4bc181fa02c491191d520912dee8e99048961b06e400880fa95eb0f441da83b1086e2c324f8c10d14d5279e1ea83d1071e06544f389f106e2055c3e8877b10660f2c185831723fa324c30b86f305f6083a043c1b9030600dc01980b9032a004c00a8011010e27b407d8c15147206cc7328546810f06e409b81830066005c00980150022021c07d4a8d891e10d42ef4087816203f40438e051c123ea416a82c907d63eb4522c27503f63eac17e82e510e728040468a44810f021c5468e64810f151c4398086952b023c5264a8d9ce206cc1fe808690e7149424a83fd209210fc73782d504060faa2a3c1b31cc248021a9c23107d506e609b8183006e02c400b8013002a004427c85290a5a14bc291887303720f442a380d1020605241a983a5001e2a3454a920b082617c41084a958d963f5c7f482e91a0233ec3538d02951b01f40d98a858062081a53dc4b7097219942ad454787a20bac058818103ae06dc20991d31f5d06e627c852d0a52175c2ea85cd033604dc0c180350162005c00980150022151c0688103240201f453d81490666005c0098015002206e47de8467081d06e61538017002600440fd81b90592104c7eb91651f9529ee27c852901a2040c542921a8a8f13e429685290bae066c058854690e702c453d887307a20eac5468a8f81a20522546c4f90a5a14a417584f90a5a14a42ea85cd0302075c0db84131f5e28ce230807e830347540c0487389f214a42eb819b10e6034408192010c7208622a3ca330a8d29ee27c852d0a5202c453d8275076a486c43980d102062a161bd814894f729ec048808f16f529ee5e0808d198521ce4398a3389f214b429480df03ae09ec90d82eb046206dc2098fae90e713e429685290bae066c2a3c103240201f40c042eb8422482c82441d983c6081a0ebc07d1f5248947d741819f523ebc0dc8412826f060c01b8033006a02e405d81950112005c00980150022065c175813706120f3c8fd818b0b1616942d585af0b62060409c81d7146a28b45158a210ea60e5c37f81d9064a0c7c5188a1d0d4e0d9c279c73f05bb49441e541d9946a1d4c51587ff1452287c46e80f71439075e2e383e307be0654193832115e648dc31d41818112065c1e7818b0b6216ac2d285c30b160f8c1eb81950302279451a8a2d14561d4c2b487ff02b228a43e787d10f0e1dec43988790b8213cc287854714621bdc37c8af51465060604483cf23f60344904413785d6065c01b8033006a022400881d707660b740c08a231436024451385af030a04dc92e418185ba075c1db83af07520f541e883cd071e0bac0cb8037006602e405d81950112005c00a8011030216bc0c281370276497454a8a7b14ce2bcc54687530dfe16440b28a850bbe14245478a910d520c440ec873f11ca1e1c41888bd07961b741b4866d241a28e2547c5270a422a243ff8a8a950b16443a98491091a2a3c542874111ca1e1c453864d0c4e17d451c8343836608420c0c2dd03ae0edc1d983af07520f541e882eb030600dc01980b9032a005c00a801123fa490c90191f50ea623744f883430b8a16ac0c08c1f24621b2c071867f979641d21a1c03305d6075c1d98015032a02e41d491f5075e47f41db92030ea623744f8803724860f4416e83d5032e022400b80130022061409b83430a3e14ac91886cb02c2489c7e24343a40647f41a1867f192630e424a86a9104930e63658ab78836003a412c0f702c23fa461c8fc48cff05942ef43438c2e48b410786f30cfe078c20d86cc85bb075c1db83b3075e0ea41ea838f05d6065c0c18037006600d405c819500262adc51189e5146a288450f8a1b0ea60dac0488157144e1f3c3e885af091e1e1c3bd882510660f2c18882dd14620d0c29586ff0df6177c516857b14652ade0eb83b7075e0ea41ea83cd071e0bac0cb8183006e00cc05c81950112004c55b8cfd19ba16bc670818499bb0edc1d983af07520f541e8838f19b933f64f68a9514f6299c3a9836b02ae1f3c3e887870ef6209441983cb06220b7454883430dee1bfc37d8a8d15261a242bd872e99c333840688cfc9a5713d41748a6e99fb149400880fc99c3123c67085de99f3195c3634ce1802203440a7857701f933760ca91fd2486480c8fa89e70ea60dac0ab87d10ef620cc1e583111926185c108852b05ae48b2649caa70122295255bc1d707660ebc1d482eb006602e40448013002a2adc2d78c9295e72bcc54a4c93832e) (ReplayFast.packedGroup 6 0x4dc04381d7030606544ff83b9046a09d49328a4d14020444509852b13d904460438199026e00cc05c8195002a00043ab831711ba2914501809b06fe1e7c1f5876d0eba1ec450a811106e619c428782ec949b09d40e98ae1041e0c1430791c8948b0c5c3ab819911ba280c1bf83eb0eb61d7450b8a15073a1aa41b982dd23c527b60cc875f0c2e48b41f582110bde0e240e243b9832a07241dc91d691af0dcc2b386f90fd71cfc39488e511ce235a1dcc9ff248a06641dc85c50b9a149492b8101142a03441c6924d02d51f4e1e38a06877306644ff92450fa6284c3ab848f082e28343f589ed0772177a4f6c3170eae162c2d085ad141e285c35383a113da288450184f386ce1bfc2794a2183320dfc1d283ea93db0e8418b875704f627ec436c36f24a51fae4ff8199248a1f4c5098757062e123c506850f0fd6282c33984f70ffe158461c8a0e8fd7284c5008a0d0d560e643ab848f13fe06642c185df0b1616b450b86cb0fd609ec4fd836f24a91fae072867f02c22f2c7f447d3891e14ac30b922d087e1bcc2f684e7082e195c54a81011416283425a8a0f01a2128c73a87fe83af065427c85bd01d203ac06e85090b8a17342ea852f0a46075c04681770fa609d44f689e50fd621b418583171a0127961d681d3190e2b82436c7eb13ca21b43ab8d61021a34024f6c37f074e486a436d21f10da0d9c680867323752796679810d1a591fae669810d19bd1f4e0ca8cc5198e32e46658673062e1d5c27b87ff0ad6332466086e502c2119a372ca7b0aad075e27c85230a5e03ac07485bd02a62f145e18b7117162f243398163062e1d5c37287ff24362f1c1c7814117560d9c8dd4087826e060c01b8033006a02e40ca8013010e0c240eb87d314462d745758329066205dc6088a4518991f4e1848327065a0cbc52e8a0513da293454841d7810e0c2409b8183006600d405c80bb032a005c009801500221fac0eb89f913ca02340bb808f1436289c17184c706d60dd4510821314310b8e3a986391469075e1848195016214b41948323066229cc1718177011e1f4c57981d71f523ebc40fc5f10385075e1f183e103ae01fc247881f209210fc571c5eb0385207e24783ff07fa117c0e18a950206177c73180d50b5a169c82586cb15ce2b94828921f09ea309a0ebc21303ad1f4e6098c61148a2bb2171cac116ae2da45ac83710eae055c3e887d30ef61df4419881f07960b8c1594a73832a29cc046817718062b8c5228c0c94e72b045ab8b6916b22d541b887570732131a526c177148b0dc43ab84c6945f024404789fc8fd7021c1968321064e0f8c1eb8137030600cc01a80b1002e004c00a8011191e03ec082800d01a606e403f8fa91f5e3eb452281fd09ca139c11a8fab0fd60b9431b8a7314d21ccc3118a768373149424a83fd2092081421f4087826e060c01b8033006a02ec0ca8013010e06e45118b5d15d613e40bc85090a5214bc6238c4d0ade1d5c57b41b9810e04dc0c18033006a065405880170026005400885bd13f202340bb8179011e286c0dc8a2686a70e9c1f541b98b7a27944fc81b915e638147048fa91f5e381c2f881c303822a5416a82c904e628b41f58fad0ad20ed41d383ad02b228d45108a1f0f9e1bfc174878711ca1cfa0dcc5bd06a62bcc0dc4353875a287c0868417145506e62de89e503722934510836b02ae1f3c3c388e524ba035403e807f04e60d4c1c1845f16f6155c51686370c7228bc51a87590dfe1d02526c21300f906e608281d700fe09cc1fe8352810f04dc0c18037006602e40ca80b10026005400881b9010e2934502808d02ee29244f680d1191e324460a83cd07aa0ed41d383ad19f9305660a920f1471324603e8213029130e62d085de949b06e40088087026e2934019803701a205241d3925d039307244f34a958b4206045464a4d949a021c0dc8137006e00cc0588017002a004406880fd152a30e464881489927167c2ef4c9184ea004c068801700220dec5a98bc08cab1d8424d865496a709d45a941d583aa081a61cc1c915e6279a5e0ce1b1c3a0faa5bdc5c90b960faa586c65f06012bd61fe857f08c52bce068925c952b01f403f827b03660e0c1fe8e9c949b021c0dc8c9085f7168424783d507a615e42ef843b15290bae3b086548393024404791d6830315dc2bc8414810f06e409b8183006e00cc05c81950162005c00980150022021c0e48a05011a05dc524827505f6039c0c082ea85f7075c2a38a5d13da034c17d81048a8f0ed41d383ad15e50bee1b881570fa21dec419827506a62b8427284e714ce0c2c46683cb15261d441c5873283930bec153854707a2021c00681b9026e060c01980350162005c00980150022034c06a8a4d1f5e3eb47d881c9148a10dc54ac24f041d29165228872949b0f4403e81b3040e0844824861515ea096c31e4a4585ca078c7d549e79412023452647af90660f2a17dc54707aa0f4c1c780870372060c01980350172065400b80130022034c06a81050a4a1ebc7d78e071f5a3ec427284e71f6a48b44f3848f0bbe162c2d085ad0b4e0bec1d281c905560abc1e5883110661e1c3bd88e50fa2055c4f989f713ea27ac27a86ff0e7d279e0c180130f5e00440dc8105010e034c7d68e070a4a151c01980350172279c11a83ad0fd6093c7d547af802206e40828015002e)))) (q (q (ReplayFast.packedGroup 6 0x2fea1dcc33106460cb419483e3061214b407583b9091e0d942a38417182e31a46318c650eae144c339856309e5151e0868c29181e309461685630a2619cc27b43b9861231846098c2318ba1d5c289867311ba0bb461a836f04262ff217dc33106460cb4194830916ae2d645b4875711ba03ac8f98b630a2619cc176836f0db1075e0eb8b5d011a301a0ebc1d7032a14b407582fb011a3014086841718150bee247836516d22d8c5b384170eae1ffc5b241d783ae02340478c0883af2d540488b608223021c09b8183006e00cc01a80b90176065400b8013002a004408881d713f2288c046817702f2023c50d8a270d1a287417d87510eba1d7c8f6923f14610bee50e8a23091e066417182fb14520d0c28485c50b9a147c2958a2b14620c5c33984f70ad61ec451243538cc60bf21a1ca29091e0d9420b8a2d0ffe28aa17dca230a4a2874511848f0332160c2ef85ad0b4e28d45158753021a287c1d682fb07d609cc0de8a1906de0d0c51883170d4e494a1a1c35302c20d0c7de4353a0920d0e27384370de90bee5118389071a06f450c91ed0c5228941fe81632091075e0cc819509f216f407480eb01ba14242e285cd0bae14bc2918b5d1822311c6268c49011a023c3398757062e04343ff8c07188a13dc6108c4b0ada0eb4627838d07d61b941398639049a05840de830505fa3f0c32e86c48223021c0cc8137006e00cc01a80b90176065400b8013002a00440eb8111140a02340bb8179011e2924543827505f60e141a183eb075a299c0868a8b01c6107400743438ea21d743af8a93152203dc3c38a8885f709d40cc8a5d0a8e0bec1f587510eba1d7c549923f15210bee1bf81c98712086a088c011002a004c00b80bb017200d40198037026e021c0eb8199030606540888385068605dc0bc808f039214242eb851f0a56149446b827510da0fac1da83a7075a1b2c45383b914de2acc540923114e62abc07182fb06a50ee61da83ad0d962cb413a810d0fd629e453a80e305f61a9c1a9c82506a50726047817902ee06540e483b90ea21d743af80f70cfe105c5538aa915421e1e28987868cff09d451b875f0eb61b2c33f8a6f156648c4532467f8ebe1d6c0868a7914ea038c3538a590cfd229e536810d15590ee613a838503320fac1da83a7075a0ee459688a7082e2aac53f8a6b154e1aa407b8aa10a2629cc552857d0b3e177c24a8a43152d229e1c2819904ea0fac1da83a7075a0ee4596886d091e0d9407b87eb14de2ac45598a81155a2abc289923114e51fae0868a6d0ffe29c21dcc617245a1a3c60f86f30cda1a2420b86a515522aac53f8aa10eaa1faa0e4c179011a06540e4841714a203dc527850b07721d443ae875f14ae29543c3c66f0ada13ce2e0926d09990ee6247836514a61ffc3aa875714ae2954344922c86870e140cc819511ae09d451b8a010686175c28f852b07d6283450983b50d561b2c071835316a605847f4435396a641d21a1ca3714020d0c5048417141a0d4c50986ab09e60ee45064343946e280413a8a450ea21d6c3ae875f0ec2285c50a8a13142216641ce83110d52478447287871062229c1e5864d06ee17d41a189fa948b28dc5008275070a06641f5838f076a0e9c50b8a030b32291c5268a130d5203dc5058513148a29cc507857d192529ce3a985630dfe27c62e089f10e7d29363a98617245a1a3c379866d0d12282c3528a150fd70db437d856d0fd5291e1c2819904ea0fac1da8a170ea60e3c51b8a01141a1ab460f8a130d96143c07b8a0b0ffe283c2be80e3148a19fc4128b5302c2118a522c5990ea612545038a438ad649824f8d24f10ed235e0e4868d81c64972279c75b0d9629921dcca130eae123c1b28a0f0ffe03dc5054365833229321a9c48f03321d7c30b922d183e1a3c346843f0b5a10542c385de8223004400a8013002e02ec05c8035006600dc09b808703ae060c0ca811102ee05e404783b909e614242eb851f0a561494521886d146e09d40cc88d714de2ac4556830b0eae19cc46e82ed15020d941a948d784ea06640868a7514da1d5c18b8a470ce61ffc1f584f714e215ac17d8a6890db2a8c51b89f089e709d4522886d091e235c20b8a37033213cc5378ab10eae2374540837f074e0fac3ad86cb15661aa453244f3821a29d452384f30eb629e436586a714cb3a0c52cc1611c5913ce0cc83eb076a0e9c53c8a650d4e13cc5388a4d8afa30e2523c3170eae0d941c683cb14ee20cc338877b13db207415d486d84ea066451b8a6b0616291c4f68aa70eae237453f837f07d61d744368aa8948f0ed41d38aab24c629fa522ca5f082e290e530810d14b628de1d68a4c91af09d43af8617245a27b420b86f30cae0ed41d686cc877302340cc81950392290c24783b90a1217142e685d70a3e14ac2928a5114aa293c18b867309ee15ac52587b1951a11823b6c13f20910ee6247808d02f205dc0ca83b914aa1d5c18b841714a2043443987b10eda1d7452b886d86e647da3b6c1990eda177a3d8c57d0b06294c3ff8a4e8edb0c5c3ab85a10b5a294c52c86a709e6291c510827b10da28da279c3170eae13ca1dcc48f011a05e40bb8199032a1d7c30b922d082e1bcc21f866d14a21a942f6810d152a21cc52986bb14b21d4c3ff8a4f0d0e235c52b4111802200540098017017602e401a8033006e) (q (ReplayFast.packedGroup 6 0x84203cc7610eba1d6c6948d23144e1d6c3b08d230eba34a4412875b0ebe349c05c8a79063a064c03c8d030a2e1d84691848702ea1f0402b807b00ea2c544e282710ffe1e8c3d3877b0efe1f4441b887d10e51f060ba875b0ebe349c3ae8d290f8219c466b80b914f20c743b08d2300f2340c2fb8517090e176c2e883e707ba11ac11983ed034a06cc2188c31109a09bc0fc87850ff51f063ad875f1a4e02e453c831d0ec2348c03c8d030bee145c243875d1a521d442ed85d10dc2188c4628d0d0efe212c0ba8431143a0fb423541758eb602e453c80791a0600fc3e089c4817305d43ad87611a461d7c69380791a0617dc28b875d1a521d441f383dd1452286c07880eb19ae2c541b983170dc202e445f82330ef606944f64a1b82ea1d6c3af8d270eba286c6944a298eb61d84691875d1a52289e3128c84943719c450d4a1d80ae1d6c3b08d230ebe349c03c8d030bee145c2438751063a1b84460877d0172064c3d28b1500e2271413880c08173015c3ad87611a461d7c69380791a0617dc28b875d1a5202e431189c500ea343250dc0f119ad05d63ad87611a461d7c69380791a0617dc3ae8d291a2219bc0ba802911af104c90585ed1e0505d63ae875b1a521d7c6938d110ec2348c03c8d030bee176c2eb85d107c6188c686846b00ae1894642807500f6271458a88d702e923963b0875f0bce186203cc75b0ec2348c3ae8d2900f22092453c5ed10db00a420a486b8bb60fa41f380cd013e028432040798eb61d846918079186221b43ae8d290bae0f8c3128c850f82271401e88a681c3005c1fb40798eb61d7c69387611a461d7469485db0bae17441f1862511ca32143e089c510d611ac21f805700f201ec2fa8b1502ea344407080b90ce2335c07391e7022103863ad875f1a4e143c28d8d1914f2106c070800e81731d743ad8d2906f215d43b08d23091609c40ca875f1a4e1d441f480b882eb1d743ad8d2906f215d43b08d23091609c40ca875f1a4e1d441f4866f0a2602e637088bf11821dec3be87d10f4a21ec0ae80bd0b8204740ba808901722ea2435c75b0eba34a4472875f1a4e1d441f683fd1a2219bc289856d143617d437088bf0ef621ac2664a1b87ce0f8c50cc20f141700c4500c25303c521b63ad875f1a4e1d84691875d1a52176c2eb83e707c621b42fa85f9186210fc10886250c4617c46428d0d03660ff466b86a30ce237da4fdc509001d279e06087a50efa1eec08c48738eba1d6c69487510b920fa41ea857506f217040ae83cb02f604748cb486d8eb61d84691875d1a52176c2e886250c46321468688e510e621b4235805700ea01ec4e28b15032a09c42ba83790ffe1e8c3bd87d102bd23963ad875f1a4e175c1f188d7863a229e27c8a7890e71d6c3af8d271a22144c3ae8d290cde1d8469186231a1a1894642875107ce0f7437088c10efa1e946f987c11bee27142f382710d461ffc11981b30c351ffe02b8075138a06543ff486d8eb61d84691875d1a520ff4412c6231a191ffe24580c08fd722fc3e9c8db11b11f062ed83e907ce01d406744c98cde144c2b686e1099249ac45f47b18cb6455a3c4c7e50f0f21d4423476d8f0a1f0236cc2d70d351a3637e8e868cff178441f854791962212284c5d107d20f74068816a89ef45ac11944f387ba0f5442983628997199c1af80d705490f0e029844886cb17bc32e914686871d843af8d810c4636ba188c4ab05f7001c43288a50edd0bb62ed85d7004a10fa171c8cb0f11075e8c181d0837303d40a5418381b2003a09bc75b0b5a177a088c27b0366081a05dc50f0eae0c441cc86ab07961b7c58b883481730f542e48188810f00dc0198035017202ec0ca8017002a00440c18137010e0664088830907c6075c0dc89f9144602340478a1b144e0b8c24782fb14520d0c28485c50b9a147c2958a2b146204343ff8a1f145a0c7c50e867309ee15ac5128a8d08c601ec0de876d24b906e60eb83d706120654058832706420cbc1b281b9011e132c5338a8714ba2a44086875715160f0c20e852d0a8e2a24289867305da0dbc1b98a3915260f1c2c484f28a8f169c1f181990b061474279848d0bbd14b609e800e89e70f5c0cc83b902d5132e1978321064e0f8c18484cb09e614b420b88a714de298455885130ce60bb41b78a3f06ce084c540452d865e0c84193830914be29ac5538aa10eae144c33988dd05da29fc1b78213147913ce0cc84eb021a229c5358a5b14ea144c33984f7091e1d5c2b0856b0fd629a42d087b08997132c17d8aa301ca2ada265c321021a0bec53541b9865e0c841938309032a28144ff8a0114261d5c46e91f30372282c289867305da0dbc8f541b9865e284c07281b90a1e003c20d8a0c8373160c1978a130642280419389ff07c60f5c1848195016206e426589fb06de0d84176866d0ce21cbc50a41b98b060f5c0cc816b03720ee6109808086cb0c840eb8a2f10e6279c1b2808d021a292420b8a5086cb075c51789e7064221cc197832707c60f5c1848195140a27fc509875711ba47cc1dc8a0b0a2619cc176836f13f60d9428f8a0d0ffe13dc507856b02821f4a1b2c48f082e0d9450687ff141d0ee651789e705f7039492e41d787c60c240ca8329065a0c8c19881d705f605e404783b918223084626875711ba30cc0758c470a2619cc176836f0426) (ReplayFast.packedGroup 6 0x17e462840eb8ebe1d7407580e902e9239629d875f0eb6175c2e483e907c60f542f388e5108e106c32b865d005e00c4182818b09f201e415d89d7157a1aac55949d78eb6042c0838be692bb1d743ad85db0bae17241f483e707c60f5401780cd031613e44f08bf9157e21ac472841b110b04246d6486b8eba1d6c3af8dbf0ec236f42ed85d7087e35bc2fb803f1be5211e3af875d0d3603dc34c453b8a76003400483e3108e0b5c8f24847801201c4423807f107d211e3ad876110d520fe3ae875b0ec236f41f383dd04661b6e3138cb68a77003400483e707c60f741ea853b243603f229dc00d001214ec34b80fa81771d843ad80ba8d2f0f9c1f183dd07aa486a29dc6a300e20b5c34b80f100621d843af85db0bae0f9c1f182070a76186c21f453b87c60f9c103850f8c46131e3b0875f0c421d6c6dd8abb18ee35a42fe82e1808637ca15dcee305ca3b2205dc6230c5232ca038c7610ebe02ec17084c700e2179c15d800f0eea186a15dc53b00e219b415d805705c217d43af875b1b1e1d746c887510bae17241f483d501a203540c38bd5031e20cc59c857506f2057c3e8877b117e1b8436d850f0d4a141c6be48338ebe1d7407280e302e91dd61f383e315091a8e27388a689930f8c1ea830080e314ec3b0875b1b161d746c88625193e0aec351807113ae122c138819502c21324143805705c217d43af8d8f0ea217241f483d50eea35e4289866f0dc239fc460877d0f4a02f40b7818717a91a8e26380bb0eb61d846c5875d1b221324069800f0576015c3af8d8f0ea2176c1f483e7167201fc0c8857506f2057c3e886a30ef6316c419826f019a027c04e8ccd17aa0e7c18d83ca8eeb0b842fa875f0eb6363c3ae8d910ea203ac07b8a9f19ce146c3ba46a38bb60fa41f383e30d46081a3bac67106e60adc370881d11b622fa29dc75f0eb6363c2eb83e3063a13e454f44c98ec21d6c6c5875d1b22189417085f5017625743af8d8f0ea20f8c1ee82d919ce19c418b8ea5107e079429d84a1099235e426d8ef1003a1fec1fd453b8ebe1d6c6c7875d1b2202ec1f183dd05b2339c3388dcb062e0dcc15d8057098e0b842fa87510bae17442e48efb0a7635f428786e1117e1dec3e888d90eca13a46bc856d0946057c3948d8516721bdc0b085588a77131c17084eb0a761d962f48437082114ee3af875b1b1e1d746c880bb07c60f7416c8ce70ce23bec41f81e51b963a9418b83730ec2362c31282e10bea25743a885d70ba23bc4274801d1af206b4289856d0fba1f9437087650eea22fc460885f108e1dec3be84ab07ee236443d84870e5214ec2e0483f8eb602ec1f183dd05b2339c3af8d8f0eba36443388ea518b606a43b082e10c42109c30d85e91de20fdc41f8765110a25742f049c58ec21d7c466c5e70c3521961f183dd2479205e32e91328f0b1e143d542bb87ce02ec3ad875d1b221d846c583dd0575131e05d875b0eba36443b08d8b07ce0f7401082bb84660aea170c8cd01761d7c3ad8d8f0ec2362c4328c5b0bf23a8c40b83dd07ce08cc010800f05c204744e28ec303d237ca170c2e1119a02ec40b875b07ba0f9c1198021001e1d7c6c787611b16219462d85f90b920fa41ea8e7b02c20d6c03f8149013a062a170c8cd0176205c3ad83dd07ce08cc010800f0ebe363c3b08d8b10ca316c2fc8dc904de0c6c02b875d1b221d442ed83e913da04740b08b3900fe0de426386a31dba0f8c1ea8ec305c20bf403c49ed8ebe1d6c6c787611b16219462d85f91dba39ec4e28ec310a613cc784833d1a7527163af875b1b1e1d846c5886518b617e473d85c907d20f5401681871ca205bc5ea48cd8ebe1d6c6c787611b16219462d85f91b9209bc18d83dd07ce02ec40b823300ae1d746c885c907d20f540688e7b030e2f540b888cd167201c406e89d7153e222e01e8df290cb02ec1f383e30421205e3ad875d1b221d8415d8d8a81771d6c3ae8d910ec2362c15d822d01751dc6073800e8db317bc8e140bb81761d7c3ad8d8f0ec2362c2fc8c5b0bea0f9c1f19127041d0a362f782d7230d02ee3ad875d1b221d846c580bb19ce1b6414685eb0ebe1d8430d46d983660aee3128c9e851317ac3b0875f03fe186a05dc75f0eb61d74153828d0bd625743b08d8b0bb60fa41f383e307aa0aec1b2869b0cae196c30d861903fe033c17f89d700f2065413885e1084e0a9c3ae875f02ea12fc3ad87611b1636443128c9f06e6363c442888b0eca1dc441f886507e61b641448d3b042646cc05d84a7086e3baa36cc4bf1dc6271476c42bb8eb625742f088850eca20fc3af875b1b1e1d746c886711c520a342f587610c32109c6fb801307ee10dc778428d8ebe1d6c6c7875d1b221d846c58625193e0a342f781bb1e0619c4673428d8eb61d746c8895d0ebe363c15d8f030ce21c743378f090db21994333865f1df23b747829195102e219414689c58d56129a36cc75d0eb61c4c199835d0bc2455476e42bb8eba1d7c15d86d8915322142f042bb8cda1d6c3ae8d911c4a06943af8d8f0cb2196c78482d70e46339c0ba84e7097e0c5c77c87511dde006c1fd82bb107e20743b2877b10be22fc253850f0dc121ce02788258bc244ac22447ff81a2003a3fdc78903591f063e888db0f711e8e3bf88a88d4700b4066469d9a761bf46c241758d46178c34e40b98056))) (q (ReplayFast.packedGroup 6 0x193252fc0eb0eba1d6c3af8dbf07d217442e483e707c60f543c0800f01aa155c0c38db717f2048473d8a4f8bf2084463e47818eba1d6c3af8dbf01d60fa42eb83e707c600c4104811b18fa222c55f45718cda22fc52b802100ae1d743ad87510ba217241f483dd07aa003c41980d501a6061c5278cb715fe0de40c8857502be1f5c3c088e10e521bdc1b185590ae1293e1ea85c907d2061c075875d0eb618945fc8a550cae293a52ac75d0eb6175c2e483e307aa141c1808dad021a01e2527c75b0ebe1b1c893850e949b09440574a4981d61d743ad862500be2d423fec5ed0ff928f63ae875b021636b251ac0d122d513de06884f6946322043eb49dd8cae179246cc5ed0bc91dee3bd8b4b164a04ac56f48bf85c2176c45f477b8ef62ef40908d4c919b0ff423545718eba1d6c65b8b77195a15c4646484781d61d7c3ad8d550bf2310a3bdc127023e2fba130cec31e0a0b9c76e40eb94620984075877b1c5103ae3ad8761119a2d3c13080f301d61424007875b0ec2211a079c75f0eba03cc07a81748ef71dec3ad87610bb60f9c1f48261019e277451885d11bee02cc72a88d90052118a46cc75b0ec209844668b4f0a1244f23bdc75b0ec2176c1f383e904c2033c4ee8a310bae0f8c1708df711b231dc01e877a94631d6c3b088cd169e1d746de875f1b7619bc3388a3c91b31d6c3b085db07ce0fa413080cf13ba02ec170875d1b7a1d7c6dd88d919de19c46fb8e290166395413083dd0eb61d844668b4f0a120f9c1198027227902ee05d8070919b09843ae875b0ec236f43af8dbb0bb60fa41f383e307ba0f54067921b13ba2aec466807100c2375c01e8c7705c238a43388cef017623661f383dd245123362ed8261117f1744233486588b238223e0c51303220c7408c87c102b5211e5188aba903b00a400747eb85260d8a3e8c3790aea1ca43f586dc8ef713e455d447d8be2104a15bc5750322057a130c75d0eb61d846de875f1b760984677867114aa2fd434b8abb063a146c02b875107c60f54083807908fa0c0435286dd117e1dec3e8877d169e058415b477d832615d450e42b78eb61d7c3b08dbb0d2e2aec18e851b0ea21d746de826119de19c452a8bf5020e01e41f183d508fa0c0435286dd117e1dec46c881d06e6008451a83dd056e003c41980e51cfe367c2b687290dee0cf4527468d81b6003a2b8c1210d19131e33186c684c3098423ec021146a3912130ca4d0ec21d7c1f183dd04c211f414488cd05b111f6130802107c60f74423847d05b217c4432447d946a29343b0875b04c2131c0f0884714aa2fd43af8dbb0d2e2aec18e851b03261d746de875107c60f5433685ed06021a9432b86c50dba1a6420b88c107fa36543be80710b3611f443d85708fef22ac3fb4a2d8042219611681c0908f098426385db0bae10fa263c697098d09863ad876107c6211c9068cb307ba0b640d28a5517ea1a5c55d82611491211e3ad876114aa2fd43af8dbb0d2e2aec18e851b03261d746de875107ce0f8c1ea866d05ae0b84432810700f20c0435286570dba22fc3bd82110bce211c5a78575145921963ad876114aa2fd434b8abb0ebe1d741f183d50bda219434c86570602292252ec75f0eb633e23fec75f0eba136432d869884c31d743ad87611b7a0ddc52a8bf5149a1d7c6dd869715760c740c980570ea2074c667839f04c21ff252cc8c30f75028e2ed83e907ce028c0664a5780421ffa52aca350042003c528c0d114a1294e010800e906b20d41e54a518b920fa41ea8186949f0d8c6a84a4d804228d43ad87610d2e2aec00787610eb617241f483e307aa0344069818705fa2fd4524c10700f1291e1f183dd01a60b62522c5e90c31290e3b0875b0c7928fe116821883ab1d843af875b07ce0f8c30c85eb03aa18f22b8c5710b8128c63b0875b0b920fa41ea802f1461279e0c989e6946b00bc51a4a3d9b3e03dc6774a31831628c45fa4a398bb617441709157146f17b42304a358eb61d842e483d507d2062c5fa8697157628c651881091b5128c63ad87610b920f541f4818b17ea1a5c55d87610eb6176c1f483e7083a106c6ca80cd1ad2277401f808f1bb528be2f586189007200c0ae4a2d8bb617443e88a1d00ae11aa3dfc8810f7d28761bc815e9437035425c49d78f02064c3df811891cb1d843ad89d70bee23924ebc7610eb6275c6b4488b8bf2222a3bfc77f0f4d22d606a80d306c6155c38848139026205e46788b48edf0cf48a94769833e068c74a46db8ede001a287c3e307aa0bf2264c07f04650b86351875f0eba0b842f3881714362874287869b0cae3bcc26482e900f1143e038850f05c2179c3b0875f0c36186421381e507c60f9c50d8a1d1bd6068c1ee83d5054e0b5c74e883f002a00840d787df0ed21e2c007883300fe02c402340bb8ec21d743ad80bb0db636f2514c0f90ee120fe1f383dd046602ec41f4a278a7e12a250ec45300e1286e40b807108a63b5240bc75f0eba205a170c50f00e20f9c1f183dd07aa486c170495d81da003a472c5fd18ed14ee2f781c285c3176c2eb843f0ebe1d742e483e707c60b8410882d70bde05d434d842309ba195c28342e18bb6175c21f875f0eba1d6c26386231b7e35bc55f8c7d0bee0b82287c0710bb6175c1f383e30d4614ec4ae88e5087e03ac018820f0a1d27b62298ef293af) (q (ReplayFast.packedGroup 6 0x357a460c75f0eb603ac47288c10bf635b251cd18b095527ee3b0875f13f646b467f85f91a0128be17782ba93f71d843af8c2b185a17dc6104979a306073a4aecc5f18c217dc62248c18ebe1d6c4728c7a917f17dc634488f9d7e0b9c76c41d785ce075a445c88f0bc122163b0875f0eba18a4313886b9b7231d42fe8d66909b1d7403c8cf50df233da425c6ff0dfa02ea41fc30505490d0e1a18db28ff71d740388d390df234d23ecc4531ce11f5e43285450f77116471847a9834247023d0c08f01222dfa3cfcd831afe189464c409b82de026c003914b0f3d1a460c8831902311a0634086910bc91b6624f828501990e361c68730878b05f43ec88e70f421f3c05e83c502b9193624a85790bbd15ce3ac864c8197127406544f38eba0cac34486f0890f198c082c0db097903fe082800b01fd0fa62e185c708cd07560c8836b024e056a0afc02715c5046e0ca80610ae6057a076c007235604ba06fc65b01aa137425d40bb8eb61d741f483e30bae046c55f80bb11861eec2ed83e703aa033c4f0875f1b7e146c18e819501be31f401e811881bf1d6c3ae85db07ce0fa40ea80cf13c2037c1f185d702362afc43580ed005e1d7c6df87510a360c742fa80bb1186230436f86a50b920f542438289004e0c140078d29147a03542834487805e176c1f383e9019e17241f183dd07aa081c12881e3014e0c040c3835b085f08cc10a40bb8eb61d742ed83e707d2075406789e101be03ac2458271032a03b404485d10f4a02fc202803d18fa11ac6c880bb005e20fc0da88be83ab03b406f875d0eb60fa42eb85c907c60f5401081d514ae003c06980d50236061c4ae8abf17f22954352842f1ade041c0848d291b5a121c17e442f8eba1d6c3af8dbf0a360c74076808901d61d441f183d50bee010c36f8c7d117a239c40281071a522b8417e8cd1038e099c1cf823a83ab00bc07640df82ae03b401781d5001e034c06f41d58056075206fc0eb0eba1d6c3af8dbf01be35bc2fb80ed005e10bc2f88a3501d61d743ad875f1b7e35bc2fb80ed005e0f8c1ee83d50db213cc1b18ec304a2179458681e28db339ec76e80ed0eba1d6c6ab833d1e12214c761850984a20872243c4171499037e076802f03aa00ac3ae875b01be31f472280ed005e0f8c3ae875b07d2175c2e483d5146a061c517875d0eb62fe4076802f07c60f5408389fb1a52105c57080ae81bf07542f8802b0eba1d6c3af8dbf01d60fa42ed83e703ca070c0e080df157e222c4f080cf00ea45d4073841483ab1d743ad875f1b7e03ac1f383e3042231f42fc842f00523912076c75d0eb61d7c6df80eb07ce0f8c28481d501da055c5278e5082af1d843af80ef886e2912076c75d0eb60fa42ed83e701da03344f040ed890e035407687a9097e14240ea8e3b1c9200743ae875b12f2008407780f51bb6380c55f8b51007e00f402f87fb07f103b60ab81d51caa142424380d50eba1d6c3af8dbf07d217241f383e307ba0f546d0867319e20b6433484b903162fe43eb80ed1bb62afc01f803d020e35bc63e8d29082e081c0e986d88faf2134243c1d51c92055c72a875d0eb6175c2e887d71c9907561f485d707c6046c3ae875b157e1d6c3ae85db07ce0fa40ea80cd13c217241ea818b17f2023c6cb8417110910be0ab8f031d461d743ad83e307ba0b6476e82b119e1075651c80eb0eba1d6c3af8dbf1ade17dc6f9875f0ec218642f481d50eba1d6c21180eb1ade121c6df85170bee10bc42588ab0f7a055c1f485d70b920f8c1ea818b17f2063c4ae85031bee046c6fd8abf0daa0462524ce4505f928e63ae875b1ade0fa42ed85d707ce0f8c06689e1007e28be08d8abe8a1314243ad875d0bb60f9c1f480cd13c2009c0ea85d70b920f8c1ea811b03162afc5fc803f007a35bc63e89fb082e1b640838d291c8a2b824fdc75d0eb62212284c75d0eb61d7c6df83e90bae0f8c08d8abf0a360c7428449c58cd217924aecdeb02ae37dc3ae875b0bae17446f787d789d213146d0450981d61d6c3ae85db07ce0fa406689e1091609c401381d50ebe36fc08b89e70fae17d42fb85f910d635bc2848c7c8faf1d6c3ae85db07ce0fa406689e1004e07546f987d7086e22fe02b875d0eb6176c2e889fb08d62d440308d90914f0c6c0fc484d83aa44fa3ebc7610ebe28ba3d5c661226d10c628d848b04e206542fb803f018210c43d5883d1099142602b875d0eb627ec5a88a4900c232dc6c881b307fa040428481048f53003c0eac0eb0eba1d6c3af8dbf0f0235bc2fb83e90bb6175c1f383e3019a278408d8abf007e37cc3b0875f03aa18823c0c419234d1b663ad87610c8115c644087a8880b09c424580bc8803100420288a685c3035c007415782ae15c40ab875d0eb60fa42ed83e707c6002436c8031005e081c06689e1138a1e020abc157117d037e06f895c82b3195c90b415781d61d6c3ae82e100ea2784245827100f62d44010805707d217241ea87d702b2047452b87810bce00bc3d38d9702ae062c5fc47a78ec21d7c20c861882af0654047859b017a1e843d388e711561f643ea817d0776055a0acc15914bd1f5e3af875d0bb6174416b846109ce05d20acc75d0eb61f5c6db83e90b920f542fa8159030e2fe23ebc5d10b92156c2ab865914710566075848b04e206543a88569024205643eb8881115a) (ReplayFast.packedGroup 6 0x468c5724cffa2a21b6a67ec665097612e427d854c99f711d463b4cf98e321c441c0873299ef074c3104cf3870e1cca678c3250de133be23a84390841339e3328a1a8f13036c151430787ee1e240d64303860e0f3c1814ce185de2fee89286b5046a2fea66fc1f1039d337606a84d70975335e33280d509b6286c25d840f09f610cc2a64ae5884e2b92669c4db2415334619786f0998b331425d454d8a9215342ef4ccf8822113c2244ccd804a1042665c2ef154d332637388a8998f136425c8cc580161052661c6650979030e061807c998344e41fb4b63894e218c42f91a3227211245b183f29973109c2104cb7a33e0fda659c03114ad32b600b876a993f12fc4364c93a38a12a2648c659242d2f0e2a08bc2991b0ba461a4c87882a12fc2544c858062314263ec2ef022931ee224913b07ed31de219842098eb10dc2104bcb83d22f2a639c48d082131b600a87f298cf0bbc8924c61a31212aa50eca1d1175317e3338c4498bb1f6c4154c5b80521042628c4370845313e22784bf082931362298824989719fc0704c498bd2009490584110a3a15fc2ef4c478a421bc2622c5e90bc9310e89d84489873007400a8f5e986b0ac48904c3385b607940f04c318da219ea616ca1d0bc130ae08991b50db530a600b87f2984b1fcc60fc8192241305e1a582a293cb17c44f24c1589320332609c2d5038930460fe8300981f1d1c31d4c0d8cea18c2605c24d03f6077a604c45f0829301e1d7818a81c3114c0704c05816601aa601c2a70d3d2ff61668ae097eb12445fa4bfb8e6a190a572cae508412fd614182ea97cf2abc3174bd583e62f2e00a81ac979313ac2368424978b1504210842308da13ac5e1c44d238a22925c5d1a308992dee21383f696e30e2c3994b69894e45fc8904b63884e2d86236842096af08d4322863e96ab02cc009876b0f2a01aa5a9c2b12242457c0d84b51803206b25a7c65911b12ce64438b2d902e1aca594c4c5094d2c9643f88ee962b1c6c322862a961b17c420a4af790161dda57ac16101092bce39a8aed8c8a18ea575c44f08b2114c7e58ae78be200ac20a4ae588da1122570c66706be2ab606b82a2943b219c25349e58056071246dd1c50895233e253919107f5232e33a828e918719648e548b781a22ab2459c459089122c6322862e9157112489d83f2905b20b42e048a58a8212aa44ec6b509561cd42988718878b06441e247d18eaa1f42449c32113c922460c891de8f8315bc3e046918a2a1a42440c191143921d6193920090bb0c84570483d8ebe48b2370c7570dc11b7e3ab86de82bb06440ae415b8322056a39fc7530e7d1d063a987408e771d4c39d473d8ea61cf236ec7570db906b60cf81ac8363067c0d841af833e06ba060c195018102f60ca80bc8233064c08c47298eaa1ca200fc83d003d20b641e882c901f20f4407482f910221723edc8810fb5001e4178006903720bc40d47cd905e1f323dbc82f0f6d1e6641787988f1f20bc3c747cb90ea1f2a3dac8750f691e5e43a87968f1b21d43c6480b9156202a410c8c31041209e46d8826911b229445947c9914a1f22441c8b711391e5645b879490fb233c449478b919e1e2a43dc8cb116121e646588908bc322342f045c19106170243bc87d0b8120e643d85c0906f21e42e0478390ee17021e5c83907951dde41b83ca803f1e0c00f40078eee001a3b3c767000d05f60c7817c817f065405f4ae383464562147c1a3051d073e0d081ce839706840e541cd8342073255fc75f1c1d0e363ae838c81970674065447d805611f2202c195080907562b481d482230c9c0884abd892a2bd255dc02323a52ade3ae91ee95670c9c90640cf833a033a064c19d0191031e0ce80c6819b0674066416b833205aa0c5c1970315061e0cb81868e671d7439946f58ebe1bd2379c75f0de51bc63af86f08ddf1d7c37746ed8ebe1bb20c2c197030906260cb81888e9f1d6c3a747318eba1cc2397c75d0e5d1cb63ae872c8e571d7439546d9833a1b621e3c389078d1fd646187f4955f1914236863e90770f2c2e08b2910752ab60b0814e906320c41e54aab879620f441d4aa988f200bc2124aa7834245e204dc05101352a9602a8aa388a64502473c65b0bc920164738804954308cc10c4a9f86662a5e10f821a9527094401680ae95230d6c10e4a8b83464602544c251005a078a543c36104392a1689491249503004400741ab83460ac40d54a7594ea230253fc75d0eb6464a522ca451da129ee07a800e94f31b4435949cd9792023c4e6495d8ec2257453c85fd0bf2356253cc7610ebe364c2fd8d5a94eb29d43ee48b9914a22e253bc19f2335234e45288d294eb1ab44fd495d8ec21d7c4ae4a4d8ebe2934539cc6f0bee312a45fc35b05491f763af88bf0fb923961778ed0917f1d7c4729169117d0a460d182908fbb23946b085f91891151e2f085470fb929c629f85451ced29be3af875b01d636d42fc8c7294db17442e4855b14d703642aa484d909a212c3ae8079109a1bec68e4a698ec21d740758db10df6351a532c2bb13f5297e2298eee94ab01bc1194a4f8346454a526c7610ebe358c6d785fd18d907460e88773800e1dcc3f84a4585ca3b9a3b7c1a30edd28f62f080070ee62232517c2351d5123963b088e4857728bc15d82e91d6d21ae3b0875f0eba21aa472cc6722d2))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac2279195096115961f383e30ac9120e2fe85f7084e17d4241844f0c522934258c0b9096224de2298ef68963114c2f286590cbe3bc436889ec890702e42138483096245040d08723a24e3b42258c00500a6178472e8857005e2d8422244838bee17f421385f50ec2176c2e883e707c6120c8a091610bc2014c8c48857088a11b4258846118aa15965df842089631c8c25f84a909b629ea241c5f50ec2176c2e881a3000a255c49b844b08c23a9442a84bf231212a453f84db1db102e621386f7017203ac2b286f90e3a120c25885fd12ed29ee72687d9805e1082391c5db0ba2104c206802508cd12c63b0875f0bb617442e48daf1b0e15542338461004a136c20944838aca1c7405c80eb0df21bdc21387610ebe113c31484831b5e32bc2588c3f082112c62e885c90aaa17943b0875f0962196c55a8d9c8907159431480b901d61be437b87610ba21724241811d0ab629a4654862d8426290a241c5f5084e02e422785650c5217f4526871d01d6120c2ce873713da114c07586f90dee1d843af875d0eb617241ea8ef10cae1a643629169148609640c58be8890717d421380b9089e159431485fd149a1f6453d851709061c843a888370c5a47743914a7b88a63712526c761082230fc8ca8bfe8e471bdc05c80eb0aca1be43908723149a1c7422985d10b92155407587610ebe1d743ad8ef108b2196c34c815d22d21b145a186a713d929363b08b4508b20572316c5650e42145c3a8848310fe17f4227871d017203ac37c86f7084e17d43b085d70ba217243168a7b0aaa29348ca89ed0d4e141c6d14a7b8bfa159422780b901d61be421385f50ec20f8c1ea80d9169a0504526919513da1aa43538d1b1b46392418284bb006229ea5a6c5fd089e159438e80b901d61be437d86f7084e17d43b0875f0eba30f4534919513da1a9c6a284b322d21a646a08ab587de3bc2316c8c70dee17442e486a50dba0c7418b862d0f561552316c761156a03a46754565817203ac37b84270bea1d843af875d0ea217442e4886b1b7225d428b8e1d0aaa36c4425859114e222a46a7811d0dce18ac316844f090615948ca8da70d4a44cc5a681391df62fca899c19106ea019c4014efb8ea2063c1d192609b4f1d843ae85c901d61d7c6dc85d713da1a9c2838da69c3b1d743af8761017236e44ba842710d617d43d585e50cb622a4373862b089e46544f686d108a63bc22fdc4eb095502e62fd80b90e3a188c4bbca43224e096411a91a70bca11b48cb865d0f52390475b868580a644ca05cc5f70bf61bdc21385f50ebe1d742ed85d10b920f9c1f1897718f2387410f86271b1a118475280b9097e466c2aa8db30a7e458444686771df6449c2f282090d0a07128cdc4bf0bb617443ae875f1b1a11844bb87fd115221ec33b8a43224e08d48cbc7a91d8d38763af875d12ee17d470e8cc9999218c270ec44f08a6116470e91958172104270ec75d0ebe32d470e83e707c608b48c9d127041102e61f383e30171462e01080d523cd460600e83faa2f707ac0e64c79884e1d7c3ae886b0bf617dc63c517987c60f548b28300860f007418351698ba2172425685549ceb39d41474a6587c60f5417f841914c9356e3bc88969aa70b6c15382a086bf1c4c388835f0aad31060f28d5a908f31044234a6fa4ba469a423c847109629ba658c1e1057530063b0875d180217e46584c418ec21d7c3ae916910961be46a78d530bf231028b4c75d14d245a42fc8c710df630ea8b4c75f0eba36cc37d8d48a2cb175c2e480db0a0d45560d1888898c3067c00e91548d5f1b44357484598c221128afc819052145664698706a2af13a407f48b58eba1d6c2e885c907ba0f5445a800ea2ab19fc1fc51538fa620da8a5c7a30fa9451e06982a2a27f113c25f8ae6a27714fc25551378d823922899c1a3104921ce0d08872a25706844444ea587ce0f8c23e82109d3b0b945274e958f0e0fda602c04b180939de00e81ac96ab012c5aa4e75a2fe12a2738c46d088939262eb85c907c60f5418086690a0d39163ef9129039d38ee43e86049c5b1dcc0e74df394b204624ebc9d70795378e7168df303d6378a716c1e903e63b0a710c0710df2112a707c3250de50f260ca887710721dfc52c80bf07920462703c16b070a04021bfc58306fe05aa6f5c5770ab5376e33380d3239d375e01584109b97149428e841e9b93391c72485de9b7f19942a980d9097536f636886009b77009c0e04db7815e02a413b80ce9b6b468c2244dad81a643126d4c4f5094d368622983fb0896367e25f85310975365e00b8d009b2b185c34f4d9385ce073a6c8c2ef039d363e16487889b17154c06c8cc29b0b12441754d8185d20a4255fc32f157d35fe1c1827307d535f638c87130af633ca6bcce211c3e0faa6b7ce771ce60faa6b6c2e7039535a617391209acf1b4433c4d61892e0baa6afc5d30bba06640ce8a329abb11642298fca982f199c1618c169ab70a9c0e14d5991721fba63ec4f518f9355e24884209aab07fc0ef42dd85ba1d026a8c42901c135368d1844a9a770b2c1504d3397922292698c02b0be21954141827f038134b625f8531095134ae068905c9a53129c693c42709d6108a691c031005e400268ec0171e993466069909c9a2300c401790149a1b07640ed474986421d241804d0388a60fea680c76b196e) (q (ReplayFast.packedGroup 6 0x1dd420587610eb618f412c863b08da178c3ae83e707c60f741ea871304363974756821f107e239478485e9126e3bdc1e1801d109e457489c86e7036230341fd483f88161d843ad863d224e3b443ba83e707c60f741ea8ead046a29ba051c77508161d843ad863d224e08d42ed85d107ce0f8c1ee83d5014611842f488731da23c245378eac8eeb1f5c2ed85d10ee9102e3eb85db0ba2102c3bad1ff004608b4051821a88171d843ad863d04b2449c31d846d0bc61d7c20588b5108e002420c841d0eea028c31086c5107e3b0c7288eef0342014c62648478fae008445a840b0dee449c2f1875f0eb60f9c1f183d5014632d40078a490d8a0c1442682bb01ae0a7c06d8a4714e2179c4428209108e297a524c00f0dee32d420580a3224e0f8c1ea8a4922ca0bfc15d884c9493178c893800f0eb61d7c1f183d50d8e034c17e48d78bb6175c2e885c908a6372245ac7d7224e1d6c3b0863b0bc61d7c1f183d5004a22d436286c7083a292245ac40b0fae0094051912707ce0f8c2f482090ec21d6c31e8235107e3b0c7518de30f5120fe37b91270eb61d8431d85e307c60f544238a6d196a20fc53240a38fae1d843ad863d0c76084c051808088171bdc3b0875b0c7a096489382350c7611b42f1875f0bb617442e483e707c60f542278461080e31e42f482090816003420e86c509720c142aa88b50666235c5328a7506b63a0c72c8a712361235e3b0875b0c7a0964893863b08da3b0c72881a100a6209245ac847109a0a94130440ba24e0f9c1f185db0ba211842f4820918f2101c20586f70ec21d6c31e85e30eba32d40078423199a22d410988471cf6235c7518de30a8a1c7463848b58bc6449c0078423199a22d410d4d1b81aa3a4a672c3e707c60bb410888c09937326c6c34cb594da003a600c6251ae922163ae80711b061bec3fd47d78eb6178c3ae87d70e2621ce1b0875b0eba178c38888530e260ccc29887610c7a08d431d846d224e096473491b11c8121964aa91408faf1f5c2e885c910e6156c2ed846710ca2214600879e910b1f5c43988849803176c2e884670fae01c4439875b0ec218ec236875d0a8a1be46908e0890cb21942f585ef0be21f5c2e885c910e6156c2ed84670ec21d6c31e81b7042622144238ce4910b449c3ad87610c7611b47438ed100aa3512432c7d70ba21724439855b07ba05ac2ed84670ec21d6c31e83e707c60f54119879f10ca3ab47438e310446096457c818902422dca432c3dd07ce08cc038875d0a8a1be47328c9d044638223cfc7610eba1e7a3ebc8730eb61d8431d846d10ca1f5c5e08055089a17c422c8d4090e721cc68d87bb178217b444284591c5129be0f587a8910b2f042f483dd07ce08cc3af875d07c61c7422c8e25005203444428cb523263002442c3e707c6449c5378209110935061ea83dd07c60f9c708819f225d346e43983dd07ce08cc3b0875b0c7a350412c8d1b00a6380a6a0c3dd07ce08cc0278d1b8eb61d8431d846d04360d6c3b4882490e71d843ad863b08da17c42f78bc110e638a402791271a8a3b1a439cd411a36176c2e884670be22f045a1875b0ec218ec23691270e3a3b444398e309a8b06844124d418be22f042f585db0ba2119c3ad87610c7611b43ae8e251e121c74690c04f12b6209268dd1271a352f061f383e307ba0f5422c84531781346e2f583e707c6083a672c75d1e063bbc73d871d08a615146c14ccd8ebe1d6c2eb85c907c60f5406c80d722e2141a657c19f0ce2151c0d74c9b8ebe1d746c68625193532a63b0875f0eba36246c3867119c9320e2a084a898f3176c2e883ff08c1316602a844c98ab00741fb4c3d962e20e25ffc01d084e0fe25dfc03103c12d868b08b4da2a244825a1c7610ebe1d746c48c590bf2363259cc4f510d52ad611a8218949b008451cc16101a2040a4aec0eb0c4602ea472cf090bce3c32435c16f00a204d4924811490a3035c1ad81508e4713d451c45fd97662e5c0858a02898f08cc10d44838e4e20ea1afc6670eba1d6c2e885c906bd02e64ae80b9098e1eac7878483084e0f8c1ea9127060a23942fe44c78bea109c05c895d0e46131c428846d0aca107c43589fa90a3109c05c895d0e46131c55a8517149a21448948b39084600c46ff8cdf1da12ce605c895d084e2ad43918517149a21548c48f010ba217242aa84eb167222947434b398b920f5406b835b02a211e40c54a4d878611e472e44c785b6131c5264ab5889e24dc66687ba949b3c3c2eb85c90a0e2394522c0310845131e3af875b098d1c8e05c895d1e021c8c8938a448e473b9c0d191612312222c40d888722524484153875f0eba1c8c78681750d3612fc32b84a709ea3c3a391c2a71dce0ac47578027038607940e7872292bb179432f86670906109c1f183d5224e0bfc15d85fd8bea1d843af875d0bb617441f383e31a4a34844fd86250c4608246418d09045a119a28bc5f50aca2572258c2e91671120e89384830a6217dc07584b10172449c24185f507ce0f8c768820f1b9e17dc07585910ea231e42b38dff0342222c3bc85170bfa10ac43f87a9039e23bc1d08a4c89631d743ad85e50e2a29fc32c865f06660d8425888531d9129ee1d18740949b1aa439f49778cbe141a435d1370bc912c636886a9149e3b7a241c5f7084e17d43b0875d090621ac4ba88a90dce) (ReplayFast.packedGroup 6 0x15b459783fd167d1dc61f6805716ee2b7c03a83790aea26b40ae843114622f3447083fd0e5219bc5f040798c5a09842ed85d100e2119c02b80eb017618943ad807916ee2b7c03a83790aea26b40ae840502f71dfc3ea40798a360c740c985db0ba201c42308467004a015c07580bb0a2e1d6c3a88107021201e43b880750f3e09c424584050f4a1dfc58b817b0dba1a9435a88b922c2003c8bc896a82f71c9c392877702f621da3cfc75b13b244dc28747718bb61744038846108ce009402b80eb0176189407085170eb62bfc1bc857502ba28c447087290cde19c46528771190118b62ed85d100e211841f6846700ae03ac05d86250a2e028c3af875d0eb601ec0398b77148226dc0838109086201e46538c95226e105c1fe8699194202a4652808f0cde3952130c5db0ba201c42308467004a015c07580bb0c4a145c3ad8751023a09841e3807316ee29044db800f031e05bc0b8831d04e21014071857119020dcc1e542618bb61744038846101c2028c31687fd0f3e098436891a91e1909862ed85d100e211840ab82608f3f1eac070867f814646a4787462d823a02ec070875b0ba217242ab877b06661e7c316866f0cfe01542ed85d100e2118428b875b178a15041fe8d9a8f3f01544ae85170bae17243528507084a11b4224885522a236043cf87b189ea2f0a3cfc0e10a1e3c043338ed88c5b174408e85c90aae02ec070875b0c5a150433fcefd0a1e197c780462d96962ae418e851b0fa1143e05185e485db21f440b860518661aca038c95d00e1075e10f87610eba44b43cf40e183ae1d7c3b080a30c360f9c1f180e1224e081a144c19f0cfd03860eb80a30ec21d7c30c842705120bb4070850f0f621c746fb862d1d8d1ec62ed85d103ae055c230845300e21a943af875d07c60f546c686a9060a342a287c75f0ec2028c0eb861b03ca18640ab875d0eb63bc475d871d034202ec44387a9225208d40e786410d5a1aa43fd40e185da075c14485db0ba2055c23080a30ec21d7c30d86f70eba175c2e480e11de63bc43d5871d0aaa13a4775853f1b0636c46d98d990c4e19cc655811119d903860eb85f502ae028c3b0875f0c32186c0f284270bb6174423082ed08a603842ed85d103ae055c23086f70eba17246fd8df70f561c742aa8def0a7e360a070c453002e038442088430f16468c02480470a1e1c7471080531486096472a450f8ec21d7c3ae8d890a1e3632316c1a11895143e18e851b091609c436f85730f4623121b2c1a112f10bb605187b103ae0a241b2850f14ba176c2e8815708c21bdc3ae85c90aaa0bb429f87dd1dfa01c444786f91a150bb60eb828906ca143c52e85db0ba2055c23082ed110a213422989ed1d760b9c76a42ed86ca1bdc28b83dd07aa28d41b141d785da1eac051862d03ae239c78541d78c5a0bb40519127148608d42f286690cb63b1c76f81a103ad212e0f881cc8c5b1c74176884b0c59219601381c29097028c05c87ab0ec21d6c1f183d5224e290c11a85e50c7619a417f884b1d921ea40f88dfa909702ec3af875d0da234946b586ad0ff7105c6d5462d85da09863d580a3224e290c76182350bca0684334888704c22a12176c5170c5a0bb477c8021001e14fc2e886f70b9215543ae83dd07aa295c0698e7b06c63b7419e8a690346352c311878085db0bb43fd47819112468c8b091890f021112176c0a3017218b42e886f70b9215542ed83e707c6009401182ed19ca1184108853f0df21f745a147fb8ba21bdc2e485550a2e003c3fd884b224e028c3b0875d0eb6290c12c85e50c7611b443281a1034625c44b98eb70df60a6c4a64865814622248c691a3097e11342228053089e105446b484b8ec21d6c8938a431d7e096431d81a11c9a11b4444805317151fee28b800f0a7e212c53880d7224e290c76c91991d7d18b62e886f70b9215542ed84670ff621942ed85d108ce1d843ae862d178221cc8c689710c4625b2439c0a3193d18b63cf862d110921961f383e307ba0f546bc804f08b221923fdc5d10dee17242aa83e707c60f741ea853f109629c46bc87fb009e11641ad8ed90346209423691a68ff7176c2e883e707c60f741ea84671af211643fd47dd88a63baa3d3c44d0f0311b42fd842485db1d843af83e707c60bb40118d651ac608442fc8a728acb00948a44517806222d43ee8031005e39042ed83e7019a17241ea818b01461d843af83e3060a3b243c0841d083618642b28ec30172145c46089fb0d5227323c0c7dd00620f8c1ea830501461d843af87a70c361e0443947a780620f8c05183e7041e1e9c8d347dd81461d843af87dd0f0218623eec7810fb923965ac8c270212287a3eec1c70fba22d61a9841d234d1f761f383e3038e083c05185d70b920f5418287dd0a0e22d44fd89c5057522d60d08f0505de221c8949125046a290a3eec3e707c6071c107802f0b920f540c581a10012028c20f846d0fba39447828a4300a60bbc11a91250fe2313442b8ccf1ddd1f761f183d5038e0c1405180b90fba29d44fd8dfb021a07c45ae48739d8629d4764484785ca4482365c0a324290d4e3af875b07c60f5436583530d8920fe6a5811f16911f5e2e883dd14a605aa3bac0a3081719742f240a38ec21d6c31e87d7224e0964205877510e6028c7688e5d0022002401281a100a624dc6808ef68eeb))) (q (ReplayFast.packedGroup 6 0xf40eb4075814601d451681e503ad01d6038807501f2176c2e88461004a145c051800f04c2055c070807903af03845219127046a1ea476840f980e2038405187610ebe1d746c38d8d0c4a05dc75780f90c3618640ab81e5084e0c1c77b417780e2028c3af83e307aa29fc2f2865f0602342489382ba81f30f9c038875f01c2145c05183e307aa084462b807914fe179432f83011962342203ccf091bfe07cc75740758ec21d7c2ed85d107ce0f742338233193501c603a802901f201c403a80110eea1eac331875b0ebe1b142758a7f01c23c3477b89371e021314467407180e201e403a80f90eea176c2e884610022038405187610ebe1d743a88a7f1b9e3c3c7868ef7126e1b4436a86d31e12186c30c81e5084e37fc1fb88410f0e1e2c2f0804712b6249c4ab827109161c9c392859d074620ea09cc28907f503e603a807101c2176c2eb85d10b920f8c1ea8177027200a423080f90cae196428383011e1e24dc0eb40f981461d7c3ae80f882730a6c03a81770d9603843b0875d0bb6175c2e885c91e1a3c042aa802908c213a477b8937098a35dc6ba8d730c4a150464b81391d0d0a6e03a802907aa0f8c180817700ea01e403885db0ba2118414d802117810a6e2e885d709d2172428381d71dfa45f45e78d71021a34120ebc6a70d52341a0bbc0750022038405187610ebe1eac28786650cb63b9c7878f0d03461b442f08f090f0e18640ab84271dee24dc1fb413d95aa041c4f940bb959204244f440758a2e003c06a807480f7028c8d44075814602ec90a80bb0a2e01d403d80e11e02295c0708e8700aa150409e85fb224e0d4a09ec517001e29b4070886310be468c8ae844b089e24dc04281d702ae37fc1168f0917aa3aba05dc517001e03842eb85c907c60f54283842508da02ec18080d714fe3a1c780813d1e1d02ee28b85c90bae141c007807500f601e403880e1017629b47808f0f09ea1aa45888b9f1a26048452b8e868177145c893807514ae05da03ac0a300ea02ec130c5e50cca197c89380d102ef145c2e485d70a0e109423688531cd23afc764813d80aa1ec205dc07b0bb61744233807500f203843dd8a6d01763a1c09e8177027f2cc45e9811f1a6904f605183dd07aa0d8c14d85e4827703642a9814a81cb2b0c5ba812716dd01ee03d85170eba1d6c09d813f0e2a003c29680e50666028c09e80e301a620cc0e28e6d1cfe1da48ad8e64827f145c2e885c9001e04fc06a85568277047428b87d7023a214c02a85170146175c2e480d50bca197c283842508da449c75f87b11d9103962e887610eba1d6c2e4807501aa155c38a82130c7901ee07080a30ba217241ee80bb1d0e05ac2ad813b00f601d406a883301ca3c04786886d0a8224dc77b84c51ae504ee2e885c90176156c0708e87027601d407080a30eba035407180d310663c040e28ee71e1a15047578179856233b209dc13b0ba2172405d855b01c23a1c312807501aa20cc0728f011e1a15043378ca2827717442e480bb0ab6038474380e10ec21d7409d8db100ea05de2a080d51e0104ee070876100ea035407188331e023c342a0867119d501e603c85c907aa061c28b80f381a2207203cc5c907aa061c03c80bb81a201d203cc5db0ba2118403c85c907aa061c07080bb126e038428b875d004228d409c8e311d5e088c64e40bb8b920f540c3813901730d8410d40798b920f540c3876100f20ddc1bc8a51017601d40798177017230fc57c862315f902e607080b9126e04ea05cc0a30ebe1d740bc40798b920f540c380a30ebe1d7403c8a5100ea05dc05d80f3017205e632c80f98d3603e434c40b981c2028c0bc8157004a100478487bb01722c9a0bcc0e10ec224dc599862502772be409cc51707ce0f7401084f681e703cc03a40bb8b920f540c3875d0eb602ec0bc813902761c520bcca5100ea05dc3b083e707ba009c0108029178208cc599862515f105de28b85db0ba2119c8ba8460817717241ea818701c2294403a80110a2e028c3b0875f07ce0f8c1ee8f0d01761eac78786d11e12186c0f28caf146a3ab205dc0e11e1a19c433785c907aa061c52880750a2e17441f383dd0aaa05dc40c8179029e03d40108a35046602ea0bcc0e106660a3c1ad8ee682ef004407087871a0600a477b407987aa0f9c1f183dd243601e20a2c8e101d728c40ad40798b920f540c3818b011201e407541438eba1d6c0a281430e2903ae2ed85d108ce15d40a9811d01c2145c1f383dd146a056c11987d514621dfc47087290cde19c405d80eb191e00a40678bc1137232a463f805f080903ae28b8a288177176c2e8846701461d844368bc11802325a03cc5c907aa01e40c340758a2e003a038c5c907aa1a5c03a81870bb61744038846700f3145c52b40758bb61744038846700ae03ac05d862501c21d6c3a882610c5a01e450b89f71482063c1bc857502ba01d43ea8a3123ba26143bf88e104e2122c202872902ee05e41e586d7106d01e631682610bb61744038846700ae118407580bb0c4a03843ad875103260c7428d80790ee205dc0bc84310f3e0de42ba815d146247741e5864b106d1e7e57f8075132110c60bc817700a6146c18e81930bb61744038846107da119c02b895d017603ac3ad875104e2122c218808f089221643cf887710761dfc1bc80c11246021c003479f8aea) (q (ReplayFast.packedGroup 6 0x1c34059872d11f527b644781a3034207140df802b03ca08147ae90c3218e10a44f64a1788520fda4fdc22d004628b419381c49277223c0d181a10432087410f822d1f9224ec4fd8a2108b2254c1f48a169443068c0d08fc908b216b450bc5e507561cd419981a303421c34866874f0cae432438e86310e06234c44f49fb9276068c0d0888f043208b47e4821f000a18f422c86450c5e228442b8448927711b40d181a1111e08641168fc9043e087431f81a3034211642368333000a191431788a1113e215c469844b0c861cd42f2870d219a14fc38190c50e3a196c8644911911e08ac49d8965182523ee47d89110c4a24324fbc031084127ce059804693e314ac37a49ed8006116c05983f7130a011a49dc88f1276223c11585eb07ae0f6410d837b041e27a601381bc93b315fc14d49d383820e0c0e149cd83fe07044e2c00903c126e60188424936f08ac10d49ad80fa305404249758702086a49dc25312752596013888e927708ac10c446992762584312896488cb11a42e78464927f24fc4ab89390c4a256a49fc93f0c4e188c4a0493f927e18a44ba49918d8e1b3429086f4930b1e3c424488f8346067c0d0908d04a6223a4bcc52309f1223e0cf81a303424234447921892ef16842d384bc9183094401688c10a110df610e837d04312576123893784fe0862493c2530431248e0b181489237147c1af4917a38a12aa48ac25303bd244e23b842491eb0d3c10d48d791f217e4487488580622212460c1df04320e9445ac3210fb9223e0d1819f03424234018877504a622160ef8321043a0e943fdc7fb043921de1d788758b56062a439c5a50315214e129883d0ebe21361d4818a907b16bc2d886429067093c10a47fd845e086a3fdc2190fbb09ec1be82888fb7094401681de8faf0c8414447b183fe187a3d5c1fd03bd1e9611382188f2700b43d2477587c206740cb83db07ca0f4c0cf81a10f261ec43ba8e8b01a61da400480210f76384471b87ab11ee1f540b78e608fab065c0cc835b02911ec63c981990336068c0d080270f861ec407e8eb3001a034473587bb1c861f546f247bb833a065c3d24793833a065c0d181a10f261f0c3d88eb30f7628d47358de50faa1e9472147d5833a065c0b780b311ed1eee0d181a100623aca3c9c79300521dd406987bb001d1f460188a528f270f840ce819907b617742e983e507a6067c3c987b11c22008451947b1833a06640d187c3157638523c9c4bf033a17742e981a300ae1e4c3d887c31da611ac22d87d112091f0e01381990336034c3e147d1832e06640d18003124e24743e8916b146a034c06a8e6b1da63b5c090878b8f160fea3e8c19b122a009c0cc81a3001a03ec0d982c9126200f46f247b18f761e4c0cf8e99043e12fc3d887ab033a115448247bb833e06840188e8a8f63067c74c81a11d160014001844f07f6210c3ca806b0f5600b471b80b31bbd1eae0cf81a11d1606740cb8ddf016638dc3d2c251014d1e4e02b87930ba617742354793833a06643c9893911f6018448d4793833a1e4c033879f80be24123c9c19d0332247403188f48f17464425447758346067c7484771805203f23b4c1990336034c07e47618cd212e23afc25304391d762d581848eb71d1436247518c7a190c5fa81de8daf01ac023878b0f251b2e33382a2828f0ea42d28147030d1a6e2a2844c8d2f09f452a468585960a7a341c667054119fe0d082e51c59193629086f2895b14742568506879b0e0c1be83d7079a0c043c485068c970cbc41e4317862e19c436e462d8b52177e1d886c30e9d176e1c587308baf0a1406745d183e218146ad81ce8b930bac2b2c7310a9b3244399452d804203ea05bc7db10fe02dc0be45178bd606fa287c6830bc913de10c83a704350fbe48a891307de245a277c5790afe12ea276c08500fe09f406644318b9a05a4200c4d707d7040c07e832909f101c60388d7e87cf01c466b43e380e231221eec07119f90f56038854c86bf01c4326435380e22a521a1c07110e90c1e0388a20857701c4546429b80e2177a144c07107d50986199821c83af20fc5f6417782422c8a0abc04b0fe5050e65e8cbf0df232ea07cc2a70cf9028e011808480f7206c147407588ce009423040718ebe1d74038807b014601d40ab8daa80eb028c03d807500e21d843af862302ae3692070c59d074627c2051c075089e01c4070851701461d7c3ae85d10b9224dc3dd8025082a295c26d8e870ab63c042a0834280f701d422780e1014603e427a807b126e1eec2b28f0080f701d44ae80f90d5a13bc27a86a50a2e165422b845908a201c4070875f0ea20f9c1f183dd07aa01ec6bc87dd1b8e21fc53f88ef02860c0453d8ba481f313ac07080f909da05dc3d5867e82ef3c040bb8efc81f3038427580f900ea25742ca845708a21d4443f88ef0e7503e66e781771b9901d628b807500f603e4275842508da05dc23c835f03ae39643428ee283af01d403d80f909d60d7c28b842508f211b427a8e4d0d0a3b620bbc75f0eb62d7a07cc51700ea176c2e880f908ce11840a180710ebe175c2e483e307aa1b2c1af850706022f9468a810709f22ac20abc0a30bae172403d89770bc9050e2e483d5030e050c8ba40f982ee01d203cc46d0c7501d607080710ebe176c2eb85d107ce0f8c27c8dff00ea119c0678a9b13a6) (ReplayFast.packedGroup 6 0xa22481c5210dd9011e1718046920312fc07e48ff893a033247bc161029123ce0f083ad036b0c7c03840998132094c0da488f845a086a3d5c43f08451e761db85b1031106d60da821c8a2f12fc080437f8af61cc20dac0990eea06d4123824f04260dfc488828886ff223c04c81fd12ca0b3c0de41b5813200c444780990f56086404c888f0eea08ac1138289074a077444787750456089c14483ab0a2e06d42ea879c836b1dd4447822b044e0a241d2822d036a06cc1ab84f90132078c006810106fe03ea33dc16b01fd145e04c888f0eea17ac0ff88f70c3623cc47f85170432089c33d4517848e084c28b48ff84360874115822711f3093c14448f78eea223c04c895d0a2e19ec3af48f383fe17ac1958325138a070a33dc22b03fe17ac1098d5503ba00241d281c3063e0a2228bc1ff0bd6086410d89cd0a2e093c18f867a88d308b423448d7864a0a2242ec5eb242921062f789dc88d311a410c478b898a1e2a3cec2eb0c791e6e37d86ff12e11c3e2d1870f0e9d1b5e1da83ab043914361d6922088ff1c54231c7190cb21cca220c5ad07621d3a1f7c63b06bf190c097c27905d5032e2cf891a813311fc12c81a3034204bc7e49011013202cc7ae409988fe068c0d083ef2022095c1258235025e00140658f5d018e0264481841b0f3a24241af809511ee1e6c0c587910b8616944858441120a1b5c23140998346068412b888f0a1a02642f585f1218e10a4861450d85fa217419188f9008623ca1afc10d021223fc479832305f9032e0d081a307de404423f8257049604bc2368421084a147c065879d0a1a062c1af450d87de223c2e1859f0a0a242c1818441013247fc482435f91ee1e743ba850d06be0a6a3cec1a3034204bc7e484950866241422a90c286bf0fbc0d181a106be242c22089050b0e052c0a680d906c2431429f90cc86bf04bc0d0888f0eea0d7c2bb8aeb120914360d081a302de415223fc219034606840978fc907de11b410f84590a1a00bc31f90111eba1914059847e8a1b068c0d0812f1f92223c22c8227043e0fbc23681a30342000c210863f084e191432a862f18ea228474a90c2825f223c1168219111e04bc3ba822d08d3095c46b821a825f068c0d0888f045a17ac2f88219218e430c12c812f1aa23d72097c0050346068444785f12186114c42187c710821e74116821904360ccc11a85ef21920fbc236901108d243341b0905502de04bc04a815301622aea234c8d111061c743158af30e050fbe0d181a1111e1dd400283ef08d208b427b82190436235c2f8850d2186210c2298db491af008c1168a2d13f6235c0e2467b86f60a22286c88f0346000c0d085f11a06430a23dc71d0cf911a61f781a30342223c0028fc9120e430c2f8802b121a1164224884f10aa1b9c43d918908d2143410f81c5054e2404864867d0e3611ea286c45903460684318871b09ce432423dc71d219a11ec26d90c488f7068c0d084a90a62150482a8a8706c218e438a4469800a068c0d08fc908b2112442a9189109e21ec373879107de241c861890d111e00ac2f88eb11d6a000c4a98abd0afe253c233847b0baa125c234821f00da18c42ba83790cf619b426c90c5094e12a4286853f0a7223ee8a987288cf7068c0d0888f21921c74866867b128a070c3388963065e4854378467b92c2223c0d181a1054e06cc33d89330d9e17e431090c688d3068c0d08fc908b2254c1f78907218624342bf8467092e223c01585f1038a11a44808cf28baf002410d821903820714168837b11f50fbe25f890d127606840d190c31f9211544878959000a1124427887b0dce1e442328953034606842138fc9097e223c4f683ef004e068c0d0888f1eba3f240e289310922175c482847901664042498c2a71272068c0d08957127e186431286cf0d1219e486443ef834606847ae8427000a000c10f806b0c5e010401f864512620fbc30c832f0a5f14bc27c49ed834606844f690c692b306840d190c3097e223c2f185ef0bd6432423290c7098a431450d84fb0a06432c37686d112b124ee0d081a3097e2434861888f127617ac8638453121e27b62148f5c9277223c011822d0eea28b44fd81c50436086427b88d786f6235a487c005000631ea486c88f000a17c4015847d161a113c224884f0f2210dc36b822d145a27ec107827504311b5e0d081a3086e3d74447802b0be200140018fc90dae087c0358d310166404412c84790c7d1b5e44786d70381241e002800308aa310c1fd4901851a223a36bc77512221b5c47ec21b043223ee1d388d784ea0a2236bc6d7111d0266488888f0eea24ec12582570512026436bc02705a3071419381c08133068c0d0888f043e0b4449d824b0eea244412b828913f63f2412c9011046a3d7405980990c76191422c847f800a000c035862f0f32228a04cc005000611b422c809900d61e443cd42d183460684447893b04961dd44888257051227ec7e4830904b2404400280030c7218d422c82d1043e084c46b8f5d018e02cc48388ff1202243447e806b07220d9c23f8795108623ec0f2832f040a1b5c48785f7218d23ee0d181a11d62223c00181c311f200ac13790c3142e474246bc1a30342223c4fd81b30656186c86381a303423f248088f5d018e02cc46b890c85a3068c0d0888f13f63f24808821b13da0b442f28f5d018e)))) (q (q (ReplayFast.packedGroup 6 0x75c3aa8199033a263c2ec8197031a17742e983e505d63c1c5a282710bee17e4311862515562cac578813f15f623c4464873d0dba144c18b877b0cda2cf45838ab307fa13a433180db054a1b0c243433586da1d5438d819703322b5c1ca819d131e283c0eb85d907c206342ee83e5066a1c543bd853705d61bcc37a8b450d4a19b4138873d11d223c43e98aab0e520c542b68b070d1e2cf229bc1d7033206744c78dfd007e00f4595861715e10cee01e8dfc866b1c6c2ec85cb07c20f4c19a874f0de2196438b4335832e066456b8a0f0d76041c58941d78b9606641e986f703ae1d3c19a86bb0d720cec29b8a0f0a7a047c5a0810d162514f60cb8ba102162f8a29bc197176a350c0868cf486771bdc2e983db0e62065c0cd833b078214dc09085fc8a6f065c0cc8acb0793041c585433b832e06641e4433583ae174c1ed86f70e62065c0cc833506760f2609581270dfa2b7219dc6f70b960f4c3a786a5033a0664462833b0a6e0f24090898b0916120458f8633163114de1e0851b063a174c1ed86f70e6205dc3aa853d0a6e06740c681990bba0f94309887f0bea231c17586dd0e3e20ec3908121131609c458f4721833a065c4cd8271176d0cee2e983db0dee1cc40bb83c10b960f4c3a786a50e420cea462c19703322ee40908b2082ef065c0cc81768e4306740cc83c902420e7c4c58b01091618d458f43c9833a065c4cd848b09022edc3198bae8783065c0cc819b13d60484501433b877a0f0429e8537031a146c43f88c70e410cd637b85cb07a6075c3a786a50ba60f6c398819d032e06342ee83e503360f2417589f5066a2ed44e48d4b150635246a3875506f20c7428d8271118a05c45554335833a065c0c683350676283c08f8beb17da26945f08be893eb06740c6819903362c745a48b47131e27d45a2833506762f863aa831d0a3609c455588c591921c8638e86dc87931bdc2e583d303ae1d3c35285d307b61cc40cb81990bea0f2419a833b0e4223145a3811f17d5231650786a5031a1d5c18e851b0dbe231446487a315562f843098173033a065c4d2891b04ca2fa431a8b7e97c306740cb8bcf023e269448d848117d218cc5eb4bcf833a06644c7891b09022d143198b3a8e43174c1ed86f70e62065c0cc8bc10e422d225e0c11f0aea2fb2507c1970332066c507811f13e9184e3ab831d0a3630f436f43c9833a065c0c6819903362ed44e48d4b163a2a0c6a487550aea0c7428d86df118a231c3d1891b1a8e18cc69e859b090221fa0ebc5d307b61bdc398819d032e06642ee83e503361dec3a981d717822ed44e48d4b163a2a0c2ce8575179a09c413682651a8e30ec0a182eb0c26185431b8d491a5e34f428d803f0912023c1e44bcd83322c742e983db0dee1cc46a5857506f2065c5da859d0746066c541819d13921d4c0c685dd07ca2f341e58aab11e247843528bcf1a8e0bac5f08d490c2234bc244851910752f860cc8b1d0ba60f6c37b87311a9615d40cb8bb50b3a066c541819d13921d4c0c686a70a36350c43f8489090234bc20b8d3c979f063455588af03362a0c0ce89c90bb20f84245891b107617d428d86f31a912f360cb8bb50b3a0e8c0cd8a83033a27243a985d907c2063418c830f063a0c5461d8cf51a9233645e18d4709162f343798b310d4a1af469f91e11a86142c5924bcd8bea185c2b98d2f115a146443f4bc38bba0f9430982ea8eff02fc3bf877683af065c0cc86ff0df6075a5e0c19703321be40bbc17717752e2e0ce819907b60f94119802500fd2dde22c8e0496eb1a2c37a4b6f8e26199c15286cb07622dae18f830496bf09cc1194b5d868e086a3d5cb0d0f552d2e3e381308a27144c33786dc968715f40b54b3f99221d3a599c5ab030d2cc6195868f0de9033e13e80ce965f014400344e389be138c14d4b2780aa2f0a586c423091e109257fc16f021d2bf6499854324552be62bc846695e717c426d886c8faf0d6c01382c9053a0a8c2f18a910436070c13983ad04561f5a575c81510c60a3c25482a715bf12fc0814abd86b6086a55cc5b10e9d2ac62628c30953709541248288952b00946044a8f81ae0a8c18f82a4951b06c4545ca9f051d2a16199821a916b0e940e288b50a7529fe21a841294f712a48ed8704815300bc054417d872a0d1462e817c94eb10dc2f4861c94e7002c03f4a418ba6172c52084a10aae15540cc819706c22a3a538c22316a129be537804b00a23812537ce01009a38ca536c7450c7529a6892829114cf08d41304a6586660a3a52fc4f51515297616c80fe94ab00043c54a5186662a3a524c1cd1ccd1f5606b87d4948f46bc0d64a43833a06645194a419452065c0cc804f00aa014c7198e011c9603640a487d50666390c6598e9d1c7928ce010807e945306740cb802f04b2029a511c2e52249288612c821c93db19842f249cd8e3a33220bdc3790e5102f60ae817b017926f610f81b093071974150496599fe0a424b1c3e107a60c024b0c4bf01fd25660cb819b16ba041c5114957897e0a9c07f4953833a066c6108a67007a26f24a7c66706961c4a4a2c327063e078249dc22b182524ce2a184aa9263268c0838982923709c4245857292230c8413a81d3041d243e2d8818a921b149428e8422852f178c14b81c4879b141c33483cc92132dac15c49078caa355c175490584e6) (q (ReplayFast.packedGroup 6 0x352428d831d073606744e481d7031a0ef43bd859d0e8223bc478887f155612041328d3d0c6e32ea1dec19d1392065c5da818d0c6a18cc65d8d3d04ca166c240883a866b0f6c2e9856482ab066c0918a8301c2352428d831d0736066458e819d1392065c5da818d07b6174c19a883f0e621ccc32c83bd02aa0dc43098cd8877b065c0b88bb482ab05cc245827110760f2c0aa857102de101219ac17306f215d424582710a360c740b8883a81c30e6c091819b1506066458e819d1392065c5da81d70bb20f840c683db0ba615b419a8319061e0c5461d8cf519b22f0c09f8d470ef6122c2ce83bd0e661bc4325883f0d4a34bc2ba851901c10ef60cd8a8303322c740cb8bb5031a19b434786891a7e20fc2b7851511f50e6e0918197176a075c0cc83db0bba174c1f287590eaa37446a3883f0a9a0baa19ac123073615b419a819b1506066458e819d1392065c5da81d70bb20f840c683db0ba60f941e587af106a15c43df85370fa61fd46978599187600f43488d3f077a1ccc37a883f0bea18440fc8d47034a122c31280c11916015c119459982460e6c2b68335033a27240eb8bc30b32122c6a3439b832e2ed40cc83a307361dec09f8cf48adb06640918b1d032e2ed41ed85d306e20de466c856d107d16660cd8a8303322c740ce89c9032e2ed42ec818d07961ebc3e985371a5e192c1de8d3f0ade14540b9883a8a6f1efc28c85fc877b19b4343883f0aea1ca219ac19d139209b41388c3b1786351a091c1d7033a065c0c68199141e0cd408f836b134a048c2da85bf0b76145428885190a362f7c5f18bc717d60ef41fa877b0a6e1664555826d04e22d9c3078be88b3317640cb8319062a2d9c5c9868f0c9514de2ec83e1032e23c4471873f0d4a1bc433686870db90fd62ec85cb07c20f4c35c86f3167e1bc21dec19703320e441cb8ba1027e1dea091c197066a047c0ce89a506d6283c0c6819902462d9c01e826d06320ef43bd83f517d21d6424584f307222e8409f8beb0bf2279c18c826d007a065c0cc83db07ca015c02f80e5023208cc3de81a50fee229a279c3190a6d0fd60ce8197134a0634319863517ae02b45bf84810f420e4c6e0877e877b283c18c819d032e047c4d2836b031a1d4c1cb85368247065c19a811f033a269450781d7031a06641ed85d307ea048c1de830f063a0c545d08beb17262f0c5f4848b027e1dec27986a50d7a2f8c2ca873f11de21fc5e0856d8d121cca279c197023e06744d2836b0bb20f8427986f319e22f045f685f50cda1ca446f87a3123504fe2ec85cb07c20f4c35d86f3167e33c2091c335023e065c0918199027e0e4c1c8839716fe2e843bd863517d215b42cc8bec8d2b172c1f083d30e9e0bfc33387168b331dd431191408adb0f6c2e987310e66144c2b6413f866a047c1fa819d032e26940eb818d03320f6c2e9813f04ca09c45bf8be90c1e18dc31a8bc717ae1dec23f84890b321cc43a08bc1164904fe19a811f07ea06740cb89a506d6283c0eb85d9031a2aac41a88e314b217f45e3813f17261a545f5864b0cda1a245e086dd8e522fb234ac335023e065c09f8b93141e06744d2818d07ea0dac41a8a59079617f45e3860f17d228c44188899155621bc47181230eea0f6c2e986dd0e6619b434a8bdf0ade046a09fc18d066a047c1fa836b106a2964507813f0231046e08c811b099a00cc65b46dd866a0dac08f81d7032e06645e08bed0e5219c4312866d1726039455982870681183e2ee83e50c2a0baa2fec03f02310fd60cb87590eae2fa45e18bea827f065c19a811f07b617742e983e5027e1d643aa8be90b922fb209fc335032e047c3ba8a0f033a26940918033000e212401f8bc7054e0dac0eb85d9031a06642ee85d3079628c408d813f08c62f7c1fa83fd1dea10fc30785e51922199427444638332066c4b0433583320f6c2e9819b066a2d2439984630d121a1c07f4537807a09b44eb44638ba60f6c0cc833516921cc43998659032e2b5c1ca8a0f0bba0f945a3853705d62d1423185fd06ce2c1c309c6930bc917f60cc819d131e09c428d831d0eae19b40cb8ad7031a2aac41888c9100a1b842fc8af10bfa02340478b030c722cea2fec19703322b5c083824116262c0c2b6c3e107ca074c461820888c7066419a8b490ba60f6c23187308a6f174c1ed87310e66196438c85138b960f4c0ac8b3e866b065c0cc8ad7072a06744c78a0f0e360db419a8b47063a146c28987150a6e17d42b6826504e22c0c31a8b448adb1c6c38a831d0eaa06640ce898f032e2b5c0c68aab106222bc4028bcf23a22d14319863516762c0c04782408a6f0c743aa8199033a263c0c685dd07ca0bac5a2827109162aac29b91d08a7b197c38b453783320f942ee82eb168a17dc595819d131e122c28d8755032e2b5c0c68623027e14dc0b985c08a6f06642ee85d30ada2cf41fe84608a271d540cc819d131e065c56b81d70b9606342ee83e507a6144c3a7877b0b3a14dc2fa82eb168a09c416e4537832e066456b859d0eaa06744c7818d0a6e2d14138848b155620ec46487250dc114de0cb819915ae16743aa819d131e06343a088eb11de23c458b8aab0dc209943928b0310fe18dc2408b3a8a271d540cc819d131e075c0cb818d0d4a144c2fa86df117a23249278aab04ca09c45818b450c6a1cf43bd45138d4a) (ReplayFast.packedGroup 6 0x3840908adc82572b140568ad1024f024471941218ba60f6c08dc7330332066c072c12502ed0386322819703322b5c565814d018217641f0871b0dfa18947428ac30e2a1d1438b8e810bc6199c32c86f11cfa2b6c33886d1158e39e4559861a818317641f0819d032e06340cc83db0ba6066c0eb80e1018204ac09389e3130e046c56c875904e2122c09080e50ef60e6c1cb87310e822b7447488ed249e159c1b687d30f461e0c39485730a3619b42fa86f515b50396090819901c20304095819d032e049c4c3811b15b2122c3ac818d07b6174c0fc80e5123622b40aa887e81cb0384060812b024e07e40908199033a065c4c3811b15b2122c13887590336278c09681d70bb20f840c683db0ba60f942fa82430d4a1d143988add0ace0db43128837107221fc07287d3162e1ca433686f515b60c742fc831707962b04563839103662acc56482f90411090e2fa8199032e066c4f185d907c20f6c2e986f315b60c7412182b702ab159c2b18add02aa2b4a15bc1f9033206740cb898709161d640cd89e3031a37cc41c4243833206740cb89870336278c3ba82b683f306640cb819b13c6144428d8ad507ea2b6a0bbc68101fd04860cc80e10182049c095819707b6174c090836d06ce2b745638733024b1a4c2874121818203840958127032e06642c8877b0b1e2b4431c8ac50726066c4f1858d15aa0fd456d831d033a261c08d8ad9091609c40c691d10bee105c566411b81c20304093812b032e066408d85910b1e1dec3198ad082370384060812b024e048408d8197033217741f282eb066a2b741b685670eaa06744c3819b13c6075c2ec83e1031a21fc2e088e10eda1ca43368125159a00fc0bb8adb0de214f46fe4177832e066c0cc89e3063a0462092c121032e06640ce89870336278c091860f15b62b0418e803d023104860cb819b0332278c28c851b159a048c56d411b8182065c070812b024e06642ee83e505d60cd456e836d0eaa06744c3819b13c6075c0c685b7090212245688acd0c6618dc091877b158a2b6c1cb8265063a0b72060c0e103ae06740cb818d03320f6c2ee85d307ca0f040908acb1336090c06088c5063a046c2db848b09022edc5d786330c6e17243bd8b7902ee0e84132837905b9046e07083c10182231428d831d0486065c0cc8121159615a40ce899b031a046c3bd85910b821db409285fd03f22eac01e860f16b5049607083c10182231428d818d032e06640908acb0ad2090c08d877b0b2221fc45688e111de06744cd81d707b6174c5db891b07361d0439d873107761b4439481768237090c07083c10182231428d8197033204845658569031a046c2e0831d024a06744cd877503f20ade0198a3c83f31db408c411b81c2065c090858f175e18e410e40c18486065c09080e1033207e4060811b0b1a16445d983f50ef5090e0cb812103320f6c2ee85d307ca1d643a98755176e1dec5dd82eb0a261cca060c1970242066456580e1078217641f085150a2214645d88bb317560fd43bd81230e42090c06086f30dea2cc435e868717122e5c0bb8373062a0e7444840c182461c840cb8bb703f206744cd85f50c2e2d6c01e80c10ae222b42b94243832e06744cd8199159617742e9805700c223345d641238bba0f9409141f9832e06744cd85dd07ca122c2448bb71756048e30882ea823703840cb819902422b2c2b4819d13360f040c685dd07ca21fc41b85c111c21fe48ee926b0eda046c5db82eb178618445ad8bab063217f208dc0e1032e06640908acb024a15a40ce899b0782075c2ec83e107b617742e9864504e2046c33687330dea05dc2fa86230c4a2eb40728123176207e45c483150efa17f402b88cd175507e60cb819915960de40fc8057056d07e61ed85dd0ba60f94119846b0bd606cc1fe861c8247065c0ce899b03322b2c1ed83e50cea22045c48057046606940d98b5b007a0c640fc411b832e06744cd819915961dd41ed85d302f62eec39986870d122ec45c4831506e217f408d4121833a066407081211316090c58f848b04e2065c091877b0ea605c42c983c103ae17641f0818d07b6174c3a088ed11de1e8c2b985f507361cc40bb856710fe146c462833b0de90e6e1ed85d308fd0cee33688e90fa623bc0c681990ace1ca443f83730a2a2c143478b1a8487065c0cc81230ef61d4c0b8819d01c204844c585930782075c2ee83e505d617d419a874102ee1c5447588ef11e2159c58b8243118a2f0c19d8ae8848706740cc898b031a0c7428d86e110fe1c9c2408aab1632099431b8b00824705c40ce819901c204844c5859303ae17641f08197031a17741f28123163e0bac31a8633066a2c0458c80ad073605dc132808d0902396c3aa87451922395c3788e53118a1b4c36a8482824705c40cc80e102420f0409183a3033a0664090898b1602023424582710eb204a42c983c10eea063428d839b10fe170440688ad0f0a090c2b980bf0bf2041c0e780330ee5048e070819d033204844c58593078218e458c808f0736048c1d1c8c5027e0f22091c51b02450e6e0cc83db0ba6159c2b18b23163605563408732824706740cc898b09161d640c6878310b611ca070c1970332048c5da81551a8e03841d1839f0ef618d465d40e18332048c58e8197176a17741f281551a8e0bac19a883f06f215d40cd8a8301c2))) (q (ReplayFast.packedGroup 6 0x18c469c8b3713aa2a7464e88a111460e541b58b8b0f0e1f9c7378c551cee14642794127834a03e405b81970332053406080e5024e1c5c742812b1cde2e2c64c8c9d0dfa3222095c0c1032e06640a680b7024e1c5c74280f901ca04ac09686310d3a1be437d8d34825b065c0cc814d0182039405b8127025618bc32287170eea172c1e9874f0a8e04b209fc5e70dc61862096ce7703ca04b473c8bd51bb904b62f386e30c3504ae00e88a111461e1c3f38d0307ee06c425f82a70d4237742f384291cf1049e0d280f9032e06640a680c101ca066c38d86311142228c3c387e7024e39bc00e8d0312ae06c2093cb8b043503e605b85dd0ba6118446c81990bba174c2338461004a067403e821f032e05340608abb016e03941ed819b0e6639f438b8e850e3a18c4451889f0fce2234093876901a612fc07c80fa824f39f473083e1033a06641ed819b1cd60b641588b0919b6298c4dd836b035619f433c803d0f8102de0cb8199029a030407283e1033a0f6c2ee85d307ca0f4c05b865f0cae198c33087311d0a39f47358d6f0e3a14fc6c184671576398416c8178816f065c0cc814d0182039407085d907c20f6c2ee85d307ca0f4c74081270dee11fc32c86670cca1c2473e86f11cd635bc0968e0508ce013c09f80b70256360c2b48b36816f39f439280b6827f164c2cb8917089504b63ba819d03322aec730821d0562094c0aa40b79cfa1c9c73583d307b60f841f28d6f0bb206740cc85d3025a02dc7028abb0106398416c8b8b056239bc27484c519c504b60ce8199131a271c1ca80eb868a03ac41540b7809e1dd40cc80b7166a34dc02d817d011e45341e140b79cd639f46e1818d0da602dc8bb875f1ccd02de1ca80b6825739f40728dc3033a06340cc85dd0ba604ac70284671a722cdc6c689d5072a0dac36980b7816e20ac1a2412b9cd639f41f0819d03320f6c55d8e6105b2087451082b10c7238cc674808f1375049e0cb8199029a030474281271cfa065c0cc814d018203943ba8a971399049e2e583d30e9e03040cb8199029a3a142e983db0e623a041f083e50cb619746b78e6b0a7e049c0cb8199029a0304072877502561bec10d821f199104ae0cb8199029a03040ce89c922ee2f34733826504a6050a093c0c1032e06640a68e6b1d020f841e9821d04a6399c17f82e71a3d03860cb8199029a03040728a9701c103960ce8199089e2ddc229808315762e2c73740e181c21c6c3ba8cc881c30384096836b02561cd409380e5032e06640a680c11b861dd42ec83e1031a066c3a28e810e2e178c33386650cb21bc473e813f1cf21b44324864717d6284c2b48887102e1ac43578391061e1634288883a827f39f41b58645033a065c2fa861b0c32057409f8beb135215a448d914b02b50576735877507c20f6c15382d903fe055673382e716c104fe0ce8197027e2fb44d5891b115a28c40ea413f8bb2065c2e986230ce219bc5c6921d171d04b609381970332053406083db0ba604b43998155027e2eb20aac453169e39ba09fc5dd0ba62d3c230412d8182065c0cc814d024e04ac3a280e5033a266c24580e1176a15a40cd8a031b8617641f0818d07b617742e983e507a62eec38b83790c46199432c8bad1ade1bc423385391772015c28d880282570e6c093c197033205340608e85024e1c7473e80e50c46172c2ee85d307a604b45da8bad0df204ac5de412d8b96065c2ee85d307a61bf437d8bd317de04ae3a78657146e1792093c197033205340608e850ba60f6c39880e501c2370c2e583e107ca0f4c5f68bbb0ad21bfc1b58bf90e9e049c095839106722e9c73586c3090e14fc6b7412b832e06744d582710eea06341e58a3102ba017c0308cc8824f066c0cb8a15061e0c745d3813f17ed046e11a819d032e11b409340e58182065c0cc814d033a0f6c2e980e50e623a1408d812b17da2eec4d586ff17f218d4319812d024e2e12095c3e50bba065c2e983db01ca1cc40608199029a3a1408d82eb0b960f4c38e8e7d02aa2ed437c812b177905562e5819707a61bf437d8bef025705643a7411b976e2fa437e8bf281cb065c08d839b01ca18d431c8bd881cb0e6c08d819701ca2df43198b8081cb0e6c08d80e10182065c0cc83db0ba6066c095812d17e60394399412d832e17741f282eb0c660cd45ee412b8e8a065c0cc814d1b8617641f0819d031a066c38d857506f21c5c32c86f1025a18cc5d78a09134204ac5ed412d86f215d40ce8197031a066c5088bb7134e2fc4095c39304ca0c7407583ca823703040cb8199029a0f6c2e9812b08fe11b40ce81970bba0f9408d82eb0c6a02b4719812d135602445c2412d87b6174c2a64127815a049a08dc5d307b6065c08d8bf282571c6c38a846d0dee03040cb8199029a17641f0819d0e8a3a0438b86670cb239ac378812b1c6602b431a825d1cce1a541738ba28257065c0cc814d018203846e1819d025a04ac4cd8bb7012218d45bc412d833a065c4d28be90c6a1e82095c3790aea065c0c6819b0b1e04ac096848102ee18d44fe8155170505de1bc8575032e06340cd8a1117e2055628d883723ba056a096c19d032e265c31a89a682570de41c981d50f9e048644c834481c303040cb8199029a06742ee83e515962b5c4c380e115b20bac19a8add0dfa3a1438a86350c6604aa070c199032e) (q (ReplayFast.packedGroup 6 0x12e43be84fb09fe0fb42f980210782294c392838501fa33cc14d841b02c2156c23582d9064e0cac32786208eff058407e4691854e16d4348877f033e0074454915d035e07a43c645b58ac616d4800478d9e62131479a47898b9e15fc276478582d213b2392c5d30e491e0e2f18351054a1b0e1d6821c87070d1c1c1821a88d7178c1ae8d7d08d61b0c152477fa032131480a477d865225e23bdc199033a01f23b9c15302651c962ee81990e4d0e161c283830e4a0f641c28383019a01f23b6c78d0fc91d8635d825305b2080418f81dc8eb70034069894505b11cfe38e87048e7b0c7c0c6473b857e0a22397d1510b211ca612582888d3b178c34e4573a2fe129a231c3ad00e10826104857308c60e6a393c46109d91c96042849900f91c8600686bb04a612240f1821d074a0a222b9c209231615ca38fc5e309f6243425c47158e8a1c42387c18b03f20ecc321470999aa2e1c0848a5a8dfb16940c246f98df22e440838a608df3043408589fe8dc30ecc0c546df8336066407d46dd84ee033236ac4fb08762912369c1af169a1f8a35dc25306f915ce10485630ae50e6e129839a8d73114c8c046af84a616e234ec7450d8d1a6e2a0844a8d2b06c454f8ae28ae7071c8038d2314ae3fc42a084a910be44e42b94691a0161314803464b833e222c317c7e703d22f2c2dd87a88c53036c150451b83421562256c235150d082628d86290bc612b40cf801d0c5e082432584bf0bc6035425c84bb09d614c40cf91610bc2222c45c88570ef23384343c46d0d0b114c222468183d6184a325c4bf003a067c3259037149a3ff427a861b10d22292325c4bf003a067c2628a4d1ff2192602a8a3c8413118c25f83ed0bc6406426290150042035450d85c9020613fc27d8169053617cc21c864f041213e419886208c5f12fc820901b098a40e401080d51436172408184eb022e05847ff805518560b6c17282a1204d18a62b1851a8c370154003461385de073c6ac8a788c230ac46b445fd8876182414d85a30c75177e0f491291b21172601081008b7f0d740bb41cd83d22f2c0e685bb843e2ad228dc4ad0bc64004806900b1c6e16d425f84c5200e146c06a802109d613ec27f8101020612ec08b857d05de0a6c23a8113236a1ed43f788bb17f516d60d085e10f0e15ce2b98d028b3b15dc14d456da2ba2044571456985fe144446b82ec895b178c2448569033e00742b184bf0b3a12b481b84530a0612e400680d91a0201547fe44ad897e178c29e84ad0ada16d22dbc503097115b600e85e30ada40841588591102245740d781e91e6116d62b690148b3b12fc262802108a6166c51c8ffc8b37150402a914e8b33087c54291228887110c25445918562211a2c6c35b155915a61f685f30bc6400480581a10ad212fc26290070adb140c50d45698ad2401c281856d0ae7005c794456d88a638dc68188432272468c2b68ff100aa1d8a2b6c5e301b212e425e85770a62153c222846d083e372c21c829a8ad3114c2b48a551926112a2b4c5e30a6214fc2a0900f1fe21d141b087188acf06bc33986048acb1cd4383456388a604e2256c0d3054212b460c455f803a067c8b0888b027222343f3867d0c5206c22aec53f2319156644582e50a9b1de4527854794ce449229ec19b033203fa29bca650435146e25f8a1a8a33086c27bc4f706c5144e16d87350d99144611788f48a1f11b411a864289e7156405b44cd89f216f4291841e896303ec70b810289071d141ae87130906086a256c351068e0bd414444898452121e125821889071c6423fc57b16e10bee17d84a888d7199c5b7443183462d821fac1a309610f9e02a8bc48723145408c431183460c42092c12519e5046e1c8811a8797068c5974139803a04e21e4c5ef11690f060108430877b00a41f343ab833e31b21d1c0d70fad0e760098c048737221490c438d848e1e9219dc5ed198d05ee2ba817a841b17b401484e7082504163348104841708341ef820a852f002c14b433980422bd219ac8c115110c762cf84ac8633015434d43178bd61ec217fc65f10e10bb632f875a856f1974342425d84a6190a121c6691b1d08260cd8fee83f70edc55c41f9876e243a0ebc0db0ec107561d5870e835716142ed418d8cd244d20bcc5f11bad05de334878882bb16241c6415b802e10a41fc415583c2078c0fe81fb11f105361a382c3053d050e2af85c30ab904b632e869e825715ec397412783260c543d7411b86ce0c2c3bb41198232133493587b881f31b4417640eb833a06644da806115f5038606982a4818319741669146816f2a5c07c80b7032e06640a680c101ca03840ce81271cc22aec702804f025604b474287170e3618c444d88a12252215c2258449023626344e38569072a03aa08dc46d032e023c08d8e3315262922096c1970332053406080e5024e39843ba8cc9016e065c0cc814d01821c748e58e7c825703040cb8199029a067407c80e501c2172c1ed85d3025a04ac4c689c713a215a41b5815b072a1f3c44c810702120d144df89cf0dee1bfc37e85df0e622782096c0f9032e06640a680c101ca03840cd8a7d153227bc1ca8569025a03ae1b580ea825b0f6c2e9819b0dee1bf43988a9c825700f46ee412781f202dc0cb8199029a030407280e11b8606740c683db0ba6066c0d281270e6639f438b8e850e3a) (ReplayFast.packedGroup 6 0x3e606a80f908d20034500825305b6216c10e44698516002c234887f12ae29f60d188d9a3062a4a234c28b08d236b40d088df0036034c53e8fd888d30a2c00581a311161de4549828b001a3af446c801b08d103e606a8d1901a2412c28d90910346178442b8887051600342298055089611242a2922f08da179490a89f713721964859842709d603e4858446988d23f3254bc469045a1dea549c2e5086231040e74a8d8d421a64195864c9073068441c4299801a0a6414b822b02a92a163c3885715ca0fda541c2e520bd29f676b846883a30b940e84a69843e02e252ec19b0ba60f6c0cc83e10bb213a452e4a598342468245ac7f311690a2e06a828a894b0b94612428b8516146c252476189d60452252c28b0342129443f80550ec21fa246bc0d311ad25961728964946f28dc06c80db1fe928de7fc80d72041284600b8429196d22b61f7835f0b52141a3f4c0d31ed91d8600b8a108e4303447fc428b894a0a2c39082871b591c86252872114724052390c4a50132114c4fa80171ec10a2e456828b094a3a7c1cd43a9803a28da145c0d301aa12941458721023a29641d490208e430a2c252899a85171fa4158801d051600743f4876114d2035408e81a5094a1c82534c05110051d8625289570fd219b41f680d5034a1d82145c2e516a6087c10d8219066608d41454a6388a6296a530c50305fd273e28184248fd329843f4482588a6067c2f088250f0e273a390c3a9202a392c3904a61803a067c46fc00d11b3114c02a8d008fd3035406888d9094a237c3f4906494b71e1c42b8ae518a9236625288d914b300740cf845313e929560689044949315ec2ab486f90de0a42221c0010f0e219c22183fa8c4f189c1fd4a3981a20ea251bc19f147928c62828912945f03447fa4a1583360f6c0cc83e114b9280e3f881ce8d271a4c38949fd88b6012c8d0489f87161c4a252c9fd113e034c2f780d1140628bc25289a7142912962529068945f034c04c80d113fa17bc44f84c520d226ac02a91a3195a3dc2501ca0301a6026406889fd0bde227c83489ab08a601542a0816f10aa27d43e4801b026a28747ee44a5801a114c2a0869b109e215489c918907e6349c2524a1d8666223a501c4c5001a114c50149fd81a6227c4fe845301320344823912f0d3527f600e8453001a27f4069819f003a114c4fa889f01a228561d48ff49427007400b8f4e9423114c0068d00939f11b465c8c5491b71504552489f88a600344e785ef0a36284450980550a82236c34d89fd10aa006c3e491512312227c452888f066604d408682909427034445689fe9423114c4e7851b0bde068c006805313ea22ac00d84c5115a34ac7e885410d3605bc44788550666283e3e481349407014c455cb6309d6108c212842708da22aa4e7c4530346003428d8a03003a03444e79045141315043c04a038a36114c0d1800d13ea03444fe89cf13ff0ea47f949fd8d360f9c4278427198127d600689eb80a634024f3c22d111e0b944f1c219066628ba4f0c4f505d2287453c49d790ce22ea4eac6d109ea0fd2448cd2907f11d862f987611121274627a8c2c939f0fb400587211abe22424e4c12909550ea6006847914422aa412c80af07522cca3f4c1eb05ca1ec43f487ef22ba454473b89c7953e0a424ddc4fd084526d602a8541228526ae068845320d21a6e02a869a9353034482349a788a6236a4d0c3250de91bf62f186fc9337035443f499784fe36124c7c235147d26361ac821c8cab178c67c465394da0d7c32986549007068c40146018eb21d5c300498b81a2415a4bcd0190bda404a28ac3330ebd046628a82a9023125862e2818a92af035406890589237034406a906e8dfb1bf422381f90e311c863908890922f246c2f589169237246c82648f581a223d248dc5e7209d245e2f7908091b701542a088db121f131464148fb8f2e1f9247cc153026123d606a907891df17bc2f6904891d7034c04c48e99fc617c47df48e380a23ec2401c7f31005238647091090bd2445a470c5e70bda441a46fd0790bce41ea46cc0d501a23fe43f1905891af035487b48cd81aa445a464c7450e31231e7dd85f11fad23160689062918307ac523917a917b013400348ad801a22b2448c00d112122d617288af8fe2206453447bf8f7e42da456c253043206dc0ef48a78e8a094c3a8489f9fa21f8c7d1489b809a1fca448c2530d7608640ef827b046522162c891670f612206068904a90ff034c068906490e3035406990ec90df04d43e5881890bf083c0de454d8a9a222a42dc333149d200e15888028ec3034c39087610336174c0cc85d922ad211e172884383d220fe72281ae9073014451e4837802e32da415c0d5215d200e3f2881915191f8e00683348faf07ac3f287f10b7706b42dd917a8fa708d463347b183d61ec2390c00d0e42094c3e7c1e30642077a3e0d1b718f91efe2f8910e8f7b14c473a47b98e8a18f23d8c2e5039d1e8e0689066866b1eec19a455f898a0ac42af47a183be078c19082108acf07cc2b3478d839e459c2c8446b97aa11ac62a475b86ba086a17dc54100aa0bea392c1eb03e63d821afc74506be29b2313cd4d108511ae3138602870b08bc5ae420984120e1423546918b4237aa1c2c7d100160e143ad446b88d608222dac1eb03d23cca235c69101aa16d42f184bf0976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11dc60740a180fe124c05084ec96330bb490a82ff064a17a437a4b178cb6136425c4b138aee14742cf829a8197032c2094b0b809e11542254b098a7e1c02065c415019612ea4ecc413082214744ec440b8bce102a583c2cd14992c160b780949607087c55e453b85ae14ea580c495083d2bee0b089ac8adf009c53e43918ade0e421e0c0d507812a0e2f38a829277009c49d433b8cb60cea57ac32905b12bc60898acd2241229e0d188da8e93229c3a44ae985ca26aa524ca490e252b9614189068e93094c50081df0e921d4256ec253140218b43a84adb846a07460d181d095b310a40f989f295af08b47d24ad394da190c24b812e938f1ec40f587ef0c9245444e3474b8e960fba54bc023152d2b4610f833304292b361538117020128260d18a08866b00c419a4251805a0942565d24710c212aa2a3c2e9034614e43f888190a8d2b1e6338a671b012b162f39214958313e42e6816a957f07a433f40038a82000a252c1a309492ae617e83210c412ace15381028fb7005c7ad47bb805e294a284c03122d509463dd82510a121f6c10c835904021f723d1c0d30f452ab62f084431479000e0018001231a0fc48a0481390261aca555c4bf0d41237e19988de916b068445a4aa98d9e187a549c0d11e892a2e28e86c8821f063c0c9810e81271edc3bc8092917b006c45e4a838cae1b8c34c4a5f85d2297a2acc7790ab1298e894915d0ab1184e27a86128a7314e43f94a5589ea1a02517c1a1033e4112507c54118b127d614080cc93d7469425349e38a8221a442c8d3318b1272610f89ab93c6086a2a3c54722c514e627a87b510ce14e24b2c0171eb115ce27a84c50ae632324b1c2e909ea2da2467c4f5094e0b94467493381a24202360c5e110ce22942a080550d812246158889091b305bc09a489183460eac8988819151521fe2a08c930d3521160d189648fc7014c7fe47ab898a2242360c4eb22e6109235fc4c5231913ce1e985d307b60d8c279415b8f0e056a324ce450359183e3ad85b90b77087c11a88c08ab307ac2dd454d85d22a0a29ec81b0b2105f617282e921b903e606a817d01f200740cf864882fb05f443f854d0a7a05f414585e501f2067c5078a930f5a485432c88ab13a244ac26291a3135514f6069853c8a9b05f43f1854d01a628ba0bec0d50ab205f414585e5050e28e430780f9003a23642a690148c1f0034500825307361eac36086bf03be18f430784228ab303542ac4721856210c22acc17d01f2067c2a687210fc615644ab454d88a603e400e819f13e914e64e48c7c82fb24cc0be44c980a205bc26486da82fb153427a80f9033e00344228a0f0a721784531805302f91eae006855f8736258c500417d833e222c40d87b705d236042188115055a05f22a6c9330a9a157c07c801d08a62aa451c87aa8a9b157c2a646eb88761bac30c454d8a9a03e400e819f001a114c3f189eb0f55157e2af89338a8221122afc28b0bca195c32f80f9141e157c4994a0f8a7e211622988449413150c19e89a980a205bc50786da92670344844484581f20074006884508da11144278855227246241fb8d27095521160068421084a109c275884518a9235e068905a8e83034c846417389ea31f463382ef12661ad40b8816f02e6073c3a0826311da202c12048cf90c221a4894881b039e31046b4489b8036226a049cc7d18ce024c00348ab81a2034c83547ab81a23ffa3c0c6cf18051536068905e899346d408a446981a23cf207cc54d01f211a4264453d81a24152234c78101a60344234800d03fe1eac25f84c511560b5c29e839a915739f41cd47ab801a114c1f688ab0002233c27587ab0bb20e6a234c09908d11e060698453013226a446b84c51a56230c006878093530a2c229800d001601544d389b507ce22ac4278427097e44e437383f71412006c54b8fd08f0303443c0906091bf13d42b98d8091af0a2c006800b152e28e445586bb80a6013c7cc44c98a9a002c1f686bb14aa0e6c12983e50ba617741ed8199033a086423084c88d770a2c07c854d0942003408e89a7136a21548c488a509ea235c2f2814311be0e6c50086bb07a63a9c05b82f906c5237e84b86572129216e32b86e30d3d1536068854d01f2237c22981a1001a216c54987818a7e1e0242dc54d01f2237c0d0912b23460a2c2f292150f5a196483589a91355153642d854c954b08b41464a9381a603448364a0985ae0a340e1821f0c621c6c35081750cae185c55f49a9898a27422a6c8df0fd20b942a687e891eb034482948df834203e4234c00d08d1235e90a85e50cb242f2440c6e30d8915360d0854c8fd3034c4d4446988a6282207cc7e901aa03e4145800d001611a447a888101a22a92234c7e901aa03e41458aab11ae11a4145800d0016237c5494469801a002c0d1877508d236b246bc8d71f02068c46f4aab81aa34640d18f5311bf005c46f47e99556034c3f44aab81aa220442d887e8fd303543f488d9002e216c7b648f38a8a112a3f4c1a101aa23cc22987e91ea52aa60d089f490b70a2c0d0885a954b39cc2349058953b0a2454d835704292a4e6f684691ec123ce0298a39200d23660d088de90b7002c46c47e9801a365a0ffc1ff122911a66aa81ff038623cc0e040f981aa03e443f81a3115244e46a880d11e8503e607c80d511d601542298a110fd1) (q (ReplayFast.packedGroup 6 0x49e01e8089034209641228942823f00f41cc82591285031e04c835106b6046c495810b030e16ac4b3403d813205c401e80c705860532063c17101320b2401e80c7019b08f404c40c7807a05c4066818b01321dd41a8821305120af405a81fd03161dd404c8351051205c401e80cd04260af405a832f12de0d748c38947013206842f185ef0be20a84396828b12e219c486940b5837e06f42f1800b054100f60b880cd031602643ba81a1075a074c14482f3057a0c941918321128e25bc48c8935016a25341ae8213037e06f42f780230e5a031c4b8890b0ce200f47b240b5831603341d68775013205c40e98289064a25bc3ab819512560af41918919128e02d40d18367072a049c08f8827067d074e1a389b6829b0d1c115814d052e0a720dbc0990eea0a7c14c829c823f24ac0c780cd075a05c405a818b01321dd41448309057a0c94190894712de09a44b8811f06ba084c0df85ef0e59047e495809910a22534447811f123e16240b54195875a02643ba83a323f505c604c819f03420654800817103a621dc17c810512ce403427a900682e306540cf809910a23fc44958e390342400471a81b7016a03340c5877502e2099c144830905e62524083891906620ca4196896f128e24d4135836706de2534109893c84d7067c0d181a10eee1ebc41a87f7240e20840fb82b50da20bc2134c19f03460dcc338890884cf06540cf809910a23fc44958347129a047c48f838916ba0262132c36f056506560ca82530199074e0db818b01321dd41328375053a0724162828883930afc04c4195836e062c04c8775032a24ac0e481d305120994133835b06ed099e4a48099033e0684152829d0cc6199c195909703f625bc354897284cb035c8fd41d381320d1c0e4821b01320d1c4a683d71292067c0d08e8d1d1206dc05a80cd0eea01c446e8946839306dc0c580990eea067c0d08877020a259c848826505120d1c0e481d284cb02640cf81a105ea13d484b41d381320a048fd4195813205b44288194836f033404c819f03420ecc12788510b1624aa0cac16f145d02d60668257032a242c1368935019a09a449e8213036e09944a6818b01321dd40cf81a106860a241c4822f123e099c14e81d3200202d47dc42678132067c06b91fb1256047c7f880b51f51099604c8327064208f20dbc0cd032a242c134893d042609c44b6826d126a062c04c81b3036e08b40bb826506420cbc102894912de0bac31a91c90b8e17544b985070d520e3a132c195121609a449e822b019a062c3ba8257051106560c586d912da09ac137893d126a065411680c6832b033410980990eea06540e9824f068608f6069829c832b0334109818b0132067c0d181a1040e04441908741053903a61d991fa819b250c066826704ca25b436c890a819b250c18d818b01321dd40cf81a1019a242c202892b011a08ec40487f5104203a41a3835105120c2408d894906420c8c49a8919007a07d208dc3090132068c0d082f1021a041c352896712320cc44b786a912e616a458f40e99286068418d80cd12161014495808d0476201c4138805032a062c11287750346253411e891f023605744b8875506da20c418480e90511046e1c4821481d3068c4a1831b080a24ac0d080cd1216023411d8807104e253411e891f101620140ca822506d225244a6815d12e21d541b6811b1062251c18780e912310da64a68943019a242c202892b011a0264428822503420ec417b89731fe6407408f83690f3510161ba821c86ef0f3c8fd437581320d6c223431b81320e841c9839f12e62534495835b0f3908962dc8098819b02642dc818b04320894066428586b60a0606b814e847b047c1b5833e844b173c24c849f12aa25b431185db12e1062e04c83d104be0f64125818b12160a1413e82810b2e24d411291fb1255089604c8597127a250c0cf81a1031e0e7c11e880706361f1402b82250eb60ddc1ba897106d3057448f431b92da1d6449e819f100e20143e28369123e0dd4418822506260c6c0338625128e25bc4aa89710d122ada1b4c16b0b0e162449f418b8496250c1ec825f013206840c5893504f60a0c49e859712da1204495808d073e08ec4068571080a015c02f8063123e25542c3816a83170f441b4818b03f211cc4b9436987be20bc1258943033e24ac04683691e5120be01e885312310da612589430342097c495808d073e08ec4028195044e24f41c68e3f06d22524083830d123220bc4184369927a092c4a181a104be24ac046839f047620140f281950162026471f83690526251c1b78801862620c21b4c93d0496250c495839f013221444a68369121624d40ca8099033e068440089470592162a429c0410b7a2542400c25f033e068c1898800905f0dbc1ba894701d2247a407c2c90379162e517816f200112061e891fa88e7162c2d7895f08e6092c4a144738902097c0d08091074208f4406882f08e5165e1ad8214871f259c04c81a11642165c80d8fd3016a214c2d786e11522250c3ce818912e60e3c2ca91e1047a203c478485383420264428892b02de417a2cbc0990342094c4298943125609941cf808d0b2e08fc405875f11da47844b985ad163d2c860d089b920363f4c0598f66963f0d441ae874e87930f241514b1d8cb6003425c80090bda032a58dc65b097514ae29586ec8927) (ReplayFast.packedGroup 6 0xe34002853103420a8411e84bd0a020c12057c0990eea028c1a383510391028e10e85ef01320b2c32e8775014602bc15189b700160a2411381c4815f02640518775068e084c1448275015d028e1a883ad056d00f604c8775007a089c115828906a2028c062c3ad05920332051c11b013100f604c81d3007a02643ba838d05120d44419403d800a14c404c87750342075411e866901b612f411d823f0a3a0a6c01e849901462aec232802b0be202640d08005047a036c3ba85d7001d028e04c877502d6051c164824302e20d4418382750ff500f611f81a1000a08f404c803d02d6008c1648243010205c40628306807b00140d080a303163f5449f8459093e00f211fc099000a14c40d0823d0cd233720c5c1a10a8a3eac38e818a847b08f486f854520b108f629f854120c108ee33480db0975075600281a121d2151482e41c98512089c47e80ae831724844ad80671281062631b8218817f08640de82a10bd6244201ec9390f3e2472016c5790ab500160028099007a0d741a8834706b600b43ba814303120a2415e8171064202fc04c803d06a20d1c3ba8189051200b41ad835d0286001415e81710646036c10c822d168603ec0138004831300141138486828f008c40740c7857a0bd40b840af859617bc0df4005813200b401e835b06ba031c0a3814301b619a41a880af0312062c0cf81a1200242645178347066600140ea81a1033e425c0b7892f03920b6c18283250479072604c82a1124a1ab43548929125a0cac290864d08161bc2002c09901b619a43ba800502de04d43e588d50e0e1cd431d864304f20a2417a81c90541051e01e833301320d6c0c580af08da067c0d09001145e001422688550f922362057c259028e11e401780ae828f00f40a3802c83930cac363418b8316026401e8351005a1dd40ea82530cc60be40ee81e3001a1fec19382a08317094c04c803d06a20d1c3ba825d0c7a12444ae828905e6077410082ea818f00b42d085a304ba08ec01e809906a20d1c3ba82190e5200f401685a10b461694063818b0476086404c835b145e07240b882db0666067c0d082f5064a425c11e8259200108f6435816f125e1a9c496423b807a00b42d085a302a9072601e802d0b42168c04c8351068e072410980990eea190413f873a8393026415f803d01320d441a38775090e0a220c5c099059202641a883470eea05c40aa89e906420a2413a82830c8105561098642829b02641a883470eea0e3414482f301320d441a3877502aa00240a685e3052a175c0e1821303fa1fea0a6c77501320d1c0aa800d06a20a8415e818a818f026401e835d06b6050c016403d805a087401e8a210ebe031c0e4412b870605da063c25704961bdc0a6819f0342400404c877511d608ec0b790451246052410d82890afa031c547909703ea1974848812b09ea15542d1859f12d225ac37d894a8477067c0d082570dee026410d80c7212e07d484884f51252167c28381f78b9a15520fac18d16d605da063c0990eea198c0638c18839308740a6819f03421d7c0e4909883b701c43ad41c98ebe087404c86670eea092c12b88eb054a1b2c18f830505121d141c3894e836f0e2c5ae41b589ea068e5658114832b1c74827419381320af417981b6829b23ac04c814d053a0a8c2f1889310c905361648098824f376c04c40c7836a0a9201eca21007902d6283851f084100f610e83b310e600b601e8a21016a00b401e80990eea0d1c1a8814d018e049c0c5c38d0511053604c8351068e1dd417a8a9b0f4a0a22093c02d01320d4418280c781320d740938943029a0e841cf80c6829b00b41908935024e250c13183231232064c192896f0eae0c2404c8293128e0d7401e8089034208ec134880512e220c40ae8371123d049e016832101320a4c05a80bf842627a205ac03d04b2026401681270526251c1a88347007a02243ba80b505ea0a2410c825f0eea067c0d087dd04fa09fc49a890b12da0c4c417848b03ea02fc2b887f8816b250c04c802d024e0a4c4a38351016a00f4044819f0342425c182819f034606841848325064225bc49a8263047e20243fa921303ee1b4415c4127944200f208fc367100102d619a803c805b00f419a8099005a05c408f803d0b7202d40cf81a12132424409386631522087484b8a2f06660532093c1a1016a067c04c802d02e2424401e811f0b7242642c6829f145e0ccc093814d89ea05320b8c6690c510536044819f000a068457e816d1a4611e405741279292047c4a18399005a251c18581a30342062c178411f84b200f2016c1c9005a00f404c877507062a6a08dc351043900b605a803d005a0c9c04c8775043a0d443fd402d9292250c1cc80890132067c0d181a1126a098c186823b10121fd441081f705e200b415f8099059a1a942fa819f03421bbc84a86d112dd00b601681da816b026416480b4818f053449540b59292047c05a8809024d02d605a89191292033408f809906ba251c18581a30342208417886a5018e0cc408d896f12561aa40a6c1fb12e5031e4a480cd0346251c185921301320d440a68775033e0a241138170816b2524066811f01320d444a3830b029a00f404487750342064c0638a9b0512250c12f8227047624f405a880506de0a0c418875912d9031e4a480cd023e031c0c5c8231016049a0b8c2651279))) (q (ReplayFast.packedGroup 6 0x39a1cac19d032e0b943948b59135e023c611426784da28a41f0819d07a6066c71e8e4f1c6e005430782fd1c860b94073c953135e00fc50f40058eae28a40ce81990bba174c55d80e7072a119c0bc8717000a3ae47098e3d0852012c22d82668e2f06740cd8e231dda393c059845b13961c5c4d8400587c20f4c0f88005085225644a987c305f900160f88e47000a386a1cac759072a05e46f44395833a066455d8dd51452376400d800d001206640cd890107291d660ce8199157617742e9846681cf1d5c5148027001e1d6423e80e701891d663ac87630ece1dac3af80f91d711dae07c8de88ebf07c43af476781f2391a3b1c0f91dd91d7e3ab80048eb306740cc8abb01f2386a002c19d032e066c00980b3132625f408380048eaf0f841f2820e8eab0b9415886d28e8346a4283473d8bba174c62f87ad08c217ac0ce819907b60f943ad8a3304651cee229831a8e530f840ce819707a6066c14382e505fa287c5ac89af021200fc613841712a51c8e15a87d68e2f010c4c04715809e22ca384c66706ba0a92383c35d03191bee17183088df30d7405b46f380a20ad2136c6f304da3b02379c1e903e23a82377c01d035d1b6e2cd84aa8d831b7c91e80fc8d7f0a9c344c2b5183d09c61f083db0bca32442f582708ce3065c0cc814a8c9b06640cd84db0ee1102620484ba8c83136c23e4635802a07a4314c1b7035d189657180150b15186e0cc819b054e240473a45e1a42a13ca2edc5eb0bd229722eac04d056917465a784f28b7310dc90545a98292052c19987bc8b37001c43445978bb2174c2748199033603f40138a5c8b170ad440c44f38b9613ca2c4c459056516062268571a3460be201cc2e505de3b8201ac19d033600d44d78033143d00d60ce819b007200d44bf455d8da2174229cca790a3f22e41654501833a066453944c98b96065c0cc85d3029605241b08554893f0f841f28d0c836f0ad43f24005800a06da0abc00502ad12460028aa2891700146254487800a2ab2049c0050125120600288bc88e7001429c4463800a226a223c0050d811016002855c879b001450843c9800a236a1d7c00513a10e8600286be873f00143914399800a13221cac00513f90e3e0028b2e870700148984377800a166a17dc00505f50dd6002861a86e700144e64371800a33221b6c00514790da6002918c869700148a2432b800a30b218dc0051a010c3e0028c4c861b0014656430b800a1d9a184c0050ec50be6002876a85eb001436d42f1800a222a165c00522c10b0e00288a8857b001444442b9800a178215bc005110d0ad600287f2800f0014003409b800a026a076c00501d90ace0029140853f00148c74299800a30a214bc00513510a061f6827f8bba174c230427185b21b7a137c65f0e2909b60f981f11d1509ae0028b5484d3009c16b86de84cf001441b4265800a32da12fc005234109764338857001a1e9a127c24b152a29fc14d424b89c2139414d42478cc60a82122c32f047f09ec10741fd8cba34ea0f0c1fd057a27140e185e303c2003415042258b4e141a096c4e70bda04b210ac6f30c9a149c25c41dd83c209d40f141db806209340ef82830c7d075631e84770e9d074e1a586ca812b1fb404a4073893201cc2c384668393150409841bf845a08520dbc1571405068632e82cb0791067e26a8b1a83270c7c3ad84630b7105ae17a82bf0541051e07d81010b0605aa095ca39001d049e32e82a282371be438440af8aee168c14d40a380a2236204cc2570e5100f601e85410a8a443201ed0770a7e41ba002c0af007a0014298809906ba199c38c87750146046c14f83b10436241410e411b807a0894051803d000a14c404c835d0cce1c643ba83b503b503361ae8dda8147028c01e800501320d743338a8f019a049c0cf81a1145e150484840cd813200f41ae873d0b7d028e0578099007a199c1ae87750146093c123828905e60382057c099007a199c002853106ba06dc38b40a3813216e401ec00501321dd40cf803d014602bc0c5812b02e206341a8811b019904ae04c819f000a00f4051818b0cd214c406d84bd0c5a02bc17c82f705e608ec28e8775025609740a385a705120d1c1e68216825702bc04c82f705e61dd41238289068e067c002803d014604ac0c5c14d20a614fc825414d8a8a48ba0a3c95d0c79046e12980ae819b07741a18218815f028c01e8005033e068451785452131028e002853101321dd442880a3019a02bc1d7811b00e22af208dca910131033604c82bf0147026406b835b000a14c40a78851007a1dd40cf81a102ee0a741d78a91043609cc1c4828905e6426429f9090807b02643ba83a3007a026415e80cd01460c844f440a3807a028c04c82bd000a06840b8823c819b00f41eb80a3047e08b40b58099057a00140d0823d01b605c4191802701f50316015881e814705340c9403d81321dd401e80c501460d1c1a88289071a1cc40028531013206842c0811a814700f405180cc823708ec11e40cd936e1cb2062c0990eea0e8a01ec0990eea0e8c01e40af8132035c002853110a20d6c3ba829d1522086c1d98070807b00f404c8775043608744db8227018a0a2201ec0af007a001404c877503420d1c1a88289071a08f406d8099059202641a88775068e0a2411380cd0bc623f40df40cd81320d443ba83470512) (q (ReplayFast.packedGroup 6 0x65c0cc803e807302340cb81990072034401fc13b099100e60208a2908aa013c01f808d000e212422a806100ce041c01c8e6118aa109c00240398f86009c1468e6b0d7e00e2030c06300c1019e0cc819b13de06740cd8a3b00be2602020c08d1452020c02680a908aa00fc020825f097e1d6c50a4041810601340468a290152115401f8463103206640cd8027008203f425f825e8083009c01c82a70f86086c53285da807f0c243c881990336087c035825f097e03fc15382650706019c135803f008238dc0d98a2480cf377c0cd8199004e03e407e4063833a065c0cc8063159e017c4cf4063833a065c0cc806700c6261a054c05707b60f94054823301f209a2054c4550cb212044248859009a06640cd828d04be12fc07f82a7015a26d40548e9e815b0134053c2230705020e041811d011a06740cc8a29014e2aec7008a6f06ea0a5c42c88490a82387c33280a98bca0a2c6d040a7811a28a4041811d07c20f6c1f283d3050238047088a6f052e0ad42988541103202dc70f835d1c2a2b8c06f8e26810702340ce8199066602dc520830922ba28a428a80a71c0238f40418abb043e03aa053c0b71482001c42488590b96174c08e85570cca029c2808da0814f029c05b8a41061644a42e585d3023a155c1ed83e51c2602a411a842e81531994633809b1c5611b42818a6d0e8a107c09186c4814f02dc520830b2252172c2e9811d0aae19942ec83e1033a066455d8e13043a08d46338e2b10ba140c3a288c30dea1b12046c08d093e02b409280a7050202a218cc5451cb502a60ce81971c5e151418d82971c020dd442c831908da02a218dc01d0c35029e09280ad011a029c3ea8e0503120394008813380120c6a053c197033229041ca8a41016e06740cb81991c0a020c0c48053042600240538e32824b013c2e585d3024a156c056801b093e02340ce81970c9a1e4c0998e851cce11542cb853f1ce608ec25f8a588267049404680ad032e172c2e9855b0036066c22a8133098e3bfc2a086db17a6042454c464d88aa006c1f083db07ca0f4c326869d1d0a35bc38bc53f0b2d1a7634e86af8d5e113477f46af8a820a5a34ec3771c9519362e585d30ab604ce11d84bf0265131e2a28596889b151414b41338036097a092c7d5011903ae71b8bcb1bb102b624f808d0faa290c70d84c71cde013477a85cb033a065c2e9855b0a8a02dc092800705f221643e3844d089604cc2368067015a084c075462189ea1b6a030c19d032e06645b98ac300c22652263c019098d186e3e18e0c898f1f0c74c449f866602343e18a4307b60f9426340e782de2d2c17c408d832e066430d8a510c9a186c0cb8199011a290407c814a811b1934394808d0022005c0c48dd4811b186c394864d08a61abc0ce81970d3a1e4c38b862105b60ba40738e2b1c02065c046810b020e2f4406885030991039e0ce81990106039c03f82130012127a046c19b033a26040cb8a07011a094c52547298c36193439482db003611543104729833a065c30d864d0036115434e86af0332066c3108717056a206414782a70e52041c4cf8acf00be2dcc10981e30012323a394c19d0332066c4f7898100be28ec10992188d3b1a7438bc5710e2d188617c91a30c421c5e772844b032e0664298853f0296036476b469d908a3b342cb8197033214c429f814b01b23af2326c61b07c206740cc83d31da6193417e8eb905ca1a743578333108a004403f8e1b0e2e26fc02d8b0e8e2f06740cc806500ba2622357c5cb032e06642e980b714d6052234ec19703322904027814b0a02386a326c253033a065c3c98e4700a63bd430d8ed30b960f842e983d30062486416d83010c9a13242aa8ee9016e14fc199825d22bd193602980d90a0619c400784250a620044313c46d0b0118862c582908c37172c1ed85d307a60d8c2ad80b68c1f12fc31345db81f23b4a2cbc57108950e5606b814a850300840c4c19d03320622138c2cd0b7d099e06a864c83b305240a583330a62186a01cc5d90332174c0cd803901fd0626140807e822313ac0eb40e7833a066455d403989d2035436f4005800a1cf40028c910bb20f8407386f103b2001401c8423001a002420f8a4507c206642f486190c3e12c4088818883b3001401c8423001a00240ec866504e107660028c910072108c006859681cf0f8401c8a4507a60bf40028c910cbe21745308c4514b900e60028c9107c20f4c01c85e90bd61cf407383010a062972073c0050e7a324401c80e714c2176a073c0050e7a324401c85eb01ce0c7450a41259cde0a5c72340e78bb20f840028c910de21cf401c85eb0bc6174c32a80e708420024006827081cf0f841f2841d0c7218cc0ec8620800b0014357800500621d2201dc19d032e066c4ce803b12f500e62ec85cb242a1d02002ca2907c206740cb83d30eae001407382fd007237946f08dd91be2377c17281eb110a2d644d78df50116083433f801d1bd100e607380050eae00e413340e78b960f842e983d30faa199c1ae80b701ce0c143a285570e2604942df40e786ba02dc3ea85cb0ba61c1c2ab40398eae09b42ec83e107a60bf40738959072a3b6c759842900723b4c32f85e5169e1bd434e439587c20f4c17e826d0bb20f6c2ee83e5072a3b0474584291d722d3c37a8ec505b20bac1588c1b0bee3072073c19d0336) (ReplayFast.packedGroup 6 0x28ac0868a1e820f041c0848c2682172d944fc810b16b10c662468466862f0dec1d38062861714fc15942bba2a24624469828f095219d4382429b801a00240d783f9054e145a14ac4cf00c905fe26c817e8513005c00d8f1485034564165427f81f23d42136cf5d1eca0ac47a6426988ea0192133c4ff00c9032e06a802909b6032a132c8bf0b1a0d6c54882bf049f086c1d68070849726e458685a100c902462d08577099e01940488c7284233e247aa82b11edd076632f88c8838312340d9c43d0821068625c8691097906762f4841108ba02b20cdc3d7064e051a0ccc53f0695032e06584b8800b00140d040cb800a032a04cc0050131065e00289d8832700141254189800a093a0bfc005163904f60028192815f0014057413b800a2c4a09bc005073504ce0028a9c824b00142fe4123800a15a208ec00509c503ae00283a281cb00143ee40bb800a175a038c00500e102de00283bc815b00141f140a9800a0f7204dc00507a902460028352811b001409b4083800a0d0a033c00505750196002829a80c70014144405d800a15dc14d80af0b421b34362841f064a18345ba405b800a10942d08b0d09721c7c2ce404182fe36da01dc3fb007344e4161403791f60e72019c5ed13b9001601d8039005200dc01c83db07a6016c05b8363006610dc002403387b600dc1e9805b016e0d8c01983e106020f940208a19007217c42ee83e50382084c17585e50e1a18f2020c03907c20f94108803707a600cc18085d90b962efc032804104ce141a020c04100b900de3e18039006617642e583e107ca0f4c01b850701060c14103806700c60102041c5cb0bb200cc01b850700720f940188c8504a61e82033c5cb0bb2141c01c83e107ca0f4c182820700ba018e03285e9086e3144031861f0012003432e85b90d1e0a82032c26d1be2377c0f58de080bb065c0cd88e480830104086810b23d101060cb819b1456041c5b240338072099c01980410b96174c2ab86f8806701048e4803700ba00bc2e585d30ab602dc199803300ca0ad400388d510b2019c7428e7301ca01ae29f844a80cf00e42f680330d5e396c72983190e7d017602080d300b9019602a80531c65017640e8038808300e413380410b96174c2ab404187b6174c01c80410bda1ccc1e980b704de0d8a020c5e1006f099c01c403580161022019c3d300ba0f8401a8301006e004401980390082099c03280d10bc217442038a14806b00d4032800d1401019602e8037002200e41f0819907b6066c360405d806a00cc00887d500b602dc3bd821324321f5402d80b70022019a02dc0390b96174c1338556806b00cc008877b00b600e42e585d304ce00ec2ab80b70426019400885cb0ba600e401d82670aae02dc035803707c20f94103805d006901ae1f083d305fa019e14980d30dbd01962e585d3033a155c05b8333032e37b46ee816f0a822dfc4d280910f65017603280330022172c2e980390076099c2ab80b700820b9402e80d30ed21b7c20382950bc9019601b8e8b002a378202ec0371d2200546f2405b945200dc71b80151bb100ee01c826700c900de0cc819d157600ce019803700760064035403b806e02347064037807217a400883e1032e06641ed83e507a6066c13387c3006e38546bc803b041a016c2f080d103b2323a02dc03908fa12fc2f485d907c238ac37888cf062e384a01dc437007100de3e1803904ce0044009803b086e00da01dc0131bda37942ec85cb07c20f4c18085071bf213d41748066806f00e423e84bf0f86099c2f481970332066c2f080d1191e0a9c01d4033810600cc01b80390bb2172c1f0819d032e06641e9819b04ce1f0c02e83010a0e016a02ec7c30072099c2f8809b0bc1016e02e8067021202ec02d897e813700440cd8199191e034407e84bf054e1f0c01c82670026065c01dc671029214c4199803a80cf06740cc8b1100b6270202ec19d032e06640cd810d027a016c498403b9bda39d46f24037810600e40d2861b006e00c41e983e104ce17c401d80a9060100ee04181a50c36282c01bce151baa0f841f283d31c260bf410782e5006900ce041805d006600e423e84bf0be200440cb8199033637c413387c309ce37b46f28df513c237e42f080d1191e0a9c2d44033832e066c01d8033006e281202ec039010617c40d283e107b60f941e9806700ba186c1338d7909ea38ac2f0806581a2132202ec0110072004c02e83fd0f8601943e184eb007217641f081990336099c07e80ff1bda034416b84f509e61bd46fc865f0d91019601c85f107c20f4c17e830104ce00c4054405d833a065c0cc8065130e01745674065833a065c032805b133d019e041809b0f86019c01c85f10bb2172c056409b8106026c01c85f1034a17642e5861b015b099c283841b015328d42f0409b833a065c0cd89a3141a00cc6ea408381060064046c0151ba9020e1f083db07ca0f4c708806b8026377a033c19d032e06644d1805b15a9018e2ec85cb07c20f9437885070c3e291410340618cd2137416686a0807309fc01c80611452391c10f8a431c36018c1358de880c700e452184591c35018601c8a431c36018401c808d145202e4723816f1cdd00e601c80110036005c6ea8041833a066403f403f852e299c04d4039808200e401f8e05145238cc0c480e500a604ca01fc08d01f2)))) (q (q (ReplayFast.packedGroup 6 0xf9e06a80550f563d821afc7a504220ac43cf85e9001a015459389e307ce1eac236881b08663d9c1af8ae30f4f0cf47b447a584221e7c2f487a701a2416c02a87a51ec51e9e10885911032206c3d3805507561e7c2f4800d13c603547c047a78f3e17a43d3801515251e9e108879f0bd20b94158800b094a1b4c0f4812b00a63cca108c79f0bda17a43d390e112661e7c2f685e90be2003446682e5050e278c40d83752242005410847a78f3e17b400687c501aa34ac86d89e31eca00541ba447f8e3211fc389407b93c60cf403d479f81aa1e9c3cf47c58f661ec23c6c2e70f191f0e0b781b48f7b0ccc74e47a78a361d64145898b001a111c3ac828b219e146c3d347b3a2520ada3d7c0191f391e7e069828b10e20a2c3cf88c48f5717441d587e48ab31f9c2ac47a7851621c21e3c5e3078d1d7e172875e8f4b005444846258c4a2a7c1c1479f801a111a1e3ca310e8a29240ec40ff820203fc06883c681e300ac2f880f1059e16f4209479d87be0f5c1198518877f0efc081413f88a6340c1fb84bf084e04fa3cdc2b10ba107760ee82a48a4b005442140af8a4a02ba125c577121a092a3c9c2a301ca091a3bdc02919a51dde01480d102c20fe40a585c70b5e13b420f91d923f11cce0278455079917460f98015035d0fe606883f88b4f0f442e845538af61cca02ec5e300b9039e02880e687c3154c1f044c980aa13221bcc22b0b4d01062e38040825700bc095418980420622091c489024505161bc8144869303441a4418f80aa063a3bac05511e5092e018824a84cb0344132452d81a214b23b8c1f70acd01f6010807c8deb035c37a476b8cae22021cdc4d907350a2600e82888ed3035c45f43198af20c620b5c0d302d504b6166812c805b168401647678bce216a34ec4790fb116c61c0869c8b5319842d845678af216a21e2c0150acd02f605e83c4824b10e409246998dc6195c2f38699070e216a1dec52509aa19842818439110202bc1de800d09791d8e006800b03811d7e17490d48eb7419c172905a8eb300341a1ca0104a6249c0ef87cf0686087238bc459009e1c5a2bacf71204a02cc7ee417b89fa01920a2c17b0aea0512090c12110611d5e2bc859f00c91d4e2bc85a10aad1d4635f8f7903d63d7a09fca83162a04fa3a4c503083d1d06338854f00c91cf6383813d0b7d0ed61ad8a91076a086a1a4c163069205221dfc3bf09710b0616082c700c51cb601789ce8b3b0034005859d08451ca63c388670f551c3633084bc8e17013c1b646f981ae198c13246f586b60a721c6c2db07191bae01881de8dbf00ac30cc5f114f901f60b0807c865f10dc2f486190dd61ba4293832e8537005c171915d2272012408b829a838310dc0e043e187c20d84543800f02a2029436043fb8f2244e403683fb02a62b7a36bc22308b20e72360c3b310e907de2e281f685d71d4c930427984f20baa35fcf51214e07c4847427984f224da16ec75305b91abe84a8f6503e6438234fc2b1058621ec33c469d8e160dfa348c69105411a4e02782b2833b00940ce42838a561bb42678412840f187c14182068d2307740c6468f89b22c6a122c2d7051a131c122869e80b7178c02d41dd83ba078c4a283168cf717a4065452d82c214b2338c4bd0976193627f864789a60192315c65b0bda032a30dc02b0b710476209813f092e0472307c71b2312454432f874504de1c4c2988333119612a2228c64708a218aa2fec37510b107062f48423084207042f4859c844b108c11284208bc300c4271c5e909c5177624b81968bb719a406541c98cca032a01ac5ed09b2196c20680350825064620985e31435063e0c8818f039117660f280c484d311dc13445d789ea27ac63e45bb8afe01921c6c2a713050c1e166898283c3078416482a3054212c41c6830684ff005c00e85bb00220fb4018827f001d174e2cf855a8ba30c5c1d9814884b7096c3a883b103c5172e40a828e8b7700c407c916a83c30bcc0f041b585d206d22dbc66709e516c600580090a0612f425c8425161a16842bb890d00c916a62d0848d00c9169e11386d700c516762d38196812310dc2f485030cc2108c20f8009001a16e404884bc8ad346d48a88af08a7717ac2f240e5874a07140e1832101c914be2938a8a8a2f166c253451581f244f2280c2cb11a61cfa279c35d049f0a8c12782a489c7314463a84370b4e1022265c6d11c760ada127c31f049e0872264c5450565131e013853a893f161413744818e8a2b4a231c099150d10f6196820e885f0b4404c8218883702e42dd8a86881300a42088413091a064a203c14b109a053a1fcc02102c222dc89e884d02950f9631f83950c750f8e25c85310c1d0f866df855306c203d40a743dd83d61bba050c00901410f6e26d85b680b7016c25e43d589b636fa1e9ce0701f90efe3be80fc8143058405043bd884a2c3404643bb8b9219ea149c5e305261a4a1dbc45906e50ed606b82a3151e01c21d3c667099604f42c6427784ee23fa084c3b702110e8e141832100c50dee1bd83a50fd5061e0c3872c873717b432d8cc4872b0ed43a7435389a621b42f18cdc865f17a42dc918514ea00241978c4718a10d0e1d280e483fb168c2aa4005800a07f2198cb5f150d0c6e32d84dd1435061e1c5897482170cc429741098b62061a05ec3bf077602f2083c10b020e) (q (ReplayFast.packedGroup 6 0x7260e481c288c719a423185f10195118e33480db1f72118c7ea82f105961f9c45c8575097e075c2758a7905b60a8415385d11e2d15d6161887b0da21c7433b446389b6075c275853905b61c1a0e4c2a70aea3f2c01582c310f630c425f847d084e132c0f289d315ce113c15e8d670e3a3f548d182cf03923f3434d84631f5515d6161887b1ace1c747ea8c31097e114c5588fcd01aa19946df84bb1f5614c402a82b2844b216411243e38a060f8c8de456d8cc2032a125c4b9049612f22b0c0ff03890ed658683b50845155e8de8503049612e2242c7510d7e12140f990d081fb040c22080fc8a57006c00b8f108a4712fc2b445218c2a2b9227ec5eb152d11fe4258b5708fd13362e2859f087e107a1cac3ef072a1d3c31f83d11ac1127e24f801900263d4224fcfbd002a3c6a22fc45f1eb9124e00e80171ea512160f486be88ff07c4301445f9ec2229c79e4441865213321ffc1e90ddd0fce7e184c51f790f1e3a38064876b10ec0324355886e1a72149c4530c61049e1668126831b199c1aa818d02ee0ec41498d7c875b18344f84317a1ae14fc8674255807e178c4bb424984920954038831704350e8e02a80531f29085626e8214810700fc2f183470105078601381e0849700c4125434f9652275c53c43278e6a04a2192c05305690c868ae91510d290c7e018824c8583109c34e424d807e0c7a10ac03f0bc612ec2f382a30b62085208dc2c10235077e316832083ab018c0ed824d03be0e8c0ea43218882109218fc50300b5093e199824e86031f943f881cc85fb008457d428b807e178c3c183b4842b036c33484b902e205d419286bd042909e622982b90f0e0fca13bc03f0bc60074137c2f9000e468c112c8491b4107760ee82a08423148c3ab41fd865201c20fdc321064e05c201bc45b044600dc53841d38ada1e6a0c2c03f0bc60c8c19482a08143028452b4151885227ca041c21701060a8a09ac35102d6018a094c6d10a3e1ac208dc1d30d060bcc031410783f605240a8857d03f9038e21380dd88da107a064c2e7115d022e0b785d680bf19cc359403f8f3e17c402f803f0fd2003406980d5088e4272033c43509f6108a02fca3901aa03443ac879f0be200fc02f800d00ce05bc223900680cf00fc3cf85f10a36411202fc00d0f3e33ec2f4875904f2019c00681850f3e33ec01f85ed0bd217c4145805f0c7a18fc2d6819301ba1ee40458287060600fc3cf85f1001a33ec0c9846d0bd22e7407180c9020e108c1128b9909d614845d285f710562c9c8264107807e1e7c2f685e90be214ac20b820b174a2e7c5ac85f9094620aa071c7530aae15ec5cd8623174d03761438143031603740648bdf05ca1d345d082fd064a0c7c1908beb17262d9c2fc86730f7d017e143800d030a1e7c67d803f0bda17c4005805f0286062c06483e71462019406e82e517420eb417e879d08be1e1206ec18b212a4004848904504224262064c2870606022c5d0405f846a0a1c00681850f3e33ec01f85ed0bd217c414585e300161e9424986390326032418180e30a621d4c2ab857b0afa103c3898277066613b406e821305d2297c5648b6d1332017c47440e3850e0c0c388871907020ccc55b840f0a56105c06e82e9173e2ea43538ba481bb45bc84b40c9801a1e7c67d85ed00160f9c58c8065082e103c3a9849e80cf00340c2879f19f600fc2f685f10016019c3d2849303261d6406483e716320f1c20b834f081e2adc3a9826e81930a1c1818ba301170b94174909680cf050c0c58be880b31bec024403f81aa04d4005812b01a600fc06880592042419402882b907563db202cc00d00b2111c8364059801a14fc22382b91fea014c12e403f8f3e17b42f1800d007e036454380b906c21e9431c847e807f035409a80d3001a1e7c67d800b02561d642f685e90be206143d2846d08ee064c27e8423084e0ffc21a806704162c643768561060603742768059019202f42bd803f0116431486584f50ca9022e09a80bd0f3e17b40f5808b18d2318c4d98c6b0cde15d206ec79f0bd217c410581350bda038c06e8169017a00fc083811b03e607ac1364059826a1e7c2f4800b09da032405e8059007f408c8338301007d016609a80bd06061e7c2f485f10416016404590c509ea432a05ec01500323c62045c1eb026a1e7c2f687d70ab2215c44b87a70c0a1aac3688575135d01663cf85e90be2082c09a85ed0caa1a040f5801516ca26cc6328c5315de1c8c2c984850116016409480bc8cab4314593905489fb00343cf8cfb0f4a11dc0c9800b082e103c3a984fd044a127c03244fd801a1e7c3d2800b19f6034c23b81930256105c207875309d611b409a87590bda17a42e684fd0a46195431c8219043e03fc15387cf218e3d743d087aa8f9f04d43cf85ed0bd21a040f48bcb0fbe1f9489488571b221e9e87d8a0f11551a067b78f730d023dc23d2ccfb0bd21094210843511591e86029875d80aa3fca1f3c435137506163ae81850b5e1092180c54121ed078e0f187cf0f420f44180435f8da213d41748813191904d63ac87a50f8a04d2108c71d14120cf47f64135826a034410887a51e7a0ac43d5805313fd04d610887a505620f9c1088135186a206402a854104b904d610887a50562003416d82e907ce0d7c275810d00aa15044f187ab0f9a3d9c09a82ff0f4d) (ReplayFast.packedGroup 6 0xae43d38ff100a60a6479d47a781aa00bc0078a530f4d1c1e27585388d0b036c181434f8a2a00bc0088b7b0841048609082db0f7e0d3c83890490ea2415a1a7c7bf02420d3c828905f210607ac16d8364869f1a143df8121069e1f3c383834f0f9e1f721a7c34f208904f601f813c827311543498d9f02711f3e9088303007e196409e47bf82421f3c3ea90752092415c178881b192241cc3ec86110bc600fc3df47d985e2206c30887ad20c51f5616d87d5003a32443ee905d098a340c424881b0fb230d482a47d981f21f623eec563056e0bc426291290fce07347a347d98cce04f23eac2c322721f5482784c51a061f5e00b8f3a8fab03e432c813d06051f3e09082db0d0a412483786652352324401f90730596454461a87bf827a418a342c685024104f61ae813d05451e9e008870b1f511a163d383030d0a063482c46858cce03e42b182b705e20b0c15c84bf22521f9c89c885706ba0a8c3428f43054e0ffa3d3d04b060606368d4835d031a07d23cfc5e723511e7661a90728ae70ac4173843088870adc8949125046a09848bb41218242110c2b9907521060b0c89c879c8ae715cc82d874b8f3e415a2b9c57320e21d2c8244573869e1c242b987530ee515ce83382e70ae6196415b82cb22ee205c8c4833309ea22722b9d0670ae642021a7d04d069e413c3d2c6bd2421110e090844320a2417c83a90830e1241ac3d887f10f0e1e766a88f488887048422190712092415c3a5c1eb0e121d2c83144438242110c3ce905b0f3f0b0c89c8d511e791e76384801d0ee60b9c4e3878586ca07a47a24773a0ce1d5e0f582ef06c91d4e173875183d60d92221d04b23521af42f9412199220484221905120ea1d4484344439922110c839904920ae0b2c8a886110e12418a221cc91024209e422187078ea24172221c01d0e0e110c3a8c4c50ac5110e3a8906884f3413c26282cb057209e48c48443084e129c18784eb01b91d4615c9177066628841928ffc8e131c2401f87ac8e0f03e4384412199220484828907d210e1c1c835854d0e410486648812120e6412482b906f0e0e0b2c177906322a230d2090c121003a03e422987090ea2416482a905d0cca153461a881910361e1c1128c550583014c160875c8ea3158c16182b9056e12fc8ae913910ae44a43a841218dee397c73190452096413c38382cb056e411c8a8912922c60bbc8908c671b220abc155839304c604823a8c68520f63d0c83282b107fd1a162298c55084e007407c86650976368429880530d0a0734793846d0fb11d3e0f4874b85ce0d923a3c1e906c91cc62f8921481ff03fc4f246c78e9a1b1a08dd23502351c7e01085148e3317c432b82d709ce1d9c122471183d20bc41b287e705b61744153824681ff00ac27380ff15cd04b625f8da880bf13d41778d91107e1fc43f788671172017c6d4410b81a600a409682cd09ce042a1a7c4f505de0d3a35fc2b10d7d00ee22d803a8c932724324438d83d20adc161912922ba073c1c683fe81cb009c072452585621492346c17f0d1918562f388e6867705fc30a833b00ce159c21246fb8a0613fc27d85ed09b20e6c2eb80648ddf305c03140e585920392376c50306351a4633486908dcb19a429d41ff806207fa36ec4370ef51afe00a884681cb05c407281768aaf19842ab419f8a92067a35ec8ef0cda245c359c2b90f0e354479d46ab8852122a353c03f0a0646f434f831b0bea00fc2f184b90a4e37ac0d085c70e951a7e126802f1fe23cec01f904d0bd2412400b805308a60f8a293c74505da149c2d645bb97921b6a246c48d0b7507267e781c91fa51a5629f86928d03109c63043fb854e0fea1f1c66107c516b636289a10d99123e306876484eb3d847c081eb1ea5083e13a820e810b0094042408d891e02322bdc66f005216b426d80d509fe103c20a8433082e178c338857b00c919be01484db01aa10542f184b880b700fc02d46558cd2036c12544cd8b8e13322d6c4cf086a16b4206840f00121c7a2aec2ef0ab9102623b84088c8f17c454b46418be228b22cec48d160101d606c8639096e12e42a785e30bae019403a8a7e832300a426d819087fb198424691bd096a00fc1fe859c8c07180c26d80d50af2168437242958afe0a5231cc5790afe12da24cc4990db90e1e0d58731070e2792311c0d30b6d042e08581008c07136c301461589b2196c25a460d80123142302c03f0bc9180e06a84b68bf30fa41ca451d8a3a191a2edc5e90bb515f62f8856c8af715f407e439b8bda196c54685850af60e6a0bcc45d02f117de2698a948baf10cc209840d0012123463b417b8a0a05ea2d8c773020516b6005803f082500d621b80348aeb10dc10644cb96be08721e2c6650a9233720e4c3c503923f342658fc913aa3f42265c3c503923f347e885751faa0ae443382c9018a0794265842708fa164e25f8a268aeb0f14231c5f10f590f161e28fd508c61eb42ba8fc888c70f147ea8fb91fa2178c01f82f110360c9c6468fc8864f0d7415282a31afa0b6c19343c59f723f4436882bd0586234443d83c50bc600fc38e8d670d3e0a9c7e482a308c60ccc7e6853f0e090f167e882c310f20ae443382f10fce3ee42ba8fc908c63f3429f84a9005212fc2098427078a3c5a2bacfd105e2206c6468fb883933f442f8802b0392079426584270c81))) (q (ReplayFast.packedGroup 6 0x171c21f405f806a017c13c84c309de09e483881eb242a00fc12690630ac70b941b244ef827a418c1659151158a1644839413d8cbe04f2261c4c300be09e4277801d0a9b0adc53182c289e7007455f44ef856e0b0c894915d039a3d12261c05f04f232443ee427984f241221ffc38d07fd09e63d2827889771b3c33b43ff827e413a1c6c4c5007300e4681405f80be0e34837904b20f2114c00e836d00a615647fc884916f61a721eec2350f710e3601a805f2352197c281803f097217cc0d7c68b05d9017e01a805f035e41bc825907b071a419415882f10fce0ffc7a1438d81f2093632f84f2835f00d402f81af0cbe140c8d4803f049a12e401784bf0e7a0a7c7a090731fee418c0f4801500a60c9e1588628853f007422986b907c6212402987e3103616447fa41af8bea1a7c8d4418d88a603e43eb83e280bf2b1401a404391061e1c09f4035806a063482c804320c214f482f4043806a3cf401a804320be2d3c82e805f20b6411417887e7064e1e6c82a418d806a017c8228043031a0cec82e8f3d20b60bc43f3879b032a41520c6d05f208a0cec82e82cb22a232340c6905480bf00d479e803500861c2482c805f20c205c621b82cb080a462425f84bb001216e202fcc5f20aa17a4908905d086e411415880150d3a3fcc0298624806b00d4828805f1e9241ac2a6874680bf158c01a908b20a2010c143810b210e05c484188ab032a41f429f8f4905e21f9c89588d10ba21d1c15382db00bd05c62ed907d1e9214fc14381e9002a22ac17882cb0e8e1f9c46982db035e0a9c02fc29d06660a7c3824035808605c401a805f05e2206c0248f470c223cfa02fc5750f0900d60b884c3006a0bc43bc83dc806b05c426180430ac600d4085820b002a07a4250814301a6017c178853f0e8e1f9c16d838d035d13661858c4f0809130e01a804305964624014812d825a16e202fc01503d2017c84440498bbe0ada01ac171008600d4024866702e2010c2b180350f9e065606d86690af6136c68d84ef03ae13fc2ad4049808605c401a810b009241e43a99064809318ac0214035806a0654024907b0ae64192024c04905e2206c79f8c8d1e8d11460f28aa8809307a400a80d500521dec26d842705e21e3c3f38049159a06ba0cac59920ca1d3c7a140358bb61872016c4370bd205fc26c803518ea00b420641718ac6010c8298171065e41340ca90471e760b9c19fc1f106c90656826810b209e0b2c44682870a7e44ac46888830da2398c72f81950a02359c2288b090cee0d9c39b87390982130c416833e865f15d4829853f209e1404199802914423fc402982b3089e1d920c8ca7501de0cbc66841718ac6010c825871f209a05c482382e70ba6413c3688539056e04a4275887d0e6a19bc0c88603084e2bb42ff45d38c56412a0b8d04d20a6036c1cd904f0da20b2c44681951ace19dc15384bf02e2075c16d87068737136458b868f0736174a38fd04b0e131b740214685805216e22ccc65b0cf5158e02185630b321a148418b4f210e1c24442906a8e1307ac37dc36505b61c22342c5990ac6010c5a786230ccf1a140f586670f1a1dca342c685210104f62f2813d0e111a162b990668ccf42043a990688b33158c02185990df6421c3b18f490cce1afc83546678cce1ab22ccc0430ac61a142cc46fb8bd24842342c437041a317c37d86850ae63cfa37dcf470e9e41a2356c2f10fce07a400a87470d53354c0d7468583d2005402f45998bd20444908907b059645443d6861120c9158e02185630b310c9e33387ad007e0c9a2ccd04d0b32414219dc6fb06751666177836503e23cea2b1d05118be411c221c2e7088504462f491a88087010c83a905702224122090c5e70f39044617787471e81010e09080430222414400e908b0a7e03e415c885716163edc0108325227a3ffa088c12100861284088823d01f20ae442b8b0b1f56008489e8ff300a6124229ec2cb231204e627a913a822304440908139008512ee160842287bb332c7a2438d854e0a7419982810d521ab4637890318c90d3e22a804f14b504e609c853f0572215c585864b1e260084248851500a63c9a160c4eb227508ee1d08f46827303e415b8563225213148448f4b071a07a46c9906c8223048402184a10316114c248869300a63ea438f8ff08087010c828907d20be04e407c8453003a0b0c15c85632272215c25f8da10976014c29881111ffd04e632d866905e2421c29e906a8087010c82c8121208a4184160823b20aa114c00e82f105860ae440d913910ae315421381390cb64174158859906e504e607c81391b410b06822823b0a9a415211dc66901f2114c00e82c3057244e442b8c550582368209cc0530d3a1d72021c13900861874825404380860b6c34283030e8e19a415c8857058644e400e84530ac6368425f805304763c9c29881119ce20d3a021c2c322720bc43db82db1e760d9418180170916340c02184bf0222044a09cc13907ba412c3e7c75720f10f7635983dd0f0b1d5c83382e70f090f7617887e702e20a9c1ee83ff1e891e9e5538f448d671acc82641398f4e04e430ec2ef0e8e3d0a09cc7a7003a0ae419282c30dce44e415b912905de1d1c07c81390bc6114c1b2912518aa079411a84270432187410f88b082733c9c017813914a63c4a3dfc2b722522ad463347a7a096) (q (ReplayFast.packedGroup 6 0x18960f5850e8c3b02644c680628c1b06a427a84aa8a1f00041a5850f0f5106a6434881b10c244a46c981a91ad1154e3a2865f03b2154c389459b889e321a206c5e9081912ee25d82ec8603166c02a83010c1a1c8c81a43ff856a0ffa306c055192216dc81b902109063cc2180c59b00aa0c042db8325024e1fc440c90f710062b1c7c09119242a13cc470430180aa16dc648832506023db44018f8287ff1fc41ff459b8bfe166c269c05509a5180e02a836c8b3717fc02a85b719220f242cd8f2f203e120c81745ff80a20db22efc15301cd0ffe0f583fe8bb748447c14275838e07a413a459b8b360bec45284bf09d618342dc43ff839e0ffc31445d388b20dda2d8cad9130a285a1fdc3fb0611166617283988aeb006c1b64047808e0c222b4c43103520d922b2d00500363e5a0a8c1f102a11496199886e8a433e0c0ac8f84894712fc25185b089df0b9c34443fb87f60e0a1ffc2a707fd134e39182b506023cca25ac7c710c612aa241c2b10c69108e2cd84a887ff0b6c34143fd83d219221bfc01d10e1032615a80c8824f0144391406181b6018406f812707020dfa1f1c04f1f5d0dee1748a4e86a700541b6432fa3120b2a190c4550d250c7e0108568858b0c7c90a429f81aa155a123c05306d908560188add122a28041298a450a42077c31e408385ee0bcc0188253122a020c0ea416781b6008416281670961078e018825303c5068602983a8827f09a40ed413d859a0852086c0f904dd023659682b6808704dc01e9045006a010c029804f1fe63eac02fc0250255010e15c83ab1e7900d601e874b007a010c01a805f208a415c07c90610a7e416c00e815920ba1e2c046845500a63fcc3dd8faa811b13141ff405f807a411482b801d008600d482c84530cc2140c07c81a107c61cb40298ff2808700f482280350086017c5a7905d242a00fc09e905505620234029804f1fe6091c7d5408d8f563cf202fc03d0e96010e01e905b006a411402f905500860074086808d003a0b0c89c86e7027d043600e90590f3e417415882cb06420b0a02fc03d20b600d4822873d00be010e021905680bf416482d801d00be02361c6905c80bf179c3d6403d811a00f402f810d05964544325829e821b0434826908120ce0ac43ad8430807b00f40198034821b411c79d810983e2158a070c87d056d023601a808d00be00f410584a101c20cbc09e814302160adc1659129231207ac331816b01a61c447a587a70a7e0b6c2558991021a04245b3432f9e8a198c14387a30d59038633184a1209a3cec0f886fb0316414c085912b06ca234416d816b01c22644199856483031e6c090c7e705e10236090803d006a0cbc04690651e86026e1728746811b017c01e80350cc2140c2d4833b013605c4006803f00ce108c21285ad011a134c0c084b482e30cec2818661237a12e426781711bd5026e01a803d00be026c006837a81370cec281866100ce108c58684250b5a026c1fe835301190dee01e80350cc2017c19d85030a4e12e2197d04b0d4e15b20b8c5a30b59048601a803d00be0484331810b02e241e483d81eb065e41fc895836511a20b6c0b580e113220ccc39a871d0e050cbe331848282e3198c06d8503237a075c26785ad0b461cf46f54121a0961a9c8e4405f80be00f401a812100860cbc0ac837b05ca05c484485251e950dee0b8906c865f017c01a803d00860cba123c025227908ee01781c080bf00f401a805f02420244832815909dd048601a803d0cc6311202fc5e90ada412a021c5e9242900f601e81210086412483887c520c5010e021805f007a0484359823b0a7e007407c82b7057244a442b8b0b048e0c943d88fad0f763fd2123cfb300420c9489e8ffa847741b43e29084807b048402f8043094200d411d9049007a41dc83882cb23120adc8948663154e44ec16d84eb0d9a1cd4140833301c108ee01a804300be091c1bd823b0ae90dee250818b0742413a123c121008603e401a866300be0dec35682b722520b3412382db0f4d0dee07c86630942414c0c586bd057a2344166812706661c1438d8aab06d1048602f8043006a0484824837b20c6166426690728b33166483b437ba092198c069837a8ae7006438b437b8d5a3d02090c05f008600d4090857306f615d429f801d01f20ae442b8b0b06da014c1d08ffd0f763ed22ccc2b9057a219c4688405227612fc2758a830ed61c6c39a8b0886f71b8c32b801d090e12fc34c876705a6026410e837b0d8e0d8a2b9c121003a05642b9823b8a7e198c11d4575803a15ce1c6908887ff166c513423b81f21ab411d41218942062c24882bd05720004441878707fd010e021803500be0484837891b087d04868378661209215cc83182f11036179417281208ae7036c13cc6610a0646f40eb81a11bd6372c2e3818d80ba1792021c043031a41e415c87871aa23d0a0c6c04300be00d407c843e808700d40c6904b04f2419400e804309df133483d4043a256010c15c42798cc609e21dec489070a1e0c031427981f21ab47a1418d80be00d413c818c853f3d1c2c88f3e84f309e4281866101f2068425c872d0e9212fc1de829e84f3140c33080db04f10636330818d0a0603e402981a10e5a3fc2266c72f059510fe2818661237a068421f84b889870ad43f8443f899a37aa13cc1d7034212fc3408748849b) (ReplayFast.packedGroup 6 0x3dc603814887230e3c42c420181b600c42ab869103be036c01886910daa155c32a86690c2a08041c88417076618dc67b43b38dd618f430585e4872300c4210863b0c1217921c5c7410a9619c21b5c0d900ca152c1b542018de233c41008bbe870703640b2840086d70594203434580ca0aae06c854b096e160c20342598b8e1c9a0f7c4532155033e7a980131f7d02ae1738431149e14e40948365055e0aac1cb859503de0b72037c12b08f21a7412c802f0c7e02ac10c849b00de033a1a0c1f11e9d0b4e16985bc824f0344093432f89ea36448e688a486031504156c369189e0aca11bc377189e0bea0fec3610085048657b82408117048451c808a83534854879412d809e11541fd4121811600bc007802f04b211e410c837d0d2e02aa05bc7bb1e45022e045804301a202dc0fe812d0242022c02182a9169e18a2096c12d03fa048400a80190116010c08882a91e3904b60fe85e90242005400c808b008604b415492151e4504b605b8121002206a409641fd8242022c021801d0552127a090c2370116010c156841b0116010c05c8361060204840fe903c855b02dc11b83010242022c02182e7150e02e411a821f16a60ab45a7903a855b07ac5238d6c846f04842f48301016e08dc0888f31242207a481b878d077108de05b8121060217a40458043046e0b9405c92152422087c5a99040846f1bdc11b804f095a0b9c8928ea90fe21fbc199886722a218446b482a706820daa11bc2e7056a13bc3f88819055a364c892916303ce0e4c1a28241101620a20fecb4f02610486180808b008604840fe841b205907f605b808b008607f424384bf065e1bdc20d8fa1009e08da0feca870172049c11a821f118240d2090c3010116010c0908361150e02e4093902b03fa0c0405b808b00862a1c11a83831f39048605b808b008604841548a87024e08d47cf8383809e0742090c08b0086121c25f8121065f00840b08a4d0efe0ca454380b90b4e01c2090c0b70116010c24384c5097e0d8454380b9043e04841538adb009e3e8c26586590bce0e2c3504121824229da0fec32f03f90dae6488fa283fb008445b88f7068214c41d984a903fa12fc3bf4341949a34b445b4301816e022c0218a87046a0c943f88a22846f0c243c88007114611641118631070601b41588144816f022c0218237016e02f4154c361150e22dc47b85510dc108de05b824705e21f9c3bc81cd1e5904c632f8745113e154a093c3e11b1502de04583a70085022e04580d5024e00540988f310262049c00a808b016e00fc11b8f330f6222143f88867114a13d490a9211208108de01f87ad1e5904c60938015011602dc01f823702623e0444285da8263005400e80550a820c04172816f0f6222143f887ef0f6a1f2c433915115fe04c4254912105520e42180c541002a00fc0b781b5242a3e2a11bc127002a022c01f82370f5a3db211bc127002a022c11b81eb02de032c16f803f0f5a3dca16fc03f242908de0b7830109ea31f48d288a4824f02dc269808b016e00fc11b82df024e0c9440c87f1158e485488c42df824e03e41928819007e48542a3859122222d3c88e4237811602dc01f8237024e1eb487b423780aa0be43e38325112a1fc437b8541031e1884073829706d60c040f5917b154e08e411b82df068222643008830860302dc045803f242a1eb487e40cb8f82364205bc08b01aa022c07c80cb016e0ffc00a830087ff03e402a803f07fe07a415a87f10ec6407c6c9921520610ffe07c83018ec63cba065c08b01f2015401f800d016e032c0f4801507561fc43b183ff1b260c04212846d09024854885448180aa001c42c8a0e87ff015401f90ed0a82485431090f2819702dc04580f90ec63dac7bb8763007e150490a87c31ef902de069808b816e022c33283ff002a17fc02a8481056a18343f8862501960f6c2f684c28c4b407c3d8902c8c1b015400a866504dd120602a84808bff022c05b83ff002a07a4088873d00aa0dd41d587f1103236442ff901f20621644562902e8bff00543328224899b005455f43ff816e022c1ff801d00323cbc2928f1087ff02dc0458055099a16d479983ff0cfe3cb2266c0550cca04441378f2e8987130c15a867f103207ac2c8903a8987409c81181eb0986364205bc5ff0116133439e860d0cca032c2f684db016e02a422e86290179183600a801d1ef23dac0b782e50f6222143f88f7b0f6a1d8418d44cd803a0054332867b0e7a485c7b584cd1ef5166609287488a4b136c05b845d0151143e1348748890318d415385be835f12e40d7852686b31de440d8ac6860313ac2cc408b8602005404583591e610ee690a903886b3022c1808359077216d42b143b9803a00542928f2e86b3022c18080150b6e3cb2045c301002a007404583591eee0b941dc8f81110a2d3c7c143b999221c847c1435981160c0400a85b71ed9022e18080110b6e15042878b4f0116149430686250e8a18a42888553001e0d64091841d14da120432186d9077118a600a80191e3e22147904625802a3e2c4428f8e8a4b00443b285b9089e12fc43f408b969e150400a8011011614947b987450c4a3dba292c0151ede29547b8408b988a16e432f84bf01163dca287c541002a006400e8001038e3dac3068f7d0e8a1494242850e8a4b15046488f1b0a2205bc17285250aa5))))) (q (q (q (ReplayFast.packedGroup 6 0x64201bc2ef05ca4404882871d1ee607a48798453006e3f7c1e0808f09f613fc20e83b8811f35ec041c59d08c100f60c38035038e0c0c041803d188a046c029808f0152043488a408f9a2e13fc20e870f1a1e0f945d386d9011e270a01ec083001202bc01a811b00a600f488f8f932182120c882411ba04e410479b86bf201900f60c38035038e0c0c0298399007a02a40b28d16815303dc054871d222503de38e90bc81531c7488084f31f1d020e0418c450151020e0418034815f06442dc864f095e03d2054c5e5006a003400481c705e20adc3bc8375102e449401e86b5046a1cd41be8643043a086431e841d04aa11d432886d9097a0aac2308233028201fa041c5e305e20d9415b808d0ef2079440b86cf224a1ad430f82350e6a10643214035815e03dc32a84fb01b600d404180a90236067c09f40a981b6155c018866903ba195427d8e0f05e60bdc0ef80a907b20b1c4838177070205d426a83da8153155c01881d4810703dc05780310cd2036c0ee82f305ee00d404187ad015217cc60586ee810703dc04180ae82e333ec0cb411182e210fa07bc0f7022107d6847833b212903de05780db0cd207d428191bd01ee075a0fac66906b61da428681f4844b29144fb84fb04d1083e26d857b070629fc2eb826700e902be057829f015e00d4107803104b628046088914841f02bc01a81e283a70a6415c40a9a35233ec01f805b071e02a20a4ca531f39037e0118182815f052412380af01be15f48094149848e4044057803501be404c2f8901b05e20db440d804f1b023e641998641037e27ec10740df806a405c15c87871aa23caa057c0af048e0db4093875c815f00d40a480df0a06198411280af2022404c800901d06763cac80c81d303e60ac43cd833d0da61f8402182db11a2036436691bd0e6a14c438e8700815f089406f8661015e423c302838a815f037c2818225029200d418d80af007e27b2057c0530cc2140c8de84b90a621604192846d0fca1d246e585ad015e10cc86190d30f363d7a112c0df0a06091c80080d5044a0c6c330804f1f3208242f242258cc2140c8de84b90a6212fc2c0800708da21245ff874883ff0ac43d540df81be07fc123901a83ff07fc336865b06361374275822505720ba41fa832508621b3c4bc8c0281bf052407c845301be406c02983cd1ecd037e0ff80df0636137429884eb08a6089415c82cb0d260ba4192831f1f3107fe0ff8225848e40420ffc2e905e20ae440d8325200230d480c40e390b2212422480e307ed03760118004806b00d40ff80dd02231e841b640dd806a17ac1b6804f00a63e641168a2d04060bf201ac5f501ba00d416280310e7a157a01ac5f501ba04441128665024e00d402a91a90e7a00fc13790c2844b17d406e81110cca049c01a8055049e423c1129000849f17d406e8111024e00d433291a9007e093c281874505da12e426b84d10c0e0f6e134863a849f17d406e91a9007e0154088866507b64354127901a87b717d406e91a91922015408882e907c20e6427583da87c34064809820916a6088c7cc43dba35200fc66185310a9216042368125083d0e0e2e68382855303441544275834a09d20a8c01b0b6104f600d815080c304f403043bf8cbe149a01dc01b00750ef60138560826b0d1c09a41e18cc61e4a0cdc0d303c104ee196819a80bb04ec02e43b3807e0ef21d1c0d10efd0e3e267864c870f16141c3438b8cc20f6a1b5c04f07450a26144849e860f034447b4295802e285a13bc0d3060d05ae331816a8117069404542458bde0912100c0d5077d04762f4811c832f03641c54149826e065c06e8149202e014c86390930676200c8704197826e03740a490c72126405c86880531006438432d82770bc9063621b85e90bba1d9206ec6dd01b902b621b85e90ec6193c07a84fb09fe14740568065032e103457c85870012101c63a804308da053e02a836a81eb31448ec848f001211dc14a85b881bb05241d980dd2026400430a80f50cc217941048f99009e09da07ac14907664044800861520324074181901b05d232345a98819043e215c229871d04461dd410c81871a163e64021849900f903760a483b300a6037486690990c2a200c87440dd80a6037407a80430a8a1984281858108da1d24212843908760034386818d097103d628180d90e1a14c42a783fb0c4e1d2206ec14907660e3c06e820100850376029861507fe03d484b82f522a23604199821b043a0f8406e80d9029e22dc096c16316bd03d630a805307c20bd4401915121ce3604199821b043e037406c84b7029e22dc07a812d1fa10ffe847880321a505962598164871f05241d990c307fe010c1c788590803114c3ba43ffa186014c06c83e107fe12dc06ec5310a9e16041fd80dc87ff0c2489c84bf1a050f8627f81650a960f821fdc43908760d121f0c4fb07c1059606c84fb09fe101c0b283e184d20ee6032864f07c90ece01887590aae157a112c38f01f208921b5c5450b01080619e844c83730364007836b09fe153c21285af037212da0a4c149010608041d9819521a10ece80b80530765020e33480db0062155c34880830bc90526334867b029219a406d82010086015413743b38cd2036c137424f871e0892100c66904c90526334820101b6435c80985e50516010c127844c81ef153c1ad858d0ed2) (q (ReplayFast.packedGroup 6 0x7ee00b833f21dd07d687980171ee5079e07b85eb152e077e016806701ee00d40ef81e703ea3dcc0098fde83eb01cc0ea85f100220bbc0fa8af3041e113c2648f3e83eb17c4008801319be1fc4579820f10ae113c3ba8fac83bf00d403380730dba0752039c01700363c62016c06701ee00d400881df03ea17c42fb817f005a1cac14181fb042a057c0088f5d2192021c38e82cb0da222344ef867901aa136c5798073156508560af90ca83f7057c86341f5806a12840f7803104fe21c452941ef9eba005c86141df806a057c0ef41e79ede004c7ed41df9eba004c7e441d59ed6004c7eb41d1943a45da033c51b00cd073e7a0801b1e25069e0d38f7d00363c8a0d3c013002e3fa2033c0f700ce069c0af90eb03730ba40d7ca1d149d069e01a815f02b73da40098fd480cf03dc03380350022056c0bf815f0022069c06a807520be0e6c0b7833d0a8a2e5487341a780220004174810f025312844ab807520b60e6c579905d149e04a422786ff056505fe0e0817f0151056e0ad815f81aa14220adc03502b63d9c0098fd282b700d400082e9021e056c79e80131f55056e2f880350022083a033c067006a056c0af918b21ad057e00b827f1ed1056e06f8f7f00263faa06fc017035d019e07b803500ce037c7be827f1ecd037e01a8013002e43548c58fe880cf00d400082e9021e069c0338035035e03542848f5e80cf019c7af80df1e81019e01a84a104fe0c0c4ab8f3d0782019c0af831b16e23d94041815a835f006c13f8f16834f00d400b81af034d037e01880de835f00d400881ae82bf0354033815e835f0354529803120ae0584244822d1359069e01a8017002604dc7e5419f85ce15a203ac4db0af629341d1877d00e905964b290aa8243347484740f7806a004401b802d0152048407b81652146427c177834106c90596008802d015200547b987571edd03de0e38303002200b4054816501ee3aac86090bf015642ea0cecfc700263d6a07bc011005a02a417281c70416110c07b818721723d640f88c2e832f3f140098f5882cb0b942b44121806a004401b802d015204840b282152119059600a80bd1eba03540189174824300d401b8011005a02a41f68001026e04840fa9099212e424c17491550252293c8d186ff0896113c2bd4121802a3d9c17487211ec900de01a8037024205940c1d09b002a3daa0b2c13f088642aa09fc01508863df2090c037006a007400b8f4f002e00742218f58821f05bc19e810e806f00dc09b80351872423a01bc0370069043e2a2886e806f005c00e81371e9900d601a873d006a036c01b8121006e04fc01ac10f048e00dc250803506da013c02a8f9b1fea28dc116857d0a06057e0418338806b146c01a410f848e00dc08791a90bd617c40af82c32272060a0afc037006a091c178836d009e057a087c247006e00d408785f102ca0db2087c10f048e00dc01a82c305e20db489c804f0a76057c0c1d01f20463544796415f85ca0d6456b89aa821f00d412380370bc6196c0af802b015205940878177a04e3cb4811817185de0cfa0b2c04f152e1b7c7cd415f8cb6178c1238037006a071c1818a9708ca0db402781871f363e747d18fa705ca056e229871d1a15043e33f810f0949053e0e1823f038904fe01a81c7023504862d480c7237a1b9408fc11101b60b2412181410961038e04880e28237039406d86690592090c01382a1074a0c141eb81fb030a06f401382c904ca08b40a3410f854e1762016c65b005a0cea07ac2c30dce086410f845317ce0c3a02dc2cf02bd00de01b873d006e00d404582472352071c80180f5201a016c02e40f5811638e471a8127008601540e884ef0cfe2114131839306ce0c4c090405da35200fc3328503035d00f68d4803f0a0646f401e81d708ea134402e40e381c615b201bc0370cd2180c132804280cf13fc010818307f2058420e831d01f900de01b86ed01ea091c813803520060bbc3a38f2c805b00b40bf806702e104360278f9681eb091c01a80f50886403207ac247006a0af415b8883248e44a4172810f039e4494527843103ce0e4c12081a7100a46fc08f40af82b60ae201bc0370cc202bc2f285f301c71984281803f237a12e4088854b099e100c28740af806e00d40e3808f8cc2179402dc5030cc200fc02d91bd097215dc01e841904d21ba429786c5076218cc55c403d807e46f43308503097215dc2cc4037806e00d401e82e505de428c2a690fc807b00d401b803d048e046a01ec36d00a60d9417885b506b2400a01bc035006e00f417282ef220a023c81380530e7643ca01ec037007a02bc6778035023606e40218399064a13ac40c80e3223e43042c8910481c702bc6778425122611b41a2814f008502be2e685c509f60ed201ec035007a10dc0c880af18ea194427f819d0c6e0df455040a9832216e4057864f071d00de0068035006e13ac057808301520b94177902721e6014c229800701c502a60c3803d0236014c05490c101ea4412054c1c7060602a468581ef01ea114c87940838c72020a07ac0071006444c22980e2815f064432780f4807b00f41b680532052410c390900e807b0bc415e87791036220c8928235043a0864199821f1b0200f43a3909b214202b638e8292807b3dc47b5845306e500de0c38035007a0b9417790a3220a409c01b808f815a) (ReplayFast.packedGroup 6 0x43c15c8a53069e3f5429f839f1fa505fe08d813701ee05fc01e41b980de40620bfcc9101f2043c15c872914a606b47e8411b826e03dc08790d502360024006802f2026049e029817e823704dc01e810f005a049c18b811a835f014c0d0c5bb0b01049e07b810f1922434c158844705e2010c3f389bd0171045e52b8fe8807b04dc0878127034203e408b802f0d56405c029803c822f01bc3558117202d06b60278574834304dc07b806f048e404a0cac0550569049e09b80f7021e3d7c7b380f900de3cac0298127001205fa093c06f1e56045e0298824807b00541848009007a05fc871410f80b200b408b81a1021e0d54803410f848e049c0168059022e065485981a105ca17a490a90b51ea60004008801304761d942dc8fbf200e11742bf810f02f6010c8ec87710eed068601680591ea6049c08490ae832b110c093415180260ad2093c059024d045e02c802d022e01bc8034117805a01648528493048d016602c8151086e045c016806f188a0654798801503d206840198755206d06860458287033d06560a88059022e014c2668194833f0834335419580a6071c016819f02ee14841588591094a2044008887b0b7212fc23d4151822e01bc01681510c963cc20a8c02d02a2065400a81e900e70b943f881cb046a01ca0cac053005a0ea47bb415180a60c941d5801d1eed045e02c802d035a005408b843700de04dc80a80531006083486d4117805a01bc09b90cf0342405202cc059005a09d42b14059805a06bc09b8f6121b200540f9806f202a014c02c8033064e436a02cc053005a3d8486780f9085205440ca8fcd03e600543d58059054e045c29641af805a06bc0298055009e344402181b914ae3f320dcc02d066a295c08f41af86a606ba0a8c45502a106be0168f61050e078a0d6c02d026e3d820cfcf6101163e1a0cac195008600b42498602832b010c0168f77219e42940ca91070fa23f8c0cf902b04a22a2488682db0edd067e00a805503370c243c886d6832b0054018805503e60eac500825305b601ca0c1c053009e3e6a0bfc2e909ea0bd4291851682f3014c0bbc19f06d9059e22c830a8283006c2434127805a049609b9090823f014c0278f9e82370e7c86a41158572006c22a8a8482230154172810e820b005c0e740e59f8207c478a40e380aa0f8a06dc1f10f510236178877905de3644228808c81b312141b240c780464672054c04f1f79025617484310f020fd2016c06f005902467d5826b1e79020e2c5916280e71f9440c81ad15a20a4201ec1f308520a6a01ac16f01d900b6016803d00e600d400880830d1a038c054866901b6136c2bd8d1b032a075c100831907d20e5424b81410c7618b4152408380e600f401a801101b101ce0168035002201cc04180db01ca02442f580c7023e46f2048c6690336046a041c073005a0b242df4073806a00f41444061886605e202ec015213100f601a8011005a00f4334809109b615ec68d819503ae0e8c22e8210807b00b4030803d0236017201ec02d01b6140c041831b04f2140c0eb803d077d017601683c101b619a402e873d04ca17941d98385030a0afc15083bb09a209a403984ff0c5a019431d864f0be501ce1348105083e156c092824c80c300b41e080db0cd200c432a81dd044a0bdc179841702ce076c031405d84e2018201bc07303a900b6016803701aa0172047c235066606fa02ec557011e017201bc02d006e00d4008809501b3199406a83c507aa136c68d8ce704020f4c27d8b4307ae13e204ac02d006e024606a8524806f00d406a80370122079c10780950fa2077a04ac03513ce079a048c03701aa00d404880d9022207540fa906302de1f447b5808703aa07bc4c78001012a319a088c0d9006e035408887d10ebe06ba088c0d9012200dc06a802d0cca00d40d3815f05d205bc088824b09d604543db82f08223057c0b781a705d20c0c09481110bca119437e84591735044637b8e19118617947f385eb01563f9206cc037005a00d413f80d903de07d400d80171e3208b43df40d981b2279c13f801703723d9a06cc01b002e1bdc0d380df1ba646a446185eb1e4202ac78f4091824e00b601680d50122155c0bb4091805a03542ab8091006a020c09480d90a36075206cc0d50aae04a428d80728123198404880d90c0a044206cc5030cc203648de84b90a96153c26783450866143a0bbc08f0221028685680151efd020e06a86610a06286c26891bd006a00440b0854f068a020c050807f093a1d22041c50301aa020a0afc1cf00263eba0a4c365188210c2094c0df1ebe004c7e541219426060a07bcc39024100b60a480f7005a00d4008812902fe18640bb412981ee057c01a8011029203dc0e8817f005a000480e901b20220ba43b7812883a303dc016803502be3cac0098f98829303dc01680350292077c0f3820f03f60744818420fa03e005c79641fb83ce005c0e88f3683cf14ac7ce80131e5d052601a80d5006209fc79780130291077e7958017202503d62b2801d0f5d01d603a8f29003a3cba03ac015002e4012033c06704fe401400a8f2e80cf30e4800402d80ce03dc01a8011005a44147ba8013002e3f8487a80d509b601d40af861b08fa0e6c86690ff084e1574881402d81ee077c323802d00ce00d400081f505de079c0fd8f6b05e21de4892823501e9))) (q (ReplayFast.packedGroup 6 0x326144805306c202e410f81310192121c1f984c508aa09ac7ab4173803e039431182a902e6010a064d09b019242aa0b9c54102e604840cb844302c9065e28884890c3a0f3c09184eb02de0b940d141738a82008402982fb0902068425f846d001a177c07e414d89ea42f2088c1f51e9d039600f80e500a60534014811100a60ae417882cb06da1ed443387791172065c0c981730085064e3e98a86822307f40884169802600f20a6c0290b7213943b285e9242a0644327846681cb007c154804301ca014c2a08029055a0d2c1598369007e11b422784bf081e03f4219843502d20f1c1f7411186960acc1b4846d089e12fc329840e81cb00a43b285b9089e12fc154887f0085021e10891c880af08ec37c81e7097e139453d8333116e07ec183401f81ca014c00f828906d9007e02b80e502220ae4433805306160664237847108da14fc0168021080a0db489d84bf07e215ac28584eb1d363a5c85485c1084a122400f800d01fa107c47f816902c21c74043872b0286276a088d0bf215a13148568117090d03960728053005a04440128f5b056e44a443e814d06d20ab4159834b097e17a4227846d081e42ec213847e829b1224298814d03160fe445b88f502c20bf4109883d02950446029819d06d9039602980e50222064c85080d30309064e02981671f8504b63b285b903220fa424b81928223014c143836d1eae004c7e182e502222ba44578043045e219c2c981e681cb04b407280250a7e014c0cc82f105960adc15c830b08da11c423787792312234c43e825d089e1d9411c8185804a14fc20282ad097e0ecc15f81850b9108e67478f4f213e1c7422b847f109604e4584842d04720baa072c12d00a614fc125802900a60664238846f0616113c3b282cb11a614fc20282ad0e3a14042c4845709820a2c5848e0b01ca010c1cb832f05d5092e2c48fba825b014c096824386da004429f819905960ae41b4846d0576097425f833d01fa0584021412d805214fc0cc82cb05720da423682bb04ba12fc199833d01fa087410d812d0085090619e820e847f0d74060423b869a1ff20fec5310a8207f40ec422585960cac446860f09d612ea10ac2ff05da0b6c30383dd224908460b583b2841f05bc7f68296840300b480341fb8b4a15520fac0131f7507be0278f9c83d33fe40268f9e83cf00841d18af51499029e02780a683c70084273820d149a0b4c1d141df8aaa173c2bc84ec83bb116c1ce41db8a7e06ba0e8c04b03a1075e0f9842905720bc416187870fce21e423541d5802a012c11181b683a302cc02341cf8afe13a20e5c45904d506fe07c8f6a8373012c47141b7836e2f520bcc01d02f106ce00c80151e39067e28f86b482ff00fc005869b0a82166a0bcc0151eed05de02a830082db00a4156413f821e4272093d09b1e9e3eec399909e82370b2c8a8833d0522144c1404119809e068208bc7db2159027e04f807c822711740d9410d80a60432079c65d04c9032e02a82ac816f0134003409b867a028a039c01306d900f6003886910b200f400487650b72113c25f8118807b10dc6288c7509d611b40894031807a01cc21b803101160a1c016819f188901ce0188073013600bc05b835300a61f1481e40b78f8a3e2a04dc073006200f4087809b00aa1f14079908281370d4c045809b1f2501ce018808b021e0b9c0bc8073005e05dc3a885b5207e0154027853f0196297c0218fa102da0ccc183407380620b9c3a38031007a01cc02a80f30f8a3d12039c177006301cc05b8f67002a00c401e810f022e002401787650b72406c22784bf02350466253844909d6046208bc03d09c600c205bc03d0bc200c605b80730062438c00a803d021e060415c90e710ae0c942f684e7203600a4436802f089e1ffc34d8042816f01cc7b38031806202da039c03d00e602dc004800d006200bc08b8015021e16e425f82fb0086049c20281ce824f0054093851705521aea093c5e9086e13ac20491d88237014c003851710b213ac1e1811988da476208bc0b7005e00c40398015021e072c05b802f006200f40878117202e0d7c5a781b8822f01cc00a8246816f00f405b810e80e700f40878073001200c40178f2b00a604647b1811706be3da47b2853f0bda0ab208cc287086e16e410684bf04da258a08bc4f506be3d9432c85ed09ce0252089c4a7089212fc227840c80e700f4039805501e6010a05bc0f3088e010a039c36d00e600f204dc199057211b4433817e80e7004400083ed021e0adc15c82cb248e219c8a88a81007e0ab429982e909ea32346d484310232044a01ec10f007a02dc004800d005e01cc04d810f003a0b9c24384bf07fa0b9c045811722ee05dc218833d00a6013c1538043149a3c4208bc1271e7101ce05b802f007a043c09f81171efa40c40f4832500e5045e017808b023607a46c987f110ce0c9409c9032816f00f408781170886026e04d801d01f2022c7c9853f0572215c1928b0b016e3cda0bfc2c10849045e01e817f027e0db402a804f022e010a0bfc10f007a04fc045817f03d2364c3f88867056a015402780430272295c7f5417f807a01bc08dc1791e5d00f609b80f7007a043c08d80f902fe00240178487037e179c90881cb83960ae20e7c1272039072e4338325203a04e480d41bf898a439c093901882ff046c09b817f01f2) (q (ReplayFast.packedGroup 6 0x1260168049034a023a067c227040636ea05ec1b903d101e61248218809301e40858049011e033c2f689dd006201bc08586a3089e02f40778183061503be351844f03c604b205ec64b1ee901e6024808f00f202f4067c05921ee3db400a854c817b01e40478049017a033c03780cb823e0db205ec275010e0bc43bc862f1b223e1203cc049011e01e405e864b00623dc47b78a551ee501961f38a3119f6019205ec08f009201e409a80ef0a7e071c10580290572215c43380bd0286010c0658c83114a05fc50785e3097e13ac236811b1ee23dbc0f580fd0e3a057463840bd85e2206c3bc8405097e04bc2ac917b046a0df40f38629017904be7c485911edd03be7ba82cb0e5e3e4203cc049011e03bc09a80d3005204fc15c807910ce000400c8185227613d479140798a7e0ae420284bf00f209940ca804280f30ae442b85e30826032c20a8043089e1254548835b088a04bc0838078827f3e447c68a551f2504d6325808e81df00a4043816b23921be4021854101de04d425f813f00aa198c26482b9089e219c207913b075a13ac36482db056a1d4400c8f1e827f048479241358a820da2077c54100aa034c00a863505f60be436d82a70f8e3064064c33309450126014804909ce16e2024cc4501de03242f4808f239201242f491c9005216e43b28191024e1384272844f092e09a40c491d90b3e16ac428812d8992010a024d11b00923e1a064cc45019203be33580290b721384272826923b2141435b818d01dd03260e385e923920b2c8c480c9024f00a409640c9805216e425f84e11906049c02182bf01921bd2093c4370bd20644378820681ff00bc3ff408f827e03fc0e3808f024e0232047c06f011e031436f9020811f031409a806f029e00a42f88a7d0a7e408c8128f2d0222140406d808f1f3503162f8893b00520b240e2822701d6034c06280c70276018c1a886c30539053e36f902881ff007c014802f0ffe010c0c5913d01a603fc01f8029019504fe09f81650112007c0e3814f0be2023433585e4829f17c401480d301d60b2406280c70276053a046c28d098e023413d843c827f022400f81c70e3216cc2f8802902da059c09f8a7d21f104fe32385f1127616cc01486df1fb204fc1db416d8be216cc36f80531eea2a5c0398fe082cf14fc02985f102d90596044801f026b17c401485b909c2139402b893b0269057e04c842f02b30874113835700c505360098716827f087c2174135813209a421783790c85049e273820d098e1a8c16b8617070e05d2090c04f0b11045e00a81b68223013c0b3410d87da357205ec0bd0221033e0d980ce820b004c0e840ff805a04fa07ac15f07da041206cc663026900c60d2803080b3069402c408d85ae03fa03ac0210745016e0168d1080af081402d401f803e080400f8075200a015c0468c9120121aac794408d803e0234806900b00ea401426283ae811b007c8058075200a131402b9215041203d4243407585e204dc00f900100ae188c801807506b2403203ac137003e400402b86231e52400c32f8c450212402202bc01f00ae403c29f801f200a0bc415c885716163e5c0108075090e0dd425f8ff1149a0e8c343844080af015c00f900f003e1a8c22784c906163fc40f1810c80af007c807853f011a007c807853f2016128406c8055021a3fc438e80570a7a403206cc01f201e402c18580d908b2400c1218f9681b3034c00f900f061611640c28f96811b007c80283a12015007e016801f011a188c09f408d803e00b4029808d214a124c1b6409b8b860962046c02d003e04fc085802d003e3d4c016801f216a42c412380cf0e3a04dc848809b011a061c0a1818b215e082c0f88c708137007c01690b1027e2a441ad82350436026c10f83b71f7d026e016801f026e424404680db215d023601485e9086e1d942dc857f08ba138413491d909d605ec04690b2803f007c09b809b022e014c7a68121211e03dc003884901b1048604d8b4f022f007c09b8f4d022e010c0908fb90026174a090c01f026e026c311908d1e9a045c02185410a2205bc0da9097091218742a983cf0666048c05184eb0969045e09b801f013602e4154821f03963ee206ccc911aa2424a04dc137003e036484c80530a7e026c84780f7000e21648a1409b80a61a8c2278f4d0896215442c87c9000e004c7dc81e30086042c04d908c81b3007c09b9095213214fc06c83a1211d036609b801f212a426429f802d022e42347a6824700263ee438e80d900ae0904021411781b2021c37c8fb90086174c0098f4c81b314f484b401f803e045c5a78c91026e014c123823f02420a24154804305ca150406c4117803e00b409b8053024e091c0a68121022e14fc172817302ca056406cc49101b105ce1ac88690271053600f802d0bda091c0088053029a062c156414d841a10dc3518495006603440f1925d0bf1049e079818b0cba17940798043048e17b4060827706660b6c144808716720592072c53f000e068443488590012166c22540c981a200840b0852d064612c2041c51106c2154a00fc01f01ca188c02986f702e60a24192800705ea1fc440c88bb10d21f24064804305f622940c784eb024e020c487814c810742a484d8f51215635a404182e709e2364c3398313055e0cdc0f682dd0d61049e3f8921505fe085416d88af024d) (ReplayFast.packedGroup 6 0xc2c1e4901d17fa3fca033c067011e03145528109003d019e0198067202503160478033018a179c2f580fa818b00cc80980670bde3cac07e801e811f00cc80981ad1f3100ce019810b019604f2019d0110222404480b80332036031409e808d0062007a019c08f006604f2065c121202e0504065811320350486062901b011e40442d9801f0cc60ae417887e71e5617441d582a70b1a1e82062c029005a405415e82cb05e21f1c79591890fce023c80880d3018a007c2e882a7028e407457086cb1fe61e841998120828f00b409c9014825b17c40804113805a0ebc80a40cb9e56050421b87630bd2023c808802d202a032c62d801f089e005443f8ff3025a1aec07285b72039023e33680672026023c088c141086e17a401690150052316c227887f1fe6051c089812d0222237c80d41479e5600b480a8f990d7605a2096c4370052482c27285e918b604b4089817b23b2159c3bb4141897e1a12047c66d050e019c8099017028212fc795802d202a0ae40c0885710ce007c0938ff3011e3e6435d8150828319b4033901320223cac336813d202e050409e802d202a10140c0901d0e62007a0a0d017005a40544ea901a80cf3cac09e802d202a005c1c640058022001403340e38006007c35682c301c63cca09ec1372032000c00f82f10fce1de40e68f34827701bc809413386520cb40e1413180a22c1200dcfd50036435a08ec13104350456001808b003e1ef4510411183120c1c2d288b68213277401840fd83ae405a07dc209202501ee03d8f6881eb00b401081610136077c1fc40d9802a0f2a038c48902d6036410d821d1832095c03840e3a2ba030e0f586a90ea102f6024909a817717bc54b802d0056186c21b876509be0fa408e8507091a476204fc00d0b6d01e62fe877480d300bc17040378a8a2c2a001c02d004e01e400180690092071c01b803f0bd6027c05d810921d9027e116888f14a603f410c84f7013e03d205dc03700d2012400181a50a36231c08890f481570a9c0dd8536806f2a5c037800300920ae42b78fd7006e055c80f4003804e000c03cc0d30155000e001822d00f201a40e38115152e000e013851500f2000c05e80e306d901e60688027009202ec1168aa501ea058419c80c300f245b407d8529039d02ee0688027000644f405d85eb05e21e3c28d8f6d1fb2408409e90f68177000c01380d1227a003c05d821f05e21e6453e8f6d1fb20774810407983760b3c03c400381f2000c097c02701570b2405f80eb0202178c15182a1068e051c19180aa8203009c16480bf01d624ec09980aa800703e4013913d00d2071c001822d01ea040408ac5eb0275040654b800281eb08b419c80c780fa126410c4003804e000c2f780f9227a012415c851b025d000e07c8027227a031c024800305e20dac00340c781f2009c89e80f500ae0b3c0e1832d020212fc0138049057229f401b8325022902fe063822d0bc602fa09dc0fd0a3102ae05581468267009c167813b0385030e116802702c2030c49d89fb0265047e04c8159043103d6013811e8007000c07a413f81320d8c0318227042d03be04c874d01de265c31e412f806e0c940974115a04602bc79640fd804e0f641eb82d50462217a06dc4550d2902ce027811481572b042584069805a033402480db015643b403485eb21ee114c15c8787052a3db2034c0db015601248768027152e3f647b6806f204202cc22a804f003603e4178830f00761e6423684bf00d2054c07e40db819a02ac013804901b600fc89e813f028214441168219046a009c04c82cf037a07943d44141804e00fc89e85ef009200dc123812e827f17ac7b5901f21de07c415c87a9046a0c9451f803681b701bc05580db1186012454b8037025e012454b8037048d036e05580db00923dac877813f118643c209fc1f10092184c0d4412f871a4092090cc8309462292065c02701a60b240f040ab8156009c0248121027e04bc07c913d019504fe88582e71eee0cfc0a09106825f048405581c7045a05f44d541218092217401382df227a02ac08489e70197038c06541099eee042488340e38036005c78e40ab93ce038c0558049024204fc461812e827f110c0d3412181c6009c05580f9227a230c00b838d06da110c029904081c7009c05580f9227a217442089e701c60484097c487098a06b47904121890e131424581d30852014c81d40e38036005c0978f208157279c0558027009204fc01787ff01c622d2055c121004e01240d382e7029e379c17386f711863dec05581490bd63de20a7c013067e3f940a0c5eb02910486013804905be217489e89e7024204fe1b6805303dd048609f8f1b024214c42a081d906c203d209fc01302123f9209ac4c5028104be262822481b724ec02b80cf0c39012601680490116036c08dc06f003d036e02485f10236118c90a851b01b643dc7b6817121f5036e02485f1242a118c01482b702ee44a406d80491ee6064c79f40db857a468c15b887d009217c490a893b152e071c07884630052036c543815f046a0b3c2ec87a881b73eb4833906920d6036c0f88715046a2abc6de411b8092071c078885d023504b601484e114fd049e34d913f1905046e2f88a97024d03c632c80f10235047e49d815e8237139c12240f18be2139c10684c705ae3652077c0990c85023e03a80f11499)))) (q (q (ReplayFast.packedGroup 6 0x34009801700a60a3401b84c5021a097a009c0df00963c5a006c01f005a008c006803308bd003600b845306ee00e4029830d2346007c1e6806b09fa416c05c90e4800b002c016800d0026188c18b804d007e1eec002404d801604bc07b403f8016014c01690cf0c4201c486a40139f9600fc7af800b009e00b486780130b6e0c5c0d0403f9f9600b4867809f21ae05347af400d801a00bc01f9057218600b48678541007205bc0da90d50016430c01690cf0132435c04d9214807f00cc01c8f5f005a433c7e5814d1aba435c534826a801b002c01690cf2186023c8b5908e8017034c02680f9013a1d6404a800b21aa034482b82df0132435a005c00d015a01941f3803f001601ec03482df016a034c068893b09ca146405582cf01de04fa03dc0ad05be1d6404e808d006e02fc03f804d001a01bc01c801f00a60ac43d5807b08d102b604a8759013a01fc05b808d012a1d6404e80b5009a1284069803f00de179454b8f67039200e4335801308b2174c1358a6920bd02363ac80b5011a02543ac809d00fe02b405bc031212d02b601f89dc812b1d6405f809d009a01fc01f800b09ea0ba44ea8037015a0fd405b809508620cac36783330cb20a9c25f8175043606ac20a40ad8eb2027403f804d01f202b4847809d0eb202fc03f804d13aa00dc17484f501f200fc00583f5016e067c04a843105960cac3678659054e462425f8175038a12ac0d586ff082a435a05fc0bf013a013409b80b5018e43948498f63002a003429f81af0189031e063809d016a04dc16f90e2818f027405a807f0d4a02fc09b8031212502fe04e80b5026e235c04e80b5009a03e48688f63007e002c11b8013152e3f3a04ac04d09ea01fc01f832b097e025205bc37b00fd02d6006800b0382034404e804d01f21d6482b803f001a278c1ba80f7152e04a204ec7b300fe0b94892823504c23a7403fc0d101a602d409b905500fe0274026407f816a034c006834300fd02d600180f901a602f406980490c9606fa026c0d50099016600c80b6809b1d6407c8059016a04944ab90cf009a02fc7e680131ec102fe07c8059016a1d648678647024902d600180492149016602c899b00aa034c3ac90c500064274024837f06d902963e387c9014902b607c800d011d02ae01f800b077a1052052c86310aa049a04ec03f001605da04dc0550a820acc15e82cb06d2111c1b68d5d0f8e45448c4800901ee223c05580c909550266861833d0a8602648478501006e210452f90d48133430c19e81a5027603dc226408f806230e40d2802d027606bc0fe831680eb00b403a407f81f2430a020c02f005a010405a842480fb004c4f9404d8c8e01347e64075821e4312031d0cf00660e9c1ad8fcd21be030401b8f6116061154059805b073a1e5c45080ac806700b40b080d10136027403184e500fa0c1c0a583610aaa171c03f809b00c6139c04c802d00fa0c1c1b0816101a2052c2988333097e008404e8049026e007c019803700a601d4227844b109e21548d1887b11a6023c1588aeb0cfa1c7486f408f8e7e433203ac16101a201f40a5809b00c61394016830706c215542d185a100ea021203ec09d013600b40b082a9011e21342e3807d00ff2aec4fa864080fb027401680d1013645d4154808f109a16bc1a681f900c6139c04c807500fe0b6403e852c80ff0274010816107be26b203ac09d005a0aa40aa808e80c7034404d9175013201d4526832900c616f403e81e308fa08bc0f3406380ea2934194809d060e0d341ab806300fe08a4063409b805a058401080d1013a0aa404d84070aaa07dc3c483ea813b03443dd409982c203441ad8285060e169410e8a53014a1b8203ec161004201f404e89ad09f20f444b0407f82c2008403f827d0671023e0b0802101a222dc18385a50aaa17342bb83ea8107086410d834d013101a609984f8806f02fc037803900a600dc03482f9000e468c4348f65011e417404190e900d6289c22784bf15ce114c869408f90d2049c4da90d2810701bc01c83610172223c10f81cb1fa101a601b8f65002e004c86986471fa100de01b90c9212a00c404780e11fa201a48749095006e432403780390106417406c8f64811f03847e8806921d2023c1e7909510d2035c0fe85fb024503867b29095003201bc01c80530335035e01b8031219101a684a8037219201bc01c80530a7e3d9400a85810622108c23684eb097e107c2138a0900d20c8408290d3007a1aba034d05d006e3f4411d81e6806f038482e83a721d200b486d828b006e4254034803900a6035c07280151ec9035e034802d21b6038482e83a721d214fc869832101ea3f42034c02d21b6038482e83a721d214fc034802f0022035c08c8fd081af038482e80d70f75038602a8037212a03ac7e8802d21b615047b280150c420382075c037212a00642e980bf805a436a01bc0d3025a009c05f8fd1019a43a4075905d01a6434c01b8455109e44e47b28101052a17ac8704023804602fa070c08721cd02fe06982c9017d032e02b811e818b01bc01c404b8072012c1b6404d809a0db2047c51109121872033c0e11b7900e60339011000b00b480a80332026001409e89a71fe60e8429f83a7203900160339011005a4054019901301f2001401c83c9011e12fc7f98b070d75023e03390110066404c229802d202a) (q (ReplayFast.packedGroup 5 0x1c03a8623000e00b40928017008e3f3403a802100723d8400c804f005a09ac17c8b03234608f42254021801a001c0168125002e011c7e6801900ea00840168fcd009e0be403c91a320b2008c2244021803200b4331804100f20a9c2c69058802f001c03a802d000a005c015905900aa0084311800d0eea468c1868f60804300b422a80211f9900ae0168062802f0014016805b013e3d84029800d061a468c200806320b1001e015802d000a06940038f61002e0132015c647005604ac01c85f1005a00fc7b08fcd127610bc10f81ca807f17c402e800d019a191c015893b01e2017c02b803f0c39017e01b9215025600e40e4805f1eba3d8c4ea8f6680bf014c039405d805604ac01c80530be21362026c06f00990116153804480a30ccc5f680e90439013612380388017002c071404b8016030a023c00b22e9011600584a2807b002c35640358016041a013c00b103900860058a52801f002c007401b80a615c2009c0331f99003601690df001a004c84c802b007a009c830401380263f5400c870a8027003402f8012801b435c0068fd5009e0fb400d836c801b003402290e4801b00340578f68801b0034005802d21be1eec01c803320c2014401084c5006e12fc06e82cd018242640818333003a054c01a4045801a00b486f804521d60ebc262840b006d0116043800c80830064053403f8bd6033a014c003008500966918089003d004e009803320c1004e012802900723da4009802d21be01447658ecf03e6045c3d5821f06de07547ea8221007e113c1bb403f82de014417c874306120b8c04080850162054c02380450262025c07380ed085a10ac18a858f0a6a0e4c41d40138026439201ec0ff007200cc7b485f11faa1164135821f05a2020a013c027213217c40bb402780aa0db4012c0151ed1004e7b48013005a437c83085e9004a056c0148236804b009454b805d046d004e01690df00261be40068fd502b6013c01e402388da0102009c00b0bd217940168033086e004c0c8866b15222af4139863702020d54119841f0d820d22009c0bb01e6426401890cc801b004c00690d68027002c7b490cd004a44f401c803320c2014400985f10bd217b484c90e503fe00da009c00b004a44f401c803320c201447b4802d21be004c00a801f00c208f4052864113ea05bc47c8aba8027009411b400da19a00b486f8033114e4182003c00b000a001c89e8027000a001c005913d00423ee401780b2800f007c006822d0072087c11580df021a014c0098091064a001c17c88a110b21e5403580231e2e18c403681350289008e13583cd01963f3a009c0df021a0dda006c01f0072) (ReplayFast.packedGroup 4 0x560098014803300b402184c91f0d005e78880db1e710056002851b000a000c7a7801d00de091c7964013800a000c003811a801f00cc144400d80920012004c01d05864574111845b007606c433a8370800f192c002c137000e003c012802f0072014c1a98005006e004c006871d000e003c01280090a7e15cc0178039005a3c5c0198043028605bc107818700a1004e0048005001e00bc01c8053000e009404f801303fa0474199836100860a5c05180150f8e3d7413685ca802700c41a98f5c800b004c002800f005e00e40298007004a17b4084836d002a042c7ae4013800e003c012801d005e00e4029800908a60ddc02180330026165a007c007001e010c22380088027002400385310a7e003405c83610662058c61b400f801e001c009800d01720d8400b8531186e01dc1c48330802f00240378039001e00440d74013801201bc01c800f0022076a004c017004e00642278017000e01d401681250012016c04f87651ec2014c00690d9002a1c940099059089a2a7c08b4013805a0a2c208842700262c0c5a8876d00f9006600b800700ea00b40928019005e016c04f8f6100a6003400a802120b20a2c1ad801b0786112c2368531239221440798a9121ba00d436080370c76476432290d90e4a019a00dc015003500861c887748033))) (q (ReplayFast.packedGroup 3 0x1c7b540158012003400a86f9000a000c021806f0cc6007c01e82f100b2021c78d4015800a01bc004800d0c46004c001801f0572192c4338f7f02723df2009c02d000a000c037801f001a0024815805302f20db2005c0290009002600980150012002c00280030c46114c00c4009805a0014001800b1ea60d6c01980c11e3a00247c1400b801600cc002806f0572188c001801f003a0c9400b400b800a000c021800500de000c00f801d0036198c00582b90de6175478891c9242e082200dc005000601bc00f82b905e2007400d883908e63cda00dc0051e4e024c7a4400b85864574001801f00960ae400586f31e89) (q (ReplayFast.packedGroup 2 0xc0508543067a0bc415c83690f9a206c433828f008a12aa006c0150012001400180170179002e19e8e9c800f001400c8009001a000c15c806f000e3cbc005800f064900660028049000a000c0049049005a00140018009214a005484d801f006600bc00780a9022a068429f90ac802f00140248009002a) (ReplayFast.packedGroup 1 0x140248009000a000c000800d000e045400590ac8003001c30180050092004400080050116004c00680070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41592 : (runProg 6 (evenMask 217) (s41592,get4 s41592 0) p41592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h37 h50 h51 h54 h57 h68 h69 h74 h75 h85 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u119 (R u113 (R u99 Z2613 99) 113) 119)
  have u53 := (R u54 (R u49 (R u37 Z2687 37) 49) 54)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41592 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,Z7082,(R u1 Z4 1)⟩,⟨Z1024,Z4925,Z1024,Z1024⟩,⟨Z1751,Z5325,Z1751,Z1751⟩,⟨(R (R Z2650 u50 50) u51 51),Z6030,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z296 u69 69),Z3763,Z7476,(R Z296 u69 69)⟩,⟨(R u96 Z1244 96),Z5006,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z5442,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2978,Z6342,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z509 74),Z4005,Z7730,(R u74 Z509 74)⟩,⟨(R Z1409 u75 75),Z5104,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2227,Z5669,Z2227,Z2227⟩,⟨(R (R Z3126 u53 53) u57 57),Z6652,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z766,Z4742,Z766,Z766⟩,⟨(R u96 Z1549 96),Z5231,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),Z5808,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,(R Z6863 u68 68),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3575,Z7121,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u54 Z1108 54),Z4941,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u115 115),Z5353,(R (R u99 (R Z1814 u97 97) 99) u115 115),(R (R u99 (R Z1814 u97 97) 99) u115 115)⟩,⟨(R Z2679 u115 115),Z6076,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z333,Z3816,Z7519,Z333⟩,⟨(R Z1304 u81 81),Z5029,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2083,Z5487,Z2083,Z2083⟩,⟨Z2997,Z6378,Z2997,Z2997⟩⟩,⟨⟨Z622,Z4181,Z622,Z622⟩,⟨(R u96 Z1444 96),Z5145,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z5702,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u54 Z3166 54),(R Z6728 u68 68),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4776,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1581 32),Z5253,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2429 112),Z5852,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3392,Z6895,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z160,Z3633,Z7170,Z160⟩,⟨(R (R Z1172 u21 21) u55 55),Z4965,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u37 Z1873 37),Z5371,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6120,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z379,Z3860,Z7566,Z379⟩,⟨Z1337,Z5057,Z1337,Z1337⟩,⟨Z2139,Z5542,Z2139,Z2139⟩,⟨Z3041,Z6426,Z3041,Z3041⟩⟩,⟨⟨Z654,Z4361,Z654,Z654⟩,⟨(R Z1488 u21 21),Z5178,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u37 Z2313 37),Z5734,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R Z3235 u55 55),(R Z6783 u68 68),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z932 u81 81),Z4843,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1631 32),Z5269,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2471 48),Z5883,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3439,Z6953,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z262,Z3699,Z7422,Z262⟩,⟨(R u32 Z1203 32),Z4985,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z1971 u101 101) u118 118),Z5394,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R u113 Z2933 113),Z6294,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z489 74),Z3878,Z7620,(R u74 Z489 74)⟩,⟨Z1371,Z5073,Z1371,Z1371⟩,⟨(R u74 Z2177 74),Z5612,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3078,Z6526,Z3078,Z3078⟩⟩,⟨⟨(R u74 Z702 74),Z4633,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u85 Z1512 85),Z5200,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2348,Z5776,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6811 u68 68),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z4903,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1653 96),Z5297,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z5978 u68 68),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3491,Z6991,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,Z7089,(R u65 Z19 65)⟩,⟨Z1037,Z4929,Z1037,Z1037⟩,⟨Z1756,Z5332,Z1756,Z1756⟩,⟨Z2666,Z6044,Z2666,Z2666⟩⟩,⟨⟨Z300,Z3769,Z7487,Z300⟩,⟨Z1255,Z5014,Z1255,Z1255⟩,⟨(R u48 Z2048 48),Z5455,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,Z6349,Z2985,Z2985⟩⟩,⟨⟨(R u11 Z519 11),Z4025,Z7751,(R u11 Z519 11)⟩,⟨Z1413,Z5125,Z1413,Z1413⟩,⟨Z2242,Z5677,Z2242,Z2242⟩,⟨Z3132,Z6672,Z3132,Z3132⟩⟩,⟨⟨Z774,Z4756,Z774,Z774⟩,⟨(R u96 Z1559 96),Z5236,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),Z5812,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3351,(R Z6871 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3594,Z7127,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1124 85),Z4945,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1834,Z5358,Z1834,Z1834⟩,⟨(R u54 Z2754 54),Z6092,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R Z348 u69 69),Z3829,Z7528,(R Z348 u69 69)⟩,⟨Z1309,Z5034,Z1309,Z1309⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5499,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z6396,Z3006,Z3006⟩⟩,⟨⟨Z633,Z4229,Z633,Z633⟩,⟨(R u96 Z1451 96),Z5151,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),Z5707,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3181,(R Z6734 u68 68),Z3181,Z3181⟩⟩,⟨⟨Z897,Z4781,Z897,Z897⟩,⟨(R u96 Z1601 96),Z5257,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2433 112),Z5859,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,Z6932,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3641,Z7401,(R Z165 u3 3)⟩,⟨(R u85 Z1177 85),Z4969,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),Z5376,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨(R u54 Z2853 54),Z6132,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R Z401 u68 68),Z3864,Z7585,(R Z401 u68 68)⟩,⟨(R u74 Z1341 74),Z5061,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2159 u10 10),Z5546,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3049 u115 115),Z6444,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z665 u69 69),Z4493,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1498,Z5185,Z1498,Z1498⟩,⟨Z2327,Z5744,Z2327,Z2327⟩,⟨(R u119 Z3252 119),(R Z6791 u68 68),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z957 u3 3),Z4854,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u32 Z1636 32),Z5274,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2475 112),Z5930,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3446,Z6960,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z269,Z3706,Z7441,Z269⟩,⟨(R u32 Z1215 32),Z4993,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z1975 u101 101) u118 118),Z5405,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R u113 Z2939 113),Z6300,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3882,Z7631,(R u74 Z497 74)⟩,⟨(R u11 Z1376 11),Z5077,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨Z2183,Z5630,Z2183,Z2183⟩,⟨Z3086,Z6542,Z3086,Z3086⟩⟩,⟨⟨(R u74 Z715 74),Z4685,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1521 32),Z5205,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2352 48),Z5785,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,(R Z6817 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z992,Z4909,Z992,Z992⟩,⟨(R u96 Z1657 96),Z5303,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2551 113),(R Z5990 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,Z6999,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3553,Z7096,Z35⟩,⟨(R Z1041 u68 68),Z4933,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1761 u97 97),Z5342,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2671,Z6048,Z2671,Z2671⟩⟩,⟨⟨Z310,Z3793,Z7494,Z310⟩,⟨(R (R Z1280 u9 9) u57 57),Z5018,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2064 112),Z5467,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2989,Z6358,Z2989,Z2989⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4041,Z7757,(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u32 Z1420 32),Z5132,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),Z5692,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3152 u117 117),(R Z6713 u68 68),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4767,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1573 32),Z5241,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),Z5816,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,(R Z6882 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3614,Z7135,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1138,Z4949,Z1138,Z1138⟩,⟨Z1844,Z5362,Z1844,Z1844⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6100,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z353,Z3842,Z7549,Z353⟩,⟨Z1316,Z5044,Z1316,Z1316⟩,⟨Z2115,Z5504,Z2115,Z2115⟩,⟨(R (R Z3021 u51 51) u57 57),Z6405,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4277,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1458 96),Z5160,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,Z5714,Z2295,Z2295⟩,⟨(R Z3208 u118 118),(R Z6741 u68 68),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z908 u50 50),Z4790,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1605 96),Z5261,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2437 112),Z5864,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3425,Z6939,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3663,Z7409,(R u1 Z205 1)⟩,⟨(R u85 Z1186 85),Z4973,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u54 (R u37 Z1927 37) 54),Z5381,(R u54 (R u37 Z1927 37) 54),(R u54 (R u37 Z1927 37) 54)⟩,⟨(R u119 Z2873 119),Z6148,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3869,Z7591,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1348,Z5065,Z1348,Z1348⟩,⟨(R u74 Z2166 74),Z5586,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3054,Z6448,Z3054,Z3054⟩⟩,⟨⟨(R Z670 u69 69),Z4569,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1503 85),Z5192,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2337,Z5749,Z2337,Z2337⟩,⟨Z3264,(R Z6796 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4871,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1645 96),Z5279,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2479 112),Z5951,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3452,Z6968,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z287,Z3716,Z7447,Z287⟩,⟨(R u32 Z1221 32),Z4997,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u37 Z1992 37),Z5410,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2959,Z6312,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z501 74),Z3886,Z7694,(R u74 Z501 74)⟩,⟨Z1382,Z5083,Z1382,Z1382⟩,⟨Z2201,Z5652,Z2201,Z2201⟩,⟨Z3101,Z6560,Z3101,Z3101⟩⟩,⟨⟨(R u11 Z736 11),Z4701,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u32 Z1531 32),Z5212,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),Z5796,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3324,(R Z6836 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z999,Z4913,Z999,Z999⟩,⟨Z1730,Z5307,Z1730,Z1730⟩,⟨(R u113 Z2558 113),(R Z6006 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3505,Z7068,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3560,Z7104,(R u1 Z41 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4937,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u99 Z1798 99),Z5347,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R Z2675 u115 115),Z6061,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R Z323 u3 3),Z3810,Z7500,(R Z323 u3 3)⟩,⟨Z1296,Z5024,Z1296,Z1296⟩,⟨(R u112 Z2071 112),Z5476,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2993,Z6362,Z2993,Z2993⟩⟩,⟨⟨(R Z591 u10 10),Z4101,Z7821,(R Z591 u10 10)⟩,⟨(R u32 Z1430 32),Z5140,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),Z5697,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3157 u117 117),(R Z6720 u68 68),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4772,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1577 32),Z5248,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),Z5845,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3380,Z6888,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z155,Z3618,Z7156,Z155⟩,⟨Z1165,Z4956,Z1165,Z1165⟩,⟨(R u99 Z1850 99),Z5367,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u119 Z2833 119),Z6115,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z359,Z3855,Z7555,Z359⟩,⟨(R Z1331 u10 10),Z5050,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2133 u97 97),Z5511,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3031,Z6410,Z3031,Z3031⟩⟩,⟨⟨Z647,Z4333,Z647,Z647⟩,⟨Z1479,Z5164,Z1479,Z1479⟩,⟨(R u37 Z2306 37),Z5723,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3224,(R Z6747 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z924,Z4829,Z924,Z924⟩,⟨Z1624,Z5265,Z1624,Z1624⟩,⟨(R u48 Z2459 48),Z5869,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3433,Z6946,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z251,Z3670,Z7416,Z251⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4978,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u54 (R u37 Z1934 37) 54),Z5388,(R u54 (R u37 Z1934 37) 54),(R u54 (R u37 Z1934 37) 54)⟩,⟨(R u113 Z2924 113),Z6164,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,Z7612,(R u65 Z450 65)⟩,⟨Z1355,Z5069,Z1355,Z1355⟩,⟨Z2170,Z5603,Z2170,Z2170⟩,⟨Z3073,Z6508,Z3073,Z3073⟩⟩,⟨⟨(R Z693 u10 10),Z4609,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u85 Z1507 85),Z5196,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2344,Z5764,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6804 u68 68),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z979,Z4893,Z979,Z979⟩,⟨(R u96 Z1649 96),Z5288,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2483 112),(R Z5958 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,Z6985,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z292,Z3759,Z7468,Z292⟩,⟨(R u96 Z1236 96),Z5001,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 (R u99 Z2022 99) 119),Z5415,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6326,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z505 74),Z3985,Z7715,(R u74 Z505 74)⟩,⟨Z1401,Z5093,Z1401,Z1401⟩,⟨(R Z2210 u35 35),Z5665,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3108,Z6632,Z3108,Z3108⟩⟩,⟨⟨(R u11 Z742 11),Z4729,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u32 Z1535 32),Z5224,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),Z5801,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3328,(R Z6842 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z1015,Z4921,Z1015,Z1015⟩,⟨(R (R Z1736 u33 33) u50 50),Z5312,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2646,(R Z6022 u68 68),Z2646,Z2646⟩,⟨Z3514,Z7075,Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,Z7084,(R u1 Z6 1)⟩,⟨Z1028,Z4926,Z1028,Z1028⟩,⟨Z1752,Z5327,Z1752,Z1752⟩,⟨(R (R Z2651 u50 50) u51 51),Z6032,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z297 u69 69),Z3764,Z7477,(R Z297 u69 69)⟩,⟨(R u96 Z1245 96),Z5007,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z5451,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2979,Z6344,Z2979,Z2979⟩⟩,⟨⟨(R u74 Z510 74),Z4009,Z7731,(R u74 Z510 74)⟩,⟨(R Z1410 u75 75),Z5110,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u99 Z2229 99),Z5671,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6664,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z771 u75 75),Z4745,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1556 96),Z5232,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),Z5809,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3338,(R Z6866 u68 68),Z3338,Z3338⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,Z7122,(R u65 Z67 65)⟩,⟨(R u54 Z1114 54),Z4942,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u115 115),Z5355,(R (R u99 (R Z1815 u97 97) 99) u115 115),(R (R u99 (R Z1815 u97 97) 99) u115 115)⟩,⟨(R u54 Z2748 54),Z6078,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z336,Z3817,Z7520,Z336⟩,⟨(R Z1305 u81 81),Z5030,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2084,Z5489,Z2084,Z2084⟩,⟨Z2998,Z6380,Z2998,Z2998⟩⟩,⟨⟨Z626,Z4185,Z626,Z626⟩,⟨(R u96 Z1445 96),Z5146,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z5704,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u54 Z3167 54),(R Z6729 u68 68),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4778,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1582 32),Z5254,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2430 112),Z5853,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3393,Z6898,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z161,Z3635,Z7171,Z161⟩,⟨(R Z1173 u55 55),Z4966,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u37 Z1880 37),Z5372,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6126,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z382,Z3861,Z7578,Z382⟩,⟨Z1338,Z5058,Z1338,Z1338⟩,⟨Z2142,Z5543,Z2142,Z2142⟩,⟨Z3044,Z6428,Z3044,Z3044⟩⟩,⟨⟨Z656,Z4401,Z656,Z656⟩,⟨Z1489,Z5179,Z1489,Z1489⟩,⟨Z2314,Z5738,Z2314,Z2314⟩,⟨(R Z3236 u55 55),(R Z6786 u68 68),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z933 u81 81),Z4847,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u32 Z1632 32),Z5270,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2472 112),Z5895,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3441,Z6956,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z263,Z3701,Z7434,Z263⟩,⟨(R u32 Z1206 32),Z4989,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1972 u101 101),Z5397,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u113 Z2934 113),Z6295,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z491 74),Z3879,Z7621,(R u74 Z491 74)⟩,⟨(R u11 Z1372 11),Z5074,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨Z2179,Z5618,Z2179,Z2179⟩,⟨Z3080,Z6528,Z3080,Z3080⟩⟩,⟨⟨(R u74 Z703 74),Z4637,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1515,Z5201,Z1515,Z1515⟩,⟨(R u48 Z2349 48),Z5779,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3317,(R Z6812 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z4904,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1654 96),Z5298,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2508 113),(R Z5980 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,Z6994,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z7092,(R u65 Z21 65)⟩,⟨(R Z1038 u68 68),Z4930,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1757,Z5334,Z1757,Z1757⟩,⟨Z2667,Z6045,Z2667,Z2667⟩⟩,⟨⟨Z302,Z3771,Z7488,Z302⟩,⟨(R Z1275 u9 9),Z5015,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2050 48),Z5459,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2986,Z6350,Z2986,Z2986⟩⟩,⟨⟨(R u11 Z522 11),Z4029,Z7752,(R u11 Z522 11)⟩,⟨(R u32 Z1414 32),Z5127,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),Z5678,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,Z6704,Z3141,Z3141⟩⟩,⟨⟨(R Z775 u75 75),Z4757,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1560 96),Z5237,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,Z5813,Z2401,Z2401⟩,⟨Z3352,(R Z6872 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,Z7130,(R u65 Z71 65)⟩,⟨(R u85 Z1126 85),Z4946,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1837,Z5359,Z1837,Z1837⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6094,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨(R Z349 u69 69),Z3830,Z7529,(R Z349 u69 69)⟩,⟨Z1311,Z5035,Z1311,Z1311⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5501,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z6397,Z3009,Z3009⟩⟩,⟨⟨Z634,Z4233,Z634,Z634⟩,⟨(R u96 Z1452 96),Z5152,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),Z5710,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3205 u118 118),(R Z6735 u68 68),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z905 u50 50),Z4782,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1602 96),Z5258,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2434 112),Z5860,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,Z6933,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3656,Z7404,(R u1 Z195 1)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4970,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z5377,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨(R u54 Z2856 54),Z6142,(R u54 Z2856 54),(R u54 Z2856 54)⟩⟩,⟨⟨Z403,Z3866,Z7586,Z403⟩,⟨Z1342,Z5062,Z1342,Z1342⟩,⟨(R Z2161 u10 10),Z5548,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z3050 u115 115),Z6445,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z666 u69 69),Z4529,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨Z2328,Z5745,Z2328,Z2328⟩,⟨(R u119 Z3254 119),(R Z6792 u68 68),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z958 u51 51),Z4859,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u32 Z1642 32),Z5275,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2476 112),Z5942,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3447,Z6961,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z270,Z3708,Z7442,Z270⟩,⟨(R u32 Z1216 32),Z4994,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1976 u118 118),Z5406,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2942,Z6306,Z2942,Z2942⟩⟩,⟨⟨(R u74 Z498 74),Z3883,Z7632,(R u74 Z498 74)⟩,⟨(R u11 Z1377 11),Z5078,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨Z2189,Z5643,Z2189,Z2189⟩,⟨Z3092,Z6544,Z3092,Z3092⟩⟩,⟨⟨Z721,Z4689,Z721,Z721⟩,⟨(R u32 Z1522 32),Z5206,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),Z5786,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3321,(R Z6829 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z993,Z4910,Z993,Z993⟩,⟨(R u96 Z1658 96),Z5304,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2552 113),(R Z5992 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,Z7000,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3555,Z7097,(R u1 Z36 1)⟩,⟨(R u85 Z1070 85),Z4934,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1762 u97 97),Z5344,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2672,Z6050,Z2672,Z2672⟩⟩,⟨⟨Z314,Z3794,Z7495,Z314⟩,⟨Z1281,Z5019,Z1281,Z1281⟩,⟨(R u112 Z2065 112),Z5470,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2990,Z6359,Z2990,Z2990⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4081,Z7766,(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u32 Z1424 32),Z5133,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),Z5693,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3153 u117 117),(R Z6716 u68 68),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4768,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1574 32),Z5242,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),Z5832,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3373,(R Z6883 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z152,Z3615,Z7136,Z152⟩,⟨(R Z1147 u118 118),Z4950,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u99 Z1845 99),Z5363,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u119 Z2821 119),Z6110,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z354,Z3847,Z7550,Z354⟩,⟨(R Z1328 u10 10),Z5046,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2121,Z5505,Z2121,Z2121⟩,⟨(R (R Z3023 u51 51) u57 57),Z6406,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4281,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1466,Z5161,Z1466,Z1466⟩,⟨(R u37 Z2300 37),Z5715,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R Z3210 u118 118),(R Z6742 u68 68),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z920,Z4793,Z920,Z920⟩,⟨(R u96 Z1606 96),Z5262,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),Z5866,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3427,Z6940,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3665,Z7410,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4974,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u54 (R u37 Z1930 37) 54),Z5384,(R u54 (R u37 Z1930 37) 54),(R u54 (R u37 Z1930 37) 54)⟩,⟨(R u119 Z2876 119),Z6158,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3870,Z7594,(R u74 (R u65 Z440 65) 74)⟩,⟨(R u74 Z1349 74),Z5066,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2167,Z5588,Z2167,Z2167⟩,⟨Z3055,Z6494,Z3055,Z3055⟩⟩,⟨⟨Z671,Z4589,Z671,Z671⟩,⟨Z1504,Z5193,Z1504,Z1504⟩,⟨Z2340,Z5750,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6799 u68 68),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z967,Z4873,Z967,Z967⟩,⟨(R u96 Z1646 96),Z5280,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2480 112),(R Z5953 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3454,Z6969,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z288,Z3733,Z7450,Z288⟩,⟨(R u96 Z1229 96),Z4998,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2002 u35 35) u55 55),Z5411,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2962,Z6322,Z2962,Z2962⟩⟩,⟨⟨(R u74 Z502 74),Z3973,Z7695,(R u74 Z502 74)⟩,⟨Z1388,Z5085,Z1388,Z1388⟩,⟨(R u11 Z2202 11),Z5653,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3103,Z6564,Z3103,Z3103⟩⟩,⟨⟨(R u11 Z737 11),Z4705,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u32 Z1532 32),Z5213,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),Z5797,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3325,(R Z6837 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z1005,Z4915,Z1005,Z1005⟩,⟨(R (R Z1733 u33 33) u50 50),Z5308,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R Z2574 u118 118),(R Z6008 u68 68),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3506,Z7069,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3561,Z7105,(R u1 Z42 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4938,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u99 Z1800 99),Z5348,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2676 u115 115),Z6062,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R Z326 u3 3),Z3811,Z7512,(R Z326 u3 3)⟩,⟨Z1299,Z5026,Z1299,Z1299⟩,⟨(R u112 Z2073 112),Z5478,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2994,Z6363,Z2994,Z2994⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4129,Z7832,(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1431 32),Z5141,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z5698,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R Z6721 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4773,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1578 32),Z5249,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),Z5846,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3382,Z6890,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z156,Z3619,Z7160,Z156⟩,⟨(R Z1169 u21 21),Z4957,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u99 Z1852 99),Z5368,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6116,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z360,Z3856,Z7556,Z360⟩,⟨(R Z1333 u10 10),Z5053,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2134 u97 97),Z5537,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3032,Z6412,Z3032,Z3032⟩⟩,⟨⟨Z648,Z4337,Z648,Z648⟩,⟨Z1482,Z5167,Z1482,Z1482⟩,⟨Z2307,Z5724,Z2307,Z2307⟩,⟨(R Z3232 u55 55),(R Z6779 u68 68),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z927,Z4836,Z927,Z927⟩,⟨(R u32 Z1627 32),Z5266,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2461 48),Z5870,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3434,Z6948,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z258,Z3680,Z7417,Z258⟩,⟨(R u119 Z1192 119),Z4979,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u54 Z1943 54),Z5389,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2927 113),Z6166,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7615,(R u65 Z452 65)⟩,⟨Z1360,Z5070,Z1360,Z1360⟩,⟨(R u74 Z2171 74),Z5606,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3074,Z6510,Z3074,Z3074⟩⟩,⟨⟨(R Z694 u10 10),Z4613,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1509 85),Z5197,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R Z2345 u101 101),Z5765,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6805 u68 68),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z983 u81 81),Z4896,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1650 96),Z5289,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2484 112),(R Z5960 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3465,Z6986,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z293,Z3760,Z7471,Z293⟩,⟨(R u96 Z1238 96),Z5002,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2030,Z5416,Z2030,Z2030⟩,⟨(R (R Z2970 u50 50) u57 57),Z6328,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z506 74),Z3989,Z7716,(R u74 Z506 74)⟩,⟨Z1404,Z5097,Z1404,Z1404⟩,⟨(R u99 Z2217 99),Z5666,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3109,Z6644,Z3109,Z3109⟩⟩,⟨⟨(R u11 Z743 11),Z4734,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u96 Z1546 96),Z5225,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),Z5805,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3331,(R Z6845 u68 68),Z3331,Z3331⟩⟩,⟨⟨Z1016,Z4922,Z1016,Z1016⟩,⟨(R (R Z1737 u33 33) u50 50),Z5317,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2647,(R Z6024 u68 68),Z2647,Z2647⟩,⟨Z3515,Z7076,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3536,Z7085,(R u1 Z13 1)⟩,⟨Z1030,Z4927,Z1030,Z1030⟩,⟨Z1753,Z5328,Z1753,Z1753⟩,⟨(R (R Z2652 u50 50) u51 51),Z6042,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z298 u69 69),Z3765,Z7478,(R Z298 u69 69)⟩,⟨(R u96 Z1247 96),Z5012,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z5453,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2982,Z6346,Z2982,Z2982⟩⟩,⟨⟨(R u74 Z511 74),Z4013,Z7732,(R u74 Z511 74)⟩,⟨(R Z1411 u75 75),Z5116,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u99 Z2232 99),Z5673,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6668,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z772 u75 75),Z4750,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1557 96),Z5233,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),Z5810,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,(R Z6867 u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7125,(R u65 Z68 65)⟩,⟨(R Z1116 u21 21),Z4943,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u115 115),Z5356,(R (R u99 (R Z1817 u97 97) 99) u115 115),(R (R u99 (R Z1817 u97 97) 99) u115 115)⟩,⟨(R u54 Z2749 54),Z6080,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z343,Z3823,Z7524,Z343⟩,⟨(R Z1306 u81 81),Z5031,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5493,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2999,Z6392,Z2999,Z2999⟩⟩,⟨⟨Z627,Z4205,Z627,Z627⟩,⟨(R u96 Z1446 96),Z5147,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),Z5705,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u54 Z3175 54),(R Z6730 u68 68),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z883,Z4779,Z883,Z883⟩,⟨(R u96 Z1599 96),Z5255,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),Z5857,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,Z6899,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3637,Z7398,(R Z162 u3 3)⟩,⟨(R (R Z1174 u21 21) u55 55),Z4967,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5374,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2840,Z6128,Z2840,Z2840⟩⟩,⟨⟨Z395,Z3862,Z7581,Z395⟩,⟨(R u74 Z1339 74),Z5059,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2144,Z5544,Z2144,Z2144⟩,⟨(R Z3046 u115 115),Z6438,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z657,Z4437,Z657,Z657⟩,⟨(R Z1490 u21 21),Z5183,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u37 Z2315 37),Z5739,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R u119 Z3248 119),(R Z6787 u68 68),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z934 u81 81),Z4848,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u32 Z1633 32),Z5271,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2473 112),Z5914,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3443,Z6957,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z265,Z3703,Z7437,Z265⟩,⟨(R u32 Z1209 32),Z4991,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1973 u101 101) u118 118),Z5403,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R u113 Z2936 113),Z6296,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z492 74),Z3880,Z7622,(R u74 Z492 74)⟩,⟨(R u11 Z1374 11),Z5075,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u74 Z2180 74),Z5621,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3081,Z6530,Z3081,Z3081⟩⟩,⟨⟨(R u74 Z704 74),Z4641,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1519,Z5202,Z1519,Z1519⟩,⟨(R u48 Z2350 48),Z5780,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3318,(R Z6815 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z989,Z4905,Z989,Z989⟩,⟨(R u96 Z1655 96),Z5300,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z5986 u68 68),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3495,Z6995,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7093,(R u65 Z25 65)⟩,⟨(R Z1039 u68 68),Z4931,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1759 u97 97),Z5337,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2668,Z6046,Z2668,Z2668⟩⟩,⟨⟨Z308,Z3773,Z7490,Z308⟩,⟨(R (R Z1278 u9 9) u57 57),Z5016,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2058 112),Z5463,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2987,Z6351,Z2987,Z2987⟩⟩,⟨⟨(R u11 Z531 11),Z4033,Z7753,(R u11 Z531 11)⟩,⟨(R u32 Z1418 32),Z5128,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),Z5679,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3144,Z6708,Z3144,Z3144⟩⟩,⟨⟨Z777,Z4759,Z777,Z777⟩,⟨(R u96 Z1561 96),Z5238,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),Z5814,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3357,(R Z6873 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z7131,(R u65 Z126 65)⟩,⟨(R u85 Z1127 85),Z4947,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1838,Z5360,Z1838,Z1838⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6096,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨(R Z350 u69 69),Z3831,Z7530,(R Z350 u69 69)⟩,⟨Z1312,Z5036,Z1312,Z1312⟩,⟨Z2110,Z5502,Z2110,Z2110⟩,⟨Z3018,Z6398,Z3018,Z3018⟩⟩,⟨⟨Z638,Z4241,Z638,Z638⟩,⟨(R u96 Z1456 96),Z5154,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),Z5711,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3206 u118 118),(R Z6737 u68 68),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z906 u50 50),Z4783,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1603 96),Z5259,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2435 112),Z5862,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3422,Z6935,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3660,Z7405,(R u1 Z199 1)⟩,⟨(R u119 Z1181 119),Z4971,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z5379,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨(R Z2865 u55 55),Z6144,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z404 u68 68),Z3867,Z7587,(R Z404 u68 68)⟩,⟨(R u74 Z1343 74),Z5063,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2162 u10 10),Z5558,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3051 u115 115),Z6446,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z668 u69 69),Z4533,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1500 85),Z5188,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2333,Z5746,Z2333,Z2333⟩,⟨(R u119 Z3255 119),(R Z6793 u68 68),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4865,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1643 96),Z5276,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2477 112),Z5946,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3449,Z6964,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z272,Z3710,Z7443,Z272⟩,⟨(R u32 Z1218 32),Z4995,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1977,Z5408,Z1977,Z1977⟩,⟨Z2946,Z6308,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z499 74),Z3884,Z7690,(R u74 Z499 74)⟩,⟨(R u11 Z1379 11),Z5080,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u11 Z2193 11),Z5645,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3099,Z6546,Z3099,Z3099⟩⟩,⟨⟨Z724,Z4693,Z724,Z724⟩,⟨(R u32 Z1523 32),Z5210,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),Z5787,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3322,(R Z6832 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z995,Z4911,Z995,Z995⟩,⟨Z1712,Z5305,Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z6002 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3501,Z7021,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3557,Z7100,(R u1 Z38 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4935,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1763 u97 97),Z5345,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2673,Z6058,Z2673,Z2673⟩⟩,⟨⟨(R Z321 u3 3),Z3799,Z7498,(R Z321 u3 3)⟩,⟨Z1287,Z5020,Z1287,Z1287⟩,⟨(R u112 Z2067 112),Z5472,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,Z6360,Z2991,Z2991⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4085,Z7768,(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u32 Z1425 32),Z5137,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z5695,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3155 u117 117),(R Z6717 u68 68),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4769,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1575 32),Z5245,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),Z5834,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3375,Z6886,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z153,Z3616,Z7152,Z153⟩,⟨Z1148,Z4951,Z1148,Z1148⟩,⟨(R u99 Z1846 99),Z5365,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u119 Z2822 119),Z6113,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z356,Z3852,Z7551,Z356⟩,⟨Z1329,Z5047,Z1329,Z1329⟩,⟨(R Z2130 u97 97),Z5506,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6407,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4293,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1476,Z5162,Z1476,Z1476⟩,⟨Z2302,Z5720,Z2302,Z2302⟩,⟨Z3211,(R Z6745 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z921,Z4808,Z921,Z921⟩,⟨(R u96 Z1607 96),Z5263,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),Z5867,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3428,Z6943,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3666,Z7412,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1188 85),Z4976,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1931 37),Z5386,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R Z2892 u118 118),Z6160,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3871,Z7595,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1350 74),Z5067,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2168,Z5592,Z2168,Z2168⟩,⟨Z3056,Z6496,Z3056,Z3056⟩⟩,⟨⟨Z680,Z4601,Z680,Z680⟩,⟨Z1505,Z5194,Z1505,Z1505⟩,⟨(R Z2342 u101 101),Z5751,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6800 u68 68),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z968,Z4874,Z968,Z968⟩,⟨(R u96 Z1647 96),Z5284,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2481 112),(R Z5954 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3455,Z6970,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z289,Z3756,Z7451,Z289⟩,⟨(R u96 Z1232 96),Z4999,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z5413,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨Z2965,Z6323,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z503 74),Z3977,Z7696,(R u74 Z503 74)⟩,⟨Z1390,Z5086,Z1390,Z1390⟩,⟨(R u11 Z2205 11),Z5658,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3104,Z6566,Z3104,Z3104⟩⟩,⟨⟨Z739,Z4713,Z739,Z739⟩,⟨(R u32 Z1533 32),Z5217,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),Z5798,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3326,(R Z6838 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z1010,Z4916,Z1010,Z1010⟩,⟨(R Z1734 u33 33),Z5309,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2628,(R Z6018 u68 68),Z2628,Z2628⟩,⟨Z3510,Z7071,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3564,Z7106,(R u1 Z45 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4939,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u99 Z1809 99),Z5349,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R Z2677 u115 115),Z6064,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z331,Z3813,Z7515,Z331⟩,⟨(R Z1301 u81 81),Z5027,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2074 112),Z5479,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2995,Z6364,Z2995,Z2995⟩⟩,⟨⟨Z618,Z4153,Z7840,Z618⟩,⟨(R u32 Z1432 32),Z5143,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z5700,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u54 Z3163 54),(R Z6724 u68 68),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4774,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1579 32),Z5251,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),Z5847,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,Z6891,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z158,Z3620,Z7161,Z158⟩,⟨(R (R Z1170 u21 21) u55 55),Z4958,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1856,Z5369,Z1856,Z1856⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6118,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z377,Z3858,Z7564,Z377⟩,⟨Z1335,Z5055,Z1335,Z1335⟩,⟨(R Z2135 u97 97),Z5540,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3035,Z6422,Z3035,Z3035⟩⟩,⟨⟨Z650,Z4349,Z650,Z650⟩,⟨Z1485,Z5173,Z1485,Z1485⟩,⟨Z2311,Z5727,Z2311,Z2311⟩,⟨(R Z3233 u55 55),(R Z6780 u68 68),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z930 u81 81),Z4839,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1628 32),Z5267,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2463 48),Z5871,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3436,Z6949,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z260,Z3686,Z7420,Z260⟩,⟨(R u119 Z1193 119),Z4981,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1963,Z5390,Z1963,Z1963⟩,⟨(R u113 Z2928 113),Z6168,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 Z486 74),Z3876,Z7616,(R u74 Z486 74)⟩,⟨(R u11 Z1363 11),Z5071,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R u74 Z2172 74),Z5610,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3075,Z6512,Z3075,Z3075⟩⟩,⟨⟨Z695,Z4617,Z695,Z695⟩,⟨(R u85 Z1510 85),Z5198,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R Z2346 u101 101),Z5771,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6807 u68 68),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4900,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1651 96),Z5290,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2485 112),(R Z5970 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3488,Z6989,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3761,Z7472,(R Z294 u69 69)⟩,⟨(R u96 Z1241 96),Z5003,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),Z5417,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6338,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z507 74),Z3997,Z7721,(R u74 Z507 74)⟩,⟨(R Z1407 u75 75),Z5098,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u99 Z2223 99),Z5667,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3115,Z6648,Z3115,Z3115⟩⟩,⟨⟨Z748,Z4735,Z748,Z748⟩,⟨(R u96 Z1547 96),Z5227,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),Z5806,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3333,(R Z6846 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z1017,Z4923,Z1017,Z1017⟩,⟨Z1749,Z5319,Z1749,Z1749⟩,⟨Z2648,(R Z6026 u68 68),Z2648,Z2648⟩,⟨Z3527,Z7079,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3538,Z7088,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R Z1036 u68 68),Z4928,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1755,Z5330,Z1755,Z1755⟩,⟨Z2665,Z6043,Z2665,Z2665⟩⟩,⟨⟨Z299,Z3767,Z7486,Z299⟩,⟨Z1254,Z5013,Z1254,Z1254⟩,⟨(R u48 Z2047 48),Z5454,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,Z6348,Z2984,Z2984⟩⟩,⟨⟨(R u11 Z518 11),Z4017,Z7748,(R u11 Z518 11)⟩,⟨(R Z1412 u75 75),Z5122,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2238 u75 75),Z5674,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6670,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z773 u75 75),Z4751,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1558 96),Z5235,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),Z5811,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,(R Z6868 u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3591,Z7126,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1122 85),Z4944,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1818,Z5357,Z1818,Z1818⟩,⟨(R u54 Z2750 54),Z6090,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R Z347 u69 69),Z3826,Z7525,(R Z347 u69 69)⟩,⟨Z1307,Z5033,Z1307,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5498,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z6394,Z3005,Z3005⟩⟩,⟨⟨Z628,Z4217,Z628,Z628⟩,⟨(R u96 Z1450 96),Z5148,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),Z5706,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u54 Z3176 54),(R Z6733 u68 68),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z894,Z4780,Z894,Z894⟩,⟨(R u96 Z1600 96),Z5256,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),Z5858,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,Z6900,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3639,Z7400,(R Z164 u3 3)⟩,⟨(R u85 Z1175 85),Z4968,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5375,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u54 Z2852 54),Z6130,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R Z400 u68 68),Z3863,Z7582,(R Z400 u68 68)⟩,⟨Z1340,Z5060,Z1340,Z1340⟩,⟨(R Z2158 u10 10),Z5545,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3047 u115 115),Z6440,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z660,Z4449,Z660,Z660⟩,⟨(R u85 Z1497 85),Z5184,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2318,Z5743,Z2318,Z2318⟩,⟨(R u119 Z3251 119),(R Z6790 u68 68),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z936,Z4850,Z936,Z936⟩,⟨(R u32 Z1635 32),Z5272,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2474 112),Z5926,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3445,Z6958,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z267,Z3704,Z7438,Z267⟩,⟨(R u32 Z1210 32),Z4992,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1974 u101 101) u118 118),Z5404,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R u113 Z2937 113),Z6298,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z495 74),Z3881,Z7630,(R u74 Z495 74)⟩,⟨Z1375,Z5076,Z1375,Z1375⟩,⟨(R u74 Z2182 74),Z5624,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3082,Z6532,Z3082,Z3082⟩⟩,⟨⟨(R u74 Z714 74),Z4673,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1520 32),Z5203,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),Z5784,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3319,(R Z6816 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z990,Z4907,Z990,Z990⟩,⟨(R u96 Z1656 96),Z5302,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2550 113),(R Z5989 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,Z6998,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3543,Z7094,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z1040 u68 68),Z4932,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1760 u97 97),Z5340,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2670,Z6047,Z2670,Z2670⟩⟩,⟨⟨Z309,Z3774,Z7491,Z309⟩,⟨(R (R Z1279 u9 9) u57 57),Z5017,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2061 112),Z5466,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,Z6357,Z2988,Z2988⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4037,Z7756,(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u32 Z1419 32),Z5129,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),Z5685,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3147,Z6712,Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4763,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1572,Z5240,Z1572,Z1572⟩,⟨(R u48 Z2403 48),Z5815,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3359,(R Z6881 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3613,Z7134,(R u99 (R u65 Z127 65) 99)⟩,⟨(R u85 Z1129 85),Z4948,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1843 u35 35),Z5361,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6098,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨(R Z352 u69 69),Z3832,Z7546,(R Z352 u69 69)⟩,⟨Z1314,Z5042,Z1314,Z1314⟩,⟨Z2112,Z5503,Z2112,Z2112⟩,⟨(R (R Z3020 u51 51) u57 57),Z6400,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4249,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1457 96),Z5156,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),Z5712,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3207,(R Z6738 u68 68),Z3207,Z3207⟩⟩,⟨⟨(R Z907 u50 50),Z4787,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1604 96),Z5260,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),Z5863,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,Z6936,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3661,Z7408,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1185 85),Z4972,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1924,Z5380,Z1924,Z1924⟩,⟨(R u119 Z2872 119),Z6146,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z405 u68 68),Z3868,Z7590,(R Z405 u68 68)⟩,⟨(R u74 Z1347 74),Z5064,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2164,Z5583,Z2164,Z2164⟩,⟨Z3052,Z6447,Z3052,Z3052⟩⟩,⟨⟨(R Z669 u69 69),Z4557,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1501 85),Z5189,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2334,Z5748,Z2334,Z2334⟩,⟨Z3260,(R Z6795 u68 68),Z3260,Z3260⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4870,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1644 96),Z5278,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2478 112),Z5950,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3451,Z6965,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z285,Z3715,Z7446,Z285⟩,⟨(R u32 Z1219 32),Z4996,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u37 Z1981 37),Z5409,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨Z2958,Z6310,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z500 74),Z3885,Z7691,(R u74 Z500 74)⟩,⟨(R u11 Z1380 11),Z5082,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u11 Z2199 11),Z5649,(R u11 Z2199 11),(R u11 Z2199 11)⟩,⟨Z3100,Z6548,Z3100,Z3100⟩⟩,⟨⟨(R u11 Z735 11),Z4697,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u32 Z1530 32),Z5211,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2361 48),Z5788,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3323,(R Z6833 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z996,Z4912,Z996,Z996⟩,⟨Z1723,Z5306,Z1723,Z1723⟩,⟨(R u113 Z2557 113),(R Z6004 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3503,Z7036,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3559,Z7101,(R u1 Z39 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4936,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u99 Z1796 99),Z5346,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2674,Z6060,Z2674,Z2674⟩⟩,⟨⟨(R Z322 u3 3),Z3800,Z7499,(R Z322 u3 3)⟩,⟨Z1290,Z5021,Z1290,Z1290⟩,⟨(R u112 Z2070 112),Z5474,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2992,Z6361,Z2992,Z2992⟩⟩,⟨⟨Z565,Z4093,Z7820,Z565⟩,⟨(R u32 Z1426 32),Z5138,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),Z5696,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3156 u117 117),(R Z6718 u68 68),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4770,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1576 32),Z5247,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),Z5837,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3378,Z6887,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z154,Z3617,Z7155,Z154⟩,⟨Z1154,Z4952,Z1154,Z1154⟩,⟨(R u99 Z1847 99),Z5366,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u119 Z2823 119),Z6114,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z357,Z3854,Z7554,Z357⟩,⟨(R Z1330 u10 10),Z5049,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2131 u97 97),Z5508,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3028,Z6408,Z3028,Z3028⟩⟩,⟨⟨Z645,Z4297,Z645,Z645⟩,⟨Z1478,Z5163,Z1478,Z1478⟩,⟨Z2305,Z5722,Z2305,Z2305⟩,⟨Z3223,(R Z6746 u68 68),Z3223,Z3223⟩⟩,⟨⟨Z922,Z4812,Z922,Z922⟩,⟨(R u96 Z1608 96),Z5264,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2458 48),Z5868,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3430,Z6944,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z247,Z3668,Z7413,Z247⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4977,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u54 (R u37 Z1932 37) 54),Z5387,(R u54 (R u37 Z1932 37) 54),(R u54 (R u37 Z1932 37) 54)⟩,⟨(R u113 Z2921 113),Z6162,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,Z7596,(R u65 Z449 65)⟩,⟨(R u74 Z1353 74),Z5068,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2169 74),Z5597,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3068,Z6506,Z3068,Z3068⟩⟩,⟨⟨(R Z692 u10 10),Z4605,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u85 Z1506 85),Z5195,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2343 u101 101),Z5752,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6803 u68 68),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z970,Z4875,Z970,Z970⟩,⟨(R u96 Z1648 96),Z5287,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2482 112),(R Z5956 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,Z6982,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z290,Z3758,Z7452,Z290⟩,⟨(R u96 Z1235 96),Z5000,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 (R u99 Z2020 99) 119),Z5414,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6324,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z504 74),Z3981,Z7712,(R u74 Z504 74)⟩,⟨Z1397,Z5092,Z1397,Z1397⟩,⟨(R u11 Z2208 11),Z5661,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3105,Z6568,Z3105,Z3105⟩⟩,⟨⟨(R u11 Z741 11),Z4721,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u32 Z1534 32),Z5221,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),Z5800,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3327,(R Z6841 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z1011,Z4920,Z1011,Z1011⟩,⟨(R (R Z1735 u33 33) u50 50),Z5310,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2645,(R Z6020 u68 68),Z2645,Z2645⟩,⟨Z3512,Z7072,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3566,Z7118,(R Z61 u10 10)⟩,⟨Z1095,Z4940,Z1095,Z1095⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5351,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R Z2678 u115 115),Z6074,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z332,Z3814,Z7516,Z332⟩,⟨(R Z1302 u81 81),Z5028,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2076 112),Z5480,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2996,Z6374,Z2996,Z2996⟩⟩,⟨⟨Z621,Z4169,Z7852,Z621⟩,⟨(R u96 Z1440 96),Z5144,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z5701,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3165,(R Z6725 u68 68),Z3165,Z3165⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4775,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1580 32),Z5252,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),Z5849,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,Z6894,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z159,Z3632,Z7162,Z159⟩,⟨(R (R Z1171 u21 21) u55 55),Z4960,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R Z1870 u68 68),Z5370,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6119,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z378,Z3859,Z7565,Z378⟩,⟨(R u74 Z1336 74),Z5056,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2136,Z5541,Z2136,Z2136⟩,⟨Z3038,Z6424,Z3038,Z3038⟩⟩,⟨⟨Z651,Z4353,Z651,Z651⟩,⟨(R Z1487 u21 21),Z5177,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u37 Z2312 37),Z5733,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3234,(R Z6782 u68 68),Z3234,Z3234⟩⟩,⟨⟨(R Z931 u81 81),Z4840,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1629 32),Z5268,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),Z5872,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3437,Z6952,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z261,Z3697,Z7421,Z261⟩,⟨Z1201,Z4983,Z1201,Z1201⟩,⟨Z1968,Z5393,Z1968,Z1968⟩,⟨(R u113 Z2930 113),Z6293,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z488 74),Z3877,Z7617,(R u74 Z488 74)⟩,⟨(R u11 Z1368 11),Z5072,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨Z2176,Z5611,Z2176,Z2176⟩,⟨Z3077,Z6524,Z3077,Z3077⟩⟩,⟨⟨(R Z697 u10 10),Z4629,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1511,Z5199,Z1511,Z1511⟩,⟨(R Z2347 u101 101),Z5775,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6808 u68 68),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z4901,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z5293,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2487 112),(R Z5974 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3489,Z6990,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3762,Z7473,(R Z295 u69 69)⟩,⟨(R u96 Z1242 96),Z5004,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z5434,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2976,Z6340,Z2976,Z2976⟩⟩,⟨⟨(R u74 Z508 74),Z4001,Z7722,(R u74 Z508 74)⟩,⟨Z1408,Z5101,Z1408,Z1408⟩,⟨(R u99 Z2226 99),Z5668,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3121,Z6650,Z3121,Z3121⟩⟩,⟨⟨Z765,Z4739,Z765,Z765⟩,⟨(R u96 Z1548 96),Z5230,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),Z5807,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3335,(R Z6847 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z1019,Z4924,Z1019,Z1019⟩,⟨Z1750,Z5323,Z1750,Z1750⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6028 u68 68),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3528,Z7080,Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41592 ok41592)
