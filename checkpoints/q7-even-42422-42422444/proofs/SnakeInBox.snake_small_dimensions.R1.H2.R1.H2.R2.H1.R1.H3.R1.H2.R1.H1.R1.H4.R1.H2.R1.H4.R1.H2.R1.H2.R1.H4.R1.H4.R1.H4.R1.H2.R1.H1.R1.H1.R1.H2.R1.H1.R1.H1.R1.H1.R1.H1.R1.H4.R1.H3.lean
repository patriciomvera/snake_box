import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s24704 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 6715371531134182948888) (lf 286725) (lf 286725)) (node (lf 7583703057) (lf 9371927869829187059758) (lf 7583703057) (lf 7583703057)) (node (lf 47834326425623) (lf 84671790792716) (lf 47834326425623) (lf 47834326425623)) (lf 3449251)) (node (node (lf 9346855575561) (lf 9298086838244058185752) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 9372081008709192351820) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 130851950936086) (lf 16980353181) (lf 16980353181)) (lf 3408183)) (node (node (lf 14698127515) (lf 9150566931048665137180) (lf 14698127515) (lf 14698127515)) (node (lf 2105505) (lf 141296774594574) (lf 2105505) (lf 2105505)) (node (lf 8255283307) (lf 13288226886) (lf 8255283307) (lf 8255283307)) (lf 3178861)) (node (node (lf 10846928735012546469922) (lf 8043591156435308150824) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 100344827939109294114897932) (lf 141300532691014) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66528440393833) (lf 963886874261880867))) (node (node (node (lf 9740205152083120300036) (lf 7895981166252251250712) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325524299813) (lf 8043618185729653817398) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973401625) (lf 9396191244) (lf 5973401625) (lf 5973401625)) (lf 3457297)) (node (node (lf 14295670937) (lf 7379409283991684235292) (lf 14295670937) (lf 14295670937)) (node (lf 12685058205) (lf 9372063002007264231514) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 107762474844186) (lf 14967038111) (lf 14967038111)) (lf 3162439)) (node (node (lf 12684861581) (lf 7379472335485979164702) (lf 12684861581) (lf 12684861581)) (node (lf 179225630408775) (lf 1157552657918656538) (lf 179225630408775) (lf 179225630408775)) (node (lf 139104127393965) (lf 15838691436) (lf 139104127393965) (lf 139104127393965)) (lf 3309943)) (node (node (lf 92919941079177) (lf 7896107275837910876200) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232104501263) (lf 129753177604204) (lf 52232104501263) (lf 52232104501263)) (lf 69827377979451) (lf 6862891436130552741904))) (node (node (node (lf 15944059559941) (lf 7600869289869380583448) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107859607) (lf 7896107285733515526202) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087579) (lf 107761669537806) (lf 6376087579) (lf 6376087579)) (lf 3375389)) (node (node (lf 1252047979033116695) (lf 7379472334386467536924) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325111) (lf 1157532865501102088) (lf 12819325111) (lf 12819325111)) (node (lf 2105567) (lf 11006525476) (lf 2105567) (lf 2105567)) (lf 3391821)) (node (node (lf 86441664369572614550765582) (lf 9150422816960100646942) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455614661) (lf 17248337958) (lf 114912455614661) (lf 114912455614661)) (lf 140203907735727) (lf 3506557)) (node (node (lf 11068316686594672459788) (lf 8043618180232095678508) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465169) (lf 8781289765007005958152) (lf 5436465169) (lf 5436465169)) (lf 69827243728959) (lf 9371864802941729341456))) (node (node (node (lf 112711552868493) (lf 7527172385566955733016) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 9298077857433082495048) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 78073245089806) (lf 6241869853) (lf 6241869853)) (lf 3424553)) (node (node (lf 12416393367) (lf 8043618171436002656284) (lf 12416393367) (lf 12416393367)) (node (lf 466993) (lf 891801246301208588) (lf 466993) (lf 466993)) (node (lf 66528037642281) (lf 108862791794726) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 1319071) (lf 9298140884738121613342) (lf 1319071) (lf 1319071)) (node (lf 7181393997) (lf 2105460) (lf 7181393997) (lf 7181393997)) (lf 9445818464106941382832) (lf 1144001175226703902)) (node (node (lf 131403519221903) (lf 9297996778346138517550) (lf 131403519221903) (lf 131403519221903)) (node (lf 185823237144659) (lf 9127755784) (lf 185823237144659) (lf 185823237144659)) (lf 2105597) (lf 6641539518842936737816)))) (node (node (node (node (lf 4630585349) (lf 7600815246673852039192) (lf 4630585349) (lf 4630585349)) (node (lf 16174686383) (lf 9372080992216517935150) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215052822) (lf 738667310205927436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3383707)) (node (node (lf 44531361898505) (lf 9150548914451132366872) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107771) (lf 9298239990318203011150) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 882787998256103446) (lf 8523604059) (lf 8523604059)) (lf 3350935)) (node (node (lf 14698373275) (lf 9372080982320913285148) (lf 14698373275) (lf 14698373275)) (node (lf 46734143692805) (lf 1157552657650221078) (lf 46734143692805) (lf 46734143692805)) (node (lf 1007723) (lf 13288521798) (lf 1007723) (lf 1007723)) (lf 3375473)) (node (node (lf 11678318759) (lf 7896026211044618059816) (lf 11678318759) (lf 11678318759)) (node (lf 121509793800333) (lf 17247928402) (lf 121509793800333) (lf 121509793800333)) (lf 66528306077753) (lf 1144031961552699427))) (node (node (node (lf 110512261177481) (lf 7379481339386699038744) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515701) (lf 9150485880549023481910) (lf 1515701) (lf 1515701)) (node (lf 5973286937) (lf 882782500966400012) (lf 5973286937) (lf 5973286937)) (lf 3227927)) (node (node (lf 116560313417880) (lf 7895918118056491204636) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091037) (lf 9372081028500401651824) (lf 16980091037) (lf 16980091037)) (node (lf 9371950412022486253726) (lf 10335715354) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3342663)) (node (node (lf 1302559) (lf 7379481342685233922078) (lf 1302559) (lf 1302559)) (node (lf 117661570236615) (lf 1157516374705487908) (lf 117661570236615) (lf 117661570236615)) (node (lf 138554371571884) (lf 999540) (lf 138554371571884) (lf 138554371571884)) (lf 3449251)) (node (node (lf 128104447402121) (lf 9371864816135868874792) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858267791) (lf 141303217078382) (lf 114912858267791) (lf 114912858267791)) (lf 13946306040904549089338) (lf 9371648630159615164432))) (node (node (node (lf 42334217805837) (lf 7527091320773662916632) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642742935) (lf 8043699252721969889338) (lf 105015642742935) (lf 105015642742935)) (node (lf 67626072694811) (lf 129751902421006) (lf 67626072694811) (lf 67626072694811)) (lf 3490077)) (node (node (lf 118209782210711) (lf 9371720694350722990108) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 141296371925000) (lf 12819292335) (lf 12819292335)) (node (lf 2105565) (lf 11006804004) (lf 2105565) (lf 2105565)) (lf 3162451)) (node (node (lf 122606218043535) (lf 7822320294045380313118) (lf 122606218043535) (lf 122606218043535)) (node (lf 128107668906183) (lf 141298385190950) (lf 128107668906183) (lf 128107668906183)) (lf 139654084812974) (lf 3441023)) (node (node (lf 130304007577765) (lf 9150485875051465343020) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965257) (lf 84671522357256) (lf 7583965257) (lf 7583965257)) (lf 115457138711704186097745982) (lf 6198808653873847435288))) (node (node (node (lf 25840603766799) (lf 8043681219631762702360) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622745) (lf 9371873840927309676616) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 90170020102166) (lf 8389369933) (lf 8389369933)) (lf 3375405)) (node (node (lf 1269787) (lf 9371783744745506291740) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 141296640360460) (lf 1564857) (lf 1564857)) (node (lf 1621361843598065704) (lf 130853024677926) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3514795)) (node (node (lf 303139) (lf 9372080983420424912926) (lf 303139) (lf 303139)) (node (lf 181426532761676) (lf 1157533969039278148) (lf 181426532761676) (lf 181426532761676)) (lf 66528305913909) (lf 1116991671687872547)) (node (node (lf 855780697969049742) (lf 7822320302841473335342) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135158341) (lf 891787501197901832) (lf 64327135158341) (lf 64327135158341)) (lf 3187075) (lf 7526983234382605828120)))) (node (node (node (node (lf 1122313) (lf 8855193843688383250456) (lf 1122313) (lf 1122313)) (node (lf 11879653521) (lf 7822320306140008218676) (lf 11879653521) (lf 11879653521)) (node (lf 999917878962077846) (lf 738667312890281996) (lf 999917878962077846) (lf 999917878962077846)) (lf 3178765)) (node (node (lf 82209907429036952849055752) (lf 9372026936926361485336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094009373) (lf 9372026969911710318676) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 82471560331286) (lf 8523604047) (lf 8523604047)) (lf 3473729)) (node (node (lf 10478020867438799962124) (lf 6715371534432717832222) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459212463857246212) (lf 738678859909857306) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 68727060930605) (lf 15972810834) (lf 68727060930605) (lf 68727060930605)) (lf 3482023)) (node (node (lf 22542605918217) (lf 7379535391378320605224) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472298815628) (lf 1157555961688080488) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 113643749955257345633878072) (lf 1135043453861691427))) (node (node (node (lf 109962438246537) (lf 7895990173451506008088) (lf 109962438246537) (lf 109962438246537)) (node (lf 12685058213) (lf 9371900852629469298742) (lf 12685058213) (lf 12685058213)) (node (lf 16711885015) (lf 675618014934253582) (lf 16711885015) (lf 16711885015)) (lf 3408153)) (node (node (lf 1237015) (lf 9297870667660967264284) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 88521021857818) (lf 4228341791) (lf 4228341791)) (node (lf 761937) (lf 882790197279359002) (lf 761937) (lf 761937)) (lf 3490121)) (node (node (lf 34636696870927) (lf 6863008537417445982238) (lf 34636696870927) (lf 34636696870927)) (node (lf 1646665) (lf 17248321572) (lf 1646665) (lf 1646665)) (node (lf 62129856929839) (lf 1071964471641882692) (lf 62129856929839) (lf 62129856929839)) (lf 3187075)) (node (node (lf 128105521160357) (lf 7896161319033439420456) (lf 128105521160357) (lf 128105521160357)) (node (lf 131406606491791) (lf 76974940848136) (lf 131406606491791) (lf 131406606491791)) (lf 114852675792889672658288700) (lf 8043492064049366286352))) (node (node (node (lf 10537279629) (lf 8043600154838469885976) (lf 10537279629) (lf 10537279629)) (node (lf 3825655833) (lf 8855419042361449857082) (lf 3825655833) (lf 3825655833)) (node (lf 122060556427418) (lf 9530458126) (lf 122060556427418) (lf 122060556427418)) (lf 3522847)) (node (node (lf 117659959279767) (lf 8043591149838238384156) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325167) (lf 1157507577001721868) (lf 17114325167) (lf 17114325167)) (node (lf 1777825) (lf 891802891676336164) (lf 1777825) (lf 1777825)) (lf 3293523)) (node (node (lf 8191210140627843104918) (lf 9298059819944828796958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906181) (lf 13154656324) (lf 128107668906181) (lf 128107668906181)) (lf 1974385) (lf 1116971880478433296)) (node (node (lf 846773498580074636) (lf 8855364991469339918380) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448521) (lf 738665113464373256) (lf 14027448521) (lf 14027448521)) (lf 140754602934462) (lf 6862891440528599253016))) (node (node (node (lf 1216014783430770703) (lf 9371846792941266337816) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622809) (lf 9372026963314640552008) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 738672810179985430) (lf 14832853197) (lf 14832853197)) (lf 3506477)) (node (node (lf 50031738740763) (lf 9371846795140289593372) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 10805690382) (lf 1548473) (lf 1548473)) (node (lf 136904835670185) (lf 108864805060676) (lf 136904835670185) (lf 136904835670185)) (lf 3228003)) (node (node (lf 10773132748219717271556) (lf 7379481348182792060968) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7315529805) (lf 141300398473284) (lf 7315529805) (lf 7315529805)) (lf 69827109511223) (lf 963872580610506787)) (node (node (lf 8781505959783715618958) (lf 9371846805035894243374) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262711230532) (lf 78074720927756) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3252619) (lf 8043492068447412797464)))) (node (node (node (node (lf 22541666230281) (lf 6420241640352802766872) (lf 22541666230281) (lf 22541666230281)) (node (lf 1532085) (lf 8855364995867386429492) (lf 1532085) (lf 1532085)) (node (lf 122060220711062) (lf 108861046964236) (lf 122060220711062) (lf 122060220711062)) (lf 3244303)) (node (node (lf 7674638256168252850312) (lf 6346391615862070296604) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107373) (lf 9372081014206750490710) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 738675006787321882) (lf 14967070927) (lf 14967070927)) (lf 3178821)) (node (node (lf 10478164998020239958028) (lf 7822176178857304195102) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14228750533) (lf 882794047985975322) (lf 14228750533) (lf 14228750533)) (node (lf 13429788191944845393964) (lf 129757942218856) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3162487)) (node (node (lf 89464347826477860678582280) (lf 8043618178033072422952) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302181903) (lf 141302814425192) (lf 5302181903) (lf 5302181903)) (lf 1153058409375531192) (lf 5829855753602429288464))) (node (node (node (lf 1269901) (lf 9297942723055982067736) (lf 1269901) (lf 1269901)) (node (lf 65424633159703) (lf 9372026953419035902006) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 675618017350172686) (lf 14564368537) (lf 14564368537)) (lf 3522841)) (node (node (lf 47832447049751) (lf 7379454319987958022172) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 10805583994) (lf 8523341879) (lf 8523341879)) (node (lf 106390194915959185433296928) (lf 84670583570458) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244363)) (node (node (lf 52228882882575) (lf 7527109338470707314718) (lf 52228882882575) (lf 52228882882575)) (node (lf 57729259970569) (lf 1157552658589745188) (lf 57729259970569) (lf 57729259970569)) (lf 69826438324303) (lf 3391869)) (node (node (lf 8560118009301034123400) (lf 9372062974519473537064) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1071978771065200782) (lf 78074452492296) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 1153060608667254972) (lf 9371765723749927010320))) (node (node (node (lf 13758603405) (lf 7379535382582227583000) (lf 13758603405) (lf 13758603405)) (node (lf 3825541145) (lf 9372026955618059157562) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 882783600478027790) (lf 1810525) (lf 1810525)) (lf 3211559)) (node (node (lf 10330573028833030774806) (lf 9371765730346996776988) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 516153) (lf 10805673996) (lf 516153) (lf 516153)) (node (lf 876579) (lf 90168141430820) (lf 876579) (lf 876579)) (lf 3359063)) (node (node (lf 270367) (lf 8043735266125826129950) (lf 270367) (lf 270367)) (node (lf 7969930299079227113608) (lf 2105426) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 111225898279995991730552880) (lf 1116978477548199964)) (node (node (lf 1433647) (lf 7379508373079091216430) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 108860778528776) (lf 16174948553) (lf 16174948553)) (lf 1056893) (lf 8043483061248158040088))) (node (node (node (lf 13892837519) (lf 7896134288639582126104) (lf 13892837519) (lf 13892837519)) (node (lf 11585104751533025091610) (lf 8855365009061525962828) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16980353237) (lf 108861718052886) (lf 16980353237) (lf 16980353237)) (lf 3391797)) (node (node (lf 10671595675) (lf 8043708243428550230044) (lf 10671595675) (lf 10671595675)) (node (lf 1515681) (lf 1157552657113350158) (lf 1515681) (lf 1515681)) (node (lf 136355079848104) (lf 130855037943876) (lf 136355079848104) (lf 136355079848104)) (lf 3178857)) (node (node (lf 11544101029) (lf 7379508369780556333096) (lf 11544101029) (lf 11544101029)) (node (lf 5167947789) (lf 1157552660871446598) (lf 5167947789) (lf 5167947789)) (lf 1684415537923153974) (lf 1117004865827602467)) (node (node (lf 3288702993) (lf 9298086850338686091310) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 639588121087950860) (lf 1761367) (lf 1761367)) (lf 3318163) (lf 9371657641756916432920))))) (node (node (node (node (node (lf 17314365444) (lf 6862945483724127797272) (lf 17314365444) (lf 17314365444)) (node (lf 11879702701) (lf 9150666020136072118318) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003799) (lf 90169349013516) (lf 65426781003799) (lf 65426781003799)) (lf 3482023)) (node (node (lf 26939175854093) (lf 9371873814539030609944) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124085) (lf 8855392031758801862734) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 10067279894) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 120409073885339) (lf 9298140883638609985564) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445588753034933305504) (lf 88520216494094) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 893035) (lf 127556637229126) (lf 893035) (lf 893035)) (lf 3309933)) (node (node (lf 1324083581899038754) (lf 7379517376979811090472) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 130306155323589) (lf 108862456676422) (lf 130306155323589) (lf 130306155323589)) (lf 66528440393817) (lf 1117009263874179107))) (node (node (node (lf 9740205152083657170948) (lf 6641611576436974796824) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1387141674337476644) (lf 7822320307239519846454) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 8120901717) (lf 9396207628) (lf 8120901717) (lf 8120901717)) (lf 3490065)) (node (node (lf 14295670941) (lf 7526983236581629083676) (lf 14295670941) (lf 14295670941)) (node (lf 16980091061) (lf 9372081016405773746266) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 108861986488346) (lf 17114587343) (lf 17114587343)) (lf 3211591)) (node (node (lf 14832345229) (lf 7527046288075924013086) (lf 14832345229) (lf 14832345229)) (node (lf 179226167279687) (lf 1157554856941944858) (lf 179226167279687) (lf 179226167279687)) (node (lf 138554573168844) (lf 15972876398) (lf 138554573168844) (lf 138554573168844)) (lf 3342711)) (node (node (lf 128104447402149) (lf 9150485872852442087464) (lf 128104447402149) (lf 128104447402149)) (node (lf 61029271330831) (lf 141303082860652) (lf 61029271330831) (lf 61029271330831)) (lf 68727731871803) (lf 7600761199080276983824))) (node (node (node (lf 24740957921293) (lf 7896017195049270280216) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819292327) (lf 8043681238323460374586) (lf 12819292327) (lf 12819292327)) (node (lf 67626341195803) (lf 108861181181966) (lf 67626341195803) (lf 67626341195803)) (lf 3391773)) (node (node (lf 100615985504407) (lf 7600833263271384809500) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325103) (lf 141296371646472) (lf 12819325103) (lf 12819325103)) (node (lf 1826977) (lf 127554355527716) (lf 1826977) (lf 1826977)) (lf 3457357)) (node (node (lf 105014032031895) (lf 9297996769550045495326) (lf 105014032031895) (lf 105014032031895)) (node (lf 119310502125765) (lf 1157532867514368038) (lf 119310502125765) (lf 119310502125765)) (lf 132507191861423) (lf 3539325)) (node (node (lf 11068532865974057410572) (lf 7527172396562072010796) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436448841) (lf 639585921796259848) (lf 5436448841) (lf 5436448841)) (lf 69827243663423) (lf 9372026932528314974224))) (node (node (node (lf 112711552966797) (lf 7600959361861928157208) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639129) (lf 9371864833728054919240) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 1062927585304739854) (lf 6241820749) (lf 6241820749)) (lf 3457321)) (node (node (lf 14563877015) (lf 8855274910680699322396) (lf 14563877015) (lf 14563877015)) (node (lf 1056817) (lf 88520081948684) (lf 1056817) (lf 1056817)) (node (lf 62129453998121) (lf 11140743206) (lf 62129453998121) (lf 62129453998121)) (lf 3440993)) (node (node (lf 1319069) (lf 9371927861033094037534) (lf 1319069) (lf 1319069)) (node (lf 7181393999) (lf 2105462) (lf 7181393999) (lf 7181393999)) (lf 9445818463007429755056) (lf 1116985074618007587)) (node (node (lf 131404458746023) (lf 9371783754641110941742) (lf 131404458746023) (lf 131404458746023)) (node (lf 185823505580115) (lf 9127772168) (lf 185823505580115) (lf 185823505580115)) (lf 2105593) (lf 6715326495137909162008)))) (node (node (node (node (lf 2483134469) (lf 7822176175558769311768) (lf 2483134469) (lf 2483134469)) (node (lf 11879686313) (lf 7379517383576880857140) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 8560027917512914272268) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 26939175837705) (lf 9371909843336049639448) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094074925) (lf 9372026966613175435342) (lf 4094074925) (lf 4094074925)) (node (lf 6376087583) (lf 1071939182471790614) (lf 6376087583) (lf 6376087583)) (lf 3375425)) (node (node (lf 981886983952629915) (lf 6346436652957855711262) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 46734412128261) (lf 1157554856673509398) (lf 46734412128261) (lf 46734412128261)) (node (lf 1941613) (lf 13288554566) (lf 1941613) (lf 1941613)) (lf 3408241)) (node (node (lf 12215189671) (lf 8043600163634562908200) (lf 12215189671) (lf 12215189671)) (node (lf 130305886822541) (lf 17247944786) (lf 130305886822541) (lf 130305886822541)) (lf 66528305946681) (lf 1117012562409111587))) (node (node (node (lf 110512261243017) (lf 7527055291976643887128) (lf 110512261243017) (lf 110512261243017)) (node (lf 1548469) (lf 9371846809433940754486) (lf 1548469) (lf 1548469)) (node (lf 8120901657) (lf 891789700221157388) (lf 8120901657) (lf 8120901657)) (lf 3277079)) (node (node (lf 14228553880) (lf 8043492070646436053020) (lf 14228553880) (lf 14228553880)) (node (lf 1564735) (lf 9372081032898448162936) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 10335731738) (lf 778333) (lf 778333)) (lf 3408201)) (node (node (lf 17044242358287) (lf 8043564129339985739806) (lf 17044242358287) (lf 17044242358287)) (node (lf 13826064583) (lf 11006148641) (lf 13826064583) (lf 13826064583)) (node (lf 1135039063399170220) (lf 999542) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3473785)) (node (node (lf 97318121808009) (lf 7822347321140702724136) (lf 97318121808009) (lf 97318121808009)) (node (lf 131406606491847) (lf 17247977588) (lf 131406606491847) (lf 131406606491847)) (lf 68727732084845) (lf 6346391609265000529936))) (node (node (node (lf 9887797112474236461060) (lf 7600878297068635340824) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 855785096552431766) (lf 8043708259921224646714) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8255135771) (lf 130851414065166) (lf 8255135771) (lf 8255135771)) (lf 3359007)) (node (node (lf 100066162573463) (lf 6862972507520915324956) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819292319) (lf 141296371941384) (lf 12819292319) (lf 12819292319)) (node (lf 1810593) (lf 11006820388) (lf 1810593) (lf 1810593)) (lf 3195219)) (node (node (lf 122608365592719) (lf 7896107270340352737310) (lf 122608365592719) (lf 122608365592719)) (node (lf 128106595147913) (lf 141298385207334) (lf 128106595147913) (lf 128106595147913)) (lf 131957436039342) (lf 3473791)) (node (node (lf 103915460010125) (lf 7600977387255553949740) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416017) (lf 693629117593239560) (lf 5436416017) (lf 5436416017)) (lf 115457138711701987074490430) (lf 6346382606463792283672))) (node (node (node (lf 43432789811215) (lf 8855337958876459368472) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 9150539933640156676168) (lf 16711622837) (lf 16711622837)) (node (lf 6241755165) (lf 7305649325995941199894) (lf 6241755165) (lf 6241755165)) (lf 3391789)) (node (node (lf 32437673631771) (lf 7896107269240841109532) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 141296640376844) (lf 1564849) (lf 1564849)) (node (lf 136905372803273) (lf 11141021734) (lf 136905372803273) (lf 136905372803273)) (lf 3539297)) (node (node (lf 319523) (lf 7379472340983537303592) (lf 319523) (lf 319523)) (node (lf 181426532859980) (lf 1157552660737228868) (lf 181426532859980) (lf 181426532859980)) (lf 68727329169461) (lf 963870381587218467)) (node (node (lf 1071961176731410598) (lf 7896107279136445759534) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544200349672429731908) (lf 1062924286769856520) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3195139) (lf 7600770210677578252312)))) (node (node (node (node (lf 13745036271621) (lf 9150341748868272947224) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174686377) (lf 7896107282434980642868) (lf 16174686377) (lf 16174686377)) (node (lf 122060287959190) (lf 91268860657676) (lf 122060287959190) (lf 122060287959190)) (lf 3244301)) (node (node (lf 79724190736521) (lf 9372062965723380514840) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107757) (lf 9372081013107238862932) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 90170288537626) (lf 6375989279) (lf 6375989279)) (lf 3506497)) (node (node (lf 10478164982626875817996) (lf 6862945487022662680606) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 117111747322053) (lf 1157515274522755098) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129722466349) (lf 950354) (lf 62129722466349) (lf 62129722466349)) (lf 3506545)) (node (node (lf 57727112241189) (lf 7600896320263237877800) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 141302814376040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140754200363224) (lf 1144050653250650147))) (node (node (node (lf 109962438312073) (lf 8043564126041450856472) (lf 109962438312073) (lf 109962438312073)) (node (lf 1499191) (lf 9371909859828724056118) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 8559964868217642598414) (lf 14564384921) (lf 14564384921)) (lf 3424537)) (node (node (lf 30238650343447) (lf 9371657643955939688476) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341883) (lf 2105377) (lf 8523341883) (lf 8523341883)) (node (lf 1056861) (lf 882790197547794458) (lf 1056861) (lf 1056861)) (lf 3539273)) (node (node (lf 52228882915343) (lf 8043600158137004769310) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259987013) (lf 882795697723179044) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574799) (lf 107760327770180) (lf 69826572574799) (lf 69826572574799)) (lf 3219847)) (node (node (lf 128104447385737) (lf 8043744278822639026216) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978771065200838) (lf 630578722541502472) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 114852675792889672121417788) (lf 7600833256674315042832))) (node (node (node (lf 11611021453) (lf 9150404799263056248856) (lf 11611021453) (lf 11611021453)) (node (lf 8120639543) (lf 9150566947541339553850) (lf 8120639543) (lf 8120639543)) (node (lf 122060556427418) (lf 882783597793673230) (lf 122060556427418) (lf 122060556427418)) (lf 3178789)) (node (node (lf 1253401) (lf 6863008536317934354460) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 1157509776025010188) (lf 17114325151) (lf 17114325151)) (node (lf 2105553) (lf 8781541981979301953572) (lf 2105553) (lf 2105553)) (lf 3342675)) (node (node (lf 8191210140627843104910) (lf 8043699237328807100446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119310502109321) (lf 17248583748) (lf 119310502109321) (lf 119310502109321)) (lf 62129856946281) (lf 819738698689306648)) (node (node (lf 1062952877965025444) (lf 9298140892434703007788) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948559) (lf 738665113867026440) (lf 16174948559) (lf 16174948559)) (lf 1153061708313116862) (lf 7379400274593406222360))) (node (node (node (lf 10671497359) (lf 7600977376260437671960) (lf 10671497359) (lf 10671497359)) (node (lf 1531963) (lf 9298276015816687157320) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 738672810448420886) (lf 16980353243) (lf 16980353243)) (lf 3522861)) (node (node (lf 1270046982769180699) (lf 7600977378459460927516) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1548449) (lf 17248141326) (lf 1548449) (lf 1548449)) (node (lf 136355549880520) (lf 13154009156) (lf 136355549880520) (lf 136355549880520)) (lf 3260771)) (node (node (lf 99517413531813) (lf 9150368779262130241576) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436448781) (lf 107762945048644) (lf 5436448781) (lf 5436448781)) (lf 66528440148023) (lf 1116994970222805027)) (node (node (lf 1071961176664227982) (lf 8043708253324154880046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564368581) (lf 7231763265011608305676) (lf 14564368581) (lf 14564368581)) (lf 3260675) (lf 8855148807692109463576)))) (node (node (node (node (lf 40133852274697) (lf 7379472332187444281368) (lf 40133852274697) (lf 40133852274697)) (node (lf 1532087) (lf 9372026952319524274228) (lf 1532087) (lf 1532087)) (node (lf 1777753) (lf 9395912716) (lf 1777753) (lf 1777753)) (lf 3375377)) (node (node (lf 7674638256168252833928) (lf 6420178592157042720796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 9298239996915272777818) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 738675009203240986) (lf 14967070879) (lf 14967070879)) (lf 3227973)) (node (node (lf 10537361549) (lf 8043537107742221467678) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 1157532866709061658) (lf 1630279) (lf 1630279)) (node (lf 139104396091597) (lf 15570206824) (lf 139104396091597) (lf 139104396091597)) (lf 3211639)) (node (node (lf 89464347826477860678565896) (lf 7527172394363048755240) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7449862223) (lf 1157555961956515948) (lf 7449862223) (lf 7449862223)) (lf 1153058409375531192) (lf 6346364587667236257808))) (node (node (node (lf 1269903) (lf 9371729699350954491928) (lf 1269903) (lf 1269903)) (node (lf 11437260579666835849238) (lf 9372062982216054931510) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16711885001) (lf 84671925010446) (lf 16711885001) (lf 16711885001)) (lf 3195163)) (node (node (lf 1252030385236410391) (lf 7600815248872875294748) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228243487) (lf 1157502079175065608) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 91270471270436) (lf 1827037) (lf 1827037)) (lf 3260747)) (node (node (lf 52231030431767) (lf 7600896314765679738910) (lf 52231030431767) (lf 52231030431767)) (node (lf 99135754527527676485877828) (lf 11140382753) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 69826438094895) (lf 3416479)) (node (node (lf 8560118009301034107016) (lf 9372080988917983051816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8781650092566125265038) (lf 7231763262812585050120) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1153060608667254972) (lf 8043618164838932889616))) (node (node (node (lf 13758734477) (lf 7600896311467144855576) (lf 13758734477) (lf 13758734477)) (node (lf 8120639529) (lf 9372080998813587701818) (lf 8120639529) (lf 8120639529)) (node (lf 6241869909) (lf 1044913185855520782) (lf 6241869909) (lf 6241869909)) (lf 3260711)) (node (node (lf 84628054252200188107210760) (lf 7379535384781250838556) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516145) (lf 17248124940) (lf 516145) (lf 516145)) (node (lf 23757406242) (lf 1071946879455838244) (lf 23757406242) (lf 23757406242)) (lf 3359067)) (node (node (lf 270365) (lf 8043744273325080887326) (lf 270365) (lf 270365)) (node (lf 8560262142083443769480) (lf 17248878696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 111225898279994892218925104) (lf 1144000075715076124)) (node (node (lf 61026049777679) (lf 9371756733043346669614) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399313) (lf 9127477256) (lf 14027399313) (lf 14027399313)) (lf 1056889) (lf 6198817661073102192664))) (node (node (node (lf 13892968591) (lf 8043708241229526974488) (lf 13892968591) (lf 13892968591)) (node (lf 12685107355) (lf 9371900864724097204300) (lf 12685107355) (lf 12685107355)) (node (lf 14832803997) (lf 10067001366) (lf 14832803997) (lf 14832803997)) (lf 3424565)) (node (node (lf 102815008792731) (lf 8043735265026314502172) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105529) (lf 1157554856136638478) (lf 2105529) (lf 2105529)) (node (lf 1117024664621220008) (lf 13154287684) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3211625)) (node (node (lf 12080971941) (lf 7600869298665473605672) (lf 12080971941) (lf 12080971941)) (node (lf 7315628109) (lf 1062958374515998790) (lf 7315628109) (lf 7315628109)) (lf 1684412239320891446) (lf 1135019264605519907)) (node (node (lf 7583703085) (lf 9371873826633658515502) (lf 7583703085) (lf 7583703085)) (node (lf 48934106587159) (lf 6051207673089068548108) (lf 48934106587159) (lf 48934106587159)) (lf 3326211) (lf 6346436649659320827928))))) (node (node (node (node (node (lf 872488965) (lf 7379454317788934766616) (lf 872488965) (lf 872488965)) (node (lf 11879702697) (lf 9372026949020989390894) (lf 11879702697) (lf 11879702697)) (node (lf 65427317907479) (lf 7231862344203410636812) (lf 65427317907479) (lf 65427317907479)) (lf 3514795)) (node (node (lf 44531361898509) (lf 7896161310237346398232) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094124077) (lf 8855419053356566134862) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 10067296278) (lf 6376087639) (lf 6376087639)) (lf 3391803)) (node (node (lf 12550660251) (lf 9371927859933582409756) (lf 12550660251) (lf 12550660251)) (node (lf 1613893) (lf 141296774627342) (lf 1613893) (lf 1613893)) (node (lf 8255299691) (lf 129755660517446) (lf 8255299691) (lf 8255299691)) (lf 3244399)) (node (node (lf 1324087979945549858) (lf 7600878305864728363048) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 114912724033677) (lf 141300532723782) (lf 114912724033677) (lf 114912724033677)) (lf 66528440393785) (lf 1117010363385823267))) (node (node (node (lf 92919001391241) (lf 6715398552731947221016) (lf 92919001391241) (lf 92919001391241)) (node (lf 11363716799950966136868) (lf 7896107283534492270646) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973385241) (lf 9396240396) (lf 5973385241) (lf 5973385241)) (lf 3522833)) (node (node (lf 12080873624) (lf 7600770212876601507868) (lf 12080873624) (lf 12080873624)) (node (lf 12684992669) (lf 9298276037806919712880) (lf 12684992669) (lf 12684992669)) (node (lf 14966972575) (lf 10335436826) (lf 14966972575) (lf 14966972575)) (lf 3260743)) (node (node (lf 14832607389) (lf 8043555122140730982430) (lf 14832607389) (lf 14832607389)) (node (lf 179226167328839) (lf 141297579884570) (lf 179226167328839) (lf 179226167328839)) (node (lf 138554573168812) (lf 15972909166) (lf 138554573168812) (lf 138554573168812)) (lf 3408249)) (node (node (lf 128104984289447) (lf 9298059825442386935848) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929432590) (lf 141303217045614) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69827243499579) (lf 7895909104260166680592))) (node (node (node (lf 42333143965709) (lf 6863008534118911098904) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819292311) (lf 9150485882748046737466) (lf 12819292311) (lf 12819292311)) (node (lf 8255135827) (lf 9530130446) (lf 8255135827) (lf 8255135827)) (lf 3440925)) (node (node (lf 118208171548823) (lf 8043555121041219354652) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325087) (lf 1157552656710696968) (lf 12819325087) (lf 12819325087)) (node (lf 1810649) (lf 129753378816036) (lf 1810649) (lf 1810649)) (lf 3490125)) (node (node (lf 122606218076311) (lf 9371783745845017919518) (lf 122606218076311) (lf 122606218076311)) (node (lf 128106595147973) (lf 141298384912422) (lf 128106595147973) (lf 128106595147973)) (lf 140203773255855) (lf 3359103)) (node (node (lf 90673421238059478307602444) (lf 7822320301741961707564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965261) (lf 639585922064695304) (lf 7583965261) (lf 7583965261)) (lf 115457138711704186634747998) (lf 9372080975723843518480))) (node (node (node (lf 918828892453732493) (lf 7822320290746845429784) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622839) (lf 8855365006862502707272) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 78073513820174) (lf 8389369941) (lf 8389369941)) (lf 3506473)) (node (node (lf 14563877001) (lf 9150422815860589019164) (lf 14563877001) (lf 14563877001)) (node (lf 96718788214909369626001440) (lf 1157552656979132428) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66527500509225) (lf 127554489745446) (lf 66527500509225) (lf 66527500509225)) (lf 3473761)) (node (node (lf 1319065) (lf 9298239963929923944478) (lf 1319065) (lf 1319065)) (node (lf 1486246157188972620) (lf 1319034) (lf 1486246157188972620) (lf 1486246157188972620)) (lf 68727597867093) (lf 819754091852234787)) (node (node (lf 131403384938639) (lf 7527172397661583638574) (lf 131403384938639) (lf 131403384938639)) (node (lf 185823505596499) (lf 9127804936) (lf 185823505596499) (lf 185823505596499)) (lf 2105585) (lf 6862900447727854010392)))) (node (node (node (node (lf 4630618117) (lf 7895963151853741735960) (lf 4630618117) (lf 4630618117)) (node (lf 11879686289) (lf 9371765743541136310324) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 738667312487628812) (lf 122609976533143) (lf 122609976533143)) (lf 3293449)) (node (node (lf 82209907429036952849072140) (lf 9371927857734559154200) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074909) (lf 9372062995410194464846) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 1071939182874443798) (lf 8523604055) (lf 8523604055)) (lf 3408193)) (node (node (lf 1286173) (lf 6420223629252828135454) (lf 1286173) (lf 1286173)) (node (lf 1459208065542299652) (lf 141297311449110) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 68727060930667) (lf 15570108498) (lf 68727060930667) (lf 68727060930667)) (lf 3441009)) (node (node (lf 12215238823) (lf 9150404808059149271080) (lf 12215238823) (lf 12215238823)) (node (lf 1062970472298815684) (lf 17247977554) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 113643749955258445950812216) (lf 1135026961187029027))) (node (node (node (lf 92369178460297) (lf 7600842268271616311320) (lf 92369178460297) (lf 92369178460297)) (node (lf 1482917) (lf 9371864823832450269238) (lf 1482917) (lf 1482917)) (node (lf 14564384981) (lf 76974002192396) (lf 14564384981) (lf 14564384981)) (lf 3293463)) (node (node (lf 14228553884) (lf 8855148809891132719132) (lf 14228553884) (lf 14228553884)) (node (lf 4228341815) (lf 88520082333708) (lf 4228341815) (lf 4228341815)) (node (lf 778329) (lf 10335764506) (lf 778329) (lf 778329)) (lf 3424585)) (node (node (lf 34636696870935) (lf 7379508364282998194206) (lf 34636696870935) (lf 34636696870935)) (node (lf 14362935495) (lf 11007172644) (lf 14362935495) (lf 14362935495)) (node (lf 1957999) (lf 891820486546735172) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 128104984289445) (lf 8855364989270316662824) (lf 128104984289445) (lf 128104984289445)) (node (lf 122609439662223) (lf 17247977590) (lf 122609439662223) (lf 122609439662223)) (lf 68727329366109) (lf 6862900443329807499280))) (node (node (node (lf 9887797121270329483268) (lf 7822239225953552613400) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1515577) (lf 8855364999165921312826) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 9530408974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408159)) (node (node (lf 117658348617879) (lf 8043564128240474112028) (lf 117658348617879) (lf 117658348617879)) (node (lf 17114325175) (lf 88519813840904) (lf 17114325175) (lf 17114325175)) (node (lf 1777873) (lf 11006853156) (lf 1777873) (lf 1777873)) (lf 3227987)) (node (node (lf 7010483411371519295630) (lf 8043681222930297585694) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128107132035269) (lf 91270270631974) (lf 128107132035269) (lf 128107132035269)) (lf 1144046262788145326) (lf 3506559)) (node (node (lf 130304812884133) (lf 8043699245025388494892) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965201) (lf 90169080578056) (lf 7583965201) (lf 7583965201)) (lf 140203773386943) (lf 6420169582758764707864))) (node (node (node (lf 43433863553039) (lf 9150485864056349065240) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416524441) (lf 9150548940839411433544) (lf 12416524441) (lf 12416524441)) (node (lf 8389369885) (lf 738672807764066326) (lf 8389369885) (lf 8389369885)) (lf 3440941)) (node (node (lf 50029859676187) (lf 8043681221830785957916) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564833) (lf 141296640409612) (lf 1564833) (lf 1564833)) (node (lf 136905372803241) (lf 11141038118) (lf 136905372803241) (lf 136905372803241)) (lf 3162467)) (node (node (lf 1351717) (lf 7600833269868454576168) (lf 1351717) (lf 1351717)) (node (lf 181426532859982) (lf 1157554859760517188) (lf 181426532859982) (lf 181426532859982)) (lf 1675407239156768820) (lf 1116992771199516707)) (node (node (lf 1071953480082833550) (lf 8043681231726390607918) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308438262711230546) (lf 74774978936840) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3219847) (lf 7822131139562495524888)))) (node (node (node (node (lf 22541129293829) (lf 9297915701458217795608) (lf 22541129293829) (lf 22541129293829)) (node (lf 12550856885) (lf 8043681235024925491252) (lf 12550856885) (lf 12550856885)) (node (lf 118761685827734) (lf 7231871351402665394188) (lf 118761685827734) (lf 118761685827734)) (lf 3293453)) (node (node (lf 114908697059465) (lf 9372080980121890029592) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107741) (lf 9298239994716249522262) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 7231862351899992031258) (lf 8523603999) (lf 8523603999)) (lf 3522881)) (node (node (lf 10478164998020239958042) (lf 7379454321087469649950) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 13691846853) (lf 10805788698) (lf 13691846853) (lf 13691846853)) (node (lf 68726792233005) (lf 966738) (lf 68726792233005) (lf 68726792233005)) (lf 3539313)) (node (node (lf 57727112241161) (lf 7822257249148155150376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 141302814392424) (lf 1695823) (lf 1695823)) (lf 140754200363192) (lf 1144052852273938467))) (node (node (node (lf 900812294652559497) (lf 8855220865286147522584) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424767508503) (lf 9371927874227233570870) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564368585) (lf 8707538820807587446798) (lf 14564368585) (lf 14564368585)) (lf 3473689)) (node (node (lf 47830836387863) (lf 6420223628153316507676) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 141302814277665) (lf 4228309039) (lf 4228309039)) (node (lf 729169) (lf 891797394118197274) (lf 729169) (lf 729169)) (lf 3162443)) (node (node (lf 52231030431771) (lf 9371765731446508404766) (lf 52231030431771) (lf 52231030431771)) (node (lf 40136939708425) (lf 1157532867380150308) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574767) (lf 108859839103046) (lf 69826572574767) (lf 69826572574767)) (lf 3244411)) (node (node (lf 6789194545579406164104) (lf 9150548923247225389096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 999913480378695822) (lf 630578722809937928) (lf 999913480378695822) (lf 999913480378695822)) (lf 114852675792886373586534460) (lf 7895981161854204739600))) (node (node (node (lf 13758505101) (lf 9297978751853001097240) (lf 13758505101) (lf 13758505101)) (node (lf 3825639449) (lf 9298140900131284402234) (lf 3825639449) (lf 3825639449)) (node (lf 14765744282) (lf 8560172033800502018062) (lf 14765744282) (lf 14765744282)) (lf 3309861)) (node (node (lf 48929945346057) (lf 7379517370382741323804) (lf 48929945346057) (lf 48929945346057)) (node (lf 9371806279240076607646) (lf 738678858970333196) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1712289) (lf 891802894092255268) (lf 1712289) (lf 1712289)) (lf 3391829)) (node (node (lf 8191210140627843072142) (lf 9371864810638310735902) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595131529) (lf 17248600134) (lf 128106595131529) (lf 128106595131529)) (lf 111225898279995991999184944) (lf 1116976278524944408)) (node (node (lf 1062952877965025420) (lf 9372026947921477763116) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027432137) (lf 91268592222216) (lf 14027432137) (lf 14027432137)) (lf 2105473) (lf 7526974227183351070744))) (node (node (node (lf 11745239183) (lf 9371864807339775852568) (lf 11745239183) (lf 11745239183)) (node (lf 67624193450011) (lf 9372062992111659581512) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853149) (lf 91269531746326) (lf 14832853149) (lf 14832853149)) (lf 3506479)) (node (node (lf 1270064574955225115) (lf 8043699236229295472668) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 2105533) (lf 1157532865903755278) (lf 2105533) (lf 2105533)) (node (lf 136355549880488) (lf 127556503011396) (lf 136355549880488) (lf 136355549880488)) (lf 3309923)) (node (node (lf 98967590600869) (lf 9371729708147047514152) (lf 98967590600869) (lf 98967590600869)) (node (lf 6241755205) (lf 141300398506052) (lf 6241755205) (lf 6241755205)) (lf 69826975031351) (lf 1144016568389681187)) (node (node (lf 3288719401) (lf 8855364992568851546158) (lf 3288719401) (lf 3288719401)) (node (lf 14832804037) (lf 639588118403596300) (lf 14832804037) (lf 14832804037)) (lf 3285391) (lf 9150296712871999160344)))) (node (node (node (node (lf 40134926016521) (lf 7527046284777389129752) (lf 40134926016521) (lf 40134926016521)) (node (lf 12483739828) (lf 9372080995515052818484) (lf 12483739828) (lf 12483739828)) (node (lf 5973401685) (lf 127552744914956) (lf 5973401685) (lf 5973401685)) (lf 3408145)) (node (node (lf 12147990681) (lf 6715326497336932417564) (lf 12147990681) (lf 12147990681)) (node (lf 16980091067) (lf 9372026973210245202010) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 738675009471676442) (lf 14967038159) (lf 14967038159)) (lf 3293509)) (node (node (lf 12684861595) (lf 9150341752166807830558) (lf 12684861595) (lf 12684861595)) (node (lf 1468220762757857351) (lf 88521021472794) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 139104396091565) (lf 15570255976) (lf 139104396091565) (lf 139104396091565)) (lf 3252619)) (node (node (lf 97318121824421) (lf 7600959370658021179432) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989263) (lf 141303082811500) (lf 6375989263) (lf 6375989263)) (lf 69827377979499) (lf 7526956208386795044880))) (node (node (node (lf 10335928460) (lf 6715425574329711493144) (lf 10335928460) (lf 10335928460)) (node (lf 12416639143) (lf 9372080996614564446262) (lf 12416639143) (lf 12416639143)) (node (lf 14564270233) (lf 90169483231246) (lf 14564270233) (lf 14564270233)) (lf 3244315)) (node (node (lf 1252047977422454807) (lf 8043537106642709839900) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341871) (lf 10805641224) (lf 8523341871) (lf 8523341871)) (node (lf 1827033) (lf 107763145932836) (lf 1827033) (lf 1827033)) (lf 3293515)) (node (node (lf 86441664369572614550798358) (lf 8043618172535514284062) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 99135754527527676485877768) (lf 11141390374) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13503521126143666798638) (lf 3441021)) (node (node (lf 1417261) (lf 9371765739143089799212) (lf 1417261) (lf 1417261)) (node (lf 1071978770998018190) (lf 639585919380340744) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2089087) (lf 7600977371862391160848))) (node (node (node (lf 95118293082253) (lf 7896044216647034552344) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639513) (lf 8855355999663247949896) (lf 8120639513) (lf 8120639513)) (node (lf 6241869901) (lf 1062927584633438222) (lf 6241869901) (lf 6241869901)) (lf 3309863)) (node (node (lf 10330573028833030774792) (lf 7527109337371195686940) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 499761) (lf 882794047046451212) (lf 499761) (lf 499761)) (node (lf 1908841) (lf 90168141725732) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 270361) (lf 8855419026968287068190) (lf 270361) (lf 270361)) (node (lf 8560262142083443753096) (lf 17248911468) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192107241) (lf 819741997224189982)) (node (node (lf 91277957943850287122137102) (lf 7600896323561772761134) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 50033618231379) (lf 127552476479496) (lf 50033618231379) (lf 50033618231379)) (lf 1056881) (lf 6346391613663047041048))) (node (node (node (lf 927837191354318991) (lf 8855364980474223640600) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819325083) (lf 9372026965513663807564) (lf 12819325083) (lf 12819325083)) (node (lf 16980353229) (lf 127553416003606) (lf 16980353229) (lf 16980353229)) (lf 3506485)) (node (node (lf 120407194837147) (lf 8043744272225569259548) (lf 120407194837147) (lf 120407194837147)) (node (lf 1450145) (lf 1157555955648282638) (lf 1450145) (lf 1450145)) (node (lf 1117024664621220008) (lf 13154304068) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3309929)) (node (node (lf 12081004709) (lf 7822230227550390878248) (lf 12081004709) (lf 12081004709)) (node (lf 7315496973) (lf 1157554859894734918) (lf 7315496973) (lf 7315496973)) (lf 1684415537855774774) (lf 1080977167783411747)) (node (node (lf 3288670225) (lf 9371900848231422787630) (lf 3288670225) (lf 3288670225)) (node (lf 52232641470487) (lf 82472767504396) (lf 52232641470487) (lf 52232641470487)) (lf 3350935) (lf 6420223625954293252120))))) (node (node (node (node (node (lf 2483101701) (lf 7527028270378879615000) (lf 2483101701) (lf 2483101701)) (node (lf 11879702673) (lf 9372062977818008420398) (lf 11879702673) (lf 11879702673)) (node (lf 65426780905495) (lf 7305649320498383061004) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 26939175854089) (lf 8043744270026546003992) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124061) (lf 9150666037728258162766) (lf 4094124061) (lf 4094124061)) (node (lf 6376087631) (lf 10067329046) (lf 6376087631) (lf 6376087631)) (lf 3506491)) (node (node (lf 14698143899) (lf 9372026939125384740892) (lf 14698143899) (lf 14698143899)) (node (lf 46734412161093) (lf 10805755926) (lf 46734412161093) (lf 46734412161093)) (node (lf 909419) (lf 13288505414) (lf 909419) (lf 909419)) (lf 3285391)) (node (node (lf 100617059377319) (lf 7822239234749645635624) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629957) (lf 141302814277714) (lf 130306960629957) (lf 130306960629957)) (lf 66528306077785) (lf 1135024762163740707))) (node (node (node (lf 110511187435657) (lf 6862972505321892069400) (lf 110511187435657) (lf 110511187435657)) (node (lf 11363716799950966136868) (lf 8043681236124437119030) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8120901705) (lf 882782500697964556) (lf 8120901705) (lf 8120901705)) (lf 3211543)) (node (node (lf 14228357272) (lf 7822131141761518780444) (lf 14228357272) (lf 14228357272)) (node (lf 16980091053) (lf 9372063014101892137072) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 127553684439066) (lf 17114587295) (lf 17114587295)) (lf 3293511)) (node (node (lf 8117414157133615939724) (lf 6862972508620426952734) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118211393167559) (lf 141297579900954) (lf 118211393167559) (lf 118211393167559)) (node (lf 131957301805228) (lf 966772) (lf 131957301805228) (lf 131957301805228)) (lf 3424633)) (node (node (lf 128105521160359) (lf 9371846801737359360040) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405666967751) (lf 130852689231982) (lf 131405666967751) (lf 131405666967751)) (lf 13946297033705294348346) (lf 8043483056850111528976))) (node (node (node (lf 42334217707533) (lf 7379517368183718068248) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282290327) (lf 9298059835337991585850) (lf 12282290327) (lf 12282290327)) (node (lf 6107586587) (lf 127552879132686) (lf 6107586587) (lf 6107586587)) (lf 3473693)) (node (node (lf 118209782161559) (lf 9297933718055750565916) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325179) (lf 1157554855733985288) (lf 17114325179) (lf 17114325179)) (node (lf 1810641) (lf 130852890460196) (lf 1810641) (lf 1810641)) (lf 3359055)) (node (node (lf 122608365592731) (lf 7527172388865490616350) (lf 122608365592731) (lf 122608365592731)) (node (lf 110514274869385) (lf 1157552658723962918) (lf 110514274869385) (lf 110514274869385)) (lf 139654084813006) (lf 3383707)) (node (node (lf 97318390243469) (lf 7896107278036934131756) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448785) (lf 6051207670890045292552) (lf 5436448785) (lf 5436448785)) (lf 115457138711704186634616894) (lf 5829873772398985314328))) (node (node (node (lf 1171471) (lf 7896107267041817853976) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 9150512912042392404040) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 84672461881366) (lf 6241820701) (lf 6241820701)) (lf 3522857)) (node (node (lf 7969822190145161576584) (lf 9297996768450533867548) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564861) (lf 1157554856002420748) (lf 1564861) (lf 1564861)) (node (lf 1621357445551554600) (lf 129753513033766) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3490145)) (node (node (lf 1319057) (lf 9372026940224896368670) (lf 1319057) (lf 1319057)) (node (lf 181425459019852) (lf 2105466) (lf 181425459019852) (lf 181425459019852)) (lf 68727597867061) (lf 981883680853491747)) (node (node (lf 131404458745999) (lf 7600959373956556062766) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 882780301674709000) (lf 1744981) (lf 1744981)) (lf 3162371) (lf 7379409281792660979736)))) (node (node (node (node (lf 4630814725) (lf 8043537104443686584344) (lf 4630814725) (lf 4630814725)) (node (lf 16174686381) (lf 7527172400960118521908) (lf 16174686381) (lf 16174686381)) (node (lf 122060287959238) (lf 738667312621846540) (lf 122060287959238) (lf 122060287959238)) (lf 3326217)) (node (node (lf 82209907429036952849072136) (lf 9298239960631389061144) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107765) (lf 9372081009808703979598) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 82471560314902) (lf 6376054815) (lf 6376054815)) (lf 3440961)) (node (node (lf 51129237069837) (lf 6641584558137745408030) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463588810756) (lf 141297311465494) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 68727060930637) (lf 15838576722) (lf 68727060930637) (lf 68727060930637)) (lf 3457393)) (node (node (lf 1384489) (lf 9371765736944066543656) (lf 1384489) (lf 1384489)) (node (lf 990906280989720716) (lf 1157554862176436328) (lf 990906280989720716) (lf 990906280989720716)) (lf 113643749955258445145505848) (lf 1135039055815114787))) (node (node (node (lf 109961364504713) (lf 7822203197156533583896) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416622757) (lf 9371873831031705026614) (lf 12416622757) (lf 12416622757)) (node (lf 14564384969) (lf 82472901722126) (lf 14564384969) (lf 14564384969)) (lf 3375385)) (node (node (lf 116560313417880) (lf 9150296715071022415900) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341807) (lf 88520216551438) (lf 4228341807) (lf 4228341807)) (node (lf 778321) (lf 882790194863439898) (lf 778321) (lf 778321)) (lf 3457353)) (node (node (lf 52228882915351) (lf 8043591150937750011934) (lf 52228882915351) (lf 52228882915351)) (node (lf 14362984647) (lf 11006910500) (lf 14362984647) (lf 14362984647)) (node (lf 69826572574827) (lf 107760327475268) (lf 69826572574827) (lf 69826572574827)) (lf 3539321)) (node (node (lf 101716168319113) (lf 9150512894450206359592) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532684431) (lf 5239505895649074839560) (lf 131405532684431) (lf 131405532684431)) (lf 68727329366077) (lf 7526983229984559317008))) (node (node (node (lf 9887797121271134789636) (lf 7896026202248525037592) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3825655861) (lf 8043744288718243676218) (lf 3825655861) (lf 3825655861)) (node (lf 14899970267) (lf 9530425358) (lf 14899970267) (lf 14899970267)) (lf 3490079)) (node (node (lf 117659959230615) (lf 6862999529118679597084) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819226783) (lf 725157614727577612) (lf 12819226783) (lf 12819226783)) (node (lf 2105561) (lf 882795694837497892) (lf 2105561) (lf 2105561)) (lf 3277139)) (node (node (lf 8191075032088930599054) (lf 9150485867354883948574) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455598217) (lf 141298385240102) (lf 114912455598217) (lf 114912455598217)) (lf 139654017433774) (lf 3539327)) (node (node (lf 130303739076749) (lf 9371864818334892130348) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 8560027915313891016712) (lf 14027448525) (lf 14027448525)) (lf 140754603065566) (lf 6715317487938654404632))) (node (node (node (lf 1215997190170869775) (lf 9298059816646293913624) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622825) (lf 9150566955237920948296) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 8560027923010472411158) (lf 14832853205) (lf 14832853205)) (lf 3457325)) (node (node (lf 50031738724379) (lf 9150485866255372320796) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105535) (lf 1157507577135939598) (lf 2105535) (lf 2105535)) (node (lf 132506789159081) (lf 11141070886) (lf 132506789159081) (lf 132506789159081)) (lf 3195235)) (node (node (lf 10773096719422698307588) (lf 6641611585233067819048) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1679437) (lf 141300398456900) (lf 1679437) (lf 1679437)) (lf 69827109511255) (lf 1144014369366392867)) (node (node (lf 1071961176731410574) (lf 9150485876150976970798) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262509879364) (lf 5534662810227242549260) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3227907) (lf 7895918115857467949080)))) (node (node (node (node (lf 40133315338245) (lf 9371702677753190219800) (lf 40133315338245) (lf 40133315338245)) (node (lf 1499317) (lf 9371864822732938641460) (lf 1499317) (lf 1499317)) (node (lf 999917878962077846) (lf 107761535320076) (lf 999917878962077846) (lf 999917878962077846)) (lf 3211535)) (node (node (lf 7674638256168252850316) (lf 6198817663272125448220) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107381) (lf 9372026971011221946454) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 7305649328194964455450) (lf 14967070935) (lf 14967070935)) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 7527028273677414498334) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14228717765) (lf 17248239642) (lf 14228717765) (lf 14228717765)) (node (lf 13429788193594314408012) (lf 999506) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178869)) (node (node (lf 57727112224777) (lf 7896044225443127574568) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731143) (lf 127554154348648) (lf 7449731143) (lf 7449731143)) (lf 140754200232120) (lf 5756068777307456864272))) (node (node (node (lf 1171597) (lf 9150368770466037219352) (lf 1171597) (lf 1171597)) (node (lf 65425170161687) (lf 9298239977124063477814) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885013) (lf 675618017215954958) (lf 16711885013) (lf 16711885013)) (lf 3490073)) (node (node (lf 47832447000599) (lf 6862945485923151052828) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 141303082745889) (lf 4228309023) (lf 4228309023)) (node (lf 1056849) (lf 891797396802551834) (lf 1056849) (lf 1056849)) (lf 3195211)) (node (node (lf 34636696838159) (lf 7379535385880762466334) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259986953) (lf 1157533966891794468) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856700463) (lf 108859839381574) (lf 62129856700463) (lf 62129856700463)) (lf 3277179)) (node (node (lf 8560118009301034123428) (lf 9372026945722454507560) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071971074416623758) (lf 5534662808028219293704) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 140754468700348) (lf 9371720687753653223440))) (node (node (node (lf 11611119757) (lf 9371765728147973521432) (lf 11611119757) (lf 11611119757)) (node (lf 8120639541) (lf 9371927876426256826426) (lf 8120639541) (lf 8120639541)) (node (lf 14899962010) (lf 8781532962685419290638) (lf 14899962010) (lf 14899962010)) (lf 3326245)) (node (node (lf 10330428900450345598984) (lf 8043600157037493141532) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516157) (lf 1157515273583230988) (lf 516157) (lf 516157)) (node (lf 9445732885817342951584) (lf 891802894360690724) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424597)) (node (node (lf 1318945) (lf 8043708244528061857822) (lf 1318945) (lf 1318945)) (node (lf 8560262142083443769540) (lf 1318994) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 111225898279995991998988336) (lf 1143997876691820568)) (node (node (lf 8707709976289488437388) (lf 9372080991117006307372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432081) (lf 107761266884616) (lf 14027432081) (lf 14027432081)) (lf 1056895) (lf 7600761203478323494936))) (node (node (node (lf 11745353871) (lf 7822347312344609701912) (lf 11745353871) (lf 11745353871)) (node (lf 1414164371881811994) (lf 9372081006510169096264) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14832804045) (lf 107762206408726) (lf 14832804045) (lf 14832804045)) (lf 3375413)) (node (node (lf 1270064576834289691) (lf 9371864809538799108124) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1515697) (lf 1157533965415399438) (lf 1515697) (lf 1515697)) (node (lf 131957033337000) (lf 129755526299716) (lf 131957033337000) (lf 131957033337000)) (lf 3342691)) (node (node (lf 98967590600869) (lf 6715425583125804515368) (lf 98967590600869) (lf 98967590600869)) (node (lf 7315497029) (lf 108862456348742) (lf 7315497029) (lf 7315497029)) (lf 1684415537923154006) (lf 1117002666804314147)) (node (node (lf 3288719377) (lf 9150512897748741242926) (lf 3288719377) (lf 3288719377)) (node (lf 120960776315076) (lf 639588120819515404) (lf 120960776315076) (lf 120960776315076)) (lf 3293443) (lf 9297870665461944008728)))) (node (node (node (node (lf 40134926082057) (lf 7600833261072361553944) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 7379535399074901999670) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 130851279847436) (lf 8120901719) (lf 8120901719)) (lf 3440913)) (node (node (lf 14295474329) (lf 6862900449926877265948) (lf 14295474329) (lf 14295474329)) (node (lf 12685058221) (lf 9298276025712291807322) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 91269800181786) (lf 17114587351) (lf 17114587351)) (lf 3342661)) (node (node (lf 14832345243) (lf 6862963501421172195358) (lf 14832345243) (lf 14832345243)) (node (lf 1468220762757857351) (lf 141297579606042) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 132507057627309) (lf 15838642284) (lf 132507057627309) (lf 132507057627309)) (lf 3277175)) (node (node (lf 101716168335525) (lf 7822320299542938452008) (lf 101716168335525) (lf 101716168335525)) (node (lf 7449731087) (lf 141303082827884) (lf 7449731087) (lf 7449731087)) (lf 69827377979483) (lf 5829873768000938803216))) (node (node (node (lf 1155085) (lf 7379508360984463310872) (lf 1155085) (lf 1155085)) (node (lf 12416639127) (lf 7822320309438543102010) (lf 12416639127) (lf 12416639127)) (node (lf 16711884953) (lf 91268994875406) (lf 16711884953) (lf 16711884953)) (lf 3277083)) (node (node (lf 1252047979033067543) (lf 6862963500321660567580) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341855) (lf 17248092168) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 108862657576996) (lf 1827025) (lf 1827025)) (lf 3342667)) (node (node (lf 86441664369572614550798350) (lf 8855274911780210950174) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 99135754527527676485861384) (lf 11141128230) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 140203907735759) (lf 3473789)) (node (node (lf 59926403915789) (lf 7527109346167288709164) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 8559928836122088685576) (lf 7583965263) (lf 7583965263)) (lf 69827243729007) (lf 7896125277042280857616))) (node (node (node (lf 112710479126669) (lf 8043618169236979400728) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639157) (lf 9150503904843137646664) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 1071934784022396942) (lf 8389369947) (lf 8389369947)) (lf 3326247)) (node (node (lf 10268893321) (lf 7600896313666168111132) (lf 10268893321) (lf 10268893321)) (node (lf 1056829) (lf 1157532865769537548) (lf 1056829) (lf 1056829)) (node (lf 66528037642313) (lf 107763280150566) (lf 66528037642313) (lf 66528037642313)) (lf 3375457)) (node (node (lf 270353) (lf 9150566932148176764958) (lf 270353) (lf 270353)) (node (lf 7181295693) (lf 17248927854) (lf 7181295693) (lf 7181295693)) (lf 9445818464107209818288) (lf 1116979577059827742)) (node (node (lf 131403519221927) (lf 8043618181331607306286) (lf 131403519221927) (lf 131403519221927)) (node (lf 1522266157846528083) (lf 129751499767816) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2105599) (lf 6420178589958019465240))) (node (node (node (lf 1187857) (lf 9150512885654113337368) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 9372062994310682837068) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832738461) (lf 129752439291926) (lf 14832738461) (lf 14832738461)) (lf 3359031)) (node (node (lf 12550643867) (lf 8855419025868775440412) (lf 12550643867) (lf 12550643867)) (node (lf 2105521) (lf 141296774578190) (lf 2105521) (lf 2105521)) (node (lf 7449976939) (lf 13154336836) (lf 7449976939) (lf 7449976939)) (lf 3342697)) (node (node (lf 1368103) (lf 7896017203845363302440) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 1157555959406379078) (lf 59928551661581) (lf 59928551661581)) (lf 2039929) (lf 1144027563506122787)) (node (node (lf 7583703081) (lf 8855419035764380090414) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003847) (lf 6051225687487578062860) (lf 65426781003847) (lf 65426781003847)) (lf 3416479) (lf 6641584554839210524696))))))
set_option maxRecDepth 524288 in
private def p24704 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37662eb8da49b9704ac0098011000e0014004815f0112021c00a801701d212cc490814d0f8e372c15081630fb6028c3f68b330fba19b418182130fe637646ed87e91bbb11fc02c81269bb7118c28986c49bb3004c00a87db0f8e001c002800901462ccc3ee828504321f92336c5e10bc617943fb87f50fe611941498565084614441f881c50dae1ca43364b338542082c6d8817300c60c645994dcb8256004c0088007000a00240af8089010e005400b80e9096624840a687e10fce1f1c6e58281054a0aa409087dd0fee375c3f48dd906261fb40be856b181937660be8c049baf11a428a86c5838a0e0433886e90d89372e0af8087002604ac2598011000e00140048089002a005c0748921029a1f846e587c702c61f9c3ed80b10606082c10982050fba1fcc494828b0bba01b43f586691b9e049c22c847b08fe12043f687e90fee15ac28a81c50b6a19bc388873e9b9f058c0918dce8cd317741458005000e120c24c84a3093a1fc43fc87ef057a14d46eb80bb0c4e17b431d80f30b4a07042e48dd10cd1375e12785751bab0b946c38dd38d1637463a387449b9f0f4426b8dcd886a02aa6e5c0070baa177c2f085e30ff21fdc3fa828f0ace095c11386790bfe1a3417282b3057203cc05d863b1b931ccc3134dc78baa177c2f085e30ff21fdc3fa82bd1b870a3c12b8d998ace36e20a6c011000e0014004815f0112021c00a8013002e03a409584b3124202c40338161029a053c16582cf05a6366415584a1094a251c4a885d71b4a1f5c6e28dc30ffa01b44044dc5905201b44314dc385d6004c0038011045a06ec2788ccb1b8315c42ba888899b3111c66c4dbd80b20c626d2c283049e0b946d2822292a320ec0368882928f2094036884a8faf208c03688408f9b1f3403687d6924302c403381651ada106c25e84c5099e10e421e843f0866053c48a894b1292253c45085db013a24b42b48257166a368c2318465128e25441548303024e0aac0318921051636e611382e51b4b19e439d868c9b47176c1f886d50bfe1b8439284b9080a163259ac20b12420a2c113867b0c0219b40e044b3825603a40588013002a021c0af8067000a001c59a824d05d20bc46ce8da30fb6099c13087e10fc612cc13f8d949b470bc4174826d1b4a09fc4894d9f81ee1b3431ec71d0c792cd600880130162367c0958017000e0014004815f011200546d187e70fb62cd46dc822d021a029c65e82ef05d60b9c1fa8dbd0b6e0a543fb4b358022004c6cf810d0012001c052822d045604340538dc119792cce59a8b330605370607483f504fe11543f280ef0fe1368e0588d6d098a133c21c843d087e368c4a782e712920c5c2db89510aca33ea6dfc17b03a136f61fa83130fd211ac08c86470c061b0c1c0850b0b761fdc28787f307b213bc2b14dbb85220fd418987e908d6046432386030cde071428585150b761fda6dcc10d014936de0b98db5862e30126d9c4f10b3536c6105829f02e636be56b8ad5060536b6105829f02e607426d1c10d016235b46d1841b087210f421f84331242252c4a4894f0522119c2ed81190c8619142ff86010dc21b5c1fd83ea89670a342594dab82ca35b426783029b53046411386450e5219ea6cfc0e900ce05840a680e91b3203bc6cf4da784ce02926d2c287049a09a41368263121e2444259c2ad0966088a6d1c1651ada133c21c843d015a24546d0c29f04160c0a6cfc2ed00ce053c16784bd093612946b6883300da21ea6cec1610299366e21a83d506260d726ccc2ed00ce053c16282cf097a12946b68d9790b601b44134d95922609b43f24d938c920b9430286929b2320546c489a4967b2cf45a083029b1f08bc0cf817a9b1b02946c680ac925324a46c487de9b1b10e46b64d8b845a02926c4c165087a039a6b6c16501cd19666b686589b0b1ae436643fd852a36121fdc3fd07f612e2315c001047218aa2e5c5d70922172a6c3c5d70b9536162ec846d05ca04643468d838e76190a35dc2e50e1e1c44348463f839e05f22fac0f70c7e17d435d836c8c5702ec31585f50cb606126c0c73b0e1535fe36687358e3a1cd2363c7470d8d1c0639887008307357c0c146ef8dde136a259c6790cf617fc300868d0c8a0b9425981189afb1c1c3154d7b8bca17842ef8a8f0a6a2a22353c1db15e5197e36e86a68bdf17bc00145f9800617de2fc85f68bfb17f432f4d798cbe0c942fe86a88c2f1ccc30b4d6b873235aa6bbc16b0bca178c27984f50662063c19081830d4e1b7432e4d758bca177c2a34d7387fe35c619283e51adf1a8c6b6c7330d9535ae2818d468d731c7435c4699862217a634c85e90bcf179c00144ff89fe136a32bc5fd0cad35a66a886c88da31b7436846f38de6136a6b3c56b1acb136c1f186f38de6358e38386ce9ac30d142794d5f89b6196439986ee974b064c0c24b81974a0e5c5c04a79872e154c53c4d5d8de6136a6adc7310ca5184639886109ab3140c6aa4d459a8a1ae26abc36b00061ae438e85ee9a8f351c1b646bd8dba1af26aac36b1a8f351c35c4d539a961ada6a8c7310d31353e189838c93ff17942ef89ff140214cc1b64d4d8dde352e39986a29a930e5c5aa4d478be21bc637884da9a8b1c743784d43872e2d7a6a0c7330cb134fe0b58b409a7b13fc5ae4d3b85fe0bec0c381b69a73134c267832706ad) (ReplayFast.packedGroup 6 0x1f366de8cb08d0709e40b080b100ce18ae07c814e88e7028c08d8319184d09e60e082d3059e0b2c16282ef055603cc0b080bb002e004c00a808702be001431588050f92205c40188010ffa175c143806d022220243208643094a0f4430485ff0d061a341728253102609e421d85a50b42135c4078473102918ae0e082d3059e0b2c16282ef05d60b9c15580f302c204a405d80b1002e004c043815f00ce001436287cd094a18ac0a747cd85a60b3c16582c505de0aac3e646c58fa621c442c828702221904304868304f216942d0886910de11cc2db462b87a2004c00a8009000a004401c86c5076a0d140c68c270c5630523e6c15f128e37144a88d970f9a175c14381110c8617fc34682e504a623ac477c43b1b6523ae43f806d106d18ee31d887091830d0c1da46c5831a06e20e0c0b100ce367407c80b100ce05840aa84a70942126c26084bb090603cc05d8013002a02240af80050d8a07043e48817101e20342eb84610226190432186090bfe1b6c37083fb089a16942cf8803102a0a5c2db41c180ce02c40b0815509821b1425280f3002e004c0e088c11b8907060088007000a021c00980b1017603cc36280671b3a05840aa84c1094a12840048da102be070401c830311ab08c40dd8c05068a301c6048401073221e2460c20504560c0a0e0c2050f9a230414881110c8e180c33781c091832064036881e9127175c2ed88929177181c37546c581e6029231dc5d701fb211c41f82df10b103ce0b080bb0162005c00a80870112057c0338009000a001c00880f3049a0ba417b826904da098c1388d9d02aa126c25084a5094e18ec07e80fb013e1b1445d82df1316262425989869177265c4cc84b313291b164c0897d096625fa07ec0150176019c002800701fa19a60c581e88c77175c2ed89b88c4f180439345ed822608de25c86430e761b8207ec15f01fa08dc14681110c8a180433d8222846f22ec03688b481fb25bc036897a81e705840588d6d083612f426284cf087210f421f8433029e055415582c505960b3c169823701fa02742f685f501e6175c2ed8a7481e7189c22d80f3142636945124627942a369451345f594d6284451185db1b4917b652285db147e290452184b388b603ca11bc2ab046e26444d1898311720a1c2ed825307d7364c0884237815a0aac11b88d511e223ac47788db0ae6175c12983eb02e6230414282e503821a341f7c73b0cd50fae18b8cce846f0bac11b81110c86191432385ff0c02180c37086d70cde0fbc0b984b308ce0fac0e089c71392176c1fd44b3838227121f7c18d036908de1738287052a16dc523414d88b211d423d87f10fda03ce2428dea8177057c0448087002a004c09584b30176019c05880e905d236740a687db04de1fd400382670fc209843f185db05be03cc31d85ed0c4e02f420f87c705f60bc41268237024615a42b387ed0fee11ec2db42df855a369211bc15f0112021c00a8013025612cc05d8067016203a41748d9d029a1f6c13387e10f8e0be4178828b051e1f743fb84811bc10536178824d01d20024003826904da098c13888971222243c48e809f123215a4211812305160a0c48580f305aa18ec48b85ed08c6189c6d180bc8247176c11386790bfe1a3439282e5046e163205dc0bb1b960bbc17582e70256004c0088007000a00240af8089010e005400b80e9096624840a687c702c61f9c3ed80a30fda0fbc3ee85f50fd20b7c14981230fee120409342df88c6376c3f983d909de158c28586c4824717d40088007000a0024009801702be0224043801501d204ac2598921029a1f1c3ed8dcb05ce02ec1f7812301461fb43f484630fba02c416f82850fca03cc16382c30c761fe449485ed00da189c3f580bd091a37ac3f8849908a517d609580130022001c002800902be02240438015002e03a42598921029a1f1c6e582e702c637721f7c0a301d205cc16a831900ae301216ac16308fe018c09340bb8022001c002800902be022404380150026005c074812b096624840a687e70162372c3f08ddf125201b43f582ef05d60b9c3e381630fb602ec3ee828b05aa1fcc3348dcf024e11ec23f87ed1bb61fa216ac4ef02fa06ea05dcdcb05ce04ac0098011000e0014004815f0112021c00a801701d212cc490814d0f8e058c6f187ed0176049c22c847508fe12043f887e90fee17d42ec856b1bca168c2d8873d0c021b5c22383ee817704ac009814d0022001c002800902be02240438015002e03a425989211bc61fb43f380b11b96377c494806d0fd60f4417787c702c6048c03187e908c617d46f282731bce1fe416a85d7046602ec31385ed0c7603d42448deb0fde10bc24e84d69bd710741ee84b907d637a637086d58e761b526f3c3d105de0aac16684a30fc6135c6d2843b0bb61fd26f2c2ab0fca03cc16082c70c761f8c3fc85ed049e175c31382e5017a1a4c20e848d0dcf181437384b89bbf0b0c6ef87e48beb118c6e582ab029a004400380050012057c0448087002a004c00b80e9025612cc49080b105be0a0c3f280f305820b1c161863b0fc61fe449485ed00da189c05e841d091a15d425c86df0c121d146c385c70a0a112c2fa4de39b960b9c09580130022001c002800902be02240438015002e03a42598921029a1f1c0b1847b1bc3015c0934ddf85560b2416887e30ff2)) (q (ReplayFast.packedGroup 6 0xd6423d847f88fe0c621f5c7e102c6371c47787f50bb61f8c16f87e504ae0f443f7841f07d61fb42b48da30966116446087f087d71fd43f187ef0ae60a6c07f847b056b058c0938c9b00ae05f2089c0b102be35b46c4809d013e106c25e84c5099a10fc219811300d204dc15a82050bea17b41f585bb049e095c51445ed8592061c12545bb87d616ec2f685db14da02e451445f585360b0c6d545ed9b4a17d41418a290ad236e22ddca1f017229021f5ca0b0172284a15ac15f13d227ac4ec89ef0ad2095c2ed8da30966118c4f689e508a2046c18b838e822702c46b68433087e027c04e8d89021a252c4a48921125a253c2b4811d04ae176c59a84b31b5625341558103126e0a0c6dc407f81e602ec00b8013002a021c0af800500fe093408982b5100a245445c826904e204dc4bc85bb13450ad6126826704da09bc41f87e70fa617b4436411380fe0bdc174824d01e602ec0098015010e057c033800502260ad43ed87c900d204dc03587fd101219bc1f5828d0ffe097c334466f87a20bec17b85d70bb6177440b881310221514320c4eb0ac10ad6126806704d2098c13882b505ee0ba4334462b85e20ba413f42b582be0ad4034813712de22d42dd8972856b225c487891d1222243414685db056a0faa2f6c1370b770a342ed83ea88df01b403587de822701fc1368da680ff03cc05d80b1002e004c00a808902be0014008846f00fe201448a88b91ada04e420d8439087e267c4d184670bb617b203fc46f01e602ec0588013002a021c044815f00fe019c0048005000e00446c487db00d204dc09c806b0ffa044c404429785860c0a089c3d1016236243e487db052e18ac05280a708e2201c23581130c8e180c36183810a1616ec60282310c8205e22ddc0a7014a1f241fa85bb05e60bd446a45bb8c821fec0bc82911bae2b5c2dd88148c83080c0ea462b97fe162e116817a852f02c46c4858b00720a5a2c5c3d10592200405c880d07f7127419383b4852f02c46c487c9014a0a5c40182870222190c32385ff0c061a34370866f016236243e480a5052e200c14383d1014e18ac02d83fb100e17542f18b2508d60b94409858b097118ae3fd8065038a0c4c23b850b07190fee1e88203053e016c4a88303100e0ed458e8ab108d60c9c1fd880c852f0a5c053822d16222c4c64a83030626080c032449b86260d62237c0f30176005c009808702be019c0028007093618ac23787e700d204dc09c806b1052218c3e980a50072190417382ef0d8919063208db1103511be44682ef05da18ac24d80f3002e004c00880a7086a245c161810b08de1f5c1e888c18932135a3ebc49b0c56029c079888d002200140048013002e230401c89170586042c2378dad086a0bbc17682eb05ce021c0af8007130206ec602834d068a25f426b8c07181201ac24b87d6930308b4460497d8f8e36ec3ee4917886a0bbc17680b111e20f4413e810b093211bc26b48f1922e20b246ac297021612644788824911b2304315849b01e6005c0098067001200140038011014e00e44468981021611bc4be80a708de081421a898915ae2b540dd8c051b5e0d3446a8995892e135a4c4c20508de08c44a8844e93030814002829715b22b6c18145638bca0f642b1488d814e00e40588067122e20b4446810b08de25f624c822d15ae2b544128c04911b029c01c843500ce04244be82fd05fe08b460283f5181220946d984a3093a085436d8c11181e11146e0888c92fb0a5c1e88951076a25f41a2822d037525f656e8adf0605254626084c3060511c61898477071d0d2624c83d105de0bb423884d707720ed41a481e30371251e2f28562922f01b4035892891e311bc23883188c770b4416182c90c7520b63f58069105923ae34682e48c57126c07980bb002e004c0af80050c560aac17382ef11d61f9c03488290d8b0b4416186c491d7126c460862b01760024002800700223004053843500fe23ac64a817300ca11dc1fb48eb85d60bbc17383f5062601940b981bb03a613bc2db85229183126c052453d8aa614f2341c0b9109518ae24d80f30176005c009808702be019c00280070d061f9c3e98069026e04e4035882910c60294320881b02e62c4c3154641840a0a4408886410c8618242ff87450d1a07a40f781870a5a151442388710bae361c11a82e48d07126c05d8009000a001c0088683014920961e888c109ad1a0e03f80a70d0608b45ff46db8fc601a441246838d061b6c58946838c561a0c03247d7880221e236dcb1b02e60c4c0324683886a0f541898c9506ba2c6411881ad060518ae0b98b111b41126e05d80b10012001400380111ada10e421e862b015a00e424d462b828e08b4056449b845a36d20e0c32d0769051e18b8c9481e702ec0588013002a0224033800501e6051c1748d9d01f20702226c5c704f3374c17241c18162019c0b082e902aa129c250849b0976120c17d82f102be369c3e48817101e20342eb84610226190432186090bfe1b6c37083fb089a167c2db8814828f03cc0b080b10026005403381c1059e09e40a387fd00da18ac404414784f205840588067028e18ae252862a85a705cc0dd414784f2070416982cf05960b1417782e701e6058405d80170026021c0af8009000e251c6e289511b2e175c16f87d70d0612ec25e84a1028e36cc6e081270146) (q (ReplayFast.packedGroup 6 0x175c2ee8817102215141048640823b1ffc40283d102c602c423d84d70946127440b880d0bae02e440082c9023a0c0c101820902ea1fec408828b029a204c12b856f083e18620a6c14d023630142cd8c09068a1004603414d992a32642cd8401068a325a08ec80505020a9415481750ff636446eb88070626047464a414782c602c40af80671ada362404e809f083612f426684cf087e10cc48a8979133e268c4d0806900d615a412b80b912e226746d1898308ca0b244d2811f85520c0c1dc81df0495044e03f816301e602ec00b8013002a021c044815f00ce002400280070022044c0a687e700d204dc09c806b1052218c102834905421074181811f05a20b0c164841b10e2216442380b910ce10b4218886510da15c43ef8869020210b40a3441d8baa17842f1886f10da028c3848864823f0a84102816306060b0c16488470172219c24e885902c6028c4328147023e135c1e983cf10d6218420e881b023636da20ec2851bb5051e1168146869308140b1883f0c760d2418185d50bc2178c4378dc310d90d2631d820505360aa443785d90bda03f20a6c011000e00140048089010e0054009801701e601fc0898163017602c40af8067029a0a842268137027201ac20e841b097a1314267842f087610d42f882050d060c0c16882c305921824334884f111621746e087df110e0d24239466985a20b244498205017218a442b8853069215bc239c47308a117c6034815f106220dc41785db096619b4419441d80d604e409b80b102be019c20e85f10baa17842f180a30cd21f4c43f888110ee1c2621187088cd319a42f185df0e8a213c4458dc110551d162f185df099202e442b88530ade209c3e64609909a02e444245f1840a0a840b180b106060b4416182c91b66224c3eb87d31106216c425887f0ae2094c051887708461f7c43d8475092e135c1ea83d910e621f423184b90dbe1b8437186090bfe18043a286c10e4e361c2f883808faf0a840b1820506060b4416182c91b66224c34183d1052e028c314884f1112222c42e8885110e108c6e087de8c5302e442684b310a1107609c80690162057c03388f107f620c4051882f083a18a42ea85e10bc620e441b87098aca1194345c4b91bd20fc2314c3d1052e20cc25985db1b6620da226c15f00ce18a43eb86690fc61a2c3f587d30fde172c3fa8573105611343f7468b8cd21f8c10287e90baa177c2f085e30bca1fe43fb87f50fe6124415c82530ae214cc6c387450c121a2c38482e50ab20a4c26e82d30fb91fa633487e3040a0a840b1830305560b4416187f90fca124440c8db30fea15c405187ed08461fa43ef87f108ea26523efc5d708b6169425c87df0b8d20661508163040a0c0c16887f90bae19a43f187ef0aea028c3f684b30fe211d408087cd8542058c3e681268fd312442eb83d507b21fa43f984630a6612e46c387df9ba21b7a314c15f00ce23c431487d7897a1314217843b086a1fbc3fa87ed0bb612cc3f8866d82021142314c3d107f61fbc2e587f50bb6028c3f684b30fe20a5c177866d16661f72226c7f50bb60f4414b87f10966028c3f6429782c6208a0a6c011000e00140048089010e0054009801701e601fc08980bb02be019c0a68137027201ac314844d0836133c217843b086a1f5c3418669040a058c3ef884f1112221412785db0ad20b7c091885d05020a5a3efc20502c602e4429884d0bb6095c40c856909660c0c6d1885108c60d24424468390f219a4341444d840a02c43ef844d07a2172c3e9866902c6209442788890bb60b7c42e829b05860c0c2ef888b0ae220aa412c0b910a6206441285df10ae15bc415cb27104f046c575482582c60c0c16882c310ae21142b7828310a2208e23a88c09033095c2ed828105520b9442a868d0ace200e2ff87c98cf2089a226c20502c619a4425824f1006113443f85db05be216c14d83030bc21f24440480385a20b0c4418dd910b51f7e05888410fa61f5e42180b9107a19a616486688fa7127419384108c5301a40b180b102be019c478882307a218a420d84bd098a133c217843b086a20c441b882f04ae15a46d1846310561b164128059071d18a61e88069027204dc0af80670b9620dc2ed825707f620c405c86db0d8a18a42f088390f930a3c6cc462982c618a426b46c588ea11ec41984b3105d18a620f82570bb612642518833107615bc14188270bea082c1098819106a0a2c30cc2e50d161a3434786090bfe18043a2866b0e4e361c0e285f18aa6163a141c2570bb60a0a1fdc3d107f5172e2f18db2829b004400380050012022404380150026005c079807f022602ec0af80670fc205340ec82051bbe19a43f185cb089a1fd22e5c07f02c603cc009808702be001c2ed825705be172c3f280710536186418185f10bc218a43fb80bd051e159c20f81228cd308142f6c18703d1172e12b85db02c60b7c3f2829b0606177c2f085e50ff21fdc3f982b90ae20a3c29982790b9511360b185e309e20c0c0dd83eb854a05f20a6c0b102be23c44948dcd02990b5616a87e8829b058c3f08dc711de1fd42ed83d10b761fbc1f5844d029a135a226c2570bb6120c24c84a30fe21fe42b782bd0bda17d43f282838506169422645f582c60a6c16083028bdb0af412b85db0416084c3ee87f3051614d46ea45bb87a2058c24e832709ae) (ReplayFast.packedGroup 6 0x178451e85650baa164439386010c3e179451c80930a1e28b428889bd02ea134c264843d05aa0e4c1aa8b9285ab00fc03087b902be0cea049c1750bbe178c51d85e51472178451e85d5158e2e3c1a58355087a024c38686010e4e0efc16a8a310aca108c2c842d58bbe178c51d8175158e0efc5c7834b06aa179451c843d01261c34300866116da2df419883e705aa107c21588570056263c0cd800f06460c3c1fdcd510d410efe12d825d131e00ac42b42d582ea2b1c5c7834b06aa177c2f28a39087a024c38686010e4e18cc55b85e31476178451e85d50b22163c2b383fb141a036c16a409382ea177c2f28a390baa134c26484c10ab615541e283bf079a14b45168a2f0f720e4c04983ba887b07fc100898f00521ee21fdc0b102ea177c26784c1171e0d2c5be8417080e28ca1a4c1750bbe179451c85e1147a0c4c516850f158e0d545c7433b879a02420bac5df0bc628ec2f285e1099e132429181750846109c5188a2b06260fda0bac5e50bc2148c0ba850b0bbe178c51d8a3d0baa133c26484c1069215942b38a31141a0fdc05080a3060a0c4c42b88d9145605742368295067617fc3218739022a16cc0748451089628d219dc5df0bca28e41e485e3147609740ae85d5099e130431886ab0e4a036419d858f0162101c2098a32869305d428585df0bc628ec2f28a390bc228f42ea84d306020bfc1a488d902b611b414a82f70b6a0b8412d825d0e721d044c788570bfe181438586490ab604641e483cd007e28ac3dc802b01350d262f285e10a4614940ba850b0bbe178c51d8a390baa0d242c887250e4e1cb42ff86010c0a1ce4386863707f6215c0ae80dd00220ad43dc841d84020f342ad43fb8bc2177c51e85d5013e02745188a0d08ca0fb614785b48693097412b8857013a283217bc29508da16442da872505bf1cec39c42d58142215a15ac4d306020bfc030809a8543159421184650b220fb436a8724852f178c2f284f485171954112c6dd0d3905d62ef85e51472178c51d84df145613844c784dd0a16178451e85d505fe0bec292852302ea0e2c1898a310aca119414581bb02da05cc506828f04ae08942da867b0e521cf2145c5df0bc628ec2f28a3909be28ac270898f005636b405541758bbe178c51d85e1147a133c26483f702e90a0e3038638850313845ad424d89be2d6a11bc46d023105d6518856516c105365c283971751051e2f285e10a45048e00186cf0e0e17ca08fc7310c15040623a8101024d0476162810502a5044e276859a8207118424280ba81fb03f41448285118d03f645f829311cd03ce1ea849a817708dc08c407f89820ed200bc2ef0982054a00ac01700260054043808902be019c0048007002202ec079807f02c6044c12682fb023a03f43ed880500d201ac3fe88090cde0f44081880b0502106c25e84c5085e10ec40688130172200412f87ff0ad2368c23186c5100d040e1e882fb02c611ec21a84d7093a203405c880105ee0ba411e81e881fb04740af806704ce09841378103029a04dc09c806b024621b42ed811f01f9048e137826104ce0bec12680b102ea0a0c0a382970c12213c4218889084615a4091828b104209bc4448261109e0bdc17882e903d207bc0cf854503a2222c03185710632333a14bc42f0fa5051e137826104ce0bdc17882e9049a2104425887f10ee108c2b481230516051c40f428382c60fe405c8609109620f442984230ad2368c1e885db08b2118c314884909321b120bac26f04c2099c058843502ea0a0c3e9884f108622242ed82df023e2172141c26f04c2099c420884b10fe176c16f811f10b505d621a847b04de098413382fb02c602e4425883d10a60f4414b84d710a2128c42b856f0506047c422414d84de0984133815f0fc21f8c3fa85db05be047c6ca414783d2067c02b81d0823f03fc315410384c20474033846f0db620b40818069017220a41fd883082070474237882d04c21b6c137826705f60bc4126815f0fce1f843fa85db05be365408f87ed084615a4091828b0fba051c21787ef0966368c3f8846302060b520a3c3d10b760a5c3f784b30fe1047e237882d07a2098436d82fb02c611ec21a84d70b76128c3f787f90aea03fc23d826705e20ad208ec2f705e209340af826904da098c138811f027201ac0a389791306268c2ed82df1322027c4cf84230ad2048c145811d12d5051e138826304da09a417d824d087a027c0a383d1052e05340ba897f136a26c44d985db084615a422d868a829b02e44c58977130e263422d84230ad2368a0a3c2f705e209344d7897b130a26ac2ed84230ad20b7c0918993051604744b6411f84e2098c136826905ee0bc4126890f122224742ed82df013e365448c84230ad2048c145890b023b18ac08d8dbe822701fc07980bb0162005c0098015010e02240af80670012001400380110226051c3ed880500d204dc09c806b0ffa202408e811f0baa17842f18d911026028c384880a823f0534051880b050212f4262842f101a12cc336880e823b02c43ff811d0baa17842f18d911b86204a08ec7ff100a0f440b180b1029a04744058281083612f4217843b101a204c05c82570ad220046d182c908ca047c40a428190160f4414b8175101e12cc406411d900a10d408e414d8bb60534409417587a2058c24e832709ae11fc1ac414d87a2)))) (q (q (ReplayFast.packedGroup 6 0x353426d40938bc6177c53f85e514fa024c4d484e116b6178c2f284f50127024c01f816d0bbe178c53f85e11502179453e85d5046e298c21383c909be07144e78173142e159c14782570b22200c39241c583f6144414981c50ab636043354237812600fc0b685df0bc22a042f28a7d046e004401487c102be08041e680910c3a17fc335844d142e05cc4e7851105260712226c5df046e00ac43a80290f82178c53f85e11502159c23142378126177c2f18a7f0bc22a0411b85670aca285c53d81730146134c18082ff089a019211bc0930bbe134c18082ff046e11343e0434982b636a211bc1470bbe178454085e514fa08dc0b98348846f17942ef8a7d079a08040af8093007e05b42f18a7f0bc22a042ea8a17051e095c11386790cf617fc300861d0d1a191404682e508de08dc47b446f80ce177c180811b002e25540988b2488c7178c2ef8a7f0856095c2f08a81051e179453e83cd0402057c049803f02da1754260830105de089c33c85ff0c3a18c4346808d01b20b9403380b1026e05544aa4093828e0bfc17a81d50125101621580dc8127024c2ef85e514fa051c2f08a810693273c2888b9c8127177c2f18a7f0bca29f420284df14c613844d4843d0f82051c2f08a810ace159450b8a7b02e6273c0498348887b134c18082ff0052026a202c1470bc6177c53f85e11502179453e8405142e118c0b9843d139e23dc2888b9d0146159453d4463828e0bfc17a81d502f110f62ef8405142e10f40a385e11502179453e84d306020bfc0b981b3139e026c04987c088b317942f181a309e910160a385e30bbe29fc2f08a810ace2e742ef85e11502051c2f28a7d05fe0bd4202443d85ea051c17f85df0bca29f42f08a81171e101628881d5139d0e6e37684da8727136c6a28368827704ec2954349814623da15ac6430e7618c20bac6030e1d04ee17f82f503a1045e17f82f503a5024e08681bd0a22010c0328ae680bb17942f185e10bbe175451e8a391476024c51583c9084e137c08b885702ba097402e89bd03f614442ad870d0c0218cc06e813b007e177c08b8857012628ac269830105fe004400d809b0f7104ee2ef85e51472024c51583c90bc628ec26f85e1147a01744de85110baa07ec2ad870f0c061b94348870d0c0218cc38585ff0c8605d45ce8567141a045c42b825d02ba0e6c21380a301b204ec46c405d8bbe179451c85e31476024c51584df02ea178451e82ff05ea01742b38a0d069228b42878b8f03a617942f1817309f901762ef85e31476045c42b825d0bca28e40498a2b09be109c1e481750bc228f42ea84d309922e742c8850f0e5628b430186af056a0cfc02e830507250ad62ef811710ae024c515801100360ad43dc41178736177c2f28a390bc628ec0498a2b09be109c0ba85e1147a175417f82f5087a1014050809f141a236414782570b22045c39281d70bfe05b43e444058736177c2f18a3b0bc2101451e443d8736177c2f28a390bc628ec0ba85e1147a26f42888b9d080b159c202405d807e177c2f28a390bc628ec0498a2b09be109c1e485d504ba16443938601022e057430f88d900ba1ee41008090822f00fc2ef85e51472178c51d80931456137c21385e1147a175417b81170a1e1ee40308a2c880b0284506439b81260c5c2ef8a310992134c0ba85df0bc228f42f28a39012628ac1cd838d14590efe2f285e309e50e6e287830716d9024e26980930022133c1df835b09ba101418285df0bca28e41cd8a2d078a178451e850f08d2175418082ff087a00fc1c086c10bfe1c2c2ad82010f72113601b8098877f0efc21ec5df073628b4049801109a60c0417f843c880b177c1cd8a2d01260044269830105fe101421ec09b089a1ee2202c0930022133c2698359077f177c2f28a390bc228f41cd8a2d0a1e024c008817509a60c0417f8039006e005c591809915f624d43dc812b00d62c2c517832701a10e6e1cd8175173a05d42ef85e31476178451e84d3099215946a78a30822f17842ef8a3d052a11b42f28a39079a08040af85e31476175418085910e4a1c9c2ff86010c86187c3718117011a12e4074813300ce005c49a439b8bc2177c51e85e5147214444de834982ea0bfc17a805b03a9024e0ba85df0bc628ec2f28a390bc228f417f82fb01261374270898f06922b1c0dd8511137a05cc506856715910d262ef85e51472178c51d809309c2263c26e81750bc228f42ea843d077e00ac01488570f72057421583cd069228b4234850f089a00fc048861d0c3e188431185ff0c02180c30286c10c661b94389838101b612e42ab8305073628bc69c8a33080a2e7a226c5df0bca28e42f08a3d0a1e05d417f82f515ce011c0ea89bc8693177c2f28a390bc628ec04984e1131e00a43dc802b10ae0efc21e817509a613241c885df0bca28e41e685e3147610ac0ae803f0677024416ac61f0c0218cc06e413b816217842ef8a3d0baa130418082ef08da0a5425c811705ca04ec07481511269024e0ba85df0bca28e42f08a3d09a6132404985110a1e26f4516844d06760d241c9803f00c2018c3dc88d902be0804236829505aa18742ff8643023111362ef85e51472178451e850f145a14444de81750bc628ec17f82f504b6095c4c78a0d02e6016c0eb433b8bbe178c51d8a310bc228f42b28ac90bbe178c51d8a310846) (q (ReplayFast.packedGroup 6 0x192430086050cf61d0404485b502da142c0eb8226895b017405885e50bbe1324260830105de12b21f8c05d0162177c2f284c909820c0417783f1095b03a40a8866d12cd0fc62ef85e30bca2a9c21185e11552159414a846d02b6005c2ea84d30992045432286490c02181436b874107e216d4182838f022e0dfc574444382b609741a4c0dd056a045209dc06b15f5024e17a82ff03a217942f086ce80bb177c2f2801705fe0bd402e809303a22752049c13b037a024a09dc05d002e17942ef82ff05ea045c09d81d713aa11d40248ae6827701742f085e5002e04ea150c50b09a6132417f82f503aa089e1c88475022d024e2f085e5002e134c2648525072101760b6805d0bfe19e42f085df0bca2aa414a85e3154e02241168a1a8113159c12b82268107056c08c405d8bbe17940ad85e3154e18c402e88910856097406c405d80ba1a2c586405d802e177c2f284d306020bfc02e87c301be026a02ec5df0bc6179455382a1152e107c370864d0bc22aa4236815b002e175404182d904a6017406180df12ce123c25c81410112021455d40838e4a177c2f280831436178c55382a1152e107c049868d0bc22aa414a815b0baa0b94345858d0ae6017406189670562085452c40938bca177c17081fd03f226dc4ea85df0bc6179455385d50d16037c04985908543177c2f2808314361c9434685e115520a540ad80170bc62a9c2ea84d306020bfc06280c712ce017412982b705ca1a2c06f80a101362a443e1842303fa07e42c889b713aa024e26e862881071a3432686310bc2177c2f28aa9052a056c00b85e3154e1754269830105fe159c12b82a11122024c256841f084e2a5c5388b0d018a031c4b3805d056e0b940a08067012e1f0c1a485e50bbe133c17d82db03fa020c4db81410056259c0628d6c8693177c2f285e3154e024c2138a71083e2a5c25686310542224412b868d0c9a1784554829502b6005c2ea8ad1018a031c4b3805d056e0b940a081fd010e26dc0158aba8127177c2f185e5154e095c2f08aa90ace175439285910c620a8444886e1069217842ef85e51552178c5538567161a13742ef85e30bca2a9c12b85e11552159c10f829508da056c08680170baa134c26484c106020bfc17d80df01361f0c02280930c5629c425983cb037612e40b682270cf61804322873d022a16c407484430cd518ae26984cf06ba0c4c056434989ba177c2f185e5154e095c2f08aa90ace0a54236801705fe0bec568834901be05b455d81bb032e26da150c25702b610ac06c40178bc2177c2f28aa90bc62a9c01f866911220574215825d05421b142f085df0bca2aa42f18aa7002e286c2b3805700b227542958661022d0a862f285df0cd222442aa8967016a2a5c05884cf0982104a00bc0170bbe178c2f28aa70cd2224412e842b02ba00fc2f08aa9045a1b6c01b82a101ba18c431985ff0c02190c30f862b120e015c028805913aa1f0c08b81f9078e0242150c5e50bbe134c18082ff05f600440dd8099136e00643e140178bbe178c2f28aa70cd2224412e84dd00720a8400b8a90854317842ef85e51552178c55385d5099213042b282a1164a111c33540178bc6179400b84f3089a19bc1a284cf09920fda337c5df0bca134c17f8301006e02643e186db0aaa259c2f18aa70cd22244215815d007e178455485d5098219bc1da8a8b092601ac25c8aff0dc215942ff86a115211c2631a86638e22198a2f9c15d0be51b6e2f085df0bca2aa42368465120e028c54846d58e5218ca362c90708da18ac15a80d88d1f1a3c1724555860200dc2aa40178bca17842ef830105fe0bbc01b80390d8a07a400b8a0512ce01a43e1805500a61b3e08b852b08ea2d72362c5e10bbe179455484c909820bd41778037007209fc2298b0514b2168c54e407f8bca177c269807f0a990cee0ae833a8d8318cc394861e8d572a440518a1a8d43028c321862b120d19be2ef85e509a60bfc18080990f8613041e083b5151519a62f285df006e00e433489070cde1a2e2f085df0bca2aa42f18aa70aca159c54880a114351a0e3a3867e8cdf177c2f28301002e259c26484c1164a19b6076866b88a62a72334c5e10bbe179455485e3154e027c02c80571522045c29589d50aca198628a8b9c8cab1ba431b464196a62d541998b5a8937138c24d463b8bca177c0f285488c570a5408c43ed8ace0fb227ec60502ba18dc06e44b38bca177c25984df09f912ce2f285df096629c2314c2ff05f60b4a149c4e105251896264838e8c3b12e430cc6330e521b8a305c3e7014d180e30186208c131d1c32545f381ba0ad408c45f18e661c6a03bc301031a032c03b85f080f30c0419780cd00f217c607c80168b7706840bd459b8be6000a2aac039002d11fe06f80ce88eb17942f085df08ea11fc55444fd89ca26da262c37716e112ce27089a68937007456244998bc2177c2f18aab0bca2aa426984cf06ba29dc26f801b158912162f185e10bbe2aac2b98a9888ff144c4eb44758bca177c287851513a911ce2f285e309a6133c1ac84f288df11145d5446386aa0c52226c5e50bc606a427a41fb8c0e1892049c2ff0126177c0a385e11502179453e82f503ae07ea18ec191168d0a4e00c8ac4846f04ac57c4117812608dc0a38116846f051c2ef85e11502179453e81fb939e14445ae41c5863a) (ReplayFast.packedGroup 6 0x442ea82ff05de16242c380dd067618dc31986e90e521c4c30f808f0336155c29681f11412076c5a0419b807e0a82049c5df0bc21f140af805100c207fc008816d0bc62aac00b85d5012614b42ac870f0e2a1c4434b86350cce045c09dc9bb0056225412e8404822f096c0cd4093804a01441a582ff05de01640d081ef031101665c88af90bc2177c17f82ef00b22d1a028c011004a0c6c2f085df0bc62aac00b85d505fe0bbc53b83c909be109c19e86b10dd21c4c1df8af900a21f140188201034215645a3807f8a5a01660ed864280a30efc2f085df14ee0c0426982ff012e014402a831480a3005c2f085df0bc62aac26f84cf09922dac1fb8a930bc2177c1838055150100962ef85e109a60bfc180802501321f142f285e300b2045c03f805109e501fe17f82ef0bbe17842698301004a02643e284c1077607bc30340518bca177c2f084d305fe0c0401280990f8a016408b85e3027613d426e8051002e0f341008aab0baa133c260852d00fe15640c3870f147a1c4412980930e5603cc54984230b1e103c242413b8bbe178426982ff0602009404c87c5022e17942f182fb036a13d202cc5df0bc2134c17f8301004a02643e284cf05de01641ad845906ea07a403f405980a2177c2f084d305fe0c0401280990f8a178c555801714ee137c1df8af9158a020457240518bc2177c028855512d101462f085df00a2242401f801709a60bfc180802501321f141e68201099213041da8a8f08ea03a40768453154501462f085df0aaa25a42ef85e109a60bfc180802501321f1400b85e50982015c02c83b513ae14ac5408a8f0a2604ea012c5e10bbe178c55580170022009426f84e114ee26ec0ff802b005222543e2825d08560f3419d85df0bc2005c2f18aab004a137c53b84e1137600a43e2802b03fe004402881a106ea14b401f8017079a17842ef85e315562254215825d02ba175406e86370dd21c4c150855680a70c4c0554051807e005c2ef85e10bc62aac01284df14ee13844dd80290f8a0f340158895085609740ae84d3099e13741ab81ff00220c0426484c105ea037431987290c3e023c02880a7024e0ed407c8443151d014601f85e10bbe0bfc17a83131502011c0e889d6804b17842ef85e3155600942c680250c36177c2f080510f8a057c00880530dd218dc2f18aab067e26ec015840511290cfe0c7829680a7177c2f080510f8a009430d806103fe00442f18aab002e175433287130ab214b41ba817f035226ec12d819880a3009400885e10bbe178c555830109a60bfc04b8029004e26ec44a825b0bbe178402a8a810bc62aac215803f00a2014c48489d708d60cfa1d0c4670be5018600885e10bbe178c55580170602134c17f84b509620f341e287c51502025c014802700c2017c01f89bb112a275c484825b067f0a442f941ff802e17842ef81ff040226ec01487c4804b17842ef8025067e12b21bac4d309820bfc1778648867f0efc2f085df0bc62aac2ea825d14ee109c00880250162057406d8017079218e434b86b3067a1bac26984c115f20cfc25c83a1076a2a3a19fc0170bc2177c53b83c90022178c55584270162057412e80db0c721a5c359833f01a60c0426982ff005e025c02a8375150100962f085df06021304177815512d2009444a83bf082e2c22012c5e10bbe1304177830102aa25a42f285e30c3613ec0d480250f8a2bcc2f085df05fe0bbc325c06903d2282230dc5e10bbe13042698af90c362de220bc5e10bbe133c26080b5082e2a62324c3bb03e2181a321c1f11411186e1da8399151d181e2f085df151e005c50485370bc2177c54785e5141215340368afc8c0b1ba4311460184020f3404642938f8a0a4c4dd42378bc2177c2aa8039006e25a411b8b208bff114459084471545163612d825d137612ce0158894849b093453b44ad81be225224dc0b7147911d60af806b0926023430d86210e8e1c443258647027e0b5c088444380d625a208bc0170bc2177c26984cf05fe0bec0dd835b1376126c53b41158bca178408a811687e30d1c18a40b78bc2177c24280b715310d263748648816f02dc58740af815e241447480f1116502be057894501da295a17bc6070ca102262f285e1022e14ac23a808882031aec2ad40af81de03ac4b140898bbe0bfc17a8ae703aa02243d480490f6d02260228047119101761a3802e802f0bd400b84c90602177c2f2805d120e022409385e1155203fc0808a59153a168c5d540898bbe179402e89070bc22aa42f18aa70aca159c355405d802e17842ef85e51552178c55384d306020bfc17d82f505de01740588089013636ac3e18891015e045c0228abb003226dc5748567143636b408ac52b08ea2b9a057c5df0bc6179455382ff05de0bd417d805d016202246d5889104ba10ac2698301002e026c3e185e115520a5423680af0aca2a44256847114e2006c08a40af89a6005c26483910a16177c2f185e5154e0bfc17782f505f6017405880891b56224412e842b0602026c3e1810d0bc22aa42ea8ac905ee2ba400d801909ba010c53889b713aa11c431480ae811317842ef85e515520a5423685e3154e00441f88a91095a0224448842b0885089e1be8ad2822b056c1a44089895a17842ef85e515520a54236815b002e178c55385d509a6132417f82f50d16028450d81150c8a))) (q (ReplayFast.packedGroup 6 0x137403b850b083a1c4c37486230c02010c4eb80451502009c267806109ea03cc6d680ac80ef134c26482ff05ea07541c8808880c30efc028405986aa13ca028c051003a019c2f085df0bc62aac00b830109a6133c26482f5006e00ec093890902b62d6c26f84e114ee26ec1ad8029002207fc01587c5112a0f3412e842b05aa023a028c051002e17842ef85e3049a2aaa028c347003a014418084c905ea00dc01d81270bca178417f82f5045a05f4315852303a901462f085df0bc62aac00b82ff05f606ec14089ba804f17942f18d60803b0074579402583a20e3c295401d804a17842ef830109a6133c26082ff05f60bbc00e8051069602643e2802701ce01640a980c5018628f42428acb010200e45754059804a0074028834b0602177c2f084d305fe02643e282ef12d201a450481e90bc2177c4b4801d004a134c17f830100a20d2c04c87c500d62a3c19382fb099e009c07380d100d228240c38296804f177c2f084d305fe0c04012801d00a20d2c04c87c5068a009c26784c105f60bbc44a807f003226ec0da805902aa104c4b480b700d228f40c38a0880b3009c17d82ff004a0074028834b0bbe178444a84d3060202643e2834500fe00644dd81b502fe02042f18aab085609740af84c105de02c412380d9147a032c317863302a61d1c39480e90cfe191411d82d7055a044452d80fb1211014600e8027004a17842ef85e31556005c18084c105fe0bec177805109c226ec0dd802900561f1444a805902aa25a4034806b14122a3c69d83270935016600b802705fe0bec0dd85df0bc200a43e281ff00c200442f18aab00562254215825d0676066c2ea815f01ba18dc37487130aae14b40db82ef048e07bc0c64051803a009c2f085df0602133c17f82fb1672014444a8059158a039c0dd8077063a26ea028c5e10bbe178c555842b00a101de0138b930bc2177c2f18aab05fe0bec1238b950316160c0dd80510965016600e8027004a17842f284d309920bfc17a834701be2c2411b82a103a20e3c2958b8e80a30164008806100a1016601385e10bbe178c55580170602134c17f82fb013206ec14940518bc2177c2f18aab04ba009c59c8ab5066200943ca80170baa2b1406e81ff068e18dc5b586e9001e1994389855b0ab214b402c84ff02fe1bd437681990dba1cc434e8653061a144c0b7401d804a0c6c2f085df0bc62aac00b8a770792137c213801d067a1abc3888635077e2ad4028889504ba0372028c5df0bc2014450e80170bc62aac53b84df003a0efc55a8ac50792109c012831b067a1ab439486e30baa0c0426082ef01be028404e815516122a4c48489690272119c25c4051803a005c2f085df0bc62aac53b84df077e2b140138ab517262ce41e48427004a0c6c19e86af0e2218d435886e90d26175418084d309820bfc17782570442037444a80df02aa2c2411b8969026e025c17282010f8900762f085df14ee009c2f185e50602134c17f82fb002202643e2801d137613cc0dd40278bc2177c2f18aab002e0c0426984c909820bfc01380990f8a014403b8a77077e137c57c808115ca00e42ff8b8680ef01dc0698051004a17842ef85e3155617941988093068a13d40c7807915fe2bd400480230c1e1a2434f830f0ad208b450e40798bca024c2f1802509ea0d1403c833100ee034c2f085df00a2134c17f8301004e02643e2816d05de020408185550c9625a2081c18f0bc2177c2f18aab05f60bbc56f8ae90012008c30786890d3e0c34187836f0ad204546d88a1c812701e403b85e10bbe014426982ff0602009c04c87c50bc62aac00b84cf05f60d740dc89bb02f605e427080a115f20c64040805b15c901e62f085df00a2005c26982ff0602009c04c87c5079a057c01285e31556175426784c105de11641ae81f1064e2a6420f809302a603e408281071212296c551828700f20204081409388b201dc2f085df0126014426982ff0602009c04c87c50bc62aac00b896901a201e404080691412061c4dd817b02f213840508ae500b60c620f8c459004a01dc04985df0bc2134c17f8301004e02643e285e315562a3c19780c512d201ac03ccaff15f2160458040778bc2177c049805109a60bfc180802701321f1401288950036006453b89bb03e2068c24c8079064e181c0c380cb00ee096a03cc4d305fe0c0404c80cd00f2096e2aa80a7014a0c4c314808883e3177c2f084d305fe0c0401380990f8a057c04980b10bc62aac215825d01b218dc374871300a200644dd8017079a08042ea84c105f60bbc0dc84dd0ab214b40f883b90c0d024e02885df0bc2134c17f8301004e02643e2815f004a0c6c26784c105f60bbc0738155112a25a400d801914ee26ec0498327151e181c0358aef016617b451e40938bc2177c2f18aab0856097417d82ef153202d42478b0d01b218bc3a386d9081216042428b09147a1164125407f95822b242f085df099e132456183f707d22a4a028cabf004f05b42f085df0bc62aac00b801100a207fc03f8029004e26ec44a84e104b6045c0ae842b0e12037203fc05100c207fc00885e10bbe178c55580170baa0bfc17787c502be024c27089bb0056068444a83071692097421580dd06762bfc31b819b0dd21c4c03f8556860f177c2f080510bc62aac00b809309c226ec015889503421f140af806103fe) (q (ReplayFast.packedGroup 6 0x426269858309820ecc0848b66863b13f417241098bc227e42ef89fb05ea0bbc2d0859f13ba04244f9413789a6160c26083b306622d541cb831d026e2d6a18ecb5b09a6160c26083b3091e2d541cb83310bca0bd4177831d0a6a2d9c183c59f060e2a14084c10904fd1ac607385e50bc6177c5018533140d1abe2c18b5e804b17942f084d309920bfc17a80248b870bfc17d82f505de2cf22c1c5e50bbe15220adc201079a0a54236815b0e821c4c2b085830aae156c2c485c305c91ab62a2841e84cb099423946ab82be12d425986030daa023c17080dc8d470a940ea41ed83da07bc102818a8d430b3c0a9469d886a10b41944697872e0da2192c3ff06491a5616f88ea8d27100c1f0469184720612346c29f04060c0a345c5810ad91a261a381b8841f083c23a465b852e196a342c55109cd19fe06f802e8cf70ffc191467987a60caa339c1a3031109e613c85928cdf1ae41b5466d8bfe16ca335c4a1082519a6117817a8ccf0f8419883f9065919961bb83108ba317bc2f486b90ba118ce1d386328cc30994226416f861a0a2c0b745c98732172419045d186621742329c26f08991946380839a8c9f0cc419545e98bd20c32326c1a70482062a325c36d0c9336141f146438cbe0c8a2fdc4470bf518e61aa83168c6f0d1c18b463386820caa317c345065518b61cb8324863f0e5c18f462b800e17e2314c55905c918966a9836c8c470d14196462186de0f9c18c461f862e0c54216847709ad10c6218844c8c370cc41f383168c33037c0194615866e0c8a309c233031e062a2e7c5cf097d183e6b783e08c1b10fc0554607846205f2300c1df033a06221c4c389063117462e8832a8bff0fe41ca832e8bf70db46c285b289f707940c4404d810200142f784fb009917de123818c8bdb002c0b745eb853207522e9c6e70e9917461ca83688b9f1b441f045c986d2171e198836f062917166c2836a8b730f846b483108b6f0df41b445b58b7a15da2d9c44707c916c61cc83248b53155c2ccc175096902ee0ad80ba8b2f141c4ff405182ba01421d0c4250741070601d81c087fb056c1fe40798bb201e21f6c5db07d9044e2f181128b23176c2c845958bae171a2c9c5d70b91163e2eb85c482df05a40b7417182d205c2048c15f012102360af808c8ab717742ad40dd82ba037206cc15d01b1035e0ae80d681b7057406d458d8bb216c22c1c5d90b6915862ec85b28aaf17742ab455f8d2e19ca2acc6e90c9d000e34480028aab1b74316453b8dba185229bc6dd0c19144e38886c289ff1cec34244fb8e3a184a272c7330df5138e398871689b71cc437c44bf8dea136a25cc6eb097112d637284b889671b8c25c44ad8dbe12e2172c69305c9126e34882e4800717ec00141598bd6000a09ec159027904fe0ac813e811f057c047418582d606120c0c16b030105060ac814080ff178403f409382ce024a24cc15f0c0110762ee841c81e710d4079411d82c20472238c3d508e1123e0738d7a8137059c04d409982ce026204bc167012d049e0b1812682ab05840aa415182c20542242c5e50ac111d62f2855e88e7178c2cc444d8bc6165a221c5e30b29108e2f18592829f05840a7415382c2054a20fc5df0ba5105e2ef85d08813177c2e744058bc216e21e4c5e10b6d0f1617284b911761a521dec2e50d2e1a521ddc3af065d0ede0b58ba4867b0ffc19e41f3877a12fc1db41ed83da0bac0f9437586ee356219fc44d08e50cf62228d70863b178c2ef8017151a137c5344307802e17942f08a4d0b422a22180c5e30bc229cc2cf8a6e85ab16042bd41398bca04e416a84e509c2299216ac5e50bc62a1c2718a66854315944fe42978e0e1c7a149c7070e6d04e62f285e302710a0617a82ef04fd096e1cf839916fd095e5a081db16bd093639986a3064108de222844b163d089e38e87048443000c2fb865c83ff136c00185f70de907c612380d0833716a46bf83e483330c9400186a30e6617aa0c1c6f307c904ee6af8184827326b44d784df133904de2f285e313ee27d426f89e682331bdc26d41158b7e041e2ef801d1402168c4f14103820e112c0814111937e16944e64107844e2c8a082c9c10b42274a081caed06fa2e8a073c53b0a6e005a062c16b0305030e035806d125502de26d8d4d064102862ee855881270f6c04b407f88f216da03cc2950b6501de217849d07a2135a030c15f008a11ac08c405982b60a44021811880a3097421584b90c32036200ec051006e0072028c4c909a601441c7801d0bc2177c18084c905fe0bd4540805903aa275c08a8049121200ec0934059802e177c2f08a81078a01642f18aab0bca0bfc17a850b0a56074403087c500ee00a40d9824c80ef01442f085df0bc62aac00b85e5137613d4270807880c30164008801d00ce17842ef85e31556005c2ea815f0402023c31186210dd21c443898635083a137c270813b14ed016602885e10bbe178c55580170602134c26782ff05ea026c3e28059150201dc0ea806106ba29dc26f807996d60de457240778bbe178454089d7008e0452030c4dd0bbe178402c8a8109a60bfc180809b0f8a057c028801d00ce005c2ea850b083a1c4c37486230c020de45a9405989a61894028c5df0bc2132400e803b05ea0c0401b81271212134c17f85e30bca014402c809b0f8a005c0ad80670baa) (ReplayFast.packedGroup 6 0xd9205bc03904fd02261ca8307065d005e00b8b5b011205fc2f285df05fe0bbc05b81eb0206057205bc4c9098202dc01d8453050217942f184f30662060c088852d01ce053408a8b80830717942ef815d072a15345af415d816e00ec2f285e309e60cc4088c01d16aa2d745b38b170642140c2258624816f02240bf85e50bbe134c26082ff05de0ed40f4854d05ee02dc12b4103872a151a05bc6a704b62bf2044cb6702ba17942f182f709e613d426984c1016e0ed400e82ff05ea170c22c824d03a600dc01d801d09a613241c885e109820bd4177827f08a6049c0448111020604120aec2f709a6130405b83b505fe0bec17a82ef167a007422c803702b902de00b8b5b05fe0bec17a82ef167a35d422c85e50bc613cc198818316aa2d7c1cb80b685ef005c5ad424d806e10f211bca5501d6240a113cd5b02e107d622383e2830700742818d3d173504f61f4830e804b00940b741398806060a074c59f1289005e2f285df002e151c07484d3098200dc1da40e9802e04e40748d75072a2d54281824d06fa2b6a00bc4d309820ecc5b0813d027203a411b8b5516be0dec1b88503003a17942f185e10baa0bfc17a8553072e005c3be8a87151216242c385150ace16bc4e88a190de21bbc0e98173044e352c4d6853d063e07d415e848d15660f1211bc5e5046e2d5453c8b5e846f2d542f285e30bc22d7c2a98397150e2a24532856506262a0a09ec0e90272134c264801d071a133c26e835716c204f400e85e50bc6178417f82f514ba298452f82f70ace13844e18237141d0bde2f285e114ba14445304237804e266a0e2c56f038905765ae8b31037e2b6a074c0e916cd051e0d08032827b0ddc5a940e982720c0409c8501028e0cc42f285e30bc22a943c7842707361c0428b836f07860c542f285e1099213042278a9b08ba08dc07480170912178c55285d5099e13142e085710ade28dc54a84130162031c064888f12ca057409e82f709710c1e1fc83e4828f051c00e8b5d060316ac5b0416f8b7e15da0a3c4df0bc6178426484c1089e2a7c2228b58827300745ae407b8ca21462013c17303a500762f184c909820074013839500f62d9c284814706de2d841c98b63089e2d642c084450f1501ee0b78b5a804f193c013401d96aa007403d8d751a8604e2150c1a102f104e600e807b1aea05bc01383310c822d6c18a833706de2afc09c8b5f0342141c5988169072501ee26984c1076618ec1da401d803a0bfc17781eb03d201ec6ba416f804e0cc41df4027803a07642f285e105fe0bd4177816f0542009c29285230716074422c81eb1aea0e543598b5485430a845ad416f85422d6c00e81d90bca178c2f084d3099e0bfc17784f509e6063c180833f06b207ac0d98d75028e14941ca836f037a0c1c0b78b291aee2cda183c33f16d235dc5a14301828e0dbc18084590bca178c279834b09ea063c2f08525037a0c1c5a9416f801e05ba183cabf166200240b742a185422d9a180c01d0bca177c17f82ef03d607a41d7854685430a845b18b610a1200742f285e30bc2177c26984c10b020c042df8b5f0a8e0e5418381e5076a0c9c1c787850f2215d42d0876d04361dca1c7c5090bca17841c9836f0a450c1e1ca82ff05de07a469f83af097e016c5aa43018b0200742f285e30bbe0bfc17787931aba12fc37782970cbe13942bc84e90466063c1808547072a062c0f483af06422d52180c2ff05de062c0f542a196c22d8c2f185df099213042c08a75089e0c0210cc3070aad01c6095807080b7197c1904053888a0f92012c2971ab9007601285e50bc2133c26082ff05f60bd42918525003a06340c4805b071607446d681a1048e104c6b68053065900761c78b5316c21abc01285e30bbe13242608027089e141c00e8b4b168e2d3c5a285810b7e1114550401d8bc2179429186af003a039c1b7816b0725041e0b586f0803b17842f28523003a0094083818d099e130417d8217048e104c1968347062635b4055401d871e1abc00e8b710b7e2dd200ec107031a0e3c2f185df003a281c5b78567042e276a083c5e30bbe14bc5038017071e009417f82fb020e2dc401382191729041e297838f004a0a8401381068433138426f89750d1227c2083c5df099213042278a01020e11bc5c441078bc6177c503801d0ace16044ed8b990432041a150c5e30bbe281c00e84cf09922dbc1fb82a08a5f0e3c35785e10bca148c1b780250a5e2dd45a78bad1756009c0b58b990a0e160435883928a5f1abc29784c9098214142df8b4b02d6113c22284bf0d7a165a297cb8b0b7e2e321c7c30500b717942f085250a46134c264805b071d123e29784be8213139427440258b062d7c08485e50bc613cc198802508b22d541cb8507016d09361b4824d0d6d02de5988169016d009608485e50bc613cc247802506aa0cc469f8d4916aa0c8455f8adb0d52001400146b385fe0bec17a82ef1aee2cf2353c39f072e2bda12bc2ff05f60bd41778b5515e62cf412b8d76804b178c2f284f509e6134c267835903660092247c109006e1acc353848f16a91ace2e185e50212178419f838b0a45123e1cb8d768213160c0848b5e860f05d43a541099a92042209bc1a10311042608484d30b0613041d981370a0e2d545b385df060e1dfc05b4307891e179417a82ef0a6a0c1a27ec6d501b9))))) (q (q (q (ReplayFast.packedGroup 6 0x101217fc4d505fa150423a40278b5a03ac359816702c21ec4082815702c60bcc26a84cb05fa009c0fb82011256257423a86bb0a5a150c2a0894d12ae02bc1e58491080a164c0e285d2804f16b407586b302ce05843d88287027613440ab868f0daa1adc4a6802705fe257a013c5ad01d6058409d81670f62055c35982870d1e1b5435b894d0d7625741de874305e6132c20285ad050e03ac082816102c60bcc17e81c512c201e42c685670a2224bc01380e68d77135417e84ef128d1ade00d80dc8d6705842ee85db12ba1a9c4af45ad82c60bcc26585ad080a240a18ec01903fa0c722d6c16102c622ac158813b05121acc480825d085617640b181670f4e058445581050986055c26a82fd05da2e8420b80af092a16b426e894711fe08042a982788b5b05840b188ab092a17640b387a702ae1adc47f8201079a0ef41e2872f0b5a164235bc16102c622ac24a85d902ce1e9c0ab84d505fa11d429685930e921d343a78627077a16440fb85ad119a1b9c2a183c111f11ace09d84d105f211cc082816302ce1e9c3098acd0036006447684f11179184e0b381650c2613c401646b1806a006456646af89860bb420b410589860bb420b81048d5b05840b180f101de168c45846ab82ce05843d68201127d1a360b08163128203b4472414d82c2058c0a6459d82ce05843d683cd078224fc29f893a8a6b05840b181650fa203b43f2420f920203ac4af41c581d611b44b0413b82c2058c0b287f101d61f62082c4cb05e610140b3816102c6135417e8165015e175c34684c9127a1eec52a88e110be12542368535038a07e410081fd03ee041452889990276083c4a384ed09de150c5298a43149610ac00d83cb00d61aaa0e2c16311c2132c179840514aa11b414a8161127a125415f816510be059c3dd85d702ae135417e86ad05ca0ef43a7872f1b0e1abc528894709ba071452984eb14860f2c21483c4838b058c47084cb05e6101452a846d0b3a058449e849502ca217c0b387bb0bae0e440ab856f0856293c373859107960f042d58a43038a292c1938b7a8d5f055c1de871502ca217c0b387bb09a20be41e685cb078a1374215847314a51ab60b0893d092a059442f81670f76175c26882f902ae096412e899914a61a9c52883cd08e6137427880a114861c4c21486e68d4f135417e84ed128d14d626582f3080a05840b180af0d1a13244708a55052a24f424a82bf02ce1eec2eb84d505fa14b423a8a510a6a08041e6813b02ca217c0b387bb02c224f40ab82fd05da07ac0f780670c5228840c389990032096434bc08f0c06126a314c0b304a218a40a0468d82c2058c2d285a102b913260b081630b3e05360a6894287a30f442644689841a026a33cc16b00050f4619683d1065d1946153820303a10dc60e7863f0716149c1b885288c9f0d1c196464b87ce02b2253c4a7082d19061a183168c770f8c6bf85a68c4b0d1427b461f837e17b2309c16702ca00ba2fac5ab00f5179606c86d50d1d04fe16b82d9027e020a2b1c3e7015114561338514853f0a7c151852886730ce42c0830f0ac613a2228c49708a1178e22483e48bc30d2c19545df8732066212fc25f02f5175628386968413081410484f48b9708041e680a08833097421580db0d82023a20ac419097a10522e1c42f081d165e03482bb028116261308205030e06e22c3c44907c5160e21a842d065915d625d84c7077115360e681c903050eb60e381cb03050ea61d483ad0a9a074c1a1832c8ac7089437e454d864e01dc18a8477062d0f661ec8679090914f62b18679128d14be195832f085e0d7228bc209067e0f64195451584be062a08fc11f004113e620083e08127068415081370c0205ec0f18093002d135e124818c89a7062c164825f002d024e049814784c6062a049c02d0126051a267c32b065e10bc20944c986ba0cb2129c3e70155093e12782530ed113161f4838c80ef01dc24e8317085a074a260c4a10d411236222864a845f11141f141af845e06bc0bd430d86720c321ecc3d9090911be0d0846e88fb07940c6446f82f20a7c0bd4459879e0ee221fc4a30d5910f63b687850aea1e4a213c26d01950c7e2c0831f09d107ce22281f287a70e7c1b641f386da05566c283e481930b2c25281f3077205541e880c906590a66105829903050f0e0d184f8877f068c0bc43b382ce05940d0802c872305a4596838f82c605946c5438d862235a41f1437b82c6059405343718546146c03f831886cb149429382a306b311f41e4433f87a6150c1048484863f197c37e43078942053a181c50908960db2180c42d08250bfe13785ca85f70fbc0e142b5893e0ad20a8c07d09420324165803b02a10ad6166841682430484052413f856a0362042c5590dce021409f411d8942047217bc43f08e50bd61c5831485df157414582d10a8d0a2e2ae854a850302b405382691ad9096e2ae8526802f005c3464257802e187a03bc01700ed093600b85f483a7005c26b4183802e0c0a0aec23712c1053607688e6827727844f1859f13bd0456007830f051605c2088c2bf0b25040e47a895301d62922073c899124a03bc48f4017802e2d9a044c4e50be213a4309857a803b05ac09d4017803a2d7426484c1089e14245ac84450602005c2f0878d1aca0f9c044836f06ee0c645a940898de21ae46ae8d630112) (q (ReplayFast.packedGroup 6 0x292414a864700c101462ec829502ce1eec0b2885f02c224f408580270a16134417c815700a2083c23985d309ba107438a83bd04a21444110448f852a059c3dd80270a3a14845288a49008a11ac24786470105123e0b387bb079a0804013850b0986135430181750932155c033839f0a5a0ee4525429585e6132c14a847587922952080c201079a040220cc16302ce1e9c470810b004e07e410088c50a3a09e217fc3cd0b32107213cc16102c623fc075895c841f042c1078a5282bb042c0b0816302b9083e0b08163041d0886085816102c6288449880ed11a502262c08088821705840b1810b162906061ca8d4682b708042ab415584020f342d441358b7e15f2013c16102c6042c0138b14820b05541b540e98a0217d2050c0a10b4616844b140a181d224f2013c4d105f2059c0b0815702c60bcc2658165020a009c09a80f101de1f1c3cf815b115a177410083cd0442060429686af015e0acc202859311621d2c6e8845f02ea12b4050842b09ba11cc45741dd89fa12ca0c0c4c305da107c013813501e205840b180ef09960bcc20288b102b622b40828391015e2e845d3850d0a1e14cc1c9415b804e04d407780f102c2058c26a82fd08ea056c2448487015e14fc452415b804e04d407880ef03ba056c0b08163092222c422f85d902ce1e7c0b287c709a20be40ab84b905060604450801b04f21134457427982c205940b187c704ba03720c0c1dd02c2058c0b3879f02ca1f1c0c086bb115e225c12e801901b907760b0816502c61f1c214842b11420604457415b826a058401380f101de058c26a82fd08ea124445882890bb214b40b3879f02ca1f1c0828157095e0f041e588a5114207742a18181015e226c45782b303ee097413c4135804e04140b3816102ae058c17984d509960bf429a8135113e1eb431a81d70d1a09740ad84af079a0f0449f893b08ea07742a184050a5a02bc493814d057a07dc14a827882b7009c29a81d70d1a10ac12e863502c2058c09a889f08c2059c3d681570d5e02bc24484b90506056c35b8237126e006435d891282b7009c29a81d70d1a10ac0ab816102c604d444f84610c6a1abc05784890dce1c4c3a0874d097209740b387ad020a0e4417984cb127e08dc00985f905fe056c29685930b1e101416b85810b1a053217fc48f0b95056e0b08167026a1eb4013853502c6227c0eb868d085618d423081570d5e02bc244893f0dce041417984cb080a05840b180af029a056c2a98ba6846f0a0c06e42218882009a0eec4d505fa14fc23a418189aa0bf42758946826b0bcc26584050442059c0b1802701da1e840ee88e3079a08040b08181015e175c09a848b0a6a04140ab814d08be2e845d38553172e08dc346825d08560f1437385af0e5a164211bc16702c61e843098acd0036006446d84f1116d08860b38163004e03b43d081dd11c60f341008161030202bc2eb8135091614d408284d105f2055c17984cb0a5a164c3a5874d02ea028426e8405029a117c373842b08e61a320eec16102c6060405785d7026a059c01380ed0f42122c29a810509aa0bf40b28475128e14b426e84910b2605343a4874d0e9e117c5d0862703ba1a3435384eb0d6222da0eec16702c61e840ab825d0856164437385af07820ef446f81f70a86232a0c0c16702c6009c07687a1020a058426a82fd0302238c23a82ff0a7e232c03e80691605060609a80270302124c20c852d02ce058c07687a1119601a41e682010bba122c29a839102ae10ac11b86e7095a12e433a87130c1207ec0ee80a10b2e023c27080b3030a004c110449389860bb420f4181804e130c176841f02ce058c07687a1091614d4296854511be01ac11b81810833075c34641818856060211bc16305e6132c22f840511cd06060b381630f420f3410085dd09a2055c26a86e7095a12e438986c703f602841d2808f09ba137c18d801106b6236a09ac16702c6009c07687a10a6a04141c8816105b60afc098812d05760adc05788cb11a60bfc28888e30d1a0f3420c8019002617e445b865d030e06045a6402782c2058c013893d026a294411b82bf057602bc17f89de846f058c01388e102c224f426a82fd026a294423a8491046e0a54236852d02ca217c0eb8a530856097431a81670f7604140ab8493015e12542c9874d0e9e1b9c1de83c103ee292c2a189de8927135417e847502ce1eec0b0893d02ae0bfc29f89df149607dc24983c10789044624a8110826b0594013885f03ae294c31a816311c2059c3dd8161127a055c17984cb0b5a0146100842b04ba0a540288135025e1792028c29508da0f34100842b04ba0f1409680508c6b041455c45d382c224f415b8511144116b620282368677195421486b6804f058409d85ad01d6009c215895f03af134417c844c822f058415685111265009e0b085ad01d6059c3d882870276055c0b18027123600640fe82590ba602bc347895d0bba0f3418e82ad126614444af84e1067609640fe801902c2058c17982fd007e010c07380dd03ae18d40b68663022d0c7612c831c8d1f059c0b087b102ae135417e84750a7e0bfc4ab807d12560f0406182af155e1a5a2e9c13b04b2059c0b080eb0f620a1c0ab85d705660c72013c1610b5a03ac09d802704a20974499895f0a231344330402782c2058c01382b30d5e02ba248c2f30996) (ReplayFast.packedGroup 6 0x5840b180af0222122444f846100c214d421585db004e142c0ab82f309961b9c3a0807882230bcc26583c90991040e0b081670f5a055c26e84ef020502ee00d83cb03b901b6028816102c6227c23081670f5a0184085853504ba10ac2ed80270a16055c05d806d09ba03cc081c2ff127d03ce26182ed0aba107a036c16102ce1eb4268815709aa0bf4079893f090a0284296859d0a8224ec25684b9124e1b1c141823700da0e9435b801106360d6c49b40f38a16130c0ab82ed018704fc0aa40bb8216110402840a189aa0bf429f848480f301e4043c3c902990186085805100c203bc0b080ed03ae2502030c0510216075c0b081630d1a03c445740518216134417c816702c6014447087a700c207f410088bd04f2021c089820e810f009c02880610216058c47081670f4e080413c8087083205740fc88c50a3e23d423483c705c20b8c0b088ab02ca1f6428581570856028406d80b3025e235c373874107da085c46840a180a2018420c815d02c6059c3d381f9118a009c08588e1040209e428f88f508d20b74285863105be030c2b0408b825604cc30e80da810f058c0b387a703fa22f40fb88cd03f223140b287d905f2135417e80110036022c04388ed09de06ec0dc8485039e0794567408d802607fa030c06100d30bcc26583c880c301840b18051021605840b387a702ba02ec2348465020623ec06180690142023404740a182ca058c3ec81670f4e0e4400d801311da17a41898b72811b058c02888e102ba0a242ec816111560ac40b287d909a20be40ab860501420b92034c16102c6014445581670f4e0bf4176806700d223340f7805102c6058445581670f4e01ac47c8069119a042c04680af0186018447080270a1614b42a18111043209e2046c16302c2014445581670f4e0bb404688f901e601a421f88cc81e701440b1808d11f2057405d846511f605840858469020612ac47082890bb2018445582b102ca1f640b387a702ae18a446b8511041e097424d82e50c06156404781410022006c05a88ed11fa0c9c079408d82c601440ae80bb08ca23ec0b0810b08d2040c25588e10512176403088ab056205943ec81670f4e055c035862911ae1444107825d0936180c047808d003600fc23888ec8177057405d80c389860bb40b081630216057402888e10b42105c05740bb82c6014447082890bb2058445582b102ca1f64013850b09a20be40ab85610e860ef4050c25d089a083a030c16300a223840b088ab056205943ec81670f4e042c013850b09a2055c25b84b1078e0f341e0810304f223e428f851b02ba03f403085610e860ef412c825104ba22f446b820f09da0992030c10b098605840b182ed0b420166057853f083d014608580270a160584028813b01d60184050805905b209d408b820f085602ec0ae81c500f21cf436a80dd02160144075816102ce1ec409d80610142016416c80270a1609d405d81c502ba01e43a0833b129a1cfc0ba82af12560ab449980110032246c2c484dd09de107413c40bb8216014409d80eb00c2028402c8117041e10ac0b08163056602bc157892b055a24cc0b387b1050e009c28584c302ae135405d8279079a030c073852112a6011423581eb0e261814373808d073a019c4ab8545077107ae0b381610f620f3417e82ed0ab6056c270852d1236043e0c381ea81870f3402181c30ce20fbc302870b0122156c008801909ba162448d40bb82c2059c3d881630a3614744a98065008a2b62050c16702c2042c02880eb0f62009c0b185dd0bb209e44b0851b0a3a254c0328045155901860b381610216014407587b109860bb40fb8201125609e4041816702c2042c02880eb0f62080413c802702c607e4073851f12a614740e2815d050e142c05080790e820d2403040598216014409d80590856075c107405982c2042c02880eb02760164128825d12661444107405982ce0584085805101d61ec4143813b004e142c268815702c6135424d83bd11d60b940ba87431b06195419d894d021e0c7405d8059078a07142358467020603744ac851b00220c4c13c835d09ba040202cc10b00a203ac0b0891b129a059c3d88287004e142c26a82fd09560a542ab827909de121402c815d0ac2028429f85410186255a02cc16702c2042c02880eb0f62009c0b1851d00b2039a14ac06702c2042c02880eb0986135429683a30772255a05dc15700a20a1c475810f077a1d0c24d81750c06059c0b0810b01d61ec4013850b0986058c17680bb011a12ac021804501ce040c290851f02ba09e42b0815b014204fe296841e821f059c0b0810b00a203ac3d88287004e142c0b183c7079a040c13c851f01ce010c17d40bb89360f14301810f0119020e2a0841e80a30bcc265847502ce1eec04189c1008607e40b2885f02c224f4085846d00a2083c215825d07fa04b409f405182ce1eec04189c103f2014452885d9052a059442f84d105f2055c23985d3022613ac4cc8a4304b20cec1724083852a059c3dd816510be058449e810b004e134417c848f02ba1764236849105c207f4100899914a2044c28f820f149210ac1e38045010602ec322812f0daa0362248c48f02ba059c3dd8161127a009c26184d500a2294428f8a49078e01142488603011a019c034806b13be292c2a183b88923059c3dd8027091e05740288a510a3e))) (q (ReplayFast.packedGroup 6 0x16ac2d341318d520c8a097c1a9031504b616081168247131c2ba852e823b0904213818a822f0b0c0c6411382ca058c0524111866a2efa087c44706d5042e0b48119001e000a081cc4b0a0a3142080c0030da616ca07ec239030a196c16a4079866601e2079c34b065903be2238d5681db16ac28c40e78a12314206dc3610125030e22285091ac902ee6288501189102be34e83f681431b4c2c3409382460f8a042c15f010902460048338804b1414012408f8766024a046c1690c55022e130825e810f125c180408384e20bda03cc3e900db19ec1ff860e80d30a9c23c840480c3157427a405988ae12ec22a405183be0632013c0df08fe04740654019839e05e2009c4c302c2058c17680270a16042c028801301de03c400c80af00c2016425584af090e229403488b10512158439f8175083e058c0b381610f3e14b429f815b1159018617984cb07921ab202cc16102c6042c00c80af00c2014400980ef02ca03c43e3842b02ce1e7c2ed80270a16130c0ab82ed00da0b5c157889b011a016445885610e821b9c1e680831159016601380610bb6042c028801301de03c40b0816502c61f1c215806d05ae0ab444e82af11360234043855f05b6059c3cf850b02ae0bf41768059096a05d404588a3011e039c28e88ad02aa03cc03c408f808e070a045c0590a1605840b1851b011622b2046c16102c60bcc265845f079222c2045c16302ce05843cf82fd05da03cc2ab8079912e14b4087406d82c2058c0858019015e0184028801301de059407887c70856059c3cf85db004e142c26182ed00da1c5403c80e7050a07e404384b108be117445888a30a3622b409f8556810f1d0c285816102ae058c25c856100b222c203cc16302ce05843cf815700f212e41e383cd1146147c456407982c2058c043406d80c2042c028801301de05840b2816301e21f1c12e81670f3e176c013815700f2039c036808788be11744588521114501b6085816302c2014400980f102ae01842ed80ef02ce1e7c0b287c704ba01e40738019015e10ac013850b09860bb403688b10a3a030c4564079850a07e41de406d80c2042c028801301de05840b2816301e21f1c12e842b02ce1e7c2ed80270a16055c1448561077a1d0410081f90dce22b407383c70a3e228a00cc0610216014400980ef02c205940b180f10f8e097421581670f3e176c013850b02ae169424482b3003222c422f82890ac21d043a186e7077a0f1c1e681f9114622b428f80e68033004c159805109121694030810b01de05840b2816301e21f1c12e81670f3e176c013850b09a2055c26a801908ba116c45188a70a36148445680e704020a1408083bd09ba137c3a788a10b26165418985330ade0d5c452832711510066013810b00a2004c07780f100b20acc24485a500c205840b281630f8e097421585db02ae006445084ad0972374414185930b2a15bc454816102ca058c3e381670f3e0e4426884c3081e104c19380b1114a036c29c808c80b3058c0b381610f3e0f1c1e688a30a3622b200cc0130566014424485a500c2042c077816102ca058c07887c704ba10ac0b3879f0bb61344261815700360f2c25684b91ba20a0c2ca80db0ade02c420988a88027014408582f30996004c22f80868027059c0b18051021601b407687a10032238c1e682010916018429a825d0856176c013850b0722055c05d815505fe12b425c88b709ba1a0c0fd80590116004c03c88cb0a6207fa045c08b011d01e6028810b00c214d412e82f905fa00440dc858902fe0884059823a80b3018408580510a6a10ac0b3816300da03b43d0801911c60f342ed848b02ae12e40fd80270a160bfc26e825d017622dc100813105760adc04788cb044200442c4401982ce058c028810b00da03b43d0848b00c214d412e842b0bb6009c28584c302c2055c1768103003222dc02c84b9096a1b9c0fd82830a261d0405088bf03f2024446e851b00f2053407e859f078a02bc15d841f0a82232a050c10302ce058c3d0853504ba10ac28582f905fa14740a683ed119e05cc06e8011003606ec27788da8123059c0b187a109a213540fc804701220e04008801b060a236c277835c80f3040c28581630a3e146c07e856102990166028810b00da03b40b18019116e059c3d080610a6a09742ed802702c20f1c1e083cb11ba237c46d851f09de22fc05081f9015e0afc08880788033009c085805101da040c0b381630f42122c030853504ba10ac2ed84c302c2055c17680bb078e0f0446e88df0a36053400c859f00b10066076816302ce1e840ab85350916040c05d83c711ba146c0a6851f01fa00640fe850b00f21584096873d0daa036a081c16308be11740a6851b11b902ee00c81fd011612e40fd808e80f3059c0b187a10a16055c25883c711ba147c28d80fd029a0ef43a1856080db018408580510a6a0974215802702ce05840b187ad113e118405d8913003201b403c83c7079a24e449f851f01ce0a4402185f281e7138420e40bb82c2059c3d6810b004e058c26a82fd01761aac0fc81f701ce249c28f8939078e01e40798541090902ee028816102c6227c23081670f5a0184085853504ba10ac2ed80270a16055c03680af091202ec49b8103022201e41e383cd078224e449f893b0a3e146c19f80e7029a249c1488561057a1a5203cc10b00a2) (q (ReplayFast.packedGroup 6 0x1dd43ad823b01d613fc340401180221da4114822d045600ac0b5816919760e441de818d03060b440f18793198e33342df8cca80970ef40c682cf030500ae3b4822d02d233245978b2b02d632ec04180010466091c10a8c6919961dcc201857b0e421c6429d85550da2138c05f80c107ca0f842b680d3056203c424583e7084a116c1448c9304ee029c01c8687021a300c373808506e6012a008c39102d205ac10f80110eb20a340158cbb015a0294675805f04c6021c122817d0a9a339c03483b919dd021e11983e7056605ac0418ced08060f8410b857a80bf05ac0b48cbb043e020c1c8821d0eda33bc127817b02fa33b4111826d053219dc15582c704fa1a0c11d843d193e02c404384490f1500ae008821f072200ac6c780ad014a10e402f821d02f605f409b8299074a35b202fc21f048e16ec6b6402b843e00440418169199600ac119824718d2100c2bd87210aaa1b4405f83e101a6158a015c21f02d2332c0088759051a05ac10e876d199a093c0c68223058619dc341802b016208ec2e082b70f26129c3af402b83161db40b48ccb010631a42018785082a017c219826d1ada104c015849d0655017e3aa80a9016610b4335875e8023087c0b4801100be332c04d821d0eda0ef414d809903160ba4136827f0eaa03ec065875f016631a204dc21f002205a402f8ccb010608cc1238c69080615ec39085550da202fc12983e0813300841c882430132060c154879080430e440104099810605a4123824d18d21dcc2018ccd0f0a168415a879280bf087c0088d8f00be06740bd405f8722007c010c21d05360dd200fc24300370e441ab4011843e020c0b4816b19d60e043c88309051e1e0c04f847b0eaa095411186770cfa1a0c32a80d7002203642108ced07c21b2c2f8857b0aee0ae411d401182d633ac0b48cbb07021e44184878308f62cec59f83910002035400f8ce100221ddc21a83f702f60d041a28313031e074c672877909d2120c23486fd0dce14dc1e380208023004423d833100361d440bb805f07ee133404d80370131017e18a817d07ae017c344401f802205ac041800103ae0534198801f0036337c18a87630ea20f5c02f836081af1e0c041816b17aa035c06e841b08520fdc3bb81d7068e338201ac1ab041a00d21e5c37902a90e8e1d1817a87931d4c3aa85710ead0f1621d866087831e143b585710f110ef60c5820503190ee62d58790876702cc3b74375825a060a041c169198208b40b58ce302d233041d981a31a1a067c04183751a250ece0b4817b19810dd668a84430b021da2041c1691982087c0bd816b19c6087c0b48cc10722067c0be808301620dd414c83a58586135a041c21f02d233040c78d1302d6338c0d08bdb01060e746868d15012233cc0be819f088616043c183f3033a0e4463d8d6d014a0e941528183048608743b682c5058e02cc19343a59a1a344c68a84430b021d521d1c29902f9020e0b58ce302d2330410f839d07ce02ac0568d130702020c2b4856b0f210e760d1817a8703120415483c886eb05ac6718c7b048e08721b0c21101350a8e15183c882a7054c69a844b1969054e2238445196d03e607c815286bb0a940e8435b84161a8a106c20d02f10d5e1f5818282ef0834108817686970a9419f434983c6135a011c537044a008c129830e867f0294055847b024d0cee123818a86730ce4223844b1a5d0ce66598445195d0cce1998c9d088a3262199c44b19b1032606484a50d420632193c75d0ebe15c43b0431d887a15bc2b9876e86171e1c3c485a10ee10c262b585650ed10c0611f8229043903ae075828704ed0bfe06f80cc85f710ec21142f98aba01fe2938523054e01fa17bc31906ad0b961bc836a85c706cc2c540ed86fe03b208dc11b0149094e06982528413084c29e41a5834a08240c442e18aba13ca16fc17b02fa067c1d641418cbe1b440a0830909f104ce280813285bb14246854295888e359414a8d5485b70ffc1cb85fa85b30e5c19e42d7880603f215fc21101310af624f84088577111c36986bf0cda0db2159c16b18e90abe2848c86855b157427b42a1805e08440db42698a0a09a20a8c1510aba07920c0c4bf0da2060214ac30b03fd06062d9844703010a462848d1681ef04ac07b42858a1234a2141c5091a41043e2238649021d07f61f481fc83030fe40c0832e84f30fa46b242758a12141c64642719afa0302134cd5d04cb0a5c09a4137876604da101c44b06d504de237813703420a840c5817b04060b2428a818284bf19cc0d1817b09a605e212ec3d50a5d005e28a801683cb0ebc0f2854a84b30fe42f142518a0e04620aec00f02d205720aac155062108de283839f1a8d08861d5832e8403141c25f415d800608020a8c3bb075e079423e84fb044205740a8422187760ebc0f2847d09f60544014832a8433111c1ba42178da21c82107cd9f07c50806369869f03fb199c18741fb8806173a0fcc50306ee07720fbc3990bf507ae1f485ce83bb111c2e283e903e9075e0a08d6f09f10716601800d19790576108815c8387068427d4175843e05c20afc33506662f720aec189031a09840dd4101880204020a6c33507d205320adc3350641024e223809282af063c27d41558cde1a6a0a6c30f07f605062008322827f037c23f84c1019504ee13484331ad9044619981108267) (ReplayFast.packedGroup 6 0x86c0b18165014e0f9c00186d3002613e45ab4013805a01240098b77088a2e0a016c11302d600b400186d3008605940b180a706260f9c26184d503820fe40f54049805a010c0b28163014e0c4c195404787320da2021c25115e2011c089821b00862b845718045880203aa021c04704a2085c26884c309aa05a41da8237008601ac208821b046e011405a816702c60852023c31b00262d5c2228b64808b059c0b28253049e088a021c1630452069402380451185004e089800303fe004c369816302ca075c5bb401387f205ac016821b02c6059401c8169065a004c05a8ad9040208da009c16b02d200e40b3816102c6059400987c70f32010c3ee401387f20cbc1ca816b02d200e40b281670226086c0b180b900261e5c3cd80030d7e2b640248366802705ac197839500722b640b281630336004c3e7419b822601140cd404380862b62128c03b02d507fe1bd83e716ae044c0ff41eb87c22d5a089c16b00720e3c0894115880e03f2089cb2d00162b62016cb51005a044c0048abc822707ac5a8816502c6029c1f3836f004100b60b3816516a200bc016818f0662058c1c78113014e087c1f381151659066e0cd8366849f01243cd422382ce058c0b282530f96011c3cb41eb96a2093c006822302ce058c0f5408588020212127c24f06f2058c0b2860b004108de128823684a7058c0b287d502ce059440e80430f3909460b3816102c6094445180430f5d09460b3816102c60124023879e8447003c111424f82ce058c0f58ad8849b10040fd423d888a08ee20181fa846f059c0b081631246226402287aa8453059c0b187bd1396010c4794223871e2b520f9c50903e5086e10b8b068433140c2db421782c2059400980ca842b1e943da80490f7d083e6b180a8841b352c04c42018626029a0ffc1a707bd07ee0d383e483d705a403241d78c160f8a0d6c005010d069e00186d28263000c098406986fa01a20d2c16702c61ecc02487a283430db40cdc6b9016d066616a8181852e02a20bbc32100061aa20b5c4c305e6132c176816a8027130c265844f0436004a0b5c27f08a6004a0b4c38f05fa0bcc0e8802b8072130c26584530055000600081ea82b30004134414d80020602061c001018504ee00082948273000410c4135800207ea097c00104a104b600082788253000409c4121800208da08cc001040103be00080ee81270004049410180020402074c00101d1036e00080da80f7000403d40f1800207fa075c0010bbd038e0008d6481bb00046a340d98002173a012c0010049035e0008d5481ab00042e840d380020e4a063c00102b102fe00085e6816f00042f740b38002166a056c001023102a60008d5c813f00041cd409d80021bc204dc001097d026600086ee810f00042fc40038002000a042c0010331020e0008d6a80d300046ac40638002359a02fc33500bd0136000804c80bf00042f4402b80260bcc17680b68043000434c401f80360e2432081d280370fcc1fa81d28023082c0dc400180020044116801b084611340d8817a802300040b4816b1976004411e826f031500460008011089a006e21b860c802305a4665808304d63324218844d086e10ec1968cbf07fe1e041f4831719790006008800102d605a465d822d19d6020c1c884d919da1604672817b05c605f40d681b1003e337c1f4801b043a33bc1398299058e09f40108c9f07f211240cd863b0ae2159c3b2401b810605ac0b48cbb045a33ac66f83e919da08cc00d824505820b341598d8d08060e04677830b07c21b2c6e480bf01a602ac23d842d07ed006e0b58cdf02d232ec1168ceb0722092c59e83ad0a9a006c1538c1319ce02940568cef06fe16ac07183f708ee1dea00fc16b02d232ec1168ceb19da1604672817b036206b40be80830722007c015824b167a153400d82a719ce029467785ab018e188c3c383ff19c100ae0b58169197608b40bd81b1035a05f41718ced0106091416082cd05663634201838119de0c2c20a8345062a13cc031851f0d45007e0b581691976020c1c884d9043a33bc13983a3058e09f40108c9f07f211242f1819b0d9a15c439a87650ace169a000c001045a363c1c8817b02fa007c10e812d0531008618e83c0803f06840ce822d1b1e091c00f8d8c800305a40088cc902d200ac6658083072213642c08cc300be0874666827300d231a432683bd0676063401082c303060a6414e827b192611240008cbd015a0f9c1fa820f0c7604a42b381f108a21d9a000c08302d2000426c83e9071a18ec1b785ab0a523312034c02b00be05a46658581198604bc05883bd0316069c0108d8c80bf05a40158ccb0b02330c0b48ccb0106091c6348403048608f41198391034a060c666805f197a01a4365805280d3020c20182331b9217c405f857d01a616f405280ab049a0aa41f9830b082a104c24e862e80bf05a46668083080600041f485b907c21b2c3648dc90be2354405f8135061e034c663833102420b84601837f198900ae1c88169045208ac664802b0486060c6658581034a330a015c169199208ac114802b02d2332c2c08cc3025e05a4634808308060e4402583bd031a060c16881e307820c9c6638ccd027616fc1d983c8805705a4664822b04520e440b580b100960ef40c680cb03060b440f1809d05560b0c6638ccd1996161419385bf0ede)))) (q (q (ReplayFast.packedGroup 6 0x341a742b98a1230920edc2bd05720cba06ac00d01a903160ed850501890ea664f83418072304a0f6c3bd03da062a15ac341056909c613880a8874f00241d343a5874a0e9a159c2b317e600145dd43a7976200345eb43a5800a305a1d1cc11000a2f4a008c17b002205f2187c02d061d093e2ae824e86b705ec1ad817c8737142467f43938a0e142469243898a1234aa1bbc5070a12336a125c509199906661bb80e882b306646458159191d074e1c481d28117022c1254391866202221c7c50919dd0e362848d1c84070de410141559b1e0552021c00d0085069613681a4838b0c240e2430d80120c32101c5090405013e006804e804700240114279848e09e21c4c6b901390e1601b8c1a870300dc60b437f88061a4432c85b286f7111c0714375806e3072077c0ef0c42024a1b9c03b03f50db61ff829286d30ffc10785b286cf0ffc2008c8886af00dc5fe434f86f21312158c0371845083610682b08057111c1cb802a869730cc61c8199186d0d1e32f8614867b196434840e381c6035a19dc331058106a60d4809a821f0fc431b83e7021d0b4628382d0823f003407840bf823e02fa193c527063f0cc4342431d980600145e641858472101c0c2431397ea0dfc62e4309801e002c60b405b866e016a162c3ff0611056e106815a81d70ffc075428d880206d20fdc1fb194a32ac16a828d036a32b20fdccab03f6324c08982d519522f2412b8ca7032e0b12188c40300a5088600f840d04410b8e00580f083f732940fd8ca119560b541ff809b00021b440298cb883f70c4465141a183f60682104c5090306026c1ca86d105c60cba0f2c29b03ca082427d40d586f20352188cca505aa026c3688cad0617060c2ff805286130834316421b872a0cc410d43078732056a071c36f01c60c6217fc3970305069e1f481a685d7139404c42d183b6031213dc2330039069e0d3822e820f140c1f4802d0cc9038e1f380e280c702b432b81070e6a05c4168821f0466087413980630b4d085619882ea806709ec23f8033085e0852019c1b700650bf6139821c858b0b1404b42f38452188406142e185e618e2156c31705c20ab41f98652806709ec23f84a100650bce1f380c285db142416f42eb85c60cb2079c0f305c70fe402942df87fe06d216ac5091959036e1f480f101b60082169c23900390b460c8801c859f032c26080ce859b05841b2817c858f0cdc10b42c5866209aa039c3ff00e5099613286a480c30ab41e28060806b0fc401a863685830c7c33d421187fe0cdc18f8614836f19fc30c821104c206da15fc2f11b19010e1bf804284370b8410d857f0b6907ee2ff81fa8573128c20441859af206120f6c1bb05d207b215bc20b0bd50ad61c28314805f0e0c017407381b2186c10b402f869e0c52013c21d01be09ec0138073005d0ace0068009175d08262778208837f06fc60d41e99a2e16ac689419f882e07a42a7419d833a067c05c42b187fe16c209ac3e902690aae28480ac81f30fa420180548067037c33f8033042201cc0db82e904ce03e40524207815602942c18206854f0ffc04d86d10bc50a7e1cc833c830f09840c341818b0206042bc414f860e053c252832e828f09b40a3412f800604ba14ec39f0bf508162238120821f0dbc08741b5888a0a4a0c3c205030e06d20b8c197000e05c202fc00900bd09561a182548453142411441c38a121232089c347022506e617481b8811f070c047428984ce0a2214dc3af065500a61ed8029057d0a6628b8188852b091c0674293841e0f92147c49d093e151a146cca307fe3292144c20b05a507f6321809a8367089436881fc81a70de4069404983660d54024410d888a020a027c6111aa2013c188810d0c950a0e0c8819317b909ee06f80ca830714240c1427988fe037c10085c3062d09de6c78247045a0552137c2c502d507fe1d581fe8227044c327426b865a044e089832a84d30fd405542638a120e640c14125824a02e2103c47b07ed05a61038009001a2ec46c7822d02d2090c0aa425f845a18fa103c009001e2f320dcc2eb048606e20d4c65f0d7a1722018c1a90061074e28383d280eb03cc31c83f10bc210b423b849d03a6041202ac1a707c100c60c4835508c600c41eb807500aa081a099c50101520a4c09942578c4618bc1a2811284ab160c18b4109840a07a417481b8812f16040848098812b142422580d680bb0cac1978343081a041201ac31301be017401a83d700aa025c00d840d01be0bfc0178149012a006a08cc29f02f9016e1cb805b0231094e1be80e8840f081c04b42518a461944293424f9ac2189413784310c4508de1a8831682ab05f40bd8117843a045c0aa4229888a035a111c189031605ec0bc80138592004a10dc55d0a8d085e106867a842b128420742018942032c20a41ff874e04120f5c38b0631075e06f80a500ae0d2a0e9c3cf03830d3418a4113893a0c541e78112834b0bc4133833e833710b42074183888a037200bc5030505004e00980168037004c00d401f8026007a0b5c0130745012e009804a82d3004c16f41678026097a0b2c0130751058e00983ac82c3004c2a6415580260a6203bc01300ed044e0098256820b004c0e940b98026060a05ac3e902a901ae2848445020901260bc83150a3e13da021c311005b354404f402b8a0e0372009c02b0226) (q (ReplayFast.packedGroup 6 0x1aa040c1a91a1501ce002808080e305ac037c1b10cd100ae015801480ab30f4020ccc1199a08240204051870e0fd418c4041856232fa01ec01b046e041200ac03d002900c604d8407068d005600a8031198100560188c3d0062332c0188051006200541258039075d005601881fb002a092c65e804102d201540a68c6a808300c41258333034232fa00ac03103f60164199803d0162100c095823b07ca1b2c36686171b9218f406080bd01ee03d41198235050e32fc0a7818d03b201c403783950082005426783a1097602bc4ac406d8a120a3201ec031187a00c4660803d0062332a01ec03d006201cc028c24b041900f60188cc10062332c018806d04ae092c089803d0072029c0288bc7078a2fea028c633048e01440c5826b03760d0c133826d019d029e01c824b080603c41d1831103e61b2c1ca832b0662029c0448bd1000a3032053cbcf000a302a01ec06d006200f405380bf041231ca05fc6330441029e1258403052501b60368031187901b603680a7007200c41bb83ae814f00c46608031198e08140fd4055848e0152039c031197d01b6018820100e601b401c8031063a04bc6634073822632fa036c031040201b40898cd1192e33546698cd70892066c282807280db00c41008377066601b40e98cd280db029c02c8031066607ec12b81db065e0cb406482fb03e201b4095896312be332c2b7895a80db01b463640a7806207ec1bb820107f2029c12b8cd1053a334a053c3f9006207ec0a083770466091c053812b04e1029e637815918e101ce0948c6a806301cc0188291021502861cb815a810b03c411d8363010901ce0398c510062003c0d38c4c80e701cc1cc80a1030634aa039c073014300c400780eb0062003c05382dd1a16111468383e90796306401c80a103f5029e018800f014e0fa40ae40a7850a0eac69440738062003c68481511a5501b613a814c80ab04fc2fb4031806233cc0188c41014e00c402a800b000e0e641cd806d00e6083401c8c2680e70ce40fd8d730bf62f9c0e88c8880db0e6420081f703e607ec01c813080ab02fc018c0a700aa00c462280a700aa00c414881a88063043401880e70636066c0398c65051a30e2018c10d0062002c18d81c3005e079417a838b06620d4c17b83e700da0e2406e41e5857206a20e1c01703510436086800717b50436003810d076a01cc5e1410d800e002c1da810d00e62fb45d981c303d5043600381e517da04345f541e5800e0ed4106405580aa07920efc05b18b5015605380f100aa0e220cbcc4f05be31420a9c6a90e46086a05dc0bb189e31346288c4907fe03a42e381fc823b2ee46278c47032e3132053c0a7023a054c67841d187f2037c14a41539a02342400382dd03a2066c0ef803902a60f320efc00b00d630aa0e8c06b17d1047608e8cf3014e04741cd809b054e0ef4098411d8226029c0038bdb000e002c1da8209176a00e41dc40a7814e04720a3c35d03a20bc4108414585ba342c6848d031a0e08a42e38096823b0b7407840a783ca029c0a8825719fd029e10480a6819f09a402e40a7857e029c05fc39b01e1029e31980bf014e321a05fc0030da6031c6958d1d1a5208ec05f8692814f17dc123834903be062c08981bb019e051c08e805d059e051405342bf872603c2153c14d054d070e1cc81c2856333341318cc085530f1c66640dd87320372153c03903f5037601c80dc8533141c60f425b9836308c61282a7180106fe0df8d0e84a30e2c17c8318849b157412d852506ca0d6415482be845f013c35a421b87fe0c9410d867a82ef0d7c0bb4219845e18841b541ed8aba09420a8c4450a12068202ec1ff00b902fe1f383dd07220c5a040c081017d05060f6818c8263003c0058c28824b2f941e28c24805b00b418640a7803609a40538515024904061cb821880ab0ffc02a861b026101ae22280e2805701ac0158291006e0b8c60d406b998200ae01d8151053200ec015847d03f6091c0a080370202342c63c8d0900d63062080c00f0202112412682ed190904060078101190d05060fd8cbf049631a40a08100805700ec14c8393005607ec22482b107260a9c17f8d2280570a6401d839303f600ac0a9812d1a6d0ac60968d06853300ec14c815182a20b140fd429980760db40fd82c108fa091c01b82db08920a646848c791832002c11d42998a120a9c158829919090b6e68582db088e0abc612800b04990b6e1b48c2d05323242160c39307920b6c1608cf085b734b469882db1a650f261c9837a86db00ec199836d079211f41238cbf04960a34634436d99ba335c125836c858333e416c8cfc84930924068406b88060de40354197866e065c16043cd825231e21e4c201197d0b161c9814c805700ac69242998016040213ccc85190e0b64640416f87fe05ba050c0030141084e14c821307b1033e0a3840b0482033a021c3e900850996132862c83870f9c0e142018402331a0a0c141013508066608507040108ae19a830e83ef10040fb4201858a332a0cdc24701be09e423f8201033503760fd844701b908461158d8c832b065410843c78a0233121e2c00501e10f060ca80c4877b1b44185420f841e08ba1dcc14d17950ed62848be483cb0a44078415182a207921d9c03718890ebe0e280f0875b0df411443ab888a0682149c33305250d3e31f803c857b) (ReplayFast.packedGroup 6 0x6a005c02f072600f40538033008a00dc03583930016026a022c193072601ac69282d118a100ce1c98048805f00f400e80a700a205fc017828505220e341c4819305ae0abc02e82dd032a0ed4019833b036d00be00e803d014e01440178d171a1a344c68a81930556025c2fe83310d220c5463d836f00ba025403b803b194900be00e803d014e0144023802f0092064c04f809b1ab6136c022800b00c2306401d825a801730940058086809301ac68e402f803a029c01e804700a201240c9809f0152356c26d8d63005e0164030c5ed037a01841b7822880c30c9c18a405998462fc41068311028a01745fe402f815a17f40c9802f01c201740a240499a3a307400580030555011e17a81eb07160cc41f3807f0aa2011c0c982eb09cd011e1078d1c808b0eec14d805d085e104c18f828e807b0074053803d07260a44128824f05720e2416e800b0006054a01ec01d008e00f402280591a21011600e80a7008e00f4022804900b30e5c04c809d1a961ae41908331062a0dbc2ea4049983e002c0d480ef06e6312a01ec31b007a01dc0d48196808f011c12b8d00808f011c03a80ba808f011412b80b2808b007417a81eb068a0f9c02282f50662094402380991a960e5c1904047806e06a462540459a16083c680403d80c2020200ec03d02da0074064403d808e005c01e80a702fe02b42fe80451a3234846878d051a3e111414683b718fe08cc031803317bd01160238017013e356c01e80a7008a34340c9861f070a01da022c0a7008e005c04f8d5b007a011402481930c3e02a46b180ad0bfa138c0bf8059088a01b414683b7010608cc037803700760d5c600825908fd01be0198c2e80db064c68385ab0162087c3458d0880b3309401b80af18a101266818d1d088a01a40418375188d011600b809f1ab601140248059088a01b40418037023901666858d2917ca065469540498506027c6ad8d1d1a3601245ee4047807a029c05b80590c720f9c231836f002e02a46b18047007607ec0fa8d0f03d206fc03d405980b2005c037803b00d601f2037c01700dd02de00b803d016e00dc023c09b00ee1af405d846306de0b840238c5081770b8468540b7806e02da024c007088a012205bc0a7002e00f4037c07700de31240d48d0480ef34040d48c4480df026c35e80991a9601b42e4819680db027c6ad8d0b1a0e2f642228191000e01260ba80b0807b029c01e804900b3343c68b8d13183606fc1294049802e0b8c1048c24808b0a0c30f8c1d176230946108171088a087c058403d814e095c00b8037007a345c6868c450326031468880991a82064c68a80bf0d2231ea01ec017054d00be64386911a55004601e8077045a05ec0c78049002231ec6868d13022a3452008c077007a08b40bd818f00920044142838d055e0e2420080fc802301dc01e822d02f6063c024817d039a10541b8805102fe004401781af02c2016401d804504f201b405d405981ae01b4617829f19090046116817b01820044130826d043a03fc052404998f2341c6818d0105ae3422022c03b00b20cfc072810502960ec42e684a8807b0124037807706e202cc01e8d1718f608b42c58d1502fa063c0c28407047209940b0839505de344201ec37100ee0124059805101ba00f403780b707260abc15c83b50aba00141668045017a039a05bc07700a201240378371045a162c0be8d8d031e07340b0812704fa033a059cd0b1832340416e8bd9088a001405b80b30d72358c10c40e18352314200dc149003501de03b837102fe08b40be80e30182032e008823f01c20c0405280fb0195038e11681af03ae0584122827d043901f66128be501c632b203bc0dd009201bc1b88051045a162c038817d06c20584122821d058609bc1a7807d00ee034206ec383038101c6037822d00e205f410e824502c102f60f385cd0a9100d601a8257017a0374116817b031e03ac142829107120e3416b82ae81d705fc089822d02f6004413680ab07ce063c0618c7b05a6345206ec37102fe08b406e803b0226030206ec22d02f6063c0be81c906e201440bf80d70726039c089801102120ed4174826d01560fcc0ff854f033e127c194833100e6309206bc17b031e321c1698d2a806b095c01a80c900a20dc402e80d701ba00ec1b8817f045a0302071c00501dd03761c9806b188a2f6c68683c11a21035e1c9803502490176319825500b9032600b8d2100d6343a053c24b00aa00ec19980e3198102060288251055a0d341aa8351049a051c08281e107620a2a030c0510aba0ab41a6835506a2041414783b10292152c068818700c10076040801d014d03060bd81a50021007600e80c881770dec656401d8182142c116858b02fa063c05d8037056e0874119850b002e007205dc22d02fa06f428580bb188501c6116827d00e1033e13d821c817b05fc05e40c9988a00ec01b8d17194a306c1be8094818305fc28580bd84ae0302053c05500760ccc01b850b0552035c1be8c028103029c2858017017a0202045c1ab045a05f41ad82b703aa029410e82e701be022a053c06700aa029c285817f0183044c116817d02f60044105826104da0ba417881d5043a046c13f40bd835201ac68040818a060202053c2570a06029c0d48d00814f095c05380ae81630074099823305f902be2818d2b1a2e083468540a78a02))) (q (ReplayFast.packedGroup 6 0x16ec1ce801700ee1b440008ca119e6111c00d40018cbe057c183802302ae0002018c00f002a01440278031012a3282027cd0119c609dc1168d8f0b760212018c0510022327c13b8cab1952013c633401582da00ac00a8cde801f00740fd8031038a00fc01b8055001e33cc67f8035012602560248cf0812733cc14f8cfc806319e4018408b80160c22040c137010102261218154810b081c0428d6c80970ba40254087803a07ea035c00500d502166c484330659004e0b9818b0026062200cc2270031020e0908c3e80430fa40104081874a001a025c2e70596012a023c379008d01fe03f825719bd01fe1bc8ce3008f33ac1f48021001a011c1d4402d80e230fa001c003005901f600180d480f7000c1bd4071800606a2035c00301dd018e001810e80bb000c031405b8006034a02cc003012d013600182168093000c0a6404780060772021c003015100f6001809c8063000c05640158006042a008c0030275000601e8c4300860054023800100b20e740184001807a310c021804700b2100400a839d0006313404d80d90002197c1f3832306620c5c0084031977a316c63080030061010e00a81370086005413b8003007a310c00a8c31176e30e40c581a3058e30ca021c03d188600541238c3118720ffc1168003048e08cc00a817b03460d2a01ec015045a000c00a803d0446063c1358331189a017401e8257188d00f60018049037a00540048c4d026e31446c7804d0486091c0b182b3007a016c0358bef008630d2035c003009e06cc5fb8c630e0603b202dcc4d0012317418980e8809f000c09a404d809200546c78117031501260be8014808f08b400a4009989a011c0248059002a01340b38009009e317c0ef8bbc809f000c04d806b009d016609b8014809b005409b80470092005403881cf077e01340b4805b18ad0136001809b044a02a414b804d00b601640508bbc80b72eec02d8c5480e3011c02482b3009a01c45dd8bf300f306b400b40718006011c054809b052e08946228059802a04f41988111066a0f0c5e2857f02de2f0a026c00318be2f0462b83e90455011e02c8049188601341098015026e011c091822300e218fc1598006809b00540d1804c80e30a8c144852a809b01340c54047808e116424e84bd07a1016602c8c4280bb025c6274059802a002409b8c45000602a404d8d630616013e5e281ad17f1013600a8189059207bc0e48178802300445dd4049802a04dc6c7822302ce01c40f181b9031900f601e8c52808f0974195403d80060acc1d58c588033000c04f40178006026a008c335066e3152004c63f00320bd41c581cf002207aa003c0f100070a4401e8059050a0e6c023804d0056000c2848507002e349416e837104d6093c15c833107120e3400284030112031a001c047000600240244003808e000c0028017000e0ae41b8839a800f011c00180070495000e1488003055e02141c4404d871e002c0268047000e013c1cd405980060aba026c01d0495012602480468007000c1cd803d808e0024027400380160e3c015804d002e01e41c5804702ce0e4c1a4803d04460bc40c782cd0aa20ae416e838d000a000a026c00b04d6005c03c8387070601741c5836f008e0d0c082840d00b200ac111832f02ca129403d817d037a0a64026810280f7005c28a824900e1016600b8079070e017402c40798726002c03c802b071d01e60058017071e00f40e68118807b18041a480b904820d240ce818a8007011c19b8003007901d60b3802a80bf308c0398c4e80930cd40bb805e808f0a440238075003a092c0078048808f011c03a407797c62f745ec8be117b601e45eb4075871e01b41da4071833a0584303406f977200ec5e4406d826e00aa030c03b193d01662838ce880a300ac65d404f8522012606d8284808f002c1cd4045803a32f201ec6ff09cd009622282bc803b009400e822d02fa18fc0de803d008a344c0cc8d0e808b0074116863f002e11140968d1f027200e4654403d803a08b431f80251a2e34a469081f9007232b2017c231039605f2012c00b19e633fc2228cfb003a0094099825f19ed00960058cf319fe09cc116817b02fa087467e818f038e072c130803d0172091463b401d804a08b40be81bd003a0a4460d8379005d0076012822d02f6063c00e8045184a308c01e8bfc808b00341bc80450a12111405a8d27007a320a022cd29190e03e4695401d804a002c0bf801d074e01146108c250572308c1f482ed01360c3c60c86d104290116116817d037a0de40228509088a08bc1724045845a05ec0c78d291a562f941f48091020e047c049838d1a4201c416a403d867a0c4200ec22d02f600740454025845a05ec0c7800b02fe33cc60b8cff19fa0e6c222803d008a33c40238049007632841bf8c77003a2f5c01282ba809333f4679822d047631dc00e834f00e2032a023ccf3045a0e940da801d080631da022c00b19fa33cc67f839b05bd00f66798cf7075a33fa01ac381188100ce1cb8cf8805f013c04f4025800a000a00ec1af01be05f431f80a5015607340b0833f08f60fdc21681430199006e1b383e48023028c01480648017002c00e850b006a0042005c03d003a029c0178393015a17f40058d171a1a344c688819305a2311468a85810b7e025c348802503020cc463d83f904660c5418b80d10706) (q (ReplayFast.packedGroup 5 0x338a000c009000632f400e8cdf026e00245eb800b002a000419b8009009a33f2005c009001600240018cbd003a020466f400b809200e465040098002004400a800b003a004c016800b0022005400c8071007a005c0048c4917e21ae40d681011772023c6254019807201c403d8c3a802701ec0058013006e00ec0338c01002e06b409b806e8027002c00e807b00c1004600180a70022004c09b80490036006403c806e803700dc01c8c3a8033300401d8bf08027007461f803b006e327c609806300d62f52008c01d00220bcc67740118446063c1358331026e019c008807317c201645f1401189ba003c111818f04d60cc409b8bb11842016402f4001800233d40018cc3003a33940368bdd002200e403d8ca6802301e460e4001800601d4000804519bd000603a80010006010400e807100f6005464f801906810006000800b003a095c00a8cef05b233b2005c003014d000600180a7003a30fc674803b0001000e0b6802b0006002c0098006801705b401580030016004400d800d19fd006e006803f0086358c01a826300a6060c2ff8014801b0c14006401980fe3392001ccef19c60bcc00140159a02005467882f31a1500566808d0707d2030c6854013803a002c0e2400f805e088c15a819d003e012c007840d0491003e01b822304d600a412a8d8f026e003c00980150502366c0324015814636f2007c17d00ae3632006c0030022003c00e8039038a00540068cbd182e33fc22280170452060c03486d106de0e5467b808d17ae03cc678803303da0a2a00ac01d0072071400a8039001b036c61083790019005600e81c5197a33ec67a819319fe0064222821f002a2f5c67e817f003a32f467a819305ae016463b833101be009c11f82a10c31005600e8cbd00ba33fa001c00f0006337c01c80810055000e008800f0072000c015801a800700e41168003073a006a001c22d00060de46098c1d184205ec2dd83e9002a063c0488bb0800708b400d82770b7600540b480031a3a08f463e401b808e304a00acd2b1846009469340038006003460985bb176100360068229004234a2008ccf3001e00e460d805b00fa34041cc803b1889003e000801b001e00540088cf31a2200f435c8d170606080c1cf83b31835004600d800f002a0004011801119f1008e011801d0036003c2238015002232f40908c41006e022c00340238036003c2238015000233a466f8047182600dc041401580360052000c001003700ac09b8d8f04ee08b40bd817d1b1a0a94044819c8003000400ac00f00f6002c671400f810e327a000c00f0002338c64f801119bd0006018800f002a014418d8277045a) (ReplayFast.packedGroup 1 0x3400380010006330400e8ce30016068c679800917b6001460d8037188a01c40078014801700040018cc1003a088c67140098002000c660801d026e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24704 : (runProg 6 (evenMask 217) (s24704,get4 s24704 0) p24704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h85 h89 h101 h114 h115 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s24704 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4940,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z1221 32),Z5580,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2204,(R (R Z6934 u21 21) u85 85),Z2204,Z2204⟩,Z3333⟩,⟨⟨Z354,Z5034,Z354,Z354⟩,⟨Z1519,Z5816,Z1519,Z1519⟩,⟨(R u112 Z2390 112),(R (R Z7339 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3574⟩,⟨⟨(R u69 Z653 69),Z5184,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u96 Z1657 96),(R Z6164 u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2686 49),(R (R (R Z7653 u21 21) u85 85) u105 105),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3810⟩,⟨⟨(R Z958 u51 51),Z5347,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1950,(R Z6596 u123 123),Z1950,Z1950⟩,Z3054,Z4649⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4960,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1325,Z5658,Z1325,Z1325⟩,⟨(R u48 Z2249 48),(R (R (R Z6979 u21 21) u85 85) u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3395⟩,⟨⟨(R u74 Z501 74),Z5063,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1557 96),Z5867,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),(R (R Z7424 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3642⟩,⟨⟨(R u74 Z714 74),Z5212,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6328,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2780,(R (R (R Z7681 u21 21) u85 85) u125 125),Z2780,Z2780⟩,Z3856⟩,⟨⟨Z1018,Z5376,Z1018,Z1018⟩,⟨Z1995,(R Z6686 u125 125),Z1995,Z1995⟩,Z3109,Z4757⟩⟩,⟨⟨⟨Z258,Z4983,Z258,Z258⟩,⟨Z1394,Z5711,Z1394,Z1394⟩,⟨(R u37 Z2310 37),(R (R Z7108 u21 21) u85 85),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3451⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5092,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),Z5992,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z7505 u21 21) u85 85) u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3672⟩,⟨⟨Z749,Z5265,Z749,Z749⟩,⟨Z1845,(R (R Z6404 u21 21) u85 85),Z1845,Z1845⟩,Z2822,Z3878⟩,⟨⟨(R Z1116 u21 21),Z5459,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2039 48),Z6744,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3224,Z4875⟩⟩,⟨⟨⟨Z289,Z5012,Z289,Z289⟩,⟨(R u96 Z1444 96),Z5759,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2352 48),(R (R Z7156 u105 105) u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3510⟩,⟨⟨(R u74 Z594 74),Z5143,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1636 32),Z6066,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2646,(R (R Z7569 u21 21) u85 85),Z2646,Z2646⟩,Z3759⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5305,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u37 Z1879 37),(R (R (R Z6484 u21 21) u85 85) u122 122),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2891,Z4249⟩,⟨⟨Z1184,Z5540,Z1184,Z1184⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6826 u21 21) u85 85) u122 122),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3306 96) 112),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4944,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1236 96),Z5586,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2214,(R Z6952 u105 105),Z2214,Z2214⟩,Z3341⟩,⟨⟨Z360,Z5044,Z360,Z360⟩,⟨(R u32 Z1523 32),Z5833,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2404 48),(R Z7360 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3613⟩,⟨⟨(R u69 Z664 69),Z5192,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨Z1727,Z6272,Z1727,Z1727⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R (R Z7658 u21 21) u85 85) u123 123),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3826⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5357,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1968,(R (R Z6644 u105 105) u122 122),Z1968,Z1968⟩,Z3067,Z4689⟩⟩,⟨⟨⟨Z186,Z4969,Z186,Z186⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5669,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2260 48),(R Z7000 u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3425⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5067,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1561 96),Z5871,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2453,(R (R (R Z7431 u21 21) u85 85) u122 122),Z2453,Z2453⟩,Z3651⟩,⟨⟨Z724,Z5225,Z724,Z724⟩,⟨(R (R Z1812 u97 97) u115 115),Z6352,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R (R Z7686 u21 21) u85 85) u122 122) u125 125),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3861⟩,⟨⟨Z1025,Z5389,Z1025,Z1025⟩,⟨Z2010,(R Z6700 u125 125),Z2010,Z2010⟩,(R Z3131 u57 57),Z4767⟩⟩,⟨⟨⟨Z267,Z4993,Z267,Z267⟩,⟨Z1403,Z5720,Z1403,Z1403⟩,⟨Z2314,(R (R Z7113 u21 21) u85 85),Z2314,Z2314⟩,Z3456⟩,⟨⟨Z557,Z5101,Z557,Z557⟩,⟨(R u96 Z1603 96),(R Z6020 u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z7509 u21 21) u85 85) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3697⟩,⟨⟨Z768,Z5270,Z768,Z768⟩,⟨Z1852,(R Z6440 u122 122),Z1852,Z1852⟩,(R (R Z2835 u115 115) u117 117),Z3883⟩,⟨⟨Z1134,Z5470,Z1134,Z1134⟩,⟨(R u48 Z2047 48),(R (R Z6781 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3235,Z4905⟩⟩,⟨⟨⟨Z308,Z5016,Z308,Z308⟩,⟨(R u96 Z1451 96),Z5767,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2362 48),(R (R Z7308 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3527⟩,⟨⟨Z618,Z5147,Z618,Z618⟩,⟨(R u96 Z1644 96),(R Z6092 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7574 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5312,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),Z6536,(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,Z2962,Z4457⟩,⟨⟨(R Z1195 u85 85),Z5544,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2144,(R Z6855 u125 125),Z2144,Z2144⟩,Z3318,Z4928⟩⟩⟩,⟨⟨⟨⟨Z141,Z4948,Z141,Z141⟩,⟨(R u96 Z1244 96),Z5610,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2237 u105 105),(R Z6958 u125 125),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3372⟩,⟨⟨Z379,Z5053,Z379,Z379⟩,⟨(R u32 Z1533 32),Z5849,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2409 48),(R (R Z7397 u123 123) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3617⟩,⟨⟨(R Z692 u10 10),Z5196,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6294,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2749,(R (R (R Z7669 u21 21) u85 85) u105 105),Z2749,Z2749⟩,Z3830⟩,⟨⟨Z992,Z5363,Z992,Z992⟩,⟨(R Z1974 u101 101),Z6660,(R Z1974 u101 101),(R Z1974 u101 101)⟩,Z3078,Z4721⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4973,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1350 74),Z5692,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2274 112),(R Z7061 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3433⟩,⟨⟨Z512,Z5071,Z512,Z512⟩,⟨(R u32 Z1575 32),Z5895,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2462 48),(R Z7451 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3658⟩,⟨⟨Z738,Z5247,Z738,Z738⟩,⟨Z1818,(R (R Z6356 u21 21) u85 85),Z1818,Z1818⟩,⟨Z2791,(R Z7765 u125 125),Z2791,Z2791⟩,Z3866⟩,⟨⟨Z1030,Z5397,Z1030,Z1030⟩,⟨Z2023,(R (R Z6719 u21 21) u85 85),Z2023,Z2023⟩,Z3181,Z4779⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4997,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u32 Z1419 32),Z5743,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2343 u101 101) u105 105),(R (R (R Z7117 u21 21) u85 85) u125 125),(R (R Z2343 u101 101) u105 105),(R (R Z2343 u101 101) u105 105)⟩,Z3467⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5122,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),Z6040,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2483 112),(R Z7532 u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3704⟩,⟨⟨Z773,Z5275,Z773,Z773⟩,⟨Z1858,(R (R Z6454 u21 21) u85 85),Z1858,Z1858⟩,Z2840,Z4037⟩,⟨⟨(R Z1142 u85 85),Z5484,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2061 112),(R Z6803 u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3260 u123 123) u125 125),Z4910⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5020,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),Z5785,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2376 112),(R Z7318 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3533⟩,⟨⟨Z634,Z5156,Z634,Z634⟩,⟨(R u96 Z1648 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2674,(R (R Z7643 u21 21) u85 85),Z2674,Z2674⟩,Z3769⟩,⟨⟨(R Z907 u50 50),Z5330,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u37 Z1927 37),(R Z6564 u123 123),(R u37 Z1927 37),(R u37 Z1927 37)⟩,Z3006,Z4529⟩,⟨⟨Z1199,Z5550,Z1199,Z1199⟩,⟨(R Z2162 u10 10),(R (R Z6889 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3322,Z4932⟩⟩⟩,⟨⟨⟨⟨Z158,Z4952,Z158,Z158⟩,⟨(R u121 (R u89 Z1287 89) 121),Z5628,(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z6973 u21 21) u85 85),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3385⟩,⟨⟨Z404,Z5058,Z404,Z404⟩,⟨(R u96 Z1547 96),Z5862,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),(R Z7404 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3632⟩,⟨⟨(R Z697 u10 10),Z5201,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6310,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R Z2759 u50 50),(R (R Z7673 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3850⟩,⟨⟨Z1014,Z5368,Z1014,Z1014⟩,⟨(R u37 Z1990 37),(R Z6672 u125 125),(R u37 Z1990 37),(R u37 Z1990 37)⟩,(R Z3103 u123 123),Z4734⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4977,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1380,Z5704,Z1380,Z1380⟩,⟨(R u112 Z2281 112),(R Z7066 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3439⟩,⟨⟨Z531,Z5078,Z531,Z531⟩,⟨(R u32 Z1579 32),(R Z5951 u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2471 48),(R (R Z7487 u122 122) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3665⟩,⟨⟨Z742,Z5259,Z742,Z742⟩,⟨Z1834,Z6380,Z1834,Z1834⟩,Z2801,Z3874⟩,⟨⟨Z1040,Z5416,Z1040,Z1040⟩,⟨(R Z2027 u101 101),(R (R Z6736 u21 21) u85 85),(R Z2027 u101 101),(R Z2027 u101 101)⟩,(R Z3208 u125 125),Z4848⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5002,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u32 Z1430 32),Z5749,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2348,(R Z7136 u125 125),Z2348,Z2348⟩,Z3500⟩,⟨⟨(R Z588 u10 10),Z5137,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1628 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u49 Z2501 49),(R (R Z7551 u105 105) u125 125),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3716⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5293,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1866,(R (R (R Z6468 u21 21) u85 85) u105 105),Z1866,Z1866⟩,Z2865,Z4177⟩,⟨⟨Z1148,Z5511,Z1148,Z1148⟩,⟨(R u112 Z2073 112),(R (R Z6820 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u48 (R u32 Z3280 32) 48),Z4916⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5030,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R Z1489 u25 25),Z5792,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2386 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3564⟩,⟨⟨(R u69 Z646 69),Z5167,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u96 Z1653 96),Z6148,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7648 u21 21) u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3793⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5342,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1931 37),Z6580,(R u37 Z1931 37),(R u37 Z1931 37)⟩,(R (R Z3021 u51 51) u57 57),Z4609⟩,⟨⟨(R u32 Z1215 32),Z5564,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R Z6900 u125 125),Z2189,Z2189⟩,Z3326,Z4936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z4941,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u96 Z1229 96),Z5581,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2205,(R (R Z6947 u21 21) u85 85),Z2205,Z2205⟩,Z3335⟩,⟨⟨Z356,Z5035,Z356,Z356⟩,⟨(R u32 Z1520 32),Z5819,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2401,(R (R (R Z7340 u21 21) u85 85) u122 122),Z2401,Z2401⟩,Z3589⟩,⟨⟨Z654,Z5185,Z654,Z654⟩,⟨(R u96 Z1658 96),(R Z6166 u125 125),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 (R u37 Z2687 37) 49),(R (R Z7654 u21 21) u85 85),(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,Z3816⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5353,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1962,(R Z6598 u125 125),Z1962,Z1962⟩,Z3055,Z4661⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4966,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1328 u10 10) u25 25),Z5665,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u48 Z2254 48),(R (R (R Z6980 u21 21) u85 85) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3397⟩,⟨⟨(R u74 Z504 74),Z5064,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1558 96),Z5868,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),(R (R Z7425 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3644⟩,⟨⟨(R u74 Z715 74),Z5213,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6332,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z7683 u21 21) u85 85) u123 123),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3857⟩,⟨⟨Z1019,Z5379,Z1019,Z1019⟩,⟨Z1997,(R Z6688 u125 125),Z1997,Z1997⟩,Z3115,Z4760⟩⟩,⟨⟨⟨Z261,Z4985,Z261,Z261⟩,⟨(R u89 Z1397 89),Z5712,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2311,(R (R Z7109 u21 21) u85 85),Z2311,Z2311⟩,Z3452⟩,⟨⟨Z544,Z5094,Z544,Z544⟩,⟨(R u96 Z1600 96),(R Z6004 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2476 112),(R (R Z7506 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3675⟩,⟨⟨Z762,Z5266,Z762,Z762⟩,⟨Z1846,Z6412,Z1846,Z1846⟩,Z2823,Z3879⟩,⟨⟨(R Z1119 u21 21),Z5464,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2041 48),(R Z6746 u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3226,Z4900⟩⟩,⟨⟨⟨Z293,Z5013,Z293,Z293⟩,⟨(R u96 Z1445 96),Z5760,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2359 48),(R Z7165 u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3512⟩,⟨⟨(R u74 Z595 74),Z5144,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1640 32),(R Z6074 u105 105),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2647,(R (R (R Z7571 u21 21) u85 85) u105 105),Z2647,Z2647⟩,Z3760⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5306,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u37 Z1885 37),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2892,Z4301⟩,⟨⟨Z1192,Z5541,Z1192,Z1192⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6827 u21 21) u85 85) u123 123),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3309 96) 112),Z4925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4945,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1238 96),Z5588,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2224,Z6953,Z2224,Z2224⟩,Z3351⟩,⟨⟨Z365,Z5046,Z365,Z365⟩,⟨(R u32 Z1530 32),Z5834,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2405 48),(R Z7392 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3614⟩,⟨⟨(R Z667 u73 73),Z5193,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1730,Z6276,Z1730,Z1730⟩,⟨Z2734,(R (R (R Z7659 u21 21) u85 85) u125 125),Z2734,Z2734⟩,Z3827⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5358,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1969,(R (R Z6648 u105 105) u123 123),Z1969,Z1969⟩,Z3068,Z4697⟩⟩,⟨⟨⟨Z187,Z4970,Z187,Z187⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5671,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2261 48),(R Z7008 u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3427⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5068,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1572,Z5872,Z1572,Z1572⟩,⟨(R u48 Z2456 48),(R (R (R Z7432 u21 21) u85 85) u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3653⟩,⟨⟨Z735,Z5230,Z735,Z735⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6353 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z2786 u114 114),(R (R (R (R Z7687 u21 21) u85 85) u123 123) u125 125),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3862⟩,⟨⟨Z1027,Z5390,Z1027,Z1027⟩,⟨Z2020,(R (R Z6708 u122 122) u125 125),Z2020,Z2020⟩,Z3163,Z4769⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4994,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1411 u123 123),Z5727,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u37 Z2315 37),(R (R Z7114 u21 21) u85 85),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3460⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5104,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1604 96),(R Z6024 u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7510 u21 21) u85 85) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3699⟩,⟨⟨Z770,Z5271,Z770,Z770⟩,⟨Z1854,(R Z6444 u123 123),Z1854,Z1854⟩,(R (R Z2836 u115 115) u117 117),Z3884⟩,⟨⟨Z1138,Z5473,Z1138,Z1138⟩,⟨(R u48 Z2048 48),(R Z6792 u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3236,Z4906⟩⟩,⟨⟨⟨Z309,Z5017,Z309,Z309⟩,⟨(R u96 Z1452 96),Z5771,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2363 48),Z7311,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3528⟩,⟨⟨Z621,Z5151,Z621,Z621⟩,⟨(R u96 Z1645 96),(R Z6096 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2671,(R (R (R Z7575 u21 21) u85 85) u122 122),Z2671,Z2671⟩,Z3764⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5317,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),Z6548,(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,Z2965,Z4489⟩,⟨⟨(R Z1196 u85 85),Z5545,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2158 u10 10),(R Z6876 u123 123),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3319,Z4929⟩⟩⟩,⟨⟨⟨⟨Z152,Z4949,Z152,Z152⟩,⟨(R u96 Z1245 96),Z5611,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2238 u105 105) u123 123),(R (R Z6959 u21 21) u85 85),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3375⟩,⟨⟨Z380,Z5055,Z380,Z380⟩,⟨(R u32 Z1534 32),Z5852,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2410 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3618⟩,⟨⟨(R Z693 u10 10),Z5197,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1749,Z6296,Z1749,Z1749⟩,⟨Z2750,(R (R (R (R Z7670 u21 21) u85 85) u105 105) u122 122),Z2750,Z2750⟩,Z3831⟩,⟨⟨Z993,Z5365,Z993,Z993⟩,⟨Z1976,(R Z6664 u122 122),Z1976,Z1976⟩,(R (R Z3099 u122 122) u123 123),Z4725⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4974,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1360,Z5697,Z1360,Z1360⟩,⟨(R u112 Z2275 112),Z7062,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3434⟩,⟨⟨Z518,Z5072,Z518,Z518⟩,⟨(R u32 Z1576 32),(R (R Z5906 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2463 48),(R Z7452 u125 125),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3660⟩,⟨⟨Z739,Z5253,Z739,Z739⟩,⟨Z1821,Z6362,Z1821,Z1821⟩,⟨Z2795,(R (R Z7768 u123 123) u125 125),Z2795,Z2795⟩,Z3868⟩,⟨⟨Z1031,Z5403,Z1031,Z1031⟩,⟨(R Z2024 u101 101),(R Z6729 u123 123),(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z3182,Z4805⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4999,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u32 Z1420 32),Z5744,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z7130 u105 105),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3488⟩,⟨⟨Z565,Z5127,Z565,Z565⟩,⟨(R u96 Z1608 96),Z6044,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2484 112),Z7535,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3706⟩,⟨⟨Z774,Z5280,Z774,Z774⟩,⟨Z1859,(R (R Z6456 u21 21) u85 85),Z1859,Z1859⟩,Z2841,Z4073⟩,⟨⟨(R Z1143 u85 85),Z5501,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2064 112),(R Z6805 u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3261 u125 125),Z4911⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5021,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨Z1466,Z5786,Z1466,Z1466⟩,⟨(R u112 Z2377 112),(R Z7319 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3534⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5157,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),(R (R Z6124 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R (R Z7645 u21 21) u85 85) u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3771⟩,⟨⟨Z920,Z5337,Z920,Z920⟩,⟨(R u37 Z1928 37),(R Z6566 u125 125),(R u37 Z1928 37),(R u37 Z1928 37)⟩,Z3009,Z4541⟩,⟨⟨(R Z1200 u85 85),Z5561,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u74 Z2177 74),Z6891,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3323,Z4933⟩⟩⟩,⟨⟨⟨⟨Z159,Z4956,Z159,Z159⟩,⟨(R u121 (R u89 Z1293 89) 121),Z5649,(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨Z2242,(R (R (R Z6975 u21 21) u85 85) u105 105),Z2242,Z2242⟩,Z3392⟩,⟨⟨Z405,Z5059,Z405,Z405⟩,⟨(R u96 Z1548 96),Z5864,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),(R Z7409 u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3635⟩,⟨⟨(R u74 Z702 74),Z5203,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1765,Z6312,Z1765,Z1765⟩,⟨Z2774,(R (R (R Z7675 u21 21) u85 85) u122 122),Z2774,Z2774⟩,Z3852⟩,⟨⟨Z1015,Z5373,Z1015,Z1015⟩,⟨(R u37 Z1991 37),Z6676,(R u37 Z1991 37),(R u37 Z1991 37)⟩,(R Z3104 u122 122),Z4736⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4978,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R Z1381 u25 25),Z5706,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2285 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3443⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5080,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z5956,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2472 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3666⟩,⟨⟨Z743,Z5260,Z743,Z743⟩,⟨Z1839,(R (R Z6401 u21 21) u85 85),Z1839,Z1839⟩,Z2807,Z3875⟩,⟨⟨Z1041,Z5417,Z1041,Z1041⟩,⟨Z2028,Z6738,Z2028,Z2028⟩,(R Z3210 u122 122),Z4854⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5004,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u32 Z1431 32),Z5752,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2349 48),(R Z7152 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3503⟩,⟨⟨Z590,Z5138,Z590,Z590⟩,⟨(R u32 Z1629 32),(R (R Z6056 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z7563 u125 125),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3733⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5298,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1869,(R (R Z6472 u21 21) u85 85),Z1869,Z1869⟩,Z2866,Z4185⟩,⟨⟨Z1167,Z5520,Z1167,Z1167⟩,⟨(R u112 Z2074 112),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3283 32) 48),Z4921⟩⟩,⟨⟨⟨(R u69 Z342 69),Z5031,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u89 Z1498 89),Z5801,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2387 112),(R (R (R Z7336 u21 21) u85 85) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3566⟩,⟨⟨Z647,Z5173,Z647,Z647⟩,⟨(R u96 Z1654 96),Z6152,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2679 u115 115),(R (R (R Z7649 u21 21) u85 85) u122 122),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3794⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5344,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1932 37),Z6582,(R u37 Z1932 37),(R u37 Z1932 37)⟩,(R (R Z3023 u51 51) u57 57),Z4613⟩,⟨⟨(R u32 Z1216 32),Z5565,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2193,Z6918,Z2193,Z2193⟩,Z3327,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4942,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1232 96),Z5583,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2208,Z6949,Z2208,Z2208⟩,Z3337⟩,⟨⟨Z357,Z5036,Z357,Z357⟩,⟨(R u32 Z1521 32),Z5828,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7341 u21 21) u85 85) u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3591⟩,⟨⟨(R u69 Z658 69),Z5186,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1712,(R Z6168 u125 125),Z1712,Z1712⟩,⟨(R u49 Z2692 49),(R (R Z7655 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3821⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5355,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1963,(R Z6600 u125 125),Z1963,Z1963⟩,Z3056,Z4681⟩⟩,⟨⟨⟨Z184,Z4967,Z184,Z184⟩,⟨(R Z1329 u25 25),Z5666,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2255 48),(R (R (R Z6981 u21 21) u85 85) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3399⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5065,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1559 96),Z5869,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7427 u21 21) u85 85) u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3647⟩,⟨⟨(R u74 Z716 74),Z5217,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6340 u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z7684 u21 21) u85 85) u125 125),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3859⟩,⟨⟨Z1022,Z5380,Z1022,Z1022⟩,⟨Z2002,(R Z6696 u123 123),Z2002,Z2002⟩,Z3121,Z4762⟩⟩,⟨⟨⟨Z262,Z4991,Z262,Z262⟩,⟨(R u89 Z1398 89),Z5714,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u37 Z2312 37),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3454⟩,⟨⟨Z545,Z5097,Z545,Z545⟩,⟨(R u96 Z1601 96),Z6008,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2477 112),(R (R Z7507 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3677⟩,⟨⟨Z763,Z5267,Z763,Z763⟩,⟨Z1847,(R Z6424 u105 105),Z1847,Z1847⟩,Z2833,Z3880⟩,⟨⟨Z1121,Z5466,Z1121,Z1121⟩,⟨(R u48 Z2044 48),(R Z6747 u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3232,Z4903⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5014,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1446 96),Z5764,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2360 48),(R (R Z7172 u123 123) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3514⟩,⟨⟨(R u74 Z606 74),Z5145,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1642 32),Z6080,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2648,(R (R Z7572 u21 21) u85 85),Z2648,Z2648⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5308,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u37 (R Z1892 u33 33) 37),(R (R (R Z6490 u21 21) u85 85) u125 125),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,Z2958,Z4421⟩,⟨⟨Z1193,Z5542,Z1193,Z1193⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6828 u21 21) u85 85) u125 125),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3310 96) 112),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4946,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1241 96),Z5597,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2233,(R Z6956 u122 122),Z2233,Z2233⟩,Z3357⟩,⟨⟨Z377,Z5050,Z377,Z377⟩,⟨(R u32 Z1531 32),Z5836,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2407 48),(R Z7394 u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3615⟩,⟨⟨Z671,Z5194,Z671,Z671⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6284 u122 122),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2736,(R (R (R Z7667 u21 21) u85 85) u105 105),Z2736,Z2736⟩,Z3828⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5360,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1971 u101 101),(R (R Z6652 u105 105) u125 125),(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z3075,Z4701⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4971,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5679,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u112 Z2269 112),(R (R Z7036 u123 123) u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3428⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5069,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1573 32),Z5879,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2457 48),(R (R (R Z7433 u21 21) u85 85) u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3654⟩,⟨⟨Z736,Z5237,Z736,Z736⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6354 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2787,(R Z7740 u125 125),Z2787,Z2787⟩,Z3863⟩,⟨⟨Z1028,Z5393,Z1028,Z1028⟩,⟨Z2021,(R (R Z6712 u123 123) u125 125),Z2021,Z2021⟩,Z3175,Z4773⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4995,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1413,Z5728,Z1413,Z1413⟩,⟨Z2318,(R (R (R Z7115 u21 21) u85 85) u122 122),Z2318,Z2318⟩,Z3462⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5110,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),(R Z6026 u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7511 u21 21) u85 85) u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3701⟩,⟨⟨Z771,Z5272,Z771,Z771⟩,⟨Z1856,(R Z6446 u125 125),Z1856,Z1856⟩,(R Z2838 u115 115),Z3885⟩,⟨⟨Z1139,Z5476,Z1139,Z1139⟩,⟨(R u48 Z2050 48),(R (R Z6794 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3257,Z4907⟩⟩,⟨⟨⟨Z310,Z5018,Z310,Z310⟩,⟨(R u96 Z1456 96),Z5776,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2364 48),(R Z7313 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3530⟩,⟨⟨Z622,Z5152,Z622,Z622⟩,⟨(R u96 Z1646 96),(R Z6100 u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2672,(R (R (R Z7576 u21 21) u85 85) u123 123),Z2672,Z2672⟩,Z3765⟩,⟨⟨Z883,Z5319,Z883,Z883⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),Z6552,(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,(R (R Z2968 u50 50) u57 57),Z4501⟩,⟨⟨(R Z1197 u85 85),Z5546,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2159 u10 10),(R (R Z6883 u123 123) u125 125),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3320,Z4930⟩⟩⟩,⟨⟨⟨⟨Z153,Z4950,Z153,Z153⟩,⟨(R u89 Z1281 89),Z5612,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2239 u105 105) u123 123),Z6961,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3378⟩,⟨⟨Z386,Z5056,Z386,Z386⟩,⟨(R u32 Z1535 32),Z5858,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),Z7401,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3619⟩,⟨⟨(R Z694 u10 10),Z5198,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z6302 u21 21) u85 85),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2754,(R (R (R (R Z7671 u21 21) u85 85) u105 105) u123 123),Z2754,Z2754⟩,Z3832⟩,⟨⟨Z999,Z5366,Z999,Z999⟩,⟨Z1977,(R Z6668 u123 123),Z1977,Z1977⟩,(R (R Z3100 u122 122) u123 123),Z4729⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4975,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1370,Z5701,Z1370,Z1370⟩,⟨(R u112 Z2279 112),Z7063,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3436⟩,⟨⟨Z519,Z5074,Z519,Z519⟩,⟨(R u32 Z1577 32),Z5930,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2465 48),(R Z7454 u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3661⟩,⟨⟨Z740,Z5257,Z740,Z740⟩,⟨Z1822,Z6364,Z1822,Z1822⟩,⟨Z2796,(R (R Z7781 u105 105) u125 125),Z2796,Z2796⟩,Z3869⟩,⟨⟨Z1036,Z5405,Z1036,Z1036⟩,⟨(R Z2025 u101 101),(R Z6730 u125 125),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3184,Z4807⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5000,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u32 Z1425 32),Z5745,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R Z2346 u101 101) u105 105) u125 125),Z7131,(R (R (R Z2346 u101 101) u105 105) u125 125),(R (R (R Z2346 u101 101) u105 105) u125 125)⟩,Z3495⟩,⟨⟨Z574,Z5128,Z574,Z574⟩,⟨Z1624,Z6046,Z1624,Z1624⟩,⟨(R u112 Z2485 112),(R Z7537 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3708⟩,⟨⟨Z775,Z5284,Z775,Z775⟩,⟨Z1860,(R (R Z6460 u21 21) u85 85),Z1860,Z1860⟩,Z2862,Z4109⟩,⟨⟨(R Z1145 u85 85),Z5505,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2067 112),(R (R Z6806 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3264,Z4912⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5028,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨Z1482,Z5787,Z1482,Z1482⟩,⟨(R u112 Z2378 112),(R (R Z7320 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3542⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5160,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1651 96),Z6132,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7646 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3773⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5339,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u37 Z1929 37),(R Z6568 u125 125),(R u37 Z1929 37),(R u37 Z1929 37)⟩,Z3018,Z4549⟩,⟨⟨(R u32 Z1206 32),Z5562,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u74 Z2180 74),(R Z6894 u105 105),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3324,Z4934⟩⟩⟩,⟨⟨⟨⟨Z160,Z4957,Z160,Z160⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5652,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2243 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3393⟩,⟨⟨(R u74 Z497 74),Z5061,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1549 96),Z5865,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),(R Z7410 u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3639⟩,⟨⟨(R u74 Z703 74),Z5205,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6322 u105 105),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2775,(R (R (R Z7677 u21 21) u85 85) u125 125),Z2775,Z2775⟩,Z3854⟩,⟨⟨Z1016,Z5374,Z1016,Z1016⟩,⟨(R u37 Z1992 37),(R Z6680 u122 122),(R u37 Z1992 37),(R u37 Z1992 37)⟩,Z3107,Z4742⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u85 85) u101 101),Z4979,(R (R (R u69 Z244 69) u85 85) u101 101),(R (R (R u69 Z244 69) u85 85) u101 101)⟩,⟨(R u89 Z1388 89),Z5707,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2286 112),(R (R Z7083 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3445⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5083,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),(R (R Z5982 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2473 112),(R (R Z7502 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3668⟩,⟨⟨Z747,Z5263,Z747,Z747⟩,⟨Z1843,(R (R Z6402 u21 21) u85 85),Z1843,Z1843⟩,(R Z2810 u51 51),Z3876⟩,⟨⟨Z1095,Z5453,Z1095,Z1095⟩,⟨(R Z2029 u101 101),(R Z6741 u105 105),(R Z2029 u101 101),(R Z2029 u101 101)⟩,Z3211,Z4868⟩⟩,⟨⟨⟨Z287,Z5006,Z287,Z287⟩,⟨(R u32 Z1432 32),Z5757,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2350 48),(R Z7153 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3505⟩,⟨⟨(R Z591 u10 10),Z5139,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1633 32),Z6062,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2628,(R (R Z7566 u123 123) u125 125),Z2628,Z2628⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5303,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1870,(R (R Z6476 u21 21) u85 85),Z1870,Z1870⟩,Z2867,Z4205⟩,⟨⟨Z1173,Z5534,Z1173,Z1173⟩,⟨Z2084,(R (R Z6823 u21 21) u85 85),Z2084,Z2084⟩,(R u48 (R u32 Z3284 32) 48),Z4922⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5032,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1504 89),Z5813,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2388 112),(R (R Z7337 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3569⟩,⟨⟨Z648,Z5178,Z648,Z648⟩,⟨(R u96 Z1655 96),Z6156,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2680 u114 114),(R (R (R Z7650 u21 21) u85 85) u123 123),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3799⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5345,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1934 37),Z6584,(R u37 Z1934 37),(R u37 Z1934 37)⟩,(R (R Z3025 u51 51) u57 57),Z4633⟩,⟨⟨(R u32 Z1218 32),Z5571,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2202,(R (R Z6920 u21 21) u85 85),Z2202,Z2202⟩,Z3328,Z4938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4943,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1235 96),Z5585,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2209,Z6950,Z2209,Z2209⟩,Z3339⟩,⟨⟨Z359,Z5042,Z359,Z359⟩,⟨(R u32 Z1522 32),Z5832,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z7342 u21 21) u85 85) u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3595⟩,⟨⟨(R u69 Z659 69),Z5189,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨Z1723,(R (R Z6246 u21 21) u85 85),Z1723,Z1723⟩,⟨(R u49 (R u37 Z2693 37) 49),(R (R (R Z7657 u21 21) u85 85) u122 122),(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,Z3823⟩,⟨⟨Z967,Z5356,Z967,Z967⟩,⟨Z1967,(R Z6632 u105 105),Z1967,Z1967⟩,Z3066,Z4685⟩⟩,⟨⟨⟨Z185,Z4968,Z185,Z185⟩,⟨(R Z1333 u10 10),Z5667,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2259 48),(R Z6999 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3424⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5066,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),Z5870,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2437 112),(R (R Z7428 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3649⟩,⟨⟨Z721,Z5224,Z721,Z721⟩,⟨Z1796,(R Z6344 u123 123),Z1796,Z1796⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R (R Z7685 u21 21) u85 85) u122 122) u123 123),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3860⟩,⟨⟨Z1024,Z5381,Z1024,Z1024⟩,⟨Z2009,(R Z6698 u125 125),Z2009,Z2009⟩,(R Z3130 u57 57),Z4763⟩⟩,⟨⟨⟨Z263,Z4992,Z263,Z263⟩,⟨(R u89 Z1400 89),Z5715,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u37 Z2313 37),(R (R Z7112 u21 21) u85 85),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3455⟩,⟨⟨Z548,Z5100,Z548,Z548⟩,⟨(R u96 Z1602 96),Z6012,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2478 112),(R (R Z7508 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3680⟩,⟨⟨Z766,Z5268,Z766,Z766⟩,⟨Z1848,Z6428,Z1848,Z1848⟩,(R (R Z2834 u115 115) u117 117),Z3881⟩,⟨⟨Z1133,Z5467,Z1133,Z1133⟩,⟨(R u48 Z2045 48),Z6765,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3234,Z4904⟩⟩,⟨⟨⟨Z300,Z5015,Z300,Z300⟩,⟨(R u96 Z1450 96),Z5765,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2361 48),(R (R Z7295 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3515⟩,⟨⟨Z616,Z5146,Z616,Z616⟩,⟨(R u96 Z1643 96),Z6084,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7573 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3762⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5309,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),(R (R (R Z6492 u21 21) u85 85) u125 125),(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,Z2959,Z4449⟩,⟨⟨Z1194,Z5543,Z1194,Z1194⟩,⟨Z2136,(R Z6846 u123 123),Z2136,Z2136⟩,Z3317,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4947,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1242 96),Z5608,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6957 u123 123),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3359⟩,⟨⟨Z378,Z5052,Z378,Z378⟩,⟨(R u32 Z1532 32),Z5837,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),(R (R Z7396 u122 122) u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3616⟩,⟨⟨Z680,Z5195,Z680,Z680⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6288 u123 123),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2748,(R (R (R Z7668 u21 21) u85 85) u105 105),Z2748,Z2748⟩,Z3829⟩,⟨⟨Z989,Z5362,Z989,Z989⟩,⟨(R Z1972 u101 101),Z6656,(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z3077,Z4713⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4972,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1347 74),Z5686,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2273 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3432⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5070,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1574 32),Z5883,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2458 48),(R Z7446 u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3656⟩,⟨⟨Z737,Z5242,Z737,Z737⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6355 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2789,(R (R Z7753 u105 105) u125 125),Z2789,Z2789⟩,Z3864⟩,⟨⟨Z1029,Z5394,Z1029,Z1029⟩,⟨Z2022,Z6713,Z2022,Z2022⟩,Z3176,Z4775⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4996,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1414 32),Z5738,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R (R Z2342 u101 101) u105 105) u125 125),(R (R (R Z7116 u21 21) u85 85) u123 123),(R (R (R Z2342 u101 101) u105 105) u125 125),(R (R (R Z2342 u101 101) u105 105) u125 125)⟩,Z3465⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5116,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),Z6030,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2482 112),(R Z7529 u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3703⟩,⟨⟨Z772,Z5274,Z772,Z772⟩,⟨Z1857,(R Z6448 u125 125),Z1857,Z1857⟩,(R (R Z2839 u115 115) u117 117),Z3886⟩,⟨⟨Z1140,Z5480,Z1140,Z1140⟩,⟨(R u112 Z2058 112),Z6800,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3258 u123 123) u125 125),Z4909⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5019,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),Z5780,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2375 112),Z7314,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3531⟩,⟨⟨Z628,Z5154,Z628,Z628⟩,⟨(R u96 Z1647 96),Z6108,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2673,(R (R (R Z7577 u21 21) u85 85) u125 125),Z2673,Z2673⟩,Z3767⟩,⟨⟨(R Z906 u50 50),Z5327,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1924,(R Z6560 u122 122),Z1924,Z1924⟩,Z3005,Z4509⟩,⟨⟨(R Z1198 u85 85),Z5548,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2161 u10 10),Z6885,(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3321,Z4931⟩⟩⟩,⟨⟨⟨⟨Z154,Z4951,Z154,Z154⟩,⟨(R u121 (R u89 Z1284 89) 121),Z5624,(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨(R Z2240 u123 123),(R (R Z6972 u21 21) u85 85),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3384⟩,⟨⟨Z403,Z5057,Z403,Z403⟩,⟨(R u96 Z1546 96),Z5859,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),Z7402,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3620⟩,⟨⟨Z695,Z5199,Z695,Z695⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z6304 u21 21) u85 85),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R Z2755 u50 50),(R (R (R (R Z7672 u21 21) u85 85) u105 105) u125 125),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3842⟩,⟨⟨Z1005,Z5367,Z1005,Z1005⟩,⟨(R u37 Z1989 37),(R Z6670 u125 125),(R u37 Z1989 37),(R u37 Z1989 37)⟩,(R (R Z3101 u122 122) u123 123),Z4733⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4976,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1379,Z5703,Z1379,Z1379⟩,⟨(R u112 Z2280 112),(R Z7065 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3437⟩,⟨⟨Z522,Z5077,Z522,Z522⟩,⟨(R u32 Z1578 32),Z5934,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2468 48),(R Z7460 u125 125),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3663⟩,⟨⟨Z741,Z5258,Z741,Z741⟩,⟨Z1828,Z6368,Z1828,Z1828⟩,⟨Z2797,(R (R Z7795 u122 122) u125 125),Z2797,Z2797⟩,Z3870⟩,⟨⟨Z1037,Z5414,Z1037,Z1037⟩,⟨(R Z2026 u101 101),Z6732,(R Z2026 u101 101),(R Z2026 u101 101)⟩,(R (R Z3207 u122 122) u125 125),Z4812⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5001,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u32 Z1426 32),Z5746,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R (R Z2347 u101 101) u105 105) u125 125),Z7133,(R (R (R Z2347 u101 101) u105 105) u125 125),(R (R (R Z2347 u101 101) u105 105) u125 125)⟩,Z3496⟩,⟨⟨(R Z586 u10 10),Z5133,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1627 32),Z6048,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2487 112),(R Z7538 u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3710⟩,⟨⟨Z777,Z5287,Z777,Z777⟩,⟨Z1865,(R (R (R Z6466 u21 21) u85 85) u105 105),Z1865,Z1865⟩,Z2864,Z4117⟩,⟨⟨Z1147,Z5508,Z1147,Z1147⟩,⟨(R u112 Z2071 112),(R (R Z6819 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u48 (R u32 Z3274 32) 48),Z4913⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5029,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5788,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2385 112),(R (R Z7333 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3563⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5164,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1652 96),Z6136,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7647 u21 21) u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3774⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5340,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u37 Z1930 37),(R Z6574 u105 105),(R u37 Z1930 37),(R u37 Z1930 37)⟩,(R (R Z3020 u51 51) u57 57),Z4577⟩,⟨⟨(R u32 Z1209 32),Z5563,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z6899 u123 123),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3325,Z4935⟩⟩⟩,⟨⟨⟨⟨Z161,Z4958,Z161,Z161⟩,⟨Z1307,Z5653,Z1307,Z1307⟩,⟨(R u48 Z2248 48),(R (R Z6978 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3394⟩,⟨⟨(R u74 Z498 74),Z5062,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1556 96),Z5866,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),(R (R Z7411 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3641⟩,⟨⟨(R u74 Z704 74),Z5211,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6324 u105 105),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2776,(R (R (R Z7679 u21 21) u85 85) u122 122),Z2776,Z2776⟩,Z3855⟩,⟨⟨Z1017,Z5375,Z1017,Z1017⟩,⟨(R u37 Z1993 37),(R Z6684 u123 123),(R u37 Z1993 37),(R u37 Z1993 37)⟩,Z3108,Z4751⟩⟩,⟨⟨⟨Z247,Z4981,Z247,Z247⟩,⟨(R u89 Z1389 89),Z5710,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2287 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3446⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5091,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z5984 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2474 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3670⟩,⟨⟨Z748,Z5264,Z748,Z748⟩,⟨Z1844,(R (R Z6403 u21 21) u85 85),Z1844,Z1844⟩,Z2821,Z3877⟩,⟨⟨Z1114,Z5455,Z1114,Z1114⟩,⟨(R u48 Z2038 48),Z6742,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3222,Z4870⟩⟩,⟨⟨⟨Z288,Z5007,Z288,Z288⟩,⟨(R u96 Z1440 96),Z5758,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2351 48),(R Z7154 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3506⟩,⟨⟨(R u74 Z593 74),Z5140,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1635 32),Z6064,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2645,(R (R Z7568 u21 21) u85 85),Z2645,Z2645⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5304,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u37 Z1874 37),(R (R Z6480 u21 21) u85 85),(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2890,Z4241⟩,⟨⟨Z1181,Z5537,Z1181,Z1181⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6824 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u112 (R u96 Z3300 96) 112),Z4923⟩⟩,⟨⟨⟨Z353,Z5033,Z353,Z353⟩,⟨(R (R Z1516 u85 85) u125 125),Z5815,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u112 Z2389 112),(R (R Z7338 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3572⟩,⟨⟨(R u69 Z652 69),Z5183,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u96 Z1656 96),(R Z6160 u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2682 49),(R (R (R Z7651 u21 21) u85 85) u125 125),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3800⟩,⟨⟨Z936,Z5346,Z936,Z936⟩,⟨Z1943,Z6588,Z1943,Z1943⟩,Z3052,Z4645⟩,⟨⟨(R u32 Z1219 32),Z5577,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2203,Z6932,Z2203,Z2203⟩,Z3331,Z4939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24704 ok24704)
