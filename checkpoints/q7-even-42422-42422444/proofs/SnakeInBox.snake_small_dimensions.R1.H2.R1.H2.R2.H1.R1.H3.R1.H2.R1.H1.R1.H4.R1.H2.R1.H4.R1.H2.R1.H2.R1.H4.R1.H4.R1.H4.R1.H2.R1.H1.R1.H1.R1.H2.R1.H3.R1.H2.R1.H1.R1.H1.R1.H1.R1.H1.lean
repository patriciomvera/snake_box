import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s13637 : Store4 := (node (node (node (node (node (lf 90117) (lf 4094124085) (lf 2007157) (lf 90117)) (node (lf 9961593097067841052682) (lf 110514274869385) (lf 3309863) (lf 9961593097067841052682)) (node (lf 1315079681179164676) (lf 8929206034056095482002) (lf 1116971880478695440) (lf 1315079681179164676)) (node (lf 16040452239) (lf 6376087631) (lf 134149948997646) (lf 16040452239))) (node (node (lf 4630814725) (lf 12819292319) (lf 140204578857147) (lf 4630814725)) (node (lf 936845489248256136) (lf 1679437) (lf 3473729) (lf 936845489248256136)) (node (lf 1384489) (lf 1761367) (lf 6125057697579801018376) (lf 1384489)) (node (lf 20535754804) (lf 1777873) (lf 1343524) (lf 20535754804))) (node (node (lf 13356032135) (lf 1630403) (lf 3227907) (lf 13356032135)) (node (lf 152837888065566) (lf 131405666967751) (lf 3293523) (lf 152837888065566)) (node (lf 128104447402121) (lf 16711885013) (lf 134149546344456) (lf 128104447402121)) (node (lf 12752191671) (lf 1621357445551554600) (lf 1605700) (lf 12752191671))) (node (node (lf 1197971795471335435) (lf 1468220762757849154) (lf 3211543) (lf 1197971795471335435)) (node (lf 981871590655615122) (lf 16174948559) (lf 3309929) (lf 981871590655615122)) (node (lf 12684992677) (lf 138003407855771) (lf 108861046964236) (lf 12684992677)) (node (lf 12416524441) (lf 132507192058031) (lf 130857453863016) (lf 12416524441)))) (node (node (node (lf 1204357) (lf 12685107357) (lf 1117027414004367540) (lf 1204357)) (node (lf 96217938911367) (lf 114912455598217) (lf 3506473) (lf 96217938911367)) (node (lf 98967322140804) (lf 64327135158341) (lf 963883583041880142) (lf 98967322140804)) (node (lf 3288719401) (lf 17114587355) (lf 107762474844186) (lf 3288719401))) (node (node (lf 13221568645) (lf 17114325151) (lf 1135045111048782010) (lf 13221568645)) (node (lf 14161240211) (lf 14832738501) (lf 3342661) (lf 14161240211)) (node (lf 57727112241161) (lf 118761685926086) (lf 91268592222216) (lf 57727112241161)) (node (lf 4094074917) (lf 1892547) (lf 108862791794726) (lf 4094074917))) (node (node (lf 110510650499207) (lf 11953868501719538221060) (lf 3326211) (lf 110510650499207)) (node (lf 118759605084296) (lf 131406606491791) (lf 3318163) (lf 118759605084296)) (node (lf 8560081976655523119240) (lf 16711884953) (lf 78074720927756) (lf 8560081976655523119240)) (node (lf 3825655861) (lf 1117024664621465800) (lf 127556637229126) (lf 3825655861))) (node (node (lf 95117487743109) (lf 8486466154191170060422) (lf 3424537) (lf 95117487743109)) (node (lf 10537361549) (lf 14027432081) (lf 3285391) (lf 10537361549)) (node (lf 1548461) (lf 1126021967331868826) (lf 134149814779916) (lf 1548461)) (node (lf 4228341787) (lf 1144046262788341966) (lf 134156391448686) (lf 4228341787)))) (node (node (node (lf 1597587) (lf 16980091061) (lf 1693419988130136120) (lf 1597587)) (node (lf 927837191354310790) (lf 128107132035209) (lf 3277107) (lf 927837191354310790)) (node (lf 161631833489447) (lf 121510330785989) (lf 5239505895649074839560) (lf 161631833489447)) (node (lf 11879702697) (lf 14967038111) (lf 107763145932836) (lf 11879702697))) (node (node (lf 1351813) (lf 1548465) (lf 1139548161054572732) (lf 1351813)) (node (lf 954848893111255172) (lf 1695823) (lf 3260743) (lf 954848893111255172)) (node (lf 89464347826477860678565896) (lf 5973385241) (lf 8560172030501967134728) (lf 89464347826477860678565896)) (node (lf 16443187381) (lf 15638257863) (lf 134151559610406) (lf 16443187381))) (node (node (lf 110512261111941) (lf 117111747289221) (lf 3178761) (lf 110512261111941)) (node (lf 50031738707979) (lf 1071978771065200782) (lf 3514795) (lf 50031738707979)) (node (lf 12483674284) (lf 52232909905947) (lf 90169349013516) (lf 12483674284)) (node (lf 8120639513) (lf 199019792810091) (lf 137452242026566) (lf 8120639513))) (node (node (lf 918828892453707908) (lf 48933166964805) (lf 3178789) (lf 918828892453707908)) (node (lf 2080595983) (lf 1728595) (lf 3449251) (lf 2080595983)) (node (lf 11879702695) (lf 14832853205) (lf 90169483231246) (lf 11879702695)) (node (lf 12685107355) (lf 16175194345) (lf 137455329034356) (lf 12685107355)))) (node (node (node (lf 2483101701) (lf 12819325103) (lf 136905573990584) (lf 2483101701)) (node (lf 79724190736521) (lf 8560226109437932765320) (lf 3506491) (lf 79724190736521)) (node (lf 1035927981531660455) (lf 14564368581) (lf 76974940848136) (lf 1035927981531660455)) (node (lf 11879686289) (lf 1585318752055656528) (lf 115459727441956) (lf 11879686289))) (node (node (lf 11208302727) (lf 565315) (lf 3162371) (lf 11208302727)) (node (lf 954862087519273092) (lf 52232104501263) (lf 3457359) (lf 954862087519273092)) (node (lf 128104447402149) (lf 14564384969) (lf 108860778528776) (lf 128104447402149)) (node (lf 1499191) (lf 15503777959) (lf 115461874925636) (lf 1499191))) (node (node (lf 7379454317793297612932) (lf 954875284410613892) (lf 3178765) (lf 7379454317793297612932)) (node (lf 120409073885339) (lf 5436448841) (lf 3260771) (lf 120409073885339)) (node (lf 1417261) (lf 121510733439131) (lf 107761535320076) (lf 1417261)) (node (lf 16711622839) (lf 16107798700) (lf 130855977467986) (lf 16711622839))) (node (node (lf 43432789794827) (lf 57729259970569) (lf 3162407) (lf 43432789794827)) (node (lf 122058542669966) (lf 8929206034056162730178) (lf 3416479) (lf 122058542669966)) (node (lf 11745419407) (lf 14832803997) (lf 108861181181966) (lf 11745419407)) (node (lf 16845889723) (lf 16846332147) (lf 16845889723) (lf 16845889723))))) (node (node (node (node (lf 548869) (lf 4094124077) (lf 68727597867093) (lf 548869)) (node (lf 9961593105863934074890) (lf 128107668906183) (lf 3326247) (lf 9961593105863934074890)) (node (lf 1315079681447600132) (lf 1744981) (lf 1134986279256612880) (lf 1315079681447600132)) (node (lf 105015105872015) (lf 6375989279) (lf 1163278) (lf 105015105872015))) (node (node (lf 9463472261) (lf 17114325175) (lf 140204578660539) (lf 9463472261)) (node (lf 936845489248239752) (lf 1495245659191222284) (lf 3522881) (lf 936845489248239752)) (node (lf 26940786663461) (lf 5839151175) (lf 7231862342004387381256) (lf 26940786663461)) (node (lf 20535787572) (lf 122060556402896) (lf 137449960325156) (lf 20535787572))) (node (node (lf 891803995215036551) (lf 1728707) (lf 3260675) (lf 891803995215036551)) (node (lf 1253401) (lf 114912858267791) (lf 3342675) (lf 1253401)) (node (lf 128104447385737) (lf 14564368537) (lf 1114120) (lf 128104447385737)) (node (lf 12349530278) (lf 1621361843598065704) (lf 137452107808836) (lf 12349530278))) (node (node (lf 1155085) (lf 8486466157489772093634) (lf 3277079) (lf 1155085)) (node (lf 981886983818403986) (lf 14027448465) (lf 3342697) (lf 981886983818403986)) (node (lf 11611185293) (lf 999920078253867162) (lf 115458116829196) (lf 11611185293)) (node (lf 16711622825) (lf 140203907735759) (lf 134155988795496) (lf 16711622825)))) (node (node (node (lf 1597573) (lf 16980091067) (lf 1135041812513849524) (lf 1597573)) (node (lf 783713206245908614) (lf 128107668906181) (lf 3440941) (lf 783713206245908614)) (node (lf 98967590576260) (lf 12544308438262711230532) (lf 6420178585559972954128) (lf 98967590576260)) (node (lf 3288719377) (lf 14967070879) (lf 1261594) (lf 3288719377))) (node (node (lf 1155205) (lf 1441185969646010416) (lf 16980599029) (lf 1155205)) (node (lf 14295441555) (lf 13758931085) (lf 3162439) (lf 14295441555)) (node (lf 57727649128485) (lf 122060220809414) (lf 7305793433487435923464) (lf 57727649128485)) (node (lf 7852171301) (lf 1990851) (lf 115459861659686) (lf 7852171301))) (node (node (lf 110511187370119) (lf 11953868503918561476612) (lf 3350935) (lf 110511187370119)) (node (lf 1269787) (lf 1071978771065200838) (lf 3408225) (lf 1269787)) (node (lf 8560118005452542083208) (lf 1794139) (lf 7748272099076415275020) (lf 8560118005452542083208)) (node (lf 3825655849) (lf 1117024664621465768) (lf 130855172161606) (lf 3825655849))) (node (node (lf 112710479126669) (lf 8486466157489704943750) (lf 3490073) (lf 112710479126669)) (node (lf 14832345243) (lf 16174948553) (lf 3482023) (lf 14832345243)) (node (lf 1417357) (lf 6241869909) (lf 1146892) (lf 1417357)) (node (lf 8254906427) (lf 1144046262788341934) (lf 1949806) (lf 8254906427)))) (node (node (node (lf 106662426886276) (lf 4228341815) (lf 136905641238745) (lf 106662426886276)) (node (lf 9346855575561) (lf 128107668906121) (lf 3309875) (lf 9346855575561)) (node (lf 161631833538599) (lf 134704470319301) (lf 6051162634893771505672) (lf 161631833538599)) (node (lf 11879702673) (lf 17114587343) (lf 107763145932836) (lf 11879702673))) (node (node (lf 1613957) (lf 1515697) (lf 140204578693311) (lf 1613957)) (node (lf 954862087519273106) (lf 44535523106831) (lf 3293511) (lf 954862087519273106)) (node (lf 97318121824421) (lf 5973286937) (lf 8781532959386884407304) (lf 97318121824421)) (node (lf 12685058213) (lf 15638257831) (lf 1359910) (lf 12685058213))) (node (node (lf 110512261177481) (lf 954875284611965122) (lf 3211529) (lf 110512261177481)) (node (lf 10404369013426501148682) (lf 1071978770998018190) (lf 3539297) (lf 10404369013426501148682)) (node (lf 1425580) (lf 67626072694811) (lf 90169349013516) (lf 1425580)) (node (lf 12416639157) (lf 16980517069) (lf 130855172161606) (lf 12416639157))) (node (node (lf 1171471) (lf 57729259987013) (lf 3195173) (lf 1171471)) (node (lf 10551960982613777399822) (lf 1522263958689046594) (lf 3506553) (lf 10551960982613777399822)) (node (lf 11879702671) (lf 14832853197) (lf 91268994875406) (lf 11879702671)) (node (lf 16845873339) (lf 16175194289) (lf 2048122) (lf 16845873339)))) (node (node (node (lf 4630585349) (lf 12819325087) (lf 136904768684216) (lf 4630585349)) (node (lf 97316511015049) (lf 8560262138234951729288) (lf 3350935) (lf 97316511015049)) (node (lf 1035923583082487942) (lf 16443449557) (lf 76974940848136) (lf 1035923583082487942)) (node (lf 11879653521) (lf 1827037) (lf 127554355527716) (lf 11879653521))) (node (node (lf 13355786375) (lf 581699) (lf 3187075) (lf 13355786375)) (node (lf 152835740385304) (lf 61028197523471) (lf 3162451) (lf 152835740385304)) (node (lf 97318121824393) (lf 16711885015) (lf 115457848393736) (lf 97318121824393)) (node (lf 466999) (lf 1908841) (lf 127556503011396) (lf 466999))) (node (node (lf 1006739467) (lf 1630279) (lf 3211535) (lf 1006739467)) (node (lf 102815008776339) (lf 7583965201) (lf 3309923) (lf 102815008776339)) (node (lf 1351112876781576204) (lf 138003676356819) (lf 7748515293456293724172) (lf 1351112876781576204)) (node (lf 12416622761) (lf 16913105068) (lf 134154512400466) (lf 12416622761))) (node (node (lf 43433863536651) (lf 114912455614661) (lf 3211559) (lf 43433863536651)) (node (lf 1351717) (lf 8043744303020015894674) (lf 3383707) (lf 1351717)) (node (lf 16040452263) (lf 16980353229) (lf 115458251046926) (lf 16040452263)) (node (lf 138001528610971) (lf 16443662547) (lf 138001528610971) (lf 138001528610971))))) (node (node (node (node (lf 141841429250052) (lf 12685107381) (lf 1135043461982863572) (lf 141841429250052)) (node (lf 9961593105864873598986) (lf 128106595147913) (lf 3408169) (lf 9961593105864873598986)) (node (lf 98967590600869) (lf 48933972369477) (lf 963877533244899358) (lf 98967590600869)) (node (lf 131403384938639) (lf 14967070935) (lf 137448483930126) (lf 131403384938639))) (node (node (lf 1122437) (lf 12819226783) (lf 1144052860663513306) (lf 1122437)) (node (lf 1269907) (lf 14027432133) (lf 3178821) (lf 1269907)) (node (lf 22542605918217) (lf 119311441748167) (lf 90169080578056) (lf 22542605918217)) (node (lf 20535787574) (lf 23757406274) (lf 127554355527716) (lf 20535787574))) (node (node (lf 9740205152083120300036) (lf 46734143692805) (lf 3293443) (lf 9740205152083120300036)) (node (lf 1261056277933662216) (lf 122609439662223) (lf 3391829) (lf 1261056277933662216)) (node (lf 128105521160329) (lf 16711885001) (lf 137448081276936) (lf 128105521160329)) (node (lf 12752183462) (lf 136905372803303) (lf 134153572876356) (lf 12752183462))) (node (node (lf 24740152582155) (lf 7896134315035445444742) (lf 3293463) (lf 24740152582155)) (node (lf 981886983952621714) (lf 14027432137) (lf 3457387) (lf 981886983952621714)) (node (lf 1417381) (lf 1126021967399051418) (lf 127552744914956) (lf 1417381)) (node (lf 1531963) (lf 140203907735727) (lf 1900648) (lf 1531963)))) (node (node (node (lf 1204359) (lf 12685058221) (lf 1135043461982617780) (lf 1204359)) (node (lf 927828394321764486) (lf 119310502109321) (lf 3162419) (lf 927828394321764486)) (node (lf 1368103) (lf 119311307530437) (lf 7379454313390888255504) (lf 1368103)) (node (lf 3288703017) (lf 14967038159) (lf 7305658340891777351716) (lf 3288703017))) (node (node (lf 11074117765) (lf 1564857) (lf 139105067245789) (lf 11074117765)) (node (lf 14295474309) (lf 14832738445) (lf 3211591) (lf 14295474309)) (node (lf 57727112224777) (lf 5973401673) (lf 107761266884616) (lf 57727112224777)) (node (lf 11363716799950966136868) (lf 16242229442) (lf 127554489745446) (lf 11363716799950966136868))) (node (node (lf 92918464454789) (lf 117111747322053) (lf 3449251) (lf 92918464454789)) (node (lf 50029859659787) (lf 999913480378695822) (lf 3440993) (lf 50029859659787)) (node (lf 8560118009301034107016) (lf 67626206978131) (lf 7231862344203410636812) (lf 8560118009301034107016)) (node (lf 3825655833) (lf 1080992019110232232) (lf 134153707094086) (lf 3825655833))) (node (node (lf 774704907479523460) (lf 1646665) (lf 3277083) (lf 774704907479523460)) (node (lf 12684861581) (lf 14027399313) (lf 3252619) (lf 12684861581)) (node (lf 1433647) (lf 6241869901) (lf 137448349712396) (lf 1433647)) (node (lf 8254873627) (lf 1080995317645164718) (lf 137454926381166) (lf 8254873627)))) (node (node (node (lf 1089541) (lf 4228341791) (lf 136905641238713) (lf 1089541)) (node (lf 26939175854089) (lf 8560262142083443769540) (lf 3326259) (lf 26939175854089)) (node (lf 127005338443943) (lf 14295916741) (lf 7231754255613330292744) (lf 127005338443943)) (node (lf 16174686383) (lf 14966972575) (lf 108862657576996) (lf 16174686383))) (node (node (lf 13221798021) (lf 104466222612656) (lf 140204511576254) (lf 13221798021)) (node (lf 954862087250788484) (lf 61028331806735) (lf 3342663) (lf 954862087250788484)) (node (lf 101716168335525) (lf 8120901657) (lf 9002893888271801679880) (lf 101716168335525)) (node (lf 16443154597) (lf 16040911047) (lf 137450094542886) (lf 16443154597))) (node (node (lf 6198790635083801870468) (lf 918844288368394372) (lf 3293449) (lf 6198790635083801870468)) (node (lf 102815008792731) (lf 5436465229) (lf 3162467) (lf 102815008792731)) (node (lf 1523884) (lf 12765696389844770185242) (lf 91268860657676) (lf 1523884)) (node (lf 12416639145) (lf 16913400012) (lf 137452242026566) (lf 12416639145))) (node (node (lf 43431850270731) (lf 40136939708425) (lf 3309861) (lf 43431850270731)) (node (lf 104464276209806) (lf 1522266157712302146) (lf 3187075) (lf 104464276209806)) (node (lf 16040468655) (lf 16980353243) (lf 107761669537806) (lf 16040468655)) (node (lf 138001394393243) (lf 16175145137) (lf 134154512400466) (lf 138001394393243)))) (node (node (node (lf 2483134469) (lf 17114325179) (lf 2056315) (lf 2483134469)) (node (lf 936828446616682632) (lf 8560262142083443769480) (lf 3375425) (lf 936828446616682632)) (node (lf 1035927981128999046) (lf 14832804037) (lf 78074452492296) (lf 1035927981128999046)) (node (lf 16174686377) (lf 1827033) (lf 130852890460196) (lf 16174686377))) (node (node (lf 11208351879) (lf 680003) (lf 3195139) (lf 11208351879)) (node (lf 152837887868952) (lf 61029271330831) (lf 3195219) (lf 152837887868952)) (node (lf 101716168335497) (lf 14564384921) (lf 127552476479496) (lf 101716168335497)) (node (lf 516151) (lf 1621361844068098120) (lf 130855037943876) (lf 516151))) (node (node (lf 1812045835) (lf 1468216364308684866) (lf 3244303) (lf 1812045835)) (node (lf 120409073901723) (lf 14027448525) (lf 3342691) (lf 120409073901723)) (node (lf 11879686309) (lf 122610245066907) (lf 107761535320076) (lf 11879686309)) (node (lf 12416622745) (lf 1957999) (lf 1720402) (lf 12416622745))) (node (node (lf 43433863667727) (lf 119310502125765) (lf 3227943) (lf 43433863667727)) (node (lf 29139809902597) (lf 8929188018558074372242) (lf 954842291477438480) (lf 29139809902597)) (node (lf 12819226767) (lf 16980353181) (lf 127552879132686) (lf 12819226767)) (node (lf 16845856923) (lf 16846315731) (lf 16845856923) (lf 16845856923))))) (node (node (node (node (lf 1106053) (lf 12685107373) (lf 1135043461982863540) (lf 1106053)) (node (lf 96217938927759) (lf 128107132035269) (lf 3424553) (lf 96217938927759)) (node (lf 94569275629700) (lf 51132995625029) (lf 963877534318641198) (lf 94569275629700)) (node (lf 8781505959783715618958) (lf 14967070927) (lf 91269800181786) (lf 8781505959783715618958))) (node (node (lf 11074084997) (lf 17114325167) (lf 1144052860663513274) (lf 11074084997)) (node (lf 1728659) (lf 14027432077) (lf 3293509) (lf 1728659)) (node (lf 57727112241189) (lf 122609976631495) (lf 90169080578056) (lf 57727112241189)) (node (lf 1482805) (lf 1990887) (lf 130852890460196) (lf 1482805))) (node (node (lf 9740205152083657170948) (lf 11953832472922519257092) (lf 3318163) (lf 9740205152083657170948)) (node (lf 12416393353) (lf 131405532684431) (lf 3391835) (lf 12416393353)) (node (lf 8560118009301034123428) (lf 14564270233) (lf 115457848393736) (lf 8560118009301034123428)) (node (lf 1515577) (lf 136904835915945) (lf 115462009143366) (lf 1515577))) (node (node (lf 81000834017453136196747268) (lf 8486430125394151096454) (lf 3326231) (lf 81000834017453136196747268)) (node (lf 1286173) (lf 16174948557) (lf 3506539) (lf 1286173)) (node (lf 12684992653) (lf 1126020867820241050) (lf 130851279847436) (lf 12684992653)) (node (lf 4094124059) (lf 140203773452463) (lf 137454523727976) (lf 4094124059)))) (node (node (node (lf 1597575) (lf 12685058205) (lf 2039929) (lf 1597575)) (node (lf 927837190414786694) (lf 128106595131529) (lf 3195187) (lf 927837190414786694)) (node (lf 161631296618535) (lf 14564368595) (lf 8043600163634562908200) (lf 161631296618535)) (node (lf 11879702701) (lf 17114587351) (lf 91270471270436) (lf 11879702701))) (node (node (lf 13221601413) (lf 1564849) (lf 16980549821) (lf 13221601413)) (node (lf 810733705035399300) (lf 990906280989720716) (lf 3227975) (lf 810733705035399300)) (node (lf 89464347826477860678582280) (lf 5973385289) (lf 7748515291257270468616) (lf 89464347826477860678582280)) (node (lf 12416622757) (lf 16040927463) (lf 130853024677926) (lf 12416622757))) (node (node (lf 110510650499205) (lf 112713432342661) (lf 3547567) (lf 110510650499205)) (node (lf 50031738740763) (lf 1071971074416623758) (lf 3473761) (lf 50031738740763)) (node (lf 12550791341) (lf 67626341195859) (lf 7305649320498383061004) (lf 12550791341)) (node (lf 3825639465) (lf 8255299691) (lf 1622086) (lf 3825639465))) (node (node (lf 918828891648401540) (lf 44535120453701) (lf 3490079) (lf 918828891648401540)) (node (lf 990895282651873420) (lf 16174948497) (lf 3424633) (lf 990895282651873420)) (node (lf 61026049777679) (lf 6241820749) (lf 90169483231246) (lf 61026049777679)) (node (lf 11585104751533025091610) (lf 1144045712428351662) (lf 1998964) (lf 11585104751533025091610)))) (node (node (node (lf 872488965) (lf 12819325111) (lf 136905574121688) (lf 872488965)) (node (lf 10035389090457605734408) (lf 7969930299079227113608) (lf 3391797) (lf 10035389090457605734408)) (node (lf 819750800968704134) (lf 16443416787) (lf 7305541231908302716936) (lf 819750800968704134)) (node (lf 11879686313) (lf 17114587295) (lf 108862657576996) (lf 11879686313))) (node (node (lf 9597689991) (lf 1597507) (lf 140203706269886) (lf 9597689991)) (node (lf 954862087519223940) (lf 61029271330887) (lf 3490125) (lf 954862087519223940)) (node (lf 92919941079177) (lf 14564384981) (lf 108860778528776) (lf 92919941079177)) (node (lf 1098981675520925860) (lf 16040911015) (lf 108864805060676) (lf 1098981675520925860))) (node (node (lf 7379454313395251101828) (lf 954873085387358340) (lf 3358987) (lf 7379454313395251101828)) (node (lf 120407194837147) (lf 5436465225) (lf 3195235) (lf 120407194837147)) (node (lf 1523886) (lf 138003542139091) (lf 7305793435686459179020) (lf 1523886)) (node (lf 12416639129) (lf 16913399980) (lf 127557442535506) (lf 12416639129))) (node (node (lf 25840603750411) (lf 57729259986953) (lf 3326245) (lf 25840603750411)) (node (lf 122058542669978) (lf 1522266157846519874) (lf 3219847) (lf 122058542669978)) (node (lf 12819226791) (lf 14832804045) (lf 7748515294555805351950) (lf 12819226791)) (node (lf 12819325083) (lf 1085498367650955440) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 4630618117) (lf 12819292335) (lf 139105067229371) (lf 4630618117)) (node (lf 936845489248256140) (lf 8560262142083443753096) (lf 3440961) (lf 936845489248256140)) (node (lf 1035927981531652230) (lf 16443416773) (lf 7748272096877392019464) (lf 1035927981531652230)) (node (lf 16174686353) (lf 1827025) (lf 134151425392676) (lf 16174686353))) (node (node (lf 13355835527) (lf 1614019) (lf 3219847) (lf 13355835527)) (node (lf 152837888065560) (lf 12322920488879407095822) (lf 3277139) (lf 152837888065560)) (node (lf 128105521160359) (lf 14564368585) (lf 130851011411976) (lf 128105521160359)) (node (lf 450599) (lf 1621361844068098088) (lf 134153572876356) (lf 450599))) (node (node (lf 1812062219) (lf 1468220762355195970) (lf 3440913) (lf 1812062219)) (node (lf 837756402579759250) (lf 14027448521) (lf 3178857) (lf 837756402579759250)) (node (lf 1450157) (lf 138003676356763) (lf 108861046964236) (lf 1450157)) (node (lf 16711622837) (lf 62129856929871) (lf 137453047332946) (lf 16711622837))) (node (node (lf 9961448981879765196810) (lf 128106595147973) (lf 3260711) (lf 9961448981879765196810)) (node (lf 1315075283132653572) (lf 8929206032956583854226) (lf 963877532305375248) (lf 1315075283132653572)) (node (lf 16040583343) (lf 6376087639) (lf 130851414065166) (lf 16040583343)) (node (lf 1126004373065261210) (lf 137455330025682) (lf 1126004373065261210) (lf 1126004373065261210))))))
set_option maxRecDepth 524288 in
private def p13637 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17c36d408388b6020a31dc0a70c75091e01082468de7010408e46f18c2212440d046ef82da054a376c02b01d2029405b447b88f6186a375c03900251ba612086448dc7009c37146e78042092a372c127021d1b8e09b81068dc318d4087469984861a6232fc0390cbd1b7e0fe86828d5f00ec35746dd8c02092236dc0f10109134617981ab09a11b6624981a48daf05bc08746d580be111a368c2410da11b4e01d82688da300ec32f46cf82d6054a366c02101fd11ce23985f702211b2e22281108d9304dc363c03902351b161fe836101520bfa26dc16d09b51b0e0e981c08d8306e408e46bf86060bf235ec3af07591a8e1b080a90d451aee106818f04691ae61da82668d43044409086a102111ade1d9813902351ad60cf808e8d670c0c1a582f48d630bcc136832104d11abe01180128c3b0a3c30e43578922110a160c3fd05fe0bf41928356838b0b0434d41c3838a08b40e146ad82da044a352c31504ad10660f1841886b71a9417f435786ae0d6c1d146ab805e0952354c47109bd1a9e18982fd0d4b002412c46a387fa0c02350c1a703411a7e117823303811a7601982568d3709ec1334661876209fc13344df824a137a30ec02904ad12e61d8861c89330064223446f88de12621ccc4b90731187613f82688c1f0cec20c44fb847e0eb227cc02500b113de0d581a089eb09b41818256899313241d244f184be129417944eb888e124c0d041fb83aa07020fac1f503f513a617480a083f707ec11a41b38366042a273c27504bd139609684df803203fa26dc1b9023d134e17984d18c3a0682216c3f9085a10a2267c1ab099b0684265c60f0205132626082f2898f029434d449b8486134a1d0c0250741092e11c824a849308e412442478472091a12fc23b04bd11be268846e800b126c002449589361252233c49b08cd1196264846488ab132422a44a189d6128225cc4eb0971131627c84c680c313ec030446d89d211b2229c4f708a5128e27a84de87a3139c1e844a189ca0f421d2c4db07490e66267839888af13341cc444989960e62115c4a10455018622b8060800b1124002443d887a0012179c23d05e50bde11e82f684c308ec130449f84861982243c33f098906be01881ae84ab08fc12a4259847e096217ec24305f90bee12182fa85f3090c17c4253847e094a134c24104d10996120826484cf090413342ff84860bfa180c243060104be097822b093e13c4243444f84560e6422784a28d3703a4071449d893a08aa169c3b5058e00fc13542cf85a60e7c167444180be110234cc3fd0759120e11d84828d2f0fec1d64695806e197a349c5f908e51a460f2868f82b20552346c179007a0242026c14d009a022a345c179007a047a344c1fd02ad1a1e00a80128d0b090c1d6462b807218aa341c16b02a9097611d825c8d03069c2034633847618cc089467f822611160028445090119f61d28005088a136a33dc1ed0cf305b4317467784760984256c005095a13dc21e44d989b20bda33ac47b0221137626e83a488bb00dc315444181e20214002844108b919ce0cc809e8ce30e2421b43a1818e02d214dc2ef033e028214cc29907420a6a337c2e501730dcc1d140b381720024059448389060442336c17902ad19ae120802905020952334c3b1053d199e01980128ccb00ac0b1810688d313c4234465b8056196a279c02b002507460e88411018a13cc235c4d108d5198e01e80128cc3029c17e444d847e1132221c4430009197e01280128cbb05e408d45fb8bf60e92311c1b50c45135626a83a48cb70294009445f804e17f2226c03304b1025e04b845f089a11a406246598c0212aa32bc03b0025195623a84a78992129a329c2f7097f001425f84e9088518c6022847908a313d42284483890618c412f4651837e18ba327c0a90025192e1c983a284d7090413544c585ca192a185c399098a0c2a326c4d306c5192e1268296859b08fc1c382cd06e20dcc12c42cd85be0b341d144d385f60bf41fe836484af08fc12b42cd84fa0b32227c44f09a513be22684ee898b132c27c84c4896f134425b446189ee118224bc4f9092d190e02086428c93085c0ab464787f20eb2322c041002506be0d78135021118ee11f863a8c870ee408f434386860322320c347019118fe27684ae88fb11f4276c4ed08b918f605380128c770c5417f4263847e09fc131463988f6043a26bc4d7074918de23f846389d2118a259c4c9096518d62388478888f0014222c4470889112e22584828c67120c1308631889612d221fc43f047612b41304629847a18a222dc4f708b518be30b81128c5b12cc26484808c5700a4009462984c20bdc252c4ad09ee12f221dc24b094a10ec21cc439000911de225847685eb08f417a45ff800a17fc08144c18992130226cc3a509b2189e27484be8c4b053c1eb46238062042a310c27f079111ee1d2847b09ee135a30fc23d05ee069430ec4c10992124a30dc16f0225181e1d286070349186601780128c2f11ec21f848f0349185601880128c2717dc247461189b20e92304c0a70c11183e246847189ea11c2306c60b0c0e0e92305c1ab0345116627a84588c1300cc18a80b68c0f1364248c4e90921110627684408c0b026401b808e8c0700fc009460189ea12922ffc47109ea10e22fec037002517ee26b85f989ee12b22fbc4f708f5) (q (ReplayFast.packedGroup 6 0x1eb23e8c4470ead19e60df84ea88db1b3c33c868287230c840604357837e0d5a06dc0db07210ab6010846c854f0a9c15647cf888a1b5a3e6c2c505860e8a31fc6830c7e1b3a3e5c0210b291f2602e854888db08e433e443b847210ea069c46d01a5036e006875f03020b1c06d80908f8f054c33cc1e50cf11f1626184a90d631ac412447c3837e186a1c8c00d058e1d7c16981810122086c1c846cd824e06fc3cf847908fe11c424886cd0c0b1a440d2439581320034302808b02ae0e5410d80f68f8307e40ab47bf856202423dec6170f3d033e06080cf03491eee139878e8f7308ec256878e8f6f008400f85508f6b0c8c11d8759837e1d643ab84c308ca111c17b80cd01811ece259878e8eb3112c3ac46e5872a03da31ac1270c6a1b923d8c3090e811ebe02e8004897f08ec25f44a58f1e12943a044f186460c2427847ad837e1d5e24084930ead1cce18487328f57017422346138dee184c3cf47a98926068a3d3c23b057605bc22046ff8dfe1372356c1ab0d591e960df812508e60402040c05f0f2603c404046d584761b523d1c12708ea1204377c0ff0dde1b923cfc1270f3d075608f81d502351e8611d87608ca30ac43c9463f82da1942040c63f01011e7e0df8110839b02f406081cd01891e6e191879b0f1d0c3623b849506191e760bc81528f37129417b479989221bda32cc275061219623cbc27504b91e560c982348f270c8c13047918302054a21fc323087e1d0225fc4bf0e81196612486590f1f0c8c12f478d82f6047a156c2ad07451e2e190833c8f0b03a405844e980da13a403840c983ba0322107c20f041a1e14118820f041a0284036478988aa11d2347c47103ca1a3c08146938d260972356c1a1099a123c0ac85f70d5a054a3c3c4b504bd059e01580ed02ce01b23c2c07105d201b23c1c11f03f6046a3c0c039023903e611280f88233069409081b902311dfe0bd82068efb11dc24a86c08ef705ec321477983561b023bbc47509261b0636081008eeb040c348860a8d83048436081a08ee7050402c44df89ba11dc09284df0dde18e23b8c0c700b11dbe01580b48edb049426f810f0ddf0564377448d88e21234305428580760a14134476b88c202fa37bc1ab0ded1da626e81bf0dff112c30386ff02251d9e38681fe8e8f0a8437341f382ce07ca1a1c0af068602da264c23d09910f2e1d783ca8e4708ec002471f82ee1c7a321c7230c851c760b8871c8cbb00f432e414b80660c7c12b4149829608cc0a4472982ca1d1a0c2c72903090cf61dc833c85c30e4c17043e387620f8a3a7c2290e9d1d3611d874c8ecb09043b243cb87e20f2a1cdc273048d0da6004825686cf0da41cd83668ecb0ee41d647638c26044227dc3af09f50fae1f883af07d510b61b9842c853f0b7c14f4391872203da0ccc19901451d8602f80048ebf06040ab42df84d20b7c13540bb81e202ea369c3f9085610a2338c315089919a614086d288df0c0c05b417382fa05cc11a43e7873a0e7c135866904c90c3608186910345085618682568047008c2fe41ef87f210ac2148427075a089c1f3867081e708540f7846f01e51d761d8827f079910fe21f84bc8eb712f426185f70eb312543abc113034a1bfe0b686fe8eab069c0f281a28ea70edc0bd83ec8ca30794328461f864606fc30f46358c6a03fa265c0010996068a3a8c15902050d5e1ab81a48dbb1b7425541d383ae04720d9c1db03a604720b0c161036519ce1a982f687c70a1401d82668757015402c82ed0ce50cae15d827304b90b8612083e305c20b2a108c3ab080a102410881db04690ca6195839d06511d3e1cb80f88e9b08e42db474b867e0cdc134474186460bca39ac2ed01411ade07480de804f04dc013803907661adc08486e3023a087c0e986ba835f06bc3a0429f853e09a20aec15d0e691cb60b8814f0e591d060aa815702c205740bb82348e6b05841d98139029e1adc08c8007042e04240e982348e5b04e40a981550e6a04140bb81d30e91192610f8648870b0e14396473d82ca0f6a332c1630e1a054c0aa802d02c6199439e874102151d2610282348e8f001c0aa8153020e1d0e085873f040a1d0a3a0c2050e811d160aa81530e8708643a0c19104691cfe08581db020d1cf60b1802d0cca076c085471780821c5a39dc09300891cde01381370e6d061601e83b7030a047a39cc37707451cde083820d02111cd609c83b3020e001c08e433d808209aa064c33d01911cce13982488e5305e401e83b70e5219b2103c157040e054a398c17b02a51cbe0a086c68e5b0ce4337472b82d207ce0f981548e470ee402087228e53046c0a9821703aa1c82391c11b03aa055c10b872302ad1c961c880f88e2705ec1db87250e261c9e10d80f88e4b0e541cb83ee8e47054c390c197040e08d238fc649022d1c760ae81528e3700f40bc808a8c530c8c31446a9824a043c35484788e330dec21847178772099a38ac3d705ce0fda389c17b02ad0e2e060826108ce12d206ec21b0716037407b46cb837e1b2a19dc33b08351c461d786468e1f05ec36746ab85561aaa386c15304320552385c3af07e20fb2384c37306ee0bfa383c3f107b11c161fb81950e07057c0a9470182a6046c08f815f03aa08d237fc1e502ad1bf602d84468df70ac412e46f983fa055237bc1bf03411bd625382488db7) (ReplayFast.packedGroup 6 0x12c42498463019e06fc2aa86230b61009e068802d004e08e42d385ad04e61ee402e87dc81a300b419180d30472031413987bb094a13c43cd84ab095e12c425a8307060a0d4425184ed08c612443d780cf037206ec0ba80cd0002008400d8081031615ba066c3230f36033c0dc84a506061ee43b080cd01a202f40d180c3034e062c3b78548831700f434583a9031313cc2b54175805a0c8c06282730f361eec25884630922033c0df84b50f5e129418180d30b1e1554010802b08121ee2062c0270bc9025e062802c81030c8c0788081039a0acc2348456810b00e42794081864603c40408085017a062c0e8809705b60ef20b1c2410c0500b60b18241005a0054069864502c60904016801501a6004c3948241002a004c01d801b0042007c290863f0a25058e0b1802d0036007c00a818902ea0ea400781370cca145a0d6c17b076e046a0c4c7cb0059058e016801f072a058a0bac0d30e52004a0b1c02d0042007c2c6863f0a9d05760ba8234805b00b42e7413987f21d92016c02d00820ee41208239027205743b087c50612191c2f7415d8fe200b209cc0cb036a0ee4324402d805a04e42d9402d8b66090401380d3047217942c1803f002605740f2815702aa05b40ac87d70c6a01742d0802d0ad505760df87bd02c504e611c87d082631b4429e410b88561092084c1bf01e9041e13c812d0e7503d63cf812708fe11cc2488604804f04c408580150042006c08382f10212096c194810b0036008400a813107660c8c0698027028200e4363813f043e0ecc1dd80cb0cba03d4009850501e215c2083c5250272041c0ae81ae821708e4084813107660c8c06581890a8609d43dc805f0b06042c32441898766050409f865d03721f7c2c1413182120eec062c5b30472169c00d8021064606fc12284810926044c08881a5034206240f381cf02621224242846b092e06b43d884f1097a09c4062415182b207940a8440981a203342338495034602f40a1c1a7018602d2084c0d30212050c00a86e90286006c01081090b2e009c29c414382120ecc2e7824104721f640a18647036b160c3f185f2828704242e787d900820ecc11c85830ec21f1418485ee827f0ecc0a0878082170ecc09f41098216050c00f80210812006c010801f002a034c29381b5021110262b086230b2d050e08585cf0b6609041d886470285058e120823906ae136402f856b0b42160c0168602828717cc12080d3047207b41ab84d900be15ac20485828217173c33c801f0042006c06987370a4d0426085810902c6050c28d45278482154c35785268cf3173c2f783090cf20ec42d087370f5e1ca43e24679876216cc0d5830904721bdc33c849500be1f1401f85828d43090432b45a58082008418481ab0efa1f1226cc239003e01741ab4409807e13ca1e3c42b07b50e56332855e827f05e4336865d02a607e409f8720818b03143b540d381a61b220f7c1bf0eb61d02069c5a5072a0f1c06981ef09b1034e06983090012102412284810926168435085b28813034c191800904721f1c2d085b30bde09cc0da8109037e048424143c7802213641ca85a506120c0c00485a10bde0fe432381b502120f1c20445a589b21fcc1ca81ef86120c0c0f785ee8ae3169429387ab0ae112ee13986dd0f750e56069874109860e543d787370b410e5606980210e8212ec300824904ea130c3d787a10fe6032c2c1856b072a150a3f9c0d3004208e42d385b28f8f169c2d6439582f20e520f7c3f903de1cac21581f9081606c411a875982e21c0a350c1bf0d41136636484d90be51bd613986f50f45091625984c10f1e09143a045a786461d6226cc4d90fee034c06587f9079e1fcc39f85a689b313641e780210fee034c1a980cb04720c8c3cd865304e609d402f87f30f8d136611c84d901a51fe611c84d986a613623fbc0d303da0d4c30f85b28f5f08e400f87ae89b30c8c26c47f3801a1dfc0bd83b702ae1fcc08f47f58242045a069c0d30b9d19260bc82070fe907ee345865d0c9207ea3fac66d0d161fce10b81fe8fdb10bc0ff46ef88961bba3e3c53f0bc215fc3d5c3b3028219722e9c5d30bab0f3c2ea47698b460f3c2ce416982d207c40aa474582b21b363e38154879b0fc41e6461b84721eaa186c5dd01a7034c3f6830d07621b32186c7ed01a608e430d8769061a17ac3a287ef879e17ca30dc6c901a61fb4010823901b6160c18687450be6017c0f6835683df00440f7815681a7034c2d9430d8042003418481ab061a1f12069c7ed0d920ee430d802104721fbc0f6835301a61fc63ec85828fdf0ee43a285f28fdb1cfc2d04745831e17ba30dc021001a0c243a287c4888b111430d47db88561f6c36947eb8856102a3f4c1650e611f9e1e785d88fa306fc3e847e1866a07423a2c1ab0fc11ac618486b08e7f00240b0c16102ca041c39f874488e711cc07f47e582b205b431a46ef824e1bba3efc05f01e21f7c22146cd8d9a1792141c28308260f223f1c35303da034e02f80f101a6110a3f0c49508ee003436047d180be1f423d5c01f0f551f7e23180c08e6f19942b5462382c6188a364c0a50b15063e0088646826f1cdc36481370dc60474084818f043e06cc11a47dd8cca15523edc425043a10da3ecc1790c850cee205840503be0cea3ebc1bf0cfd1f3e09387ce8fab07940d247d3888e))) (q (ReplayFast.packedGroup 6 0x1dfc278420580821312036c02b00d90806189835a83eb00841e641df804209220eac2170d8507161da81c4836b0e1c100410b876e042a0cec2c7036906561b9858883270cfc286419187661cba0afc1850e25051e006800901cf0ec4073410b801a033c0bd87310236075428d815681ef064c386818681bb0e341c783ee813f0e0404f40d78856101a05cc2310685027e15f836d073102361af83a280d7089c10c842680af10a41c48426801f15d4069857a801716c400583f9085610140ef820d02be08d40fc842702ae089c35d400b80ae10ac1fc800b084e0374085400b80ae0f84007842b07ae0fe420285b103be0b8407b874f001607d40ca86b48017015c1fc842b080a0f1c1eb82e707c210b400580f70852035c0088397089d015e1fc842b080a16c40ef805700d6109c11181c080d7085c0e040578b620fe4215840503be0f1c1eb83e100ae090c12082e708560fe404f806b084e02341c383c905960fcc0fa408d801e024404681930a0901ae173823f06e60abc121800f00220b841c48423011a0d8c03580de813f003c08586d305c2081410e80910f2a023202bc3c708560f5c17383f9080a106c02b83f1082602e43ed405787c2003c1d483c708560f5c17383f9080a16c40ef8057033a051c1fb8191023e0f94213405787f210ac20283c707ae0b9c1f08241047e027c007800b00ae10ca0a3c00b08560f5c2a98146813f0d1414a405780ae016404f8349054d10ce1f08243047e002c1e3842b07ae0b9c14d843306e60abc036836288670f1c21583d705ce0fe420285b103be042c3698205043a08d41f98704883710ac1fc84050b62077c219839d083510ce21583d707f210142d881df07ea10cc1c484270a0a054a219c10b0da610cc3a443e188560f5c1fc840507c20f141d643e18c8e0f1c21583d705ce1c141f08152889f0e8c1a480b087930dcc1c3836286830aec1e785fb04c1092e17f81f186ba0e8a064c0c905f906d601f86b880270904020830d002501b6074806c826f0ec413f83c9026e0d0429040e784fe06d2044c24303e207f4344801301ca0224112406788b21804033824b01ce11ba112c2250e49051e0ce8146882f06a422742c385520a941d14215858600fc13d826483a3074410a84168b630fe43f5410b87f2042a244c2bb087d0c4611e84888323064408f81b30a090bfe18082ff064e0c441d1426787f606ea0dac26904ce12b40da45ad808212e22b8c3fd0375094618983fb04a6094412b444580321112174c03b0cd215c4133420f848214da0dbc20f036d028614d80a105d20f622d3c3fd04861af22cbc30105fa09ac16f838706e21d2c1d1458d879e0e922c4c38705ba0e8a0dac38d03690f8e01480c50c3a19ac1f1833706ee0e3425683a2805b118c248802c8b0f127c1d3826a850b090414240d1847e0a3c014861d01a21baa25cc4b90cc209fc2b8c38d05d915861dc86f28aa705543a181528a9f09dc34984e48a931e2402245398df21f9434442ed8066095412b82dd0631038e02c805505da0a52070c0e10e4e038a0f8c6c506c207f405680e282e305540a981f703e205c2118c231046606da187c30f074505c60b882348a4f0c5c36240c9819202c2114c1930e6903de11480f686b70fec1ad4521872a18843ae800703c6183c25c451b842e1c8228bc1ff04321b3a289c3fb062e127a1f3c28b04ad0a5e14b82c507cd03de1cb80f68097012c320450d86ee0b941d14505840a086411a44f182f6055c1db80cf042e1c02276c0210de90846189821083370b8c0cd43cd8036007c28943af875e0f3226cc0210206195412442bf85aa0afa0ddc0a700660c540dd44c587720cf416f8387074512f60df84af822618dc060447b879e11ea09dc13b027a08d2256c2dd050e0952252c3fb062606ea24ec0af0162069c18184d2837706ec17e449780361962068c0ab01a1098e1d88262891317ec3c94485847e199a128c00904a111ae181874088d302943684467864619da22bc0150c7911262288438888b04943188110884b001c12b4409822618b412f437d84760df21dec12d0a19094612882fe86ab0d54080439584fe095a1c2c78b02850df6002878686cb12b412e4355888e11d218cc319063a0e8a0c8c11d0322047a0cdc19b01450bbe22484c506a9087e10f8794813f0bbc04f435183ee055a178c23d088d0b6e21586d3084e0e241b8836281b7036c009428587620eb2141c019024a1b84080415d82fe057213cc5890b720d4c2e142458b5616d41a9858684030dcc1b241cf81161b94047419f8402067a08bc03d022d03be1be80ee833f073c24e409f833e027a108c3fb001a0bf400381ba83a30d1420b41cd87f60c4c17e412b825604020ddc25704b20e1417f41b584ae095419b8738835f016c222418b81d213a20c1c23b088d050e11e8652826f0ec414140d180721dca067c3b70f1903361fd86a6818b0ec4142408183ba06da016c0bf02860682013c0d3047200b419180d1004e031413987bb094a13c43cd84ab095e12c425a8307060a0d4425184ed08c612443d780cd019e000400a801b037206ec0408137007200f428e41378606034c00983a9023a047c09b8121026614742a083c30306103c1084175807a004c04bc3a903f5009e068802d0646009c00f809704e61eec278879b048a) (q (ReplayFast.packedGroup 6 0x3c419181bf097a03040b6846102ae123c3ea441f804217021fac6130ad10fce09b802100320e0400a85cf07e6150a1c0c5b70da214b215fc5650b9216ec29e82810d5504de09b85dc845308a403741378f6a04da150c05f05130f1c2f74137826e160a0c3c2410d5d04de09b8187050b10842f241878b9e0434142816b0d061b3c3868289083e061c1fa83d6826f160c15084250b9e04dc15f85ef035610a42f242bf857e17ac173c3810bc904de11f83e307620e3409b83f10a860b9c2f5422787f2089a216c24107190a8615085c08853049c1aa42a18542009c2b142a188521094013857b074a124c15086f70bb50a8612082a1057e175c1c085d88853009c2e3442580be1f22211c2410aca0e342b44413837e0dda1eac1bf064618ca0d7c1bf035d05ce395823502e61c0a1e3c2d3092606ac209860a8457128411543c586061872150c647074e0084005842b0606108c15083c707aa05641e2868106e903de07b8152820712340814387837e0e1a04dc09b02e61f02211c05f08750b9e00c812505ce1b5a210c05f08370b4c3d14419862e002a209c69106e9102e1f883d6880f06ac00c83370eed101617c82fb092211dc360440387f60a121fbc2ab08990fce11f865685b70b6c23b82fa87d317e416e43e5807e12121f0c2d30f510b9e1698480849f06fc127400380060b9a1aac00306a90f4e001858c879b000c23d43c9800613aa1d2c0030df90e7e00187d28733000c3eb438780061bfa0d7c003035d0d5e00183568703000c3e7437780061f7a1bac0030bfd0dce00187608677000c365433780061262192c00308790c3e001843885fb000c22142fb8006137217cc0030c210bb600184d485cb000c1d242dd8006135a169c003088d001600180048597000c22042c38006181a157c14500a909fe001867c84a709b40a540c98956032425a409d88ee0272128c0c308aa011a0dac27f04220c4c1288661036a094a09bc75d0c4204dc20c41f18006137a066c1f101990a56001860c851b049c12a428987e2108420f862507d509f6092825484f70c7c005426b864606fc2414269864606fc26942638356073a12ac0030ce9093e3a28472849b09d40ef423d80061bc211dc243014e197a11cc2430d2908de1fd8684840309b415340cd84220be406682e9032a09aa0f8c327064a0c4c100827b0745074613f82a6839f00643d241a3851a0a22088c6170221064e001863882530edc34b40038472170400182c2819311c404ec44b0ed901c60178070804707b40d14003862a113411e85dd0702000c19b8255004602a409482e5049a09f40f882fa800708ec00185ce80470a9c19b400384aa08dc19b800306f60c540538373070e1932001c33700060c541cc4003866e098c19e826d05ca09341278281014e0cdc01181cd02520bf417d849b074e0e240e882ab013a000c1f483d30b0617bc2a1833b0ad5000e01185830bca150c2f585b30ad6024c001402384aa008c11c823b039e16dc162803f01920b7411b82690326029c094849b0cb60aba134c2390476073c2db803f019209a41d3849f004608e411d81cf0b6e0b1406482dd06ee0c3a0e7c255039e0b4c1c041cf8046095406481cf052a0b1413e866f06f50a5601182dd04aa03240e7824d05960e1c1ba41cf80460954064831505ba0da417d82fd070e06541d382cb007e0ba2064c23d019208ec2e38239039e008c16282ec819308f4011823b0b8e08e40e7827d05521f32011c2c307020954011803f019209342c3412986e60ddc17d402384aa08e411d85b7007e08dc064826b074e029c172870905fa0abc19f80230529032601f82648007000c06481290c610e66212826486f70c541ba42f986260fec17c428b85160bb219dc09306750dd605382fa86770e6427e420187f60cec1bd837504010e6628084030a0509ee13d825704a6001c16e869a872f0104242428985120e8a128c27f04a10e3e0158162871b0ec4323425584aa0cde11c85c086030ec434c4255866e08f411d825505520a9418083a284ab095422642c3847a177212ac2c30066095413d823d04760c0418c42c3847608f416185c6870308ec2e742c3847208ec2db833707020c54161844c87170a94144802904a90e0611d823d06010cde19c83370d3a08e411e874d064a16e21b8c36b05dd0c062ee83270b9d00d601a8160840b0ee417e820506010786140814a81db03b43b34135826a007400b8522826b153400c8514826704cc09a823483b7076c0f080b286cb1e3c27a8740839f08f42dc409b846a05cc01b809b039d0816020820486c71c0c11a413b823a047c0bb813a86b70c84289434982de1f0c23e86da868b03c419180c0831711d4240876c822700ac0c5407d88160f6c181874680ef08ec03b84af01820e2c231807b088501de11d8077096a098403e80790cfd01de225872300ee044a1a1c3b9042d03be019831f089a02cc05a840d014a0aac077434184da1bea079c2b701e50ba613e832504d10b9e224804683a707840e942e188ee1bba064c1290dad02de06480b685b706ac14b42bf876a0904323429583260934243803f052908161b8874b04090a9e01986a4852f04b400c8100852b0e7c14b423184760d92113c2db001502261b08088844708ec1a040db807e036a10cc23d0fc5085e14082e8841b) (ReplayFast.packedGroup 6 0x29c37480490b65036e1bb84db059503262ba80210add02ee16f80bb053d03061dc804105d20ff4053831501820b02034c3fb076a01a406640c5876a1a62034c3b1036a084417481c500d10306338863b032a1a6a05dc39d05a100c60188160813f0b5404f406b814a01aa05bc01f020d02ae05287848137090c094409983ea04d2005c0fb0015023e0e4841680cf007c033408d814e02da034c0a900d1021e176868f052901de16983d280d3092c1ac82fe809f0ed412080db058e06740c0803f07da023c0a982eb009e01a40cc404980161682016c243014e1a52005c02d0092002c03b80210032021c04682430d2a15c4296408d8042029c043c5b90c2609ec2ed404b8362012a03bc1090059015605280768017002c0698055037e021c19187570966119426087930f1e030405f874105ee0e0c136833305ae0c0c1b583690b76184c1854087801606fc016861301ea006404385cf0a8607842f7402d80aa1792005c04900160abc046809b024e026400c802c8133023404d85390131026e046804900160abc02a853d0032062c25981bf0f1e094c15c408d8092002c157808d002a0064055408d80920154005810907ca1722016c1bf0646184c21d8482801702340058021002a015401685ba811b01240058019003a00840b186d10c7e155a016c1bf06461e7c240847f098200b2005c055001602342db80bb01331ed42c5408d80aa002c2dd8049071e1b442ac808d0a59002e20e800b0136049c27682730f460b8404c83070966129c27182fb04ba0e6c1e082d507be0a8c25b83d08137002c024805500e610740df802706461b342c5815903fa1a24266875f02da06a42f083d5095e03cc317400b801614e404d40998f4614e404c400b80aa01242e480c500aa04c402a841d0316186c04483030612002c2f140c5871e159204cc61b0b15023629c858b00ba0a1202ac055011a026406985ef0b8206ac0a385cf037e073c191818f0a85023602a808d0133029c2ee408d80aa09ec043c0d30b810156024809900aa1be40ac868902da1aa42a140558d1205f40fe8173004a00dc0a280c7018a01541498291010e037c07280eb0119031601281450ee100b6235802c8157083c30185368133012405580c501320ff40dd8049018a00540558099048617f4010863f0269026600c801d0042026415785468133156c04c852e818b03142b882be818b170415f81f300920ff406282390a8503160c580c9094e031215fc0ab0bb907ce0f985cf04820e340df82b883e7012405586d10472171a0b1c01502c614aa055c0ab009207cc11f8015003217f42a141f38042006400e8559013214b2055c0ab0b161ed40f942b98d9a05642678473024a1502157c23f08b907ce02482b90b9d02ae2c587b50155040e0d581028157162c02481f3055e173c1c780aa855f017415783c7050a1502157c05d085a0a1429b41f381361b442db40ab877602ac2af409b804e162a04cc03703e600ac04c809b018e0aba15cc03f09710a16178818a8193032427340498092162c05282848567008400e855a851f016c2ac4289824e06fc12a428580b201242c586df03bf00742b541a185660ae41978370831f0f1426940598b06016402481378dbe162a044c4a709821b9c0ef82f301120bd207cc6ed0d66131a05dc5390b7502261bf836d065a0b6417740598092162c04480770a72158c05580590abd02ae21186d10356073c28c40898092162c02d868902da0e6202cc1bf00b101ae0fe8689098e1adc1af80f880af10ac1fc81fd0d12015c213843707f210ac035407781121a8a02cc32300ed012602480a700b2012405580bb0af6003c2be8127037e0c8c22340bb88521772055c0ab003202ec2bc800f0afa14740f086130b0102ee01080190176173c09b83b5031e06840f7c6130bdd068629e82170b7504de2f085bd0a7e184c0f085e881fb184c2ed40bb82de006400e8021037e1f0c1a4848108f211fc23284a3092202ec37b81a10fc203f40c983df077e0afa055c0ab050a039e31f84248157017c05580e70b9e0ed40c7828881cf10842f040ab80be0b9a02cc049014e01240738059001e15ec3da80190a3a187418181ee80b304dc00c8021001a002421485b90a760a3c30e814b015606fc2ed80590dee04843b14137802204da073c049001a002418080e70b9d0c062e080d3061a171a17ec275003200141be84a9018b0c8435f824c80930bf401080c500920ff40dd857485fb031402481bf08321ab42c04285883615f2062c04907fa06ec02480c5050a008417e825b0486043409a804309e50bf614280c500920ff417e81bb0032008429880f1037e1e7c30984810a6a11941c8851285fb008400c83fd03760c042954285818a017c2a181250675031602480c500420ff40dd85c0818b0a140248243018a04de02f82fd09221e9c37b85eb0e2217ba062c05f064a17dc3e18413064203142d385ca809304dc00a8021003a00641f9843d0aee152c28f823f009110f61f98137087a006400e863f0a2110f61f98137087a110419181bf088615f409384478c26120c129858088870a3c30e814b060613442c04441804215d221ec3f30da215e21f9c3f30bb901be01085b8809313cc0b582ab0d560124037443b84da052c2a043f388520fca21cc2530bdd10ce0d582688853)))) (q (q (ReplayFast.packedGroup 6 0x244192800508a6130c3bd864302da020c216806106420894059802705ee162c1a581fd01c902ce29d80b70165020e02d800500820ee42ed85410bd2009c3e28083056a0af4183830505620bbc1c240f180820ee42ba852d00b6101c09c85be81af15ec06081390b0102ce2ed842d0bad025e3bd853e812301041dc80c1080e14ea029c0070b9d00f601e805307fa168402a817902ae1b3c06b858b02a607940ac80a7000e090c3318015020615a42e6805d03761a542df82fd0a81014e01e80a7030a00f42d080ad0486198c00a805280df007400c8518807b00f40bc80910b421b3c03780d70566025a045c0210115025e0bc815302b219b40f281030bb5024601e817903f60e9c0a981590cda07e40f286cf02e6024404b80d300de164c2ae801d020602cc2e2406f82f21b3c0a981590cda079403785a10ad60074078409782f200f404b815302b219b40f2866301ae00542d080f1820617ba06bc1790cda07e40b9809103f60e9c059c1b101ad022e00c852e80df09ec01e404d80420064296403d809a168401e8185014601bc029c179016500f6078808b03da032c0268185014616840bc803d03f60ecc3368207052a07fc116822f0e3e086c0a6871b00a6052c2fa40f18bbe01363ec80f1009a034c08b85b7030a013406985bd079e0b9426080a5064609e417b411781e2013406985c281e3173c04585f303da0d4c2d083230ce6130c24a860b08721e6a045c6c9009b022c04b8663009a07ea045c097007a1a1c0bc81850116168405180b38cda054c0f2815905f20bb4248847101fe048408b81b90349028e3f385de81171f6404581850bd5022e04b869502ea00ac00a8179007a012404583b30cda03c40a9820703ca07dc0ac82350b42028c06a80b30606047c2ea82ed058611c40dc87f501fd02ce0ed811703aa075c059411f823e0f3c2f384bb0b85047e19184c8814705e4346871b05c6028a08dc02503a606cc09e84f907420cfc071408b807a047c3c18221011502460f181d9022d022e01e80910116066c08d404d82f200f41d9866d040e07fc116822f0e3e086c026412384e609d429e40a3807a022c0cd80a30d3e045a03bc05b00ed024e18a80930c1103ce17284b304020972078c66d03ee05e40a98233032e070408b4017802e1542077c02f05561aac0b582290d9d020e02d808281d70aec33b4093815607740db4083802e024c041832481c305741b140db82da1022066c2bb0621032615d805f0461000e129831f003204b41e18003081e030c206842f01dd0316024858a81771c141ec40698ea21be2024c0a5090900ee01d84690b1500ee0628029050202ec01d824101920124034804f0bfa0da42d0800b019a02b63f785ea809303141f180c9042e0ed40148049015a1682024c00b0bca160c2f585f3024e0122066c30309920c841328215058a0c62064c0c5068616ca062c0bb004e1702060c3b90b4902f63bd85bc8177001c2ee40ad8e7e1a82034c2410e7e117a028c12100a100fe29f83cf0a89001e003803f048201a412080ad0176001c01f8457080606fc2d086ad0bdd02ee003804f037e17ac2f285a10016049c2f983cf04a902b600387d90b65023e2d783cf0b6901fe053848480d3029c30a406380be162a003c031000d018602083b901760cf2003c5830b42018400381d1001617cc2f28127009217ac03481ee80c3168400380610b6616b400385f300c61dec2f54063877203342f785e5079e0b6c1a1854280c3001c06085b280b3016c2b6401b879e07b414a4007803603242b780070ae606fc07a86cd0afa056420184cf0b01001e3bd800680a311d424980ff02a2069200dc0070036005402c877b0b660094047401b80a202a40038061003601663bd858f037e0e7c02d846d0aa1006e2c880df00360162030c0510152001c1208061037e01fc327803b00c5023e1da82410a86073c0d586970bdd018e1da82410d2e0ae2030c0070ef616ca028c0510b4101660c3852480a3001c2c5825b00b2014403080210032029c1c040518016017c02882d30826124c19086f70a2617c202cc0a7000e162c0318059008216ca031c0a700c501660f6805f00fe0b4c02c86d880ff096c0794063800e018c02080c50b69018e028805900be0b4c24983b506ee13dc19085970d320fec2f840598372033c2d94051804203142e1404982de0f3c0c940078bd6160c2d08007009200540048059021a018c0838128800f16cc02480070be60f3c00a827f00b600ac2b5400780120ff41028321064e001c2c586c506c202b407040078772001c00a805f01e20dcc06d8377064a12a415882bd056a06e40de845b08c21c5c2b0811f0b8202f4136812100a205b4124824706aa150c03f836f06620254047406180be07b41ab4049814e03ac03080df009216742a8856f035e163a024c06101d6012412080630ae616142bf81bf079e09f432b851c80c7037c03181230ace016c0984123879e0bec13f844b00b61f0c2aa40638b6a17b40d7856c80c303ac02480610b3a15bc2c781070b45018603180eb0092096c07981350ae616142bf81bf079e08f4161827f04aa07b40f580610246067a09ac04901d604a42d981070bd504c613f83cf073e16ba094c63f0b69041e0df83cc81e7008400c838081d7029c37440df8f6e156400e85908093) (q (ReplayFast.packedGroup 6 0x13427f850701d2087c063849c80ab00e40c1847509261ddc3bc81a70bde001425484b5055a00242ec80a30656015c1fc842b044e175c03e814f0321014e00b85c080a3017c011858a808300e409d402b84760032011c0a50cbd006e0858084802f00ac00680170082008c00b857f0b16014c2b8801b0b09008e0068039041a005c00680410006018c06882670b1609fc36a849308ea01442f485e10356182c27b812b004604040f481e7039608aa028c0b30b15010611f8096802f010400680170e1e0344014c38b0556014200bc0170af6003401480030b16109425f84f50f7101460b580ba809b016c02a4017802e010600680390091005e0068039041a177400180170b1500ae006801180720832006c00d00321474006801500820044054802b013203a4046805102d6044a015c04100220034034806e8023003400880990e1e000c008800d00420064020808b013214cc15d84890c521e4c181834b09621bb426384910ea90046009800c801f1ecc172400d8b06003401580410006013400780a900220ac415d806b00b601ec03a807900c2057c0bd87530536142a030c24304b616f429f856704ea01843ac86970d9e05ac14c85e1014204541de406b87f602dc17e809b0b790046008809109660d6c1304011801e01ac03b84010a7e018400885e080ef08c403080b7024609dc2dd406b86b6088a026c52707f6090c02682bb0bda0edc1d6404d87f6003c293804d0a8a100403080110bcd013605485c305fa1512007c3fb0152090c0e683130422003c19086c5009a088c02a805b064a17e412f8061075a02dc1db82770bc101561068566809b15b402d820d01d617b2015c003001a00ac02680910306016c387856a809b02b4026853b0bb20aec17284b30156097412985b8809b02b406685ea808b0f3c2b3401180b604b413b801104ba0564255817108a211c425181c7008a011c14b83c3012a0cd40d4815b091613bc208402b801a0104344817b00ad00462a784e5025a09dc03a8548801b00ac00680410b0201542c281ab002215fc1e78086805700ac02683c700b601040068055002202242b340698152090c0498618809b00ac1e3805b000600340208055009a01a414a82e503ca1a0c0604069879e02242b6404d801a010402a8003057601ac079402b801a0104001854100aa17c401585e902f60834048873102ae129c19b815903ca016c2658569034e1bb4049830300ed00ae2a0800305760f3c16e85f90156097410085be801b160c05e8003008200ac006804d0b7214ec00885d901460fa4055404d809a033c24b80110a7d01360d5804d08ea124c3ba404d85760202006c0cb083a01a405c80cf01ae129c026800c817312cc15d80810b7202ac29d408189661e4a006c00d0a5900ae04086df0055020608680b9035603140c1800506ea0d541e4849300d212a40c681cb0c16084c1018081019e032406bc0110bb1032624b80c8819f00442de40c98a5a1ccc0974081864a17e415d825d04fe0f3c04040c580b60a3c28c84970ac501a60d5847500d1030615d84b305a6097402d828f04ea146205ec0ef017a0f1c02d856a817b03bc05e402b8bb617c419182230bd202443bf84c10e820c0c01540bd800602e62ed856900b6060c0488467057617a205bc09b0a7d02ce10080c881570aec3cb404d86120932020c04d0082160a029c2670b01009e013857a8083162c00180410daa124c23a80530bd5010600180ab0b16010406440ab8b160324136814b054e017c15d83c708ce176a026c013009902062a282750b85010602085c080ef09342df404184ea150a00bc05f00130c8c07585ea8007000c2ca803b0012022401d877b0102000c0208017009202642ce856f00ee154200bc081000e000c2cc856f002e08642c54081800600242d1402b805602ac04086ec809700ac18f814b0dda012c0554097815218aa046c3fb062e0232049c0e90056084404940038006173a048c4750926014a044c02b0eb205ac341811301da13a2029c3b702f61cc40ab815903ca046407f4051846602e2008c17b0e62055c0ac81e50205000e2c18003002202240208007061a09043bd84f30ace010402d83370bd600840bd80cf035a06e402840118012000c00885f28007000c05e80030076002402940898076025a008c011000e0c3402082410311020e1d2851880a70104120852d0032170c1e7827f00be0a3c32d858a80230f3c02d82ac8007010425c80090076150c008803b0a86000c02d877b01de159a001c04100320cdc23a83b909261b040d384070ef60cdc27085e1000617a2008c0410022014a035c3cf01de15b2029c01900820ee4203833708ea124c36081a704fe0cdc27083cf0bce000c2f8401381de01ba008c05f0189003e01784a4801b0c2404440098b42014c2e780110012001c1dc80130c8e003401d800f009a03c42df83c70ab2017c09b400d8b060ee41a180110c8e0034024858b0a860064150405380a616542b78397000e166401d8241008213cc04c855100b6001426184a900820ee42c886b10272167a00bc0170a4901861d9823680a7014c1cb85ce80a7014c030806b0482010427980830ab2090402084f3018204e42b4408384820104279856280d716dc2e380270b1601ac2af406180a6173c36880f101ae1b4400e841d00b6) (ReplayFast.packedGroup 5 0x29c08680190036068c1d180430672012424d401b837e006c14685e4803702b40df8033001e0c5412b826d03760e9c011837b003617ca011c32101b6037200dc2cd06ba0e241f7867b0b15006602085c8802300442d0800f062a187413385f3002e0f3c0148012802f0bec04e85428023003c00383150c3a0434021807e801f00d400b831f0022168400780a303e214ec30e82890bad003e00c85eb029609b42f983cf001e173a00cc5eb029609b418f803303c20e5400d812700320f3c14440198a8a06fc00c83f7088a11cc19d80650ad9006e2f3853d079e07c200bc0110b42005c051802f0bb5005e019823f002e00ec00d80230bfa02942c5802b079e0d4c01785cd03da187a017c79905f100ae01d85f10ba2184c01783c50bcd008e01183cf05f2124437b81070b01008e01585850ba206fc0118492803700ec2f485cb0356184c13483c50bc1005e0098017079e0be424881f10dee150200bc5f104c61512009c5e904c614fa008c5dd002e052c13680110b421794093826b002e004c0f085ce8027168400b80110bca17cc08681c3024e05242e781bf00260d9c2c583530a1d004e0278127029609b418f80330092012c00980390f46030c22a80470099005e00885a1002e03f42eb40178b42006c084801d002e0fd2026c0830a39010630985cc8037168400880330bc601042e486f7091e124c2fc801a808306ac01d81cf0a7900e60528169016a06c4070815d06a1004601c85a1063e18740a5826d00660a1c01383f1002200f40b6817f0a861aa40208159014a0f5c3f681548083049400c8283021e069c2408251016900f6385839307d500e61ff84fa805f10cc2f8402b8dee17c2008c033002100a60c0802700661c2c1f582c9095a0a2c3254003807a000a013c2a9063a1132011c3230966119426087930f1e0d1417981a105ed006e2608364802f00bc155868302d6096403883db06f20824218401186320f9c1d1400d856e0bba002c4250b15000e2d08003083e0034068823f000a006c014400583be000e015800d007208340088053000a005c0068003004e15ec00480230766050409f8025037200e438f82f9080a0b0c31381a703ca055407c83ab03a60702011c0d3001200e412d82fb08ee008c1d4811b02e2056407f8121023a1c7c0e04027800a15ec0298003001a001400886f902b2015c2c081ab0612133c26c81b904e604fc2be401180a60014013858a801316141e7857e800b00ac006801100a60034001804107520ecc0288005096a00242ec832b0bad0106012825b059e00e402a805f0b1605a40528023008206e419485dd0646142415d807500f6))) (q (ReplayFast.packedGroup 4 0xec2e980130242119401b81bf005a028c3c7832304da005c05f4013879e001c2de8021049d003e0c0875f03ca013c00780130b2a1eb400884b3024200942cd870b06820eba012c013009e003c3d684b30b2a1494003802d0b221eec2cc401d87d6087401340138026007400780070016013c3c881590302081c3af81e5037e00441cf80f5099e1334090805d034e162c0fb80a501c2009c29e85e3006e009406383a10636038a009c00f0ebe07940c0802b005a1eb400884b3024e1b3c0c080130aca158c328870a801f000c2c7875f03ca1e440ac8181001616d43678555003a040c2948037009e16a410383dd00e6009401685ab001e0174265858b034e07dc05280e1018e0e84057830301aa1efc21f400f86461ee425f83e10286119c19781a7048a0d341a7809f05ae0294007830a80571b3c28c401b807e002e01885a10016006a014c40b0e321c1a013c03d086a0faa011c0310b41007e341816b01ee059c0368516803703ec00cc0030b65005e06184f88027157c01d8518802306fc088400f803e019c1874007800e002c01a85a0800f00d42d0800f000e00441338315014e00cc11f80190bfa009c33882a504ae17cc00b829d079e0e7419c834700260dec24d80b101b21d7a00cc033001e0c5412b8671054a009c00382670022) (q (ReplayFast.packedGroup 3 0x400b85b2800300c4003839f037e002c2a18031001e168400d858b02d20004006805b003a11b407a8564803b00740ae814507961054014816b0ad5007600e8156801b00c40068582803700c400680e7073e00c4003c63f000e037a00bc00302ca1b8c3f4801a8027059438a873c801f000c005808f001a003c00f800701be0e7a007c00f079e000c005800d0012016c00f8566801f000c005808f001a00242f6816f003e001c06f805907310036001800b001e006c04787690076174c00987ad098212cc00585ed0036001c01685c3014600843c787410f6a0c8c3c9826f04e20c1c00682f680271eb4259800b0036) (ReplayFast.packedGroup 2 0x8031003100061c3800b00060004018858e8007003400181650f3a199400287e90df2002402d8006801b000c0b2871d0fd205840a98155002a05dc0f2872d0026082c0998105034e0f82005c0fb000616cc000c0010046049400581e50021002e011815702aa05b40ac86a90001001e022856c8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13637 : (runProg 5 (evenMask 217) (s13637,get4 s13637 0) p13637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h59 h69 h74 h75 h85 h89 h101 h114 h117 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6621 u37 37) u59 59) u101 101) u123 123)
  have u80 := (R (R (R (R Z6622 u37 37) u59 59) u101 101) u123 123)
  have u64 := (R (R (R (R Z6623 u37 37) u59 59) u101 101) u123 123)
  have u128 := (R (R (R (R Z6624 u37 37) u59 59) u101 101) u123 123)
  have u11 := (R (R (R (R (R Z7375 u37 37) u59 59) u75 75) u101 101) u123 123)
  have u25 := (R (R (R (R (R Z7710 u37 37) u59 59) u89 89) u101 101) u123 123)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s13637 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u32 Z1520 32),Z2946,(R u1 Z4 1)⟩,⟨(R Z322 u3 3),Z1848,Z3505,(R Z322 u3 3)⟩,⟨(R (R Z907 u17 17) u50 50),Z2135,Z4039,(R (R Z907 u17 17) u50 50)⟩,⟨(R u85 Z1190 85),(R u48 Z2403 48),(R (R Z7149 u37 37) u101 101),(R u85 Z1190 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1604 96),Z3144,(R u1 Z45 1)⟩,⟨(R Z404 u80 80),Z1924,Z3617,(R Z404 u80 80)⟩,⟨Z989,Z2189,Z6793,Z989⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u112 Z2481 112),(R (R (R (R Z7544 u37 37) u59 59) u101 101) u123 123),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨(R u65 Z130 65),(R u113 (R u65 Z1701 65) 113),Z3321,(R u65 Z130 65)⟩,⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z2009,Z3704,(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨Z1025,(R u112 Z2280 112),(R (R Z6860 u37 37) u101 101),Z1025⟩,⟨(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R Z2651 u50 50) u51 51),(R (R (R (R Z7746 u37 37) u59 59) u101 101) u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123)⟩⟩,⟨⟨(R (R Z218 u21 21) u37 37),(R (R Z1791 u3 3) u51 51),Z3424,(R (R Z218 u21 21) u37 37)⟩,⟨(R Z666 u69 69),(R u112 Z2064 112),Z3799,(R Z666 u69 69)⟩,⟨(R u85 Z1126 85),Z2340,(R (R Z7007 u59 59) u123 123),(R u85 Z1126 85)⟩,⟨(R u96 Z1456 96),Z2820,(R (R Z7804 u37 37) u101 101),(R u96 Z1456 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1548 96),(R Z2996 u114 114),(R u65 Z21 65)⟩,⟨Z343,Z1857,Z3514,Z343⟩,⟨(R (R Z933 u81 81) u114 114),Z2144,Z4628,(R (R Z933 u81 81) u114 114)⟩,⟨(R u32 Z1206 32),(R u112 Z2430 112),(R (R Z7445 u37 37) u101 101),(R u32 Z1206 32)⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1608 96),(R Z3156 u117 117),(R u65 Z65 65)⟩,⟨(R u65 Z450 65),(R u118 Z1967 118),Z3641,(R u65 Z450 65)⟩,⟨Z999,(R (R Z2239 u75 75) u123 123),(R (R Z6810 u37 37) u101 101),Z999⟩,⟨(R u25 Z1312 25),(R u113 Z2513 113),(R (R Z7597 u37 37) u101 101),(R u25 Z1312 25)⟩⟩,⟨⟨Z174,(R Z1736 u50 50),Z3327,Z174⟩,⟨(R (R Z616 u75 75) u80 80),Z2023,Z3756,(R (R Z616 u75 75) u80 80)⟩,⟨Z1038,(R u112 Z2287 112),(R (R Z6893 u37 37) u101 101),Z1038⟩,⟨(R u32 Z1414 32),(R Z2675 u114 114),(R (R Z7770 u37 37) u101 101),(R u32 Z1414 32)⟩⟩,⟨⟨Z285,Z1815,Z3434,Z285⟩,⟨(R u74 Z702 74),(R u112 Z2071 112),Z3823,(R u74 Z702 74)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R Z2347 u101 101),(R (R Z7013 u37 37) u101 101),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u25 Z1478 25),(R Z2834 u117 117),(R (R Z7812 u37 37) u101 101),(R u25 Z1478 25)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1558 96),(R (R Z3075 u59 59) u64 64),(R u65 Z32 65)⟩,⟨(R Z352 u69 69),Z1863,Z3559,(R Z352 u69 69)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2167,Z6713,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1232 96),(R u112 Z2434 112),(R (R Z7523 u37 37) u101 101),(R u96 Z1232 96)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u96 Z1649 96),(R Z3207 u128 128),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u74 Z507 74),Z1977,Z3647,(R u74 Z507 74)⟩,⟨Z1015,(R u48 Z2255 48),Z6842,Z1015⟩,⟨(R u74 Z1349 74),(R u113 Z2604 113),(R (R Z7609 u37 37) u101 101),(R u74 Z1349 74)⟩⟩,⟨⟨Z183,Z1756,Z3351,Z183⟩,⟨Z638,(R Z2027 u101 101),Z3763,Z638⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z2308,(R (R Z6951 u37 37) u101 101),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u32 Z1432 32),(R (R (R Z2705 u21 21) u37 37) u54 54),(R (R Z7775 u37 37) u101 101),(R u32 Z1432 32)⟩⟩,⟨⟨(R Z298 u69 69),Z1820,Z3488,(R Z298 u69 69)⟩,⟨(R u11 Z735 11),Z2083,Z3861,(R u11 Z735 11)⟩,⟨(R u85 Z1175 85),(R u112 Z2375 112),(R (R Z7093 u59 59) u123 123),(R u85 Z1175 85)⟩,⟨(R u85 Z1500 85),(R u118 Z2867 118),(R (R Z7816 u37 37) u101 101),(R u85 Z1500 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1600 96),(R (R Z3101 u123 123) u128 128),(R u1 Z38 1)⟩,⟨Z380,Z1867,Z3595,Z380⟩,⟨(R Z984 u81 81),(R u74 Z2177 74),(R (R Z6723 u37 37) u101 101),(R Z984 u81 81)⟩,⟨(R u96 Z1241 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7539 u37 37) u101 101),(R u96 Z1241 96)⟩⟩,⟨⟨(R u65 Z117 65),(R u49 (R u1 Z1669 1) 49),Z3317,(R u65 Z117 65)⟩,⟨(R u74 Z511 74),Z1995,Z3684,(R u74 Z511 74)⟩,⟨Z1019,(R u112 Z2273 112),(R (R Z6854 u59 59) u123 123),Z1019⟩,⟨Z1360,(R u113 Z2617 113),(R (R Z7741 u37 37) u101 101),Z1360⟩⟩,⟨⟨Z191,(R Z1763 u114 114),Z3372,Z191⟩,⟨Z654,(R u48 Z2041 48),Z3771,Z654⟩,⟨Z1095,Z2328,(R (R Z6993 u37 37) u101 101),Z1095⟩,⟨(R u96 Z1446 96),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7799 u37 37) u101 101),(R u96 Z1446 96)⟩⟩,⟨⟨Z315,Z1834,Z3498,Z315⟩,⟨(R (R Z775 u75 75) u80 80),Z2130,Z3875,(R (R Z775 u75 75) u80 80)⟩,⟨(R u85 Z1186 85),(R u112 Z2387 112),(R (R Z7137 u37 37) u101 101),(R u85 Z1186 85)⟩,⟨(R u85 Z1507 85),(R u113 Z2924 113),(R u85 Z1507 85),(R u85 Z1507 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u32 Z1521 32),Z2958,(R u1 Z7 1)⟩,⟨(R Z323 u3 3),Z1852,Z3506,(R Z323 u3 3)⟩,⟨(R (R Z908 u17 17) u50 50),Z2136,Z4043,(R (R Z908 u17 17) u50 50)⟩,⟨Z1191,(R u48 Z2410 48),(R (R (R (R Z7150 u37 37) u59 59) u101 101) u123 123),Z1191⟩⟩,⟨⟨(R u65 Z62 65),(R u96 Z1605 96),Z3147,(R u65 Z62 65)⟩,⟨(R Z405 u80 80),(R (R Z1948 u37 37) u54 54),Z3619,(R Z405 u80 80)⟩,⟨Z990,(R u11 Z2204 11),Z6796,Z990⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7545 u37 37) u101 101),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨(R Z139 u75 75),(R u113 (R u65 Z1705 65) 113),Z3323,(R Z139 u75 75)⟩,⟨Z565,Z2010,Z3706,Z565⟩,⟨Z1031,(R u112 Z2281 112),(R (R (R (R Z6861 u37 37) u59 59) u101 101) u123 123),Z1031⟩,⟨(R (R (R Z1410 u75 75) u89 89) u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z7747 u37 37) u101 101),(R (R (R Z1410 u75 75) u89 89) u123 123)⟩⟩,⟨⟨Z247,Z1812,Z3427,Z247⟩,⟨(R Z669 u69 69),(R u112 Z2065 112),Z3800,(R Z669 u69 69)⟩,⟨(R u85 Z1127 85),(R Z2343 u101 101),(R (R Z7009 u37 37) u101 101),(R u85 Z1127 85)⟩,⟨(R u96 Z1457 96),Z2821,(R (R Z7805 u37 37) u101 101),(R u96 Z1457 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1549 96),(R Z2997 u114 114),(R u65 Z23 65)⟩,⟨(R Z347 u69 69),Z1858,Z3530,(R Z347 u69 69)⟩,⟨(R (R Z934 u81 81) u114 114),(R Z2162 u10 10),Z4770,(R (R Z934 u81 81) u114 114)⟩,⟨(R u32 Z1209 32),(R u112 Z2431 112),(R (R (R (R Z7466 u37 37) u59 59) u101 101) u123 123),(R u32 Z1209 32)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u118 Z3189 118),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u74 Z489 74),(R u118 Z1969 118),Z3642,(R u74 Z489 74)⟩,⟨Z1002,(R (R Z2241 u75 75) u123 123),Z6839,Z1002⟩,⟨(R u25 Z1316 25),(R u113 Z2518 113),(R (R Z7605 u37 37) u101 101),(R u25 Z1316 25)⟩⟩,⟨⟨Z176,(R Z1737 u50 50),Z3328,Z176⟩,⟨Z618,(R Z2024 u101 101),Z3759,Z618⟩,⟨Z1039,Z2295,Z6894,Z1039⟩,⟨(R u32 Z1418 32),(R Z2676 u114 114),(R (R Z7772 u37 37) u101 101),(R u32 Z1418 32)⟩⟩,⟨⟨Z288,Z1817,Z3437,Z288⟩,⟨(R u74 Z704 74),(R u112 Z2073 112),Z3830,(R u74 Z704 74)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R u48 Z2349 48),(R (R (R (R Z7014 u37 37) u59 59) u101 101) u123 123),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u25 Z1479 25),(R Z2835 u117 117),(R (R (R (R Z7813 u37 37) u59 59) u101 101) u123 123),(R u25 Z1479 25)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u32 Z1573 32),Z3092,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z354,Z1864,Z3560,Z354⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2170,Z6717,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1235 96),(R u112 Z2435 112),(R (R Z7529 u59 59) u123 123),(R u96 Z1235 96)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u96 Z1652 96),Z3253,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u74 Z508 74),Z1984,Z3649,(R u74 Z508 74)⟩,⟨Z1016,(R u48 Z2260 48),Z6844,Z1016⟩,⟨(R u74 Z1350 74),(R u113 Z2605 113),(R (R (R (R Z7610 u37 37) u59 59) u101 101) u123 123),(R u74 Z1350 74)⟩⟩,⟨⟨Z186,(R Z1759 u114 114),Z3352,Z186⟩,⟨(R Z644 u9 9),(R Z2029 u101 101),Z3764,(R Z644 u9 9)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z2314,(R (R Z6957 u59 59) u123 123),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1440 96),(R u118 Z2774 118),(R (R Z7792 u59 59) u123 123),(R u96 Z1440 96)⟩⟩,⟨⟨Z300,Z1821,Z3489,Z300⟩,⟨(R Z748 u16 16),(R (R Z2107 u9 9) u57 57),Z3863,(R Z748 u16 16)⟩,⟨(R u85 Z1177 85),(R u112 Z2376 112),(R (R Z7099 u37 37) u101 101),(R u85 Z1177 85)⟩,⟨(R u85 Z1501 85),(R u118 Z2870 118),(R (R (R (R Z7817 u37 37) u59 59) u101 101) u123 123),(R u85 Z1501 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1601 96),(R (R Z3103 u123 123) u128 128),(R u1 Z39 1)⟩,⟨Z385,Z1868,Z3613,Z385⟩,⟨(R Z985 u81 81),(R u74 Z2178 74),(R (R Z6729 u59 59) u123 123),(R Z985 u81 81)⟩,⟨(R u96 Z1244 96),(R u112 Z2472 112),(R (R Z7540 u37 37) u101 101),(R u96 Z1244 96)⟩⟩,⟨⟨(R u65 Z118 65),(R u49 (R u1 Z1675 1) 49),Z3318,(R u65 Z118 65)⟩,⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z1996,Z3697,(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨Z1021,(R u112 Z2274 112),(R (R Z6856 u37 37) u101 101),Z1021⟩,⟨(R u25 (R u11 Z1363 11) 25),Z2628,(R (R Z7742 u37 37) u101 101),(R u25 (R u11 Z1363 11) 25)⟩⟩,⟨⟨(R u1 Z195 1),Z1765,Z3384,(R u1 Z195 1)⟩,⟨Z656,(R u48 Z2050 48),Z3773,Z656⟩,⟨(R (R Z1119 u21 21) u54 54),Z2333,Z6994,(R (R Z1119 u21 21) u54 54)⟩,⟨(R u96 Z1450 96),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7800 u37 37) u101 101),(R u96 Z1450 96)⟩⟩,⟨⟨Z316,Z1845,Z3500,Z316⟩,⟨Z883,Z2131,Z3881,Z883⟩,⟨(R u85 Z1187 85),(R u112 Z2388 112),(R (R Z7145 u37 37) u101 101),(R u85 Z1187 85)⟩,⟨Z1508,(R u113 Z2927 113),Z1508,Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R u96 Z1546 96),(R Z2993 u114 114),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R Z326 u3 3),Z1854,Z3509,(R Z326 u3 3)⟩,⟨(R (R Z931 u81 81) u114 114),Z2138,Z4232,(R (R Z931 u81 81) u114 114)⟩,⟨Z1193,(R u112 Z2428 112),(R (R Z7151 u37 37) u101 101),Z1193⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u96 Z1606 96),(R Z3152 u117 117),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u74 (R u65 Z437 65) 74),(R u118 Z1962 118),Z3632,(R u74 (R u65 Z437 65) 74)⟩,⟨Z992,Z2217,(R (R Z6798 u37 37) u101 101),Z992⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z7555 u59 59) u123 123),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨(R Z164 u3 3),Z1727,Z3325,(R Z164 u3 3)⟩,⟨(R (R Z591 u10 10) u16 16),Z2021,Z3708,(R (R Z591 u10 10) u16 16)⟩,⟨Z1035,(R u112 Z2285 112),(R (R Z6862 u37 37) u101 101),Z1035⟩,⟨(R (R (R Z1412 u75 75) u89 89) u123 123),Z2659,(R (R Z7766 u59 59) u123 123),(R (R (R Z1412 u75 75) u89 89) u123 123)⟩⟩,⟨⟨Z250,Z1813,Z3428,Z250⟩,⟨(R Z670 u69 69),(R u112 Z2067 112),Z3806,(R Z670 u69 69)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z2345 u101 101),(R (R Z7010 u37 37) u101 101),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1466,Z2822,(R (R (R (R Z7806 u37 37) u59 59) u101 101) u123 123),Z1466⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1556 96),(R Z2998 u114 114),(R u65 Z25 65)⟩,⟨(R Z348 u69 69),Z1859,Z3553,(R Z348 u69 69)⟩,⟨Z936,Z2164,Z4789,Z936⟩,⟨(R u32 Z1212 32),(R u112 Z2432 112),Z7492,(R u32 Z1212 32)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1644 96),Z3190,(R u65 Z67 65)⟩,⟨(R u74 Z503 74),(R u118 Z1970 118),Z3644,(R u74 Z503 74)⟩,⟨Z1005,(R u48 Z2247 48),(R (R Z6840 u37 37) u101 101),Z1005⟩,⟨(R Z1333 u10 10),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R Z7606 u37 37) u101 101),(R Z1333 u10 10)⟩⟩,⟨⟨Z179,Z1749,Z3333,Z179⟩,⟨Z633,(R Z2025 u101 101),Z3760,Z633⟩,⟨Z1041,Z2301,Z6949,Z1041⟩,⟨(R u32 Z1419 32),(R Z2677 u114 114),(R (R Z7773 u37 37) u101 101),(R u32 Z1419 32)⟩⟩,⟨⟨(R Z294 u69 69),Z1818,Z3446,(R Z294 u69 69)⟩,⟨(R u74 Z714 74),(R u112 Z2074 112),Z3854,(R u74 Z714 74)⟩,⟨Z1148,(R u48 Z2350 48),(R (R Z7015 u37 37) u101 101),Z1148⟩,⟨(R u25 Z1485 25),(R Z2836 u117 117),(R (R Z7814 u37 37) u101 101),(R u25 Z1485 25)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1575 32),Z3093,Z35⟩,⟨Z359,Z1865,Z3561,Z359⟩,⟨Z969,(R u74 Z2171 74),Z6721,Z969⟩,⟨(R u96 Z1236 96),(R u112 Z2436 112),(R (R Z7531 u37 37) u101 101),(R u96 Z1236 96)⟩⟩,⟨⟨(R u65 Z71 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z3260 u123 123) u128 128),(R u65 Z71 65)⟩,⟨(R u74 Z509 74),Z1987,Z3651,(R u74 Z509 74)⟩,⟨Z1017,(R u48 Z2261 48),Z6845,Z1017⟩,⟨(R u74 Z1353 74),(R u113 Z2613 113),(R (R Z7611 u37 37) u101 101),(R u74 Z1353 74)⟩⟩,⟨⟨Z188,(R Z1761 u114 114),Z3357,Z188⟩,⟨Z647,(R u48 Z2032 48),Z3765,Z647⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z2319 u37 37),(R (R Z6963 u37 37) u101 101),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1444 96),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z7796 u59 59) u123 123),(R u96 Z1444 96)⟩⟩,⟨⟨Z304,Z1822,Z3495,Z304⟩,⟨(R (R Z771 u75 75) u80 80),(R (R Z2108 u9 9) u57 57),Z3866,(R (R Z771 u75 75) u80 80)⟩,⟨(R u85 Z1178 85),(R u112 Z2377 112),(R (R Z7129 u37 37) u101 101),(R u85 Z1178 85)⟩,⟨Z1502,(R u118 Z2879 118),(R (R Z7830 u59 59) u123 123),Z1502⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1602 96),Z3105,(R u1 Z41 1)⟩,⟨(R Z401 u80 80),Z1869,Z3614,(R Z401 u80 80)⟩,⟨(R Z986 u81 81),(R u74 Z2180 74),(R (R Z6740 u37 37) u101 101),(R Z986 u81 81)⟩,⟨(R u96 Z1245 96),(R u112 Z2473 112),(R (R Z7542 u37 37) u101 101),(R u96 Z1245 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u49 (R u1 Z1679 1) 49),Z3319,(R u65 Z126 65)⟩,⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z1997,Z3699,(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨Z1023,(R u112 Z2275 112),(R (R Z6857 u37 37) u101 101),Z1023⟩,⟨(R u25 (R u11 Z1372 11) 25),(R (R Z2649 u50 50) u51 51),(R (R Z7744 u37 37) u101 101),(R u25 (R u11 Z1372 11) 25)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1788 u3 3) u51 51),Z3385,(R u1 Z199 1)⟩,⟨Z660,(R u112 Z2058 112),Z3774,Z660⟩,⟨(R u85 Z1122 85),Z2334,(R (R Z6999 u59 59) u123 123),(R u85 Z1122 85)⟩,⟨(R u96 Z1451 96),Z2787,(R (R (R (R Z7801 u37 37) u59 59) u101 101) u123 123),(R u96 Z1451 96)⟩⟩,⟨⟨Z320,Z1846,Z3501,Z320⟩,⟨Z897,Z2133,Z4023,Z897⟩,⟨(R u85 Z1188 85),(R u112 Z2390 112),(R (R Z7146 u37 37) u101 101),(R u85 Z1188 85)⟩,⟨(R u85 Z1512 85),(R u113 Z2936 113),(R u85 Z1512 85),(R u85 Z1512 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1547 96),(R Z2994 u114 114),(R u65 Z19 65)⟩,⟨Z334,Z1856,Z3510,Z334⟩,⟨(R (R Z932 u81 81) u114 114),Z2141,Z4400,(R (R Z932 u81 81) u114 114)⟩,⟨Z1199,(R u112 Z2429 112),(R (R Z7415 u37 37) u101 101),Z1199⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1607 96),(R Z3153 u117 117),(R u65 Z64 65)⟩,⟨(R u74 (R u65 Z441 65) 74),(R u118 Z1966 118),Z3639,(R u74 (R u65 Z441 65) 74)⟩,⟨Z993,Z2226,(R (R Z6804 u59 59) u123 123),Z993⟩,⟨Z1307,(R u113 Z2512 113),(R (R Z7562 u59 59) u123 123),Z1307⟩⟩,⟨⟨(R Z165 u3 3),(R Z1735 u50 50),Z3326,(R Z165 u3 3)⟩,⟨(R u74 Z605 74),Z2022,Z3735,(R u74 Z605 74)⟩,⟨Z1037,(R u112 Z2286 112),(R (R Z6867 u59 59) u123 123),Z1037⟩,⟨Z1413,Z2663,(R (R Z7769 u37 37) u101 101),Z1413⟩⟩,⟨⟨Z272,Z1814,Z3430,Z272⟩,⟨Z671,(R u112 Z2070 112),Z3808,Z671⟩,⟨(R u85 Z1129 85),(R Z2346 u101 101),(R (R Z7012 u37 37) u101 101),(R u85 Z1129 85)⟩,⟨(R u25 Z1472 25),Z2831,(R (R Z7807 u37 37) u101 101),(R u25 Z1472 25)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1557 96),Z3052,(R u65 Z27 65)⟩,⟨(R Z349 u69 69),Z1860,Z3555,(R Z349 u69 69)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u74 Z2166 74),Z5358,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1229 96),(R u112 Z2433 112),(R (R Z7493 u37 37) u101 101),(R u96 Z1229 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1645 96),(R u118 Z3202 118),(R u65 Z68 65)⟩,⟨(R u74 Z506 74),(R Z1972 u101 101),Z3645,(R u74 Z506 74)⟩,⟨Z1014,(R u48 Z2253 48),Z6841,Z1014⟩,⟨(R u74 Z1347 74),(R u113 Z2602 113),(R (R Z7608 u37 37) u101 101),(R u74 Z1347 74)⟩⟩,⟨⟨Z180,Z1751,Z3339,Z180⟩,⟨Z634,(R Z2026 u101 101),Z3761,Z634⟩,⟨(R u85 Z1070 85),Z2307,Z6950,(R u85 Z1070 85)⟩,⟨(R u32 Z1424 32),(R u49 Z2692 49),(R (R (R (R Z7774 u37 37) u59 59) u101 101) u123 123),(R u32 Z1424 32)⟩⟩,⟨⟨(R Z296 u69 69),Z1819,Z3465,(R Z296 u69 69)⟩,⟨(R Z721 u80 80),(R u112 Z2076 112),Z3860,(R Z721 u80 80)⟩,⟨Z1167,(R u48 Z2359 48),(R (R Z7087 u37 37) u101 101),Z1167⟩,⟨(R Z1490 u21 21),(R Z2839 u117 117),(R (R (R (R Z7815 u37 37) u59 59) u101 101) u123 123),(R Z1490 u21 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1599 96),(R (R Z3099 u123 123) u128 128),(R u1 Z36 1)⟩,⟨(R Z379 u16 16),Z1866,Z3564,(R Z379 u16 16)⟩,⟨(R Z983 u81 81),(R u74 Z2172 74),Z6722,(R Z983 u81 81)⟩,⟨(R u96 Z1238 96),(R u112 Z2437 112),(R (R Z7537 u59 59) u123 123),(R u96 Z1238 96)⟩⟩,⟨⟨(R u65 Z115 65),Z1659,(R (R Z3262 u123 123) u128 128),(R u65 Z115 65)⟩,⟨(R u74 Z510 74),Z1994,Z3677,(R u74 Z510 74)⟩,⟨Z1018,(R u112 Z2269 112),(R (R Z6848 u37 37) u101 101),Z1018⟩,⟨(R Z1355 u89 89),(R u113 Z2614 113),(R (R Z7733 u37 37) u101 101),(R Z1355 u89 89)⟩⟩,⟨⟨Z190,(R Z1762 u114 114),Z3361,Z190⟩,⟨Z648,(R u48 Z2035 48),Z3767,Z648⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z2327,Z6992,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1445 96),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z7797 u37 37) u101 101),(R u96 Z1445 96)⟩⟩,⟨⟨Z314,Z1828,Z3496,Z314⟩,⟨(R (R Z773 u75 75) u80 80),(R (R Z2109 u9 9) u57 57),Z3868,(R (R Z773 u75 75) u80 80)⟩,⟨(R u85 Z1185 85),(R u112 Z2385 112),Z7130,(R u85 Z1185 85)⟩,⟨(R u85 Z1506 85),(R Z2891 u128 128),(R u85 Z1506 85),(R u85 Z1506 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 Z1603 96),Z3138,(R u1 Z42 1)⟩,⟨(R Z403 u80 80),Z1870,Z3616,(R Z403 u80 80)⟩,⟨(R Z988 u81 81),(R u74 Z2182 74),Z6741,(R Z988 u81 81)⟩,⟨(R u96 Z1247 96),(R u112 Z2474 112),(R (R Z7543 u37 37) u101 101),(R u96 Z1247 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u113 (R u65 Z1695 65) 113),Z3320,(R u65 Z127 65)⟩,⟨(R u11 (R (R Z536 u3 3) u9 9) 11),(R Z2001 u37 37),Z3703,(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨Z1024,(R u112 Z2279 112),(R (R Z6859 u37 37) u101 101),Z1024⟩,⟨(R u25 (R u11 Z1374 11) 25),(R (R Z2650 u50 50) u51 51),(R (R Z7745 u37 37) u101 101),(R u25 (R u11 Z1374 11) 25)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1789 u3 3) u51 51),Z3394,(R u1 Z205 1)⟩,⟨(R Z665 u69 69),(R u112 Z2061 112),Z3793,(R Z665 u69 69)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z2337,(R (R Z7001 u37 37) u101 101),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u96 Z1452 96),Z2790,(R (R Z7802 u37 37) u101 101),(R u96 Z1452 96)⟩⟩,⟨⟨(R Z321 u3 3),Z1847,Z3503,(R Z321 u3 3)⟩,⟨(R (R Z906 u17 17) u50 50),Z2134,Z4028,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1189 85),(R u48 Z2402 48),(R (R Z7148 u37 37) u101 101),(R u85 Z1189 85)⟩,⟨(R Z1515 u89 89),(R (R Z2942 u89 89) u123 123),(R Z1515 u89 89),(R Z1515 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13637 ok13637)
