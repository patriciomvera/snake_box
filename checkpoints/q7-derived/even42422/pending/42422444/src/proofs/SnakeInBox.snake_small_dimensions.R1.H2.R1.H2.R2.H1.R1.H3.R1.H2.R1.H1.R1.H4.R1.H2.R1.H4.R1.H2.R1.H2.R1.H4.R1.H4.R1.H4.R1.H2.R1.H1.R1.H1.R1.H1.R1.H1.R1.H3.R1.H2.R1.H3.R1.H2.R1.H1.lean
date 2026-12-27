import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s29013 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3293523) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 6862945485923151052828) (lf 15637815465) (lf 15637815465)) (node (lf 1827023) (lf 1157509776159227918) (lf 1827023) (lf 1827023)) (node (lf 17114456239) (lf 9224470993237368012814) (lf 17114456239) (lf 17114456239))) (node (node (lf 43432789811215) (lf 3473789) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638307680295) (lf 8855274911780210950174) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 1157540563290570778) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968232630) (lf 9224254827052323602458) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118209782145171) (lf 837761894164414504) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091067) (lf 9150548926545760272430) (lf 16980091067) (lf 16980091067)) (node (lf 16846119123) (lf 115459526328402) (lf 16846119123) (lf 16846119123)) (node (lf 1056889) (lf 1044950569519480914) (lf 1056889) (lf 1056889))) (node (node (lf 34636696870927) (lf 6346382602065745772560) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747289221) (lf 9371927886321861476428) (lf 117111747289221) (lf 117111747289221)) (node (lf 1712289) (lf 891797398010150924) (lf 1712289) (lf 1712289)) (lf 3359007))) (node (node (node (lf 1188989886728896521) (lf 3375457) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1417261) (lf 6863008536317934354460) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 1107974028549603342) (lf 14027448525) (lf 14027448525)) (node (lf 16846332147) (lf 115454224252948) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 837748700024881168) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 7379481348182792060968) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 141298385125414) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302006923448) (lf 945847186716246054) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7969822190145161576584) (lf 1116988373153112110) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228243487) (lf 7896044233139708969014) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 1157560360539963508) (lf 16980353243) (lf 16980353243)) (lf 3326211)) (node (node (lf 8191210140627843104918) (lf 8043618164838932889616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 9372081028500401651824) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1098987170125742092) (lf 15638257863) (lf 15638257863)) (lf 3309867))) (node (node (node (lf 1006739467) (lf 3244397) (lf 1006739467) (lf 1006739467)) (node (lf 855780697969049742) (lf 8043708243428550230044) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410953392339) (lf 10805411860) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 137447141638164) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674566190327676371080) (lf 954846689523949592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 9371864816135868874792) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 141303753916466) (lf 8120901717) (lf 8120901717)) (node (lf 1144052310303523002) (lf 127556637229106) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 102815008792731) (lf 927851479636181059) (lf 102815008792731) (lf 102815008792731)) (node (lf 499761) (lf 9372080996614564446262) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 891803994811580424) (lf 6375989279) (lf 6375989279)) (lf 3162383)) (node (node (lf 12148121733) (lf 6862963498122637312024) (lf 12148121733) (lf 12148121733)) (node (lf 8560262142083443769480) (lf 1157540562082611208) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 1125977980355641358) (lf 128108608430249) (lf 128108608430249)) (lf 3359031))) (node (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686377) (lf 8043555122140730982430) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158293) (lf 945844442500841494) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 9002956946363166375958) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650343447) (lf 963856087936163868) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004373065261210) (lf 9371909854331165917228) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 51133398278171) (lf 115462009790546) (lf 51133398278171) (lf 51133398278171)) (node (lf 2089087) (lf 1126007667170312260) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025421) (lf 1080981565829988419) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105521) (lf 9298140900131284402234) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 891790800940285964) (lf 761937) (lf 761937)) (lf 3211543)) (node (node (lf 100067236446375) (lf 6198817663272125448220) (lf 100067236446375) (lf 100067236446375)) (node (lf 14832738501) (lf 88520081686540) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930667) (lf 945833992576712718) (lf 68727060930667) (lf 68727060930667)) (lf 3457353)))) (node (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034123400) (lf 8043555121041219354652) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972559) (lf 1157532865903755278) (lf 14966972559) (lf 14966972559)) (node (lf 139654084542638) (lf 108861717659668) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 9961593097067841052682) (lf 3383707) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65424633159703) (lf 8043681222930297585694) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 1098966830100152346) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 1098987171065266202) (lf 2039929) (lf 2039929))) (node (node (lf 963870386017198226) (lf 1144006672785104936) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 1157560358258262098) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 1108013059601694824) (lf 2105593) (lf 2105593))) (node (node (lf 52228882882575) (lf 8043483056850111528976) (lf 52228882882575) (lf 52228882882575)) (node (lf 1026932878649892996) (lf 9372026966613175435342) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892581) (lf 747674507313201164) (lf 1892581) (lf 1892581)) (lf 3227943))) (node (node (node (lf 92919001325701) (lf 3490145) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686285) (lf 7600896313666168111132) (lf 11879686285) (lf 11879686285)) (node (lf 14027432137) (lf 88521021014036) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 945863679390810132) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854089) (lf 954842291477438480) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825541145) (lf 6863008542915004121128) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 1157562554328760358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979451) (lf 1044943976342028326) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029859676187) (lf 954863182198366262) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 9371783759039157452854) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 630578715964833800) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 270367) (lf 9372026932528314974224) (lf 270367) (lf 270367)) (node (lf 12101532535098593320968) (lf 17247862817) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1892519) (lf 1044912086612508684) (lf 1892519) (lf 1892519)) (lf 3457325))) (node (node (node (lf 122891) (lf 3441009) (lf 122891) (lf 122891)) (node (lf 7583703085) (lf 9371909845535072895004) (lf 7583703085) (lf 7583703085)) (node (lf 133604958691475) (lf 135250735710228) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664461493) (lf 747680008763654166) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10403111059) (lf 1134990677303123992) (lf 10403111059) (lf 10403111059)) (node (lf 67624059232283) (lf 9298239969427482083368) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 108864805806148) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019293) (lf 137452242026546) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120407194820755) (lf 1135017065582231619) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564857) (lf 9150485882748046737466) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 9224254817156718952456) (lf 17114587355) (lf 17114587355)) (lf 3293455)) (node (node (lf 125355869667460) (lf 9150395792063801491480) (lf 125355869667460) (lf 125355869667460)) (node (lf 14631420108) (lf 1157559253780561928) (lf 14631420108) (lf 14631420108)) (node (lf 136905372803241) (lf 693632411296284686) (lf 136905372803241) (lf 136905372803241)) (lf 3408193))) (node (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (node (lf 168228903354419) (lf 6862999530218191224862) (lf 168228903354419) (lf 168228903354419)) (node (lf 102762974726248130400632900) (lf 1098966829831716886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204444672243) (lf 9224480004834669281302) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1252030385236410391) (lf 1134992876326379548) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124077) (lf 9372062976718496792620) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 13288874092) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634616894) (lf 1098993771087822930) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736280076) (lf 1135039055815114819) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 9372062984415078187066) (lf 680003) (lf 680003)) (node (lf 1827037) (lf 882782497342128140) (lf 1827037) (lf 1827037)) (lf 3424537)) (node (node (lf 1384489) (lf 6862900449926877265948) (lf 1384489) (lf 1384489)) (node (lf 990906280989720716) (lf 945844441829752844) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129722466349) (lf 945864782929084430) (lf 62129722466349) (lf 62129722466349)) (lf 3457357)))) (node (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 7181131823) (lf 8043564128240474112028) (lf 7181131823) (lf 7181131823)) (node (lf 7583965263) (lf 945844441963970574) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 882790193923571732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 135801968320663) (lf 8043735266125826129950) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1157562553523453978) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 9076843004048964386842) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 31337759301653) (lf 927836086473351212) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 7822257255745224917044) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 1157560359734657128) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 1126035154961088620) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550798358) (lf 7526983229984559317008) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 127007486189767) (lf 9372081013107238862932) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443580645) (lf 76973062111244) (lf 16443580645) (lf 16443580645)) (lf 3424553))) (node (node (node (lf 110511187435657) (lf 3195235) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719375) (lf 8855274910680699322396) (lf 3288719375) (lf 3288719375)) (node (lf 14027399313) (lf 107762944606228) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 127556637229076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907356971112272592904) (lf 1116971880478695440) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639145) (lf 9371765736944066543656) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 115459526115378) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13946297033705294348346) (lf 1126008769634844710) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 32437673615371) (lf 927843783054745658) (lf 32437673615371) (lf 32437673615371)) (node (lf 17114325175) (lf 9371864823832450269238) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 891789701160206344) (lf 6376087639) (lf 6376087639)) (lf 3178761)) (node (node (lf 1319071) (lf 6862891440528599253016) (lf 1319071) (lf 1319071)) (node (lf 128106595147913) (lf 141296371138568) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1125976880844734476) (lf 1908841) (lf 1908841)) (lf 3162419))) (node (node (node (lf 24740957921293) (lf 3539313) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702701) (lf 9371927859933582409756) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954121427) (lf 725164212468531222) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9298276040563618382004) (lf 9002893895968383074326) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 29139004497941) (lf 783712101566103580) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624193450011) (lf 9372080988917983051816) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384921) (lf 1044942876494856260) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419772) (lf 137447141638194) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 981871590655615122) (lf 1144026463994478659) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548473) (lf 8043699252721969889338) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 1098987169857306632) (lf 14967038111) (lf 14967038111)) (lf 3457297)) (node (node (lf 30239724216359) (lf 7822257240352062128152) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 1157503178955145228) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 9002704740385986658318) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522881))) (node (node (node (lf 918820095555379332) (lf 3219847) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64324987412501) (lf 8043600158137004769310) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330785989) (lf 1125988427595989014) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310421719) (lf 7748380193164053757978) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 87421443301523) (lf 837756396606275614) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074909) (lf 9150404811357684154414) (lf 4094074909) (lf 4094074909)) (node (lf 12765696388745191374874) (lf 135253218738209) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17114816703) (lf 1108013064970485864) (lf 17114816703) (lf 17114816703))) (node (node (lf 990879889489084556) (lf 1144052852273938499) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1459208065542299714) (lf 9371864833728054919240) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1826977) (lf 6124994649384040972300) (lf 1826977) (lf 1826977)) (lf 3195163)) (node (node (lf 10920724719606218145800) (lf 7822131141761518780444) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1504253957957607438) (lf 1098966829160628236) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 17114734823) (lf 1107994369514717198) (lf 17114734823) (lf 17114734823)) (lf 3457359)))) (node (node (node (node (lf 40133852274697) (lf 3391835) (lf 40133852274697) (lf 40133852274697)) (node (lf 1342130966965370924) (lf 7822230220953321111580) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7583965257) (lf 88520216379406) (lf 7583965257) (lf 7583965257)) (node (lf 16175145169) (lf 91262820859924) (lf 16175145169) (lf 16175145169))) (node (node (lf 113260302041231) (lf 711647910458277904) (lf 113260302041231) (lf 113260302041231)) (node (lf 1107986675685179542) (lf 9298140884738121613342) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311441649815) (lf 108862792540198) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554793) (lf 9076897047244492931098) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107194376) (lf 1144008871808360492) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341883) (lf 9371864822732938641460) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 135250735710316) (lf 6241755165) (lf 6241755165)) (lf 3260675)) (node (node (lf 105014032031887) (lf 7822230214356251344912) (lf 105014032031887) (lf 105014032031887)) (node (lf 126457663258823) (lf 9372026973210245202010) (lf 126457663258823) (lf 126457663258823)) (node (lf 2007269) (lf 9224254819355742208012) (lf 2007269) (lf 2007269)) (lf 3162411))) (node (node (node (lf 900803498022609028) (lf 3342691) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702695) (lf 8043681221830785957916) (lf 11879702695) (lf 11879702695)) (node (lf 12470404365078758056002) (lf 115459526115348) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139104664576213) (lf 137452242026516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724190736521) (lf 711652308504789016) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622745) (lf 9150422822457658785832) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 10805411890) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663513274) (lf 107759387836466) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10404224882845128286218) (lf 1080966172667043898) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516157) (lf 9371927874227233570870) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 9076437670186895654920) (lf 6376054863) (lf 6376054863)) (lf 3195149)) (node (node (lf 12148121769) (lf 6862900447727854010392) (lf 12148121769) (lf 12148121769)) (node (lf 119310502109321) (lf 882794046778015752) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 882783596853755918) (lf 66527500509225) (lf 66527500509225)) (lf 3309875))) (node (node (node (lf 9887797121270329483274) (lf 3342709) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879686313) (lf 6862945487022662680606) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954113170) (lf 141297310908438) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2023543) (lf 108861718364182) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678521868309) (lf 900805692213452828) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8254873627) (lf 9297996777246626889772) (lf 8254873627) (lf 8254873627)) (node (lf 16711885001) (lf 1098986072023400516) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 1098987173883838532) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 1144027563506122819) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 9150539925943575281722) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 639588114242846732) (lf 778333) (lf 778333)) (lf 3277077)) (node (node (lf 161631833538599) (lf 9371909843336049639448) (lf 161631833538599) (lf 161631833538599)) (node (lf 12249124504285802504204) (lf 1157507577001721868) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9150666052578913616040) (lf 747675610717143054) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3293509))) (node (node (node (lf 7527046286980976582788) (lf 3375485) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16443220149) (lf 7600896314765679738910) (lf 16443220149) (lf 16443220149)) (node (lf 9003002018649834406084) (lf 882794047985975322) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310192311) (lf 891820488694202394) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171548823) (lf 981871586225709086) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 9297996778346138517550) (lf 8389107741) (lf 8389107741)) (node (lf 14832853147) (lf 137452242346106) (lf 14832853147) (lf 14832853147)) (node (lf 9445881521099733975230) (lf 137452242026604) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 7822104113566684741648) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 9372026963314640552008) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777873) (lf 9224047653772882788364) (lf 1777873) (lf 1777873)) (lf 3375389)) (node (node (lf 11342766217) (lf 9150296715071022415900) (lf 11342766217) (lf 11342766217)) (node (lf 14027448463) (lf 141296773791758) (lf 14027448463) (lf 14027448463)) (node (lf 16174932143) (lf 9076743918260092289038) (lf 16174932143) (lf 16174932143)) (lf 3162451))))) (node (node (node (node (node (lf 17314627594) (lf 3342675) (lf 17314627594) (lf 17314627594)) (node (lf 12416524425) (lf 8043537106642709839900) (lf 12416524425) (lf 12416524425)) (node (lf 14966972559) (lf 88520215904270) (lf 14966972559) (lf 14966972559)) (node (lf 139654084739278) (lf 9224480000436622770190) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 43433863553039) (lf 3506557) (lf 43433863553039) (lf 43433863553039)) (node (lf 30239992635415) (lf 9150422816960100646942) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 1157552657918656538) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 945864783734390810) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782210711) (lf 900812289283219496) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 9371909855430677545006) (lf 12685058221) (lf 12685058221)) (node (lf 14698569883) (lf 141301337915474) (lf 14698569883) (lf 14698569883)) (node (lf 1056881) (lf 1098993765584830546) (lf 1056881) (lf 1056881))) (node (node (lf 52228882915343) (lf 6641530507245635469328) (lf 52228882915343) (lf 52228882915343)) (node (lf 125907840311429) (lf 9372026965513663807564) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445732885817342951584) (lf 693631315676971020) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408159))) (node (node (node (lf 1188989886728962057) (lf 3408225) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7315267629) (lf 8043600157037493141532) (lf 7315267629) (lf 7315267629)) (node (lf 14027448521) (lf 1125988427059118094) (lf 14027448521) (lf 14027448521)) (node (lf 16443662547) (lf 7248166932) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 900799095143686160) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 8855220874082240544808) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164759) (lf 1157559255793827878) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854496202495295672) (lf 91266713272358) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 972878685320454280) (lf 1135002771931029550) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341871) (lf 8043618185729653817398) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 1126034058066739316) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 9371783738148436525072) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12101532535098593321028) (lf 9372081032898448162936) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638257831) (lf 1107994369380499468) (lf 15638257831) (lf 15638257831)) (lf 3326251))) (node (node (node (lf 1812045835) (lf 3342701) (lf 1812045835) (lf 1812045835)) (node (lf 3288719405) (lf 8043735265026314502172) (lf 3288719405) (lf 3288719405)) (node (lf 118211795902611) (lf 17247862804) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641205941) (lf 7231817313704694988822) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7674638256168252850316) (lf 963853888912908312) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 9371909852132142661672) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 137449758998578) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 13288439858) (lf 2072701) (lf 2072701))) (node (node (lf 120407194837147) (lf 963880277192015939) (lf 120407194837147) (lf 120407194837147)) (node (lf 466993) (lf 7527172404258653405242) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 108860778364936) (lf 8523603999) (lf 8523603999)) (lf 3211535)) (node (node (lf 15369412781) (lf 9371720692151699734552) (lf 15369412781) (lf 15369412781)) (node (lf 8560262142083443753096) (lf 1157552656710696968) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388457) (lf 891795199121080334) (lf 132506789388457) (lf 132506789388457)) (lf 3522871))) (node (node (node (lf 112710479126669) (lf 3408249) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 9371720695450234617886) (lf 16174686353) (lf 16174686353)) (node (lf 51132995510293) (lf 1157552657650221078) (lf 51132995510293) (lf 51132995510293)) (node (lf 1684415537923153974) (lf 9076843001849941131286) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 47830836387863) (lf 981870486714081308) (lf 47830836387863) (lf 47830836387863)) (node (lf 137451571470490) (lf 9298140892434703007788) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626206978075) (lf 115462009528402) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243728991) (lf 9076897070334237114436) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 51129237069837) (lf 1135024762163740739) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105505) (lf 9371927876426256826426) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 8559928838321111941132) (lf 729169) (lf 729169)) (lf 3277079)) (node (node (lf 126455515512999) (lf 6346391615862070296604) (lf 126455515512999) (lf 126455515512999)) (node (lf 13758931085) (lf 882794047046451212) (lf 13758931085) (lf 13758931085)) (node (lf 68726792478797) (lf 891820487888896014) (lf 68726792478797) (lf 68726792478797)) (lf 3490121)))) (node (node (node (node (lf 1122437) (lf 3539285) (lf 1122437) (lf 1122437)) (node (lf 3959808045) (lf 9371720694350722990108) (lf 3959808045) (lf 3959808045)) (node (lf 1712209) (lf 108861180878862) (lf 1712209) (lf 1712209)) (node (lf 139653413453998) (lf 945838390622994452) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 9961593105863934074890) (lf 3408255) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 93696104730989123407757334) (lf 8043699237328807100446) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65427317907479) (lf 1157559254988521498) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440393833) (lf 1107994370320023578) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870386419859607) (lf 783720897659125804) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 1126015366369067090) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 1126027458379612264) (lf 2105585) (lf 2105585))) (node (node (lf 52231030431767) (lf 9371648630159615164432) (lf 52231030431767) (lf 52231030431767)) (node (lf 1026937276696404100) (lf 9372081009808703979598) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1990885) (lf 891803995080015884) (lf 1990885) (lf 1990885)) (lf 3260711))) (node (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992653) (lf 7822257242551085383708) (lf 12684992653) (lf 12684992653)) (node (lf 16174948557) (lf 141297579147284) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 107759387836436) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898505) (lf 963849490866397200) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639529) (lf 7379517376979811090472) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 107762944606258) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727731871803) (lf 108862792106022) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 32437539397643) (lf 1135007169977540662) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819325087) (lf 8855337975369133785142) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 5534653800828964536328) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 270365) (lf 9372080975723843518480) (lf 270365) (lf 270365)) (node (lf 99135754527527676485861384) (lf 137449759055994) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781959) (lf 9076842996352382992396) (lf 16577781959) (lf 16577781959)) (lf 3506477))) (node (node (node (lf 221195) (lf 3457393) (lf 221195) (lf 221195)) (node (lf 3288670225) (lf 8855419025868775440412) (lf 3288670225) (lf 3288670225)) (node (lf 120410953375891) (lf 141303753916436) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664330421) (lf 108861717889046) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 1143997876692082712) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 9372026945722454507560) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384981) (lf 108864805544004) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019261) (lf 115455969345586) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120409073901723) (lf 1144024264971190339) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 9298059835337991585850) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 945864782526431240) (lf 14967070879) (lf 14967070879)) (lf 3375377)) (node (node (lf 125356406538372) (lf 7379517368183718068248) (lf 125356406538372) (lf 125356406538372)) (node (lf 1687756) (lf 1157560353292206088) (lf 1687756) (lf 1687756)) (node (lf 132506789159081) (lf 7231817309306648477710) (lf 132506789159081) (lf 132506789159081)) (lf 3440961))) (node (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 168229171789875) (lf 7822230222052832739358) (lf 168229171789875) (lf 168229171789875)) (node (lf 102762974726248130400518164) (lf 1157559254720086038) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204444672215) (lf 747682203894595610) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252047977422454807) (lf 1144000075715338268) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124061) (lf 9372080991117006307372) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844770185298) (lf 17248600172) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14093889002893577273406) (lf 1108000970342580306) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 85837127663781805736230924) (lf 1144046255204073539) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 9372080998813587701818) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 108861046554636) (lf 1827033) (lf 1827033)) (lf 3473689)) (node (node (lf 26940786663433) (lf 7379409283991684235292) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 1157540562351046668) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 1044943974731415566) (lf 68726792233005) (lf 68726792233005)) (lf 3490125)))) (node (node (node (node (lf 1613957) (lf 3473751) (lf 1613957) (lf 1613957)) (node (lf 7181033483) (lf 6715425576528734748700) (lf 7181033483) (lf 7181033483)) (node (lf 5436465169) (lf 1157540562485264398) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132188794928) (lf 108861986127892) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 855785096552431766) (lf 8043744273325080887326) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12618104422856248672278) (lf 91270270042150) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113643749955258445950812216) (lf 1098962979259252762) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48929945346069) (lf 1080958476085649452) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228341815) (lf 7896044232040197341236) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 1126027460996972648) (lf 8389369941) (lf 8389369941)) (lf 3219847)) (node (node (lf 86441664369572614550798350) (lf 8043492064049366286352) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 127008023109831) (lf 9372026971011221946454) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 1125976880844259340) (lf 15638241477) (lf 15638241477)) (lf 3457321))) (node (node (node (lf 110512261177481) (lf 3228003) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154436111) (lf 9150422815860589019164) (lf 3154436111) (lf 3154436111)) (node (lf 16174948497) (lf 141300398063636) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 13288439828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 1134986279256612880) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 7379535391378320605224) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 141301337702450) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13946306040904549089338) (lf 108864805044274) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 50029859659787) (lf 954865381221621818) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819226783) (lf 9371873831031705026614) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 9002641686692668473352) (lf 6376087631) (lf 6376087631)) (lf 3211529)) (node (node (lf 1319069) (lf 7600761203478323494936) (lf 1319069) (lf 1319069)) (node (lf 128107132035269) (lf 725162012505718792) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 693632409685622798) (lf 66528037642313) (lf 66528037642313)) (lf 3195187))) (node (node (node (lf 42333143965709) (lf 3178869) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 9372026939125384740892) (lf 11879702697) (lf 11879702697)) (node (lf 981902380739747986) (lf 747686058896179222) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9150688575524852891828) (lf 9224254824853300346902) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46731190542357) (lf 810733699330375708) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840795) (lf 9371765739143089799212) (lf 3959840795) (lf 3959840795)) (node (lf 14564368585) (lf 1157552660737228868) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 945864786552963140) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 981886983952629915) (lf 963883575726948419) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 9371864826031473524794) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 1107994369112064008) (lf 17114587343) (lf 17114587343)) (lf 3490065)) (node (node (lf 1324087980348211239) (lf 8043618169236979400728) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535388872717) (lf 88520081440780) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 9224065669270903930894) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567))) (node (node (node (lf 918828891648401540) (lf 3244411) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716799950966136882) (lf 9371765731446508404766) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134704470319301) (lf 1157562553255018518) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421687) (lf 882790193923768346) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615582834835) (lf 900806791725080606) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107765) (lf 7527109347266800336942) (lf 8389107765) (lf 8389107765)) (node (lf 14832853203) (lf 135253219090550) (lf 14832853203) (lf 14832853203)) (node (lf 17114783967) (lf 1126027463480000616) (lf 17114783967) (lf 17114783967))) (node (node (lf 990895282853224602) (lf 5756068777307456864272) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1459212463588810818) (lf 8855365006862502707272) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1810649) (lf 891795198986862604) (lf 1810649) (lf 1810649)) (lf 3244315)) (node (node (lf 10920940896786848227336) (lf 7895918118056491204636) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 183624750718990) (lf 1157559254048997388) (lf 183624750718990) (lf 183624750718990)) (node (lf 16175128751) (lf 1126008768024231950) (lf 16175128751) (lf 16175128751)) (lf 3490127)))) (node (node (node (node (lf 40134926016521) (lf 3440987) (lf 40134926016521) (lf 40134926016521)) (node (lf 1342130966160048138) (lf 8043591149838238384156) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 5436416017) (lf 141296774512654) (lf 5436416017) (lf 5436416017)) (node (lf 16175145137) (lf 108862791532564) (lf 16175145137) (lf 16175145137))) (node (node (lf 113261375783055) (lf 774698305241579536) (lf 113261375783055) (lf 113261375783055)) (node (lf 9076653869361651826838) (lf 9371927861033094037534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 141300533084198) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641107641) (lf 9224480007033692536858) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 119307280507017) (lf 837765192699297838) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309039) (lf 9372026952319524274228) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 141303753916524) (lf 8389369885) (lf 8389369885)) (lf 3285391)) (node (node (lf 122606218043535) (lf 7379517363785671557136) (lf 122606218043535) (lf 122606218043535)) (node (lf 126458200129735) (lf 9372081016405773746266) (lf 126458200129735) (lf 126458200129735)) (node (lf 1876165) (lf 945864782794866700) (lf 1876165) (lf 1876165)) (lf 3195179))) (node (node (node (lf 900812294115631236) (lf 3211625) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12819226791) (lf 7822338307344378200092) (lf 12819226791) (lf 12819226791)) (node (lf 1522263958689046594) (lf 141301337702420) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104664576181) (lf 127550597431316) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 97316511015053) (lf 819738699561877528) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622837) (lf 9371783751342576058408) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 17247862834) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501002938) (lf 1098986069003108402) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10404369013426366930954) (lf 1116994970222878778) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516153) (lf 9150666024534118629430) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 108860778119176) (lf 8523604055) (lf 8523604055)) (lf 3244301)) (node (node (lf 11611218053) (lf 7822131139562495524888) (lf 11611218053) (lf 11611218053)) (node (lf 128106595131529) (lf 1157532865501102088) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551554600) (lf 108861180772366) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3326259))) (node (node (node (lf 9887797121271134789642) (lf 3211639) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879686289) (lf 8043537107742221467678) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 882794047717539862) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 1098987170796830742) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1243039680132481045) (lf 918820090991370268) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 104466222637210) (lf 9371783753541599313964) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564270233) (lf 1157559257807093828) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975708) (lf 1107994373138595908) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15944730714125) (lf 981901273039798339) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515681) (lf 8043744288718243676218) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 5682236762817187397644) (lf 778329) (lf 778329)) (lf 3293461)) (node (node (lf 100617059377319) (lf 9372026936926361485336) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114897932) (lf 725164211797442572) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255283307) (lf 9002758783581515202574) (lf 8255283307) (lf 8255283307)) (lf 3342661))) (node (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 134153036562613) (lf 7822257243650597011486) (lf 134153036562613) (lf 134153036562613)) (node (lf 990910679573217476) (lf 108862456938522) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 135805189939383) (lf 7748515301152875118618) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782161559) (lf 1080950779504255006) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 9371783754641110941742) (lf 12685107381) (lf 12685107381)) (node (lf 14967070931) (lf 141304023007354) (lf 14967070931) (lf 14967070931)) (node (lf 2105473) (lf 1108019662040252532) (lf 2105473) (lf 2105473))) (node (node (lf 17044242358287) (lf 8043465042451602014224) (lf 17044242358287) (lf 17044242358287)) (node (lf 112713432342661) (lf 9372062992111659581512) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105561) (lf 6125012663782550487052) (lf 2105561) (lf 2105561)) (lf 3391773)) (node (node (lf 15637749927) (lf 9297870667660967264284) (lf 15637749927) (lf 15637749927)) (node (lf 14027448463) (lf 725162012908371982) (lf 14027448463) (lf 14027448463)) (node (lf 17114652879) (lf 1044913186124136462) (lf 17114652879) (lf 17114652879)) (lf 3195219))))) (node (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 6420241642551826022428) (lf 15637881001) (lf 15637881001)) (node (lf 1695887) (lf 141296774037518) (lf 1695887) (lf 1695887)) (node (lf 139654084739246) (lf 693636807732150292) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 43433863667727) (lf 3539325) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258023) (lf 9297996769550045495326) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907539) (lf 88521021685786) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372063017957162926262) (lf 1044943975536721946) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 819742003801809042) (lf 1080956277062393896) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685058205) (lf 9150666020136072118318) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 1098993768604794962) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105599) (lf 1108000964973789266) (lf 2105599) (lf 2105599))) (node (node (lf 52231030431771) (lf 6862891436130552741904) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377182341) (lf 9372062994310682837068) (lf 125908377182341) (lf 125908377182341)) (node (lf 876611) (lf 9076491715581447454732) (lf 876611) (lf 876611)) (lf 3490079))) (node (node (node (lf 84122371432581) (lf 3440993) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315234829) (lf 9371765730346996776988) (lf 7315234829) (lf 7315234829)) (node (lf 16174948559) (lf 88520752545812) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 134148203626516) (lf 16846348531) (lf 16846348531))) (node (node (lf 26939175854093) (lf 918813493921603600) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639449) (lf 9150368779262130241576) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 1157560355305472038) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056315) (lf 891820489499508774) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 1144013269854871604) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 8855274924974350483510) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 1157562559697469558) (lf 14832804045) (lf 14832804045)) (lf 3416479)) (node (node (lf 8191210140627843072142) (lf 9371864802941729341456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12101460473106039078920) (lf 88520216551438) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023655) (lf 1126008767890014220) (lf 2023655) (lf 2023655)) (lf 3375405))) (node (node (node (lf 106507) (lf 3285391) (lf 106507) (lf 106507)) (node (lf 3288719377) (lf 9371900838335818137628) (lf 3288719377) (lf 3288719377)) (node (lf 133605361361107) (lf 134151224066068) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641074869) (lf 891797398681239574) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850312) (lf 981868287690825752) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124083) (lf 9150566937645734903848) (lf 4094124083) (lf 4094124083)) (node (lf 8120901705) (lf 141304022384690) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 134153707094066) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 102814874558611) (lf 1080973869248479299) (lf 102814874558611) (lf 102814874558611)) (node (lf 96718788214909369626001440) (lf 8043681238323460374586) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 891820487486242824) (lf 14967070935) (lf 14967070935)) (lf 3244303)) (node (node (lf 15369412741) (lf 6715425574329711493144) (lf 15369412741) (lf 15369412741)) (node (lf 14698537165) (lf 141296371859464) (lf 14698537165) (lf 14698537165)) (node (lf 128108474212521) (lf 9224047654872394416142) (lf 128108474212521) (lf 128108474212521)) (lf 3350935))) (node (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 32439284441139) (lf 6862972508620426952734) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 88520753250326) (lf 64327672045589) (lf 64327672045589)) (node (lf 1684412239320891446) (lf 1125982378402873366) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 47832447000599) (lf 1080949679992627228) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705688218) (lf 9371927868729675431980) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626341195859) (lf 141301338652754) (lf 67626341195859) (lf 67626341195859)) (node (lf 14093889002893577470046) (lf 1044950575559278674) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 51131384569877) (lf 1135026961187029059) (lf 51131384569877) (lf 51131384569877)) (node (lf 9445588753034933305504) (lf 9150666026733141884986) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 9002650696090946486284) (lf 1056857) (lf 1056857)) (lf 3293463)) (node (node (lf 126456052383911) (lf 6420178592157042720796) (lf 126456052383911) (lf 126456052383911)) (node (lf 14832738445) (lf 108862456823820) (lf 14832738445) (lf 14832738445)) (node (lf 68727060930637) (lf 7748515294555805351950) (lf 68727060930637) (lf 68727060930637)) (lf 3539273)))) (node (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 3154485259) (lf 6862972507520915324956) (lf 3154485259) (lf 3154485259)) (node (lf 5436465229) (lf 108862456840206) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 1098960780235292692) (lf 1974385) (lf 1974385))) (node (node (lf 9961593105864873598986) (lf 3441023) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 105015642742935) (lf 9371864810638310735902) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856315822162) (lf 1157560354500165658) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 66528440393817) (lf 1126008768829538330) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 963870386419851410) (lf 837764093187670060) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 7822239241346715402292) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 141302814310504) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 1108019656671527020) (lf 3162371) (lf 3162371))) (node (node (lf 86440483642843358226989070) (lf 6346391609265000529936) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1026937276964839556) (lf 9371909876321398472788) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990887) (lf 882782497342373900) (lf 1990887) (lf 1990887)) (lf 3309863))) (node (node (node (lf 110512261111941) (lf 3539297) (lf 110512261111941) (lf 110512261111941)) (node (lf 103365905588364) (lf 7896044218846057807900) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432081) (lf 10804936724) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 1107993268392067092) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 981863889644314640) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639513) (lf 8855256902879259574312) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 13288874034) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243499579) (lf 1098987171870572582) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50029725442059) (lf 1144014369366499382) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819292335) (lf 9150485880549023481910) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 5682227753418909384712) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 270361) (lf 5829873772398985314328) (lf 270361) (lf 270361)) (node (lf 128106595147973) (lf 1157502079175065608) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1098955282677858316) (lf 16577781927) (lf 16577781927)) (lf 3359023))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 9150566931048665137180) (lf 7583703081) (lf 7583703081)) (node (lf 133605092909203) (lf 137449758998548) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513108) (lf 891820488425766934) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161240211) (lf 711654507528044572) (lf 14161240211) (lf 14161240211)) (node (lf 67624193450035) (lf 9298275998224501112872) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384969) (lf 141300533329988) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366109) (lf 1098993765584617522) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120409073868947) (lf 1080976068271767619) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564833) (lf 9371846811632964010042) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 1044943974328762376) (lf 14967038159) (lf 14967038159)) (lf 3408145)) (node (node (lf 125356406571140) (lf 7896026202248525037592) (lf 125356406571140) (lf 125356406571140)) (node (lf 1786060) (lf 1125988426656464904) (lf 1786060) (lf 1786060)) (node (lf 136904835670185) (lf 891797398144368654) (lf 136904835670185) (lf 136904835670185)) (lf 3473729))) (node (node (node (lf 112711552966797) (lf 3539321) (lf 112711552966797) (lf 112711552966797)) (node (lf 168229171806259) (lf 8043591150937750011934) (lf 168229171806259) (lf 168229171806259)) (node (lf 119311307530437) (lf 1107974029086474262) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672183) (lf 7231871359099246788634) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252047979033067543) (lf 774706001822973982) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107771) (lf 6863008546213539004462) (lf 8389107771) (lf 8389107771)) (node (lf 12765570287955625000986) (lf 134153707462772) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 14093889002893308837950) (lf 1126015368852095058) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 103914386186381) (lf 1135043453861691459) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 8855355999663247949896) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 76973061865484) (lf 1827025) (lf 1827025)) (lf 3490073)) (node (node (lf 57727112241161) (lf 7526983236581629083676) (lf 57727112241161) (lf 57727112241161)) (node (lf 183624750727247) (lf 1157552656979132428) (lf 183624750727247) (lf 183624750727247)) (node (lf 13429734148749316948012) (lf 108861181493262) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3359055)))) (node (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 7181131787) (lf 6862999529118679597084) (lf 7181131787) (lf 7181131787)) (node (lf 7583965261) (lf 1044923633766301710) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161131920359472) (lf 945840589646282772) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 113811198828687) (lf 684626312694005776) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287311014) (lf 8855419026968287068190) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415315) (lf 141298384650278) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 1107970178648211482) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210772) (lf 1116987273641484332) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341807) (lf 8043618184630142189620) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 1157562558757945448) (lf 6241820701) (lf 6241820701)) (lf 3227907)) (node (node (lf 86441664369572614550765582) (lf 6862963493724590800912) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1035945575865450695) (lf 9372062999808240975958) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1908965) (lf 891820487754678284) (lf 1908965) (lf 1908965)) (lf 3506473))) (node (node (node (lf 110512261243017) (lf 3260771) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228243471) (lf 9297996768450533867548) (lf 4228243471) (lf 4228243471)) (node (lf 1728595) (lf 13288874004) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 134153707094036) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 82209907429036952849072136) (lf 1143993478645571600) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 8043618178033072422952) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 127554154201138) (lf 1777753) (lf 1777753)) (node (lf 140204578857147) (lf 945863679390810162) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 50031738740763) (lf 963872580610580538) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 9371900852629469298742) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 9224002615577585745928) (lf 8523604059) (lf 8523604059)) (lf 3326217)) (node (node (lf 1319065) (lf 8043483061248158040088) (lf 1319065) (lf 1319065)) (node (lf 114912455598217) (lf 88519813251080) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 747675606019375118) (lf 66528037642281) (lf 66528037642281)) (lf 3227955))) (node (node (node (lf 42334217707533) (lf 3277173) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702673) (lf 9372062967922403770396) (lf 11879702673) (lf 11879702673)) (node (lf 1089988771796639890) (lf 1157516373765963798) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298262528114529304756) (lf 945864783465955350) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801155093) (lf 819740898585133084) (lf 46732801155093) (lf 46732801155093)) (node (lf 8254873651) (lf 7527109346167288709164) (lf 8254873651) (lf 8254873651)) (node (lf 16711885013) (lf 107762944933956) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672121417788) (lf 1044943978355294276) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 981886983818403986) (lf 1080977167783411779) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548449) (lf 8043708259921224646714) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 1126008767621578760) (lf 14966972575) (lf 14966972575)) (lf 3522833)) (node (node (lf 161631296618535) (lf 7822338305145354944536) (lf 161631296618535) (lf 161631296618535)) (node (lf 59928551661581) (lf 141296639574028) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150634525732254580904) (lf 747675606824828942) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178821))) (node (node (node (lf 918828892453732493) (lf 3277179) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11363716799950966136852) (lf 7379535385880762466334) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134704738771141) (lf 88521021210650) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805995245751) (lf 108861986324506) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118207768879251) (lf 927828389891956766) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 8043618181331607306286) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 135253218828406) (lf 138003542139091) (lf 138003542139091)) (node (lf 17114783935) (lf 134153707094124) (lf 17114783935) (lf 17114783935))) (node (node (lf 8117414157133615939724) (lf 6198790635077291409424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459212463857246274) (lf 9371909869724328706120) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2105565) (lf 675616917167456268) (lf 2105565) (lf 2105565)) (lf 3277083)) (node (node (lf 11879653543) (lf 8043492070646436053020) (lf 11879653543) (lf 11879653543)) (node (lf 14027448519) (lf 1125988426924900364) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 945833994321805326) (lf 17114734799) (lf 17114734799)) (lf 3539279)))) (node (node (node (node (lf 40134926082057) (lf 3490139) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342130966965354506) (lf 9150395794262824747036) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 7583965201) (lf 1098966829294845966) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011328954544) (lf 107756703334420) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927837191354318991) (lf 783705504496336912) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1107989974220062870) (lf 9372026940224896368670) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976631447) (lf 945847192018108454) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302812360920) (lf 882796790993535014) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 828750302635278472) (lf 918829986596020270) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228309023) (lf 9372080995515052818484) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 137449758998636) (lf 14832853205) (lf 14832853205)) (lf 3293443)) (node (node (lf 7010483411371519295630) (lf 9371765723749927010320) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 126458200178887) (lf 9298276037806919712880) (lf 126458200178887) (lf 126458200178887)) (node (lf 1908967) (lf 1044943974597197836) (lf 1908967) (lf 1908967)) (lf 3244331))) (node (node (node (lf 900812294652502148) (lf 3342697) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11745419407) (lf 8043699236229295472668) (lf 11745419407) (lf 11745419407)) (node (lf 1522266157712302146) (lf 127554154201108) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 134706483601589) (lf 134148204101652) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114908697059465) (lf 837753098071392280) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524441) (lf 8043681228427855724584) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 134151224066098) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663316666) (lf 1126007667169984562) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10404369013426501148682) (lf 1135009369000796218) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516145) (lf 9372026953419035902006) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 891795198718427144) (lf 6376054815) (lf 6376054815)) (lf 3293453)) (node (node (lf 15369347241) (lf 8043492068447412797464) (lf 15369347241) (lf 15369347241)) (node (lf 8560262142083443769540) (lf 141300532838408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 78072573493262) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391797))) (node (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686381) (lf 6862963501421172195358) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 108862456905750) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511223) (lf 1107994370051588118) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1243039680132513813) (lf 927827290380328988) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 137451705696443) (lf 9371864818334892130348) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711884953) (lf 1126007669787672644) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606779068) (lf 1126008771648110660) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 33537051025429) (lf 1135023662652096579) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105529) (lf 8855419042361449857082) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 639588116256112652) (lf 778321) (lf 778321)) (lf 3326229)) (node (node (lf 127005875314855) (lf 9372062965723380514840) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027432133) (lf 1157509776025010188) (lf 14027432133) (lf 14027432133)) (node (lf 893035) (lf 882783596854001678) (lf 893035) (lf 893035)) (lf 3375433))) (node (node (node (lf 17043571204107) (lf 3416479) (lf 17043571204107) (lf 17043571204107)) (node (lf 1499191) (lf 7896044219945569435678) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716114) (lf 141300532985882) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957968363734) (lf 9002893898167406329882) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100615985488019) (lf 783718698635870248) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107373) (lf 8855337970971087274030) (lf 12685107373) (lf 12685107373)) (node (lf 16846151899) (lf 1044950573076250706) (lf 16846151899) (lf 16846151899)) (node (lf 1056895) (lf 1126034060549767284) (lf 1056895) (lf 1056895))) (node (node (lf 34636696870935) (lf 9371630615761105649680) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111478853765) (lf 9372081006510169096264) (lf 117111478853765) (lf 117111478853765)) (node (lf 1777825) (lf 693631311784656908) (lf 1777825) (lf 1777825)) (lf 3440925)) (node (node (lf 128104447402121) (lf 9371657643955939688476) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695943) (lf 1157507577135939598) (lf 1695943) (lf 1695943)) (node (lf 17114652847) (lf 1107963581578444814) (lf 17114652847) (lf 17114652847)) (lf 3227987))))) (node (node (node (node (node (lf 1196164) (lf 3424597) (lf 1196164) (lf 1196164)) (node (lf 15637749897) (lf 6862963500321660567580) (lf 15637749897) (lf 15637749897)) (node (lf 13893165199) (lf 882794047180668942) (lf 13893165199) (lf 13893165199)) (node (lf 131956832059566) (lf 882787994900283412) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 9961448981879765196810) (lf 3359103) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424633258007) (lf 9371783745845017919518) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232641470487) (lf 141297579819034) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372058511608756486326) (lf 108861986799642) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963857191877664914) (lf 1116985074618228776) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091061) (lf 9372026949020989390894) (lf 16980091061) (lf 16980091061)) (node (lf 16846119067) (lf 1108000967859552338) (lf 16846119067) (lf 16846119067)) (node (lf 2105597) (lf 1126015363751706706) (lf 2105597) (lf 2105597))) (node (node (lf 34636696838159) (lf 7822122127965194256400) (lf 34636696838159) (lf 34636696838159)) (node (lf 1026937276964864197) (lf 9372081008709192351820) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 23757406274) (lf 9224065668171392303116) (lf 23757406274) (lf 23757406274)) (lf 3211559))) (node (node (node (lf 92918464454789) (lf 3473761) (lf 92918464454789) (lf 92918464454789)) (node (lf 11068532865974057410572) (lf 7379535384781250838556) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448465) (lf 141297310679060) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 108864805044244) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898509) (lf 927820693310562320) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639541) (lf 7822230227550390878248) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 1125991177113255974) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979483) (lf 945864784539697190) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 32437673631771) (lf 837769590745808950) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 9150422830154240180278) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 5239505895649074839560) (lf 16980353237) (lf 16980353237)) (lf 3449251)) (node (node (lf 1318945) (lf 8043735258429244735504) (lf 1318945) (lf 1318945)) (node (lf 12101532535098123517960) (lf 10805583892) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1892551) (lf 945832894810177548) (lf 1892551) (lf 1892551)) (lf 3391789))) (node (node (node (lf 1812062219) (lf 3408241) (lf 1812062219) (lf 1812062219)) (node (lf 3288702993) (lf 8043744272225569259548) (lf 3288702993) (lf 3288702993)) (node (lf 120410819158163) (lf 141303619682324) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664461525) (lf 891803995751104534) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674638256168252833928) (lf 1116976278525206552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33539064487963) (lf 9150666016837537234984) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 108864805044257) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084797) (lf 135253218738226) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 120407060603027) (lf 1117002666804314179) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564861) (lf 8855337977568157040698) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 882780301003620360) (lf 14967070927) (lf 14967070927)) (lf 3260687)) (node (node (lf 98967590600836) (lf 6862999526919656341528) (lf 98967590600836) (lf 98967590600836)) (node (lf 14631420108) (lf 1098966828892192776) (lf 14631420108) (lf 14631420108)) (node (lf 136905372803273) (lf 6125012664882062114830) (lf 136905372803273) (lf 136905372803273)) (lf 3375425))) (node (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 1378133375436881971) (lf 8043564129339985739806) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135043605) (lf 141297311383574) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684415537855774774) (lf 9076897045045469675542) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 47832447049751) (lf 1116978477548462108) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124085) (lf 9372026947921477763116) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195803) (lf 141302815047784) (lf 67626341195803) (lf 67626341195803)) (node (lf 14093889002893577470014) (lf 115462009356370) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 85837127663781805736280084) (lf 1117024657037197379) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 9372026955618059157562) (lf 565315) (lf 565315)) (node (lf 106390194915959185433296928) (lf 76969169551372) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408153)) (node (node (lf 126456052433063) (lf 6641539521041959993372) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724033677) (lf 141300532871180) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930605) (lf 9076680867865308987406) (lf 68727060930605) (lf 68727060930605)) (lf 3391821)))) (node (node (node (node (lf 1155205) (lf 3408215) (lf 1155205) (lf 1155205)) (node (lf 3959808011) (lf 7822203199355556839452) (lf 3959808011) (lf 3959808011)) (node (lf 5436465225) (lf 141300532887566) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695761) (lf 1107967979624251412) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802505322663) (lf 8043708244528061857822) (lf 135802505322663) (lf 135802505322663)) (node (lf 12617996333166656897046) (lf 1125988427864424474) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 66528440393785) (lf 9076743924857162055706) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13745439023113) (lf 918828887084392492) (lf 13745439023113) (lf 13745439023113)) (node (lf 9298010295745849426076) (lf 9371765743541136310324) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369947) (lf 1157559260223012968) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 1126034055449444460) (lf 3187075) (lf 3187075))) (node (node (lf 86441664234464075638292494) (lf 6862900443329807499280) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 118211393167559) (lf 9372026969911710318676) (lf 118211393167559) (lf 118211393167559)) (node (lf 16242229476) (lf 108861046800396) (lf 16242229476) (lf 16242229476)) (lf 3326247))) (node (node (node (lf 92919001391241) (lf 3162467) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 8043618171436002656284) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 17247387668) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 115462009143316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44533509398537) (lf 1080943082922860560) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639157) (lf 9150404808059149271080) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 17248600114) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13946306041455445884986) (lf 1107994371125329958) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 50031738724379) (lf 900822184887869498) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 9371846809433940754486) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 7231754255613330292744) (lf 16980353181) (lf 16980353181)) (lf 3383707)) (node (node (lf 270353) (lf 6641530511643681980440) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 1157503178686709768) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1107962482066817036) (lf 15503777959) (lf 15503777959)) (lf 3506479))) (node (node (node (lf 15944059559947) (lf 3506545) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703057) (lf 9298140883638609985564) (lf 7583703057) (lf 7583703057)) (node (lf 133605361344659) (lf 141304022384660) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513076) (lf 7748515298953851863062) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 115459056910483) (lf 774704902311346204) (lf 115459056910483) (lf 115459056910483)) (node (lf 4228341787) (lf 9372062974519473537064) (lf 4228341787) (lf 4228341787)) (node (lf 16711885015) (lf 945863684692525124) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 134148204101682) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 837756402579759250) (lf 1135019264605519939) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2105535) (lf 7822338323837052616762) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 108860778840072) (lf 17114587351) (lf 17114587351)) (lf 3440913)) (node (node (lf 1368103) (lf 9371765728147973521432) (lf 1368103) (lf 1368103)) (node (lf 1786062) (lf 725157614727577612) (lf 1786062) (lf 1786062)) (node (lf 9150666052579048063176) (lf 693632415188598798) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506497))) (node (node (node (lf 774704907479523460) (lf 3187075) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1482805) (lf 6863008537417445982238) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 1157560354231730198) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775308983) (lf 891803996019539994) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252047979033116695) (lf 783713201077731358) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074925) (lf 7896026214343152943150) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844770185242) (lf 141303620354164) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 17114816759) (lf 127556637261928) (lf 17114816759) (lf 17114816759))) (node (node (lf 121506572230797) (lf 1144050653250650179) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953868503918762827842) (lf 9298077857433082495048) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 2105567) (lf 1125976880844013580) (lf 2105567) (lf 2105567)) (lf 3522841)) (node (node (lf 57727649128457) (lf 7600770212876601507868) (lf 57727649128457) (lf 57727649128457)) (node (lf 183623811194894) (lf 141296640294924) (lf 183623811194894) (lf 183623811194894)) (node (lf 13429788191944845393964) (lf 1098987170259959822) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3440975)))) (node (node (node (node (lf 22541666230281) (lf 3359067) (lf 22541666230281) (lf 22541666230281)) (node (lf 1342104577880981514) (lf 7379508363183486566428) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 5436448785) (lf 1157552657113350158) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279994892218925104) (lf 1107970178647539732) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 95668115996815) (lf 702640711203520528) (lf 95668115996815) (lf 95668115996815)) (node (lf 1107989974287310998) (lf 9150566932148176764958) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748119) (lf 882796797234806822) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955257345633878072) (lf 1125984577426128922) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107210760) (lf 1135001672419401772) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 7822338320538517733428) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 141303619682412) (lf 8389369933) (lf 8389369933)) (lf 3252619)) (node (node (lf 87421577519247) (lf 9371720687753653223440) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570236615) (lf 9372081014206750490710) (lf 117661570236615) (lf 117661570236615)) (node (lf 16443547845) (lf 882782500026875916) (lf 16443547845) (lf 16443547845)) (lf 3522857))) (node (node (node (lf 756688309946753156) (lf 3309923) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11142112670088899641358) (lf 9371783744745506291740) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 50033618231379) (lf 17248600084) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 135253218738196) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82209907429036952849055752) (lf 702645109250031640) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 8855274917277769089064) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 141302814277682) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663513306) (lf 1044942872669356082) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 50031738707979) (lf 981886979388497978) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325151) (lf 9371909859828724056118) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 891790800671850504) (lf 6376087583) (lf 6376087583)) (lf 3178765)) (node (node (lf 1319057) (lf 9371648634557661675544) (lf 1319057) (lf 1319057)) (node (lf 128107668906181) (lf 141296371384328) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 78068681179150) (lf 62129453998121) (lf 62129453998121)) (lf 3277107))) (node (node (node (lf 42334217805837) (lf 3309941) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 9372080982320913285148) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970819895442) (lf 88520752775190) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9298276040562678857908) (lf 1044943975268286486) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46732801187861) (lf 837755297094647836) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924949019) (lf 8043618180232095678508) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368537) (lf 141300398391364) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792886373586534460) (lf 108864805371972) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 981886983952621714) (lf 1117005965339246659) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2105533) (lf 8043735281518988918842) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 9224479997138087886856) (lf 17114587295) (lf 17114587295)) (lf 3178773)) (node (node (lf 161631833489447) (lf 9371864807339775852568) (lf 161631833489447) (lf 161631833489447)) (node (lf 12249052440094493409292) (lf 725162012774154252) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9150666052579047833768) (lf 891803995214233614) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227973))) (node (node (node (lf 918828892453707908) (lf 3342715) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16443187381) (lf 7527109338470707314718) (lf 16443187381) (lf 16443187381)) (node (lf 134705007206597) (lf 141297579343898) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310323415) (lf 945840589646479386) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615985504407) (lf 963857187447791646) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107757) (lf 8855274920576303972398) (lf 8389107757) (lf 8389107757)) (node (lf 16846135515) (lf 141303754571894) (lf 16846135515) (lf 16846135515)) (node (lf 17114587327) (lf 135253218738284) (lf 17114587327) (lf 17114587327))) (node (node (lf 990895282853224588) (lf 6862873421732043227152) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111747322053) (lf 9298239987019668127816) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 9076473701182937939980) (lf 1810593) (lf 1810593)) (lf 3293467)) (node (node (lf 12416524455) (lf 8855148809891132719132) (lf 12416524455) (lf 12416524455)) (node (lf 1712335) (lf 88520215658510) (lf 1712335) (lf 1712335)) (node (lf 17114734767) (lf 9002956941965119864846) (lf 17114734767) (lf 17114734767)) (lf 3244369)))) (node (node (node (node (lf 1188972293469110281) (lf 3318163) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1342130966965370890) (lf 9371756723147742019612) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 101553901283135817486237712) (lf 1157559254183215118) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577896691) (lf 13287964692) (lf 16577896691) (lf 16577896691))) (node (node (lf 113261375897743) (lf 819734301515366416) (lf 113261375897743) (lf 113261375897743)) (node (lf 3825655861) (lf 9372080983420424912926) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1157552658723962918) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 108862791630886) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320454294) (lf 1080959575597277230) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341879) (lf 7379535399074901999670) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 141304022384748) (lf 14832853197) (lf 14832853197)) (lf 3318163)) (node (node (lf 8191075032088930599054) (lf 7822257235954015617040) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 9372063014101892137072) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 108861047275532) (lf 16577798375) (lf 16577798375)) (lf 3260715))) (node (node (node (lf 900812294652559497) (lf 3178861) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819226767) (lf 9371864809538799108124) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846519874) (lf 141302814277652) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139104933028053) (lf 135247849947156) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6493974569610265067656) (lf 927825091357073432) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622825) (lf 9371846801737359360040) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 141303619682354) (lf 5973385289) (lf 5973385289)) (node (lf 1135045111048782010) (lf 115462009143346) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 87421711769747) (lf 1144016568389754938) (lf 87421711769747) (lf 87421711769747)) (node (lf 1056831) (lf 9372062982216054931510) (lf 1056831) (lf 1056831)) (node (lf 8523604047) (lf 891797397741715464) (lf 8523604047) (lf 8523604047)) (lf 3326221)) (node (node (lf 12148088965) (lf 6641584554839210524696) (lf 12148088965) (lf 12148088965)) (node (lf 7969930299079227113608) (lf 945844441561317384) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 1107963581577723918) (lf 132506789404873) (lf 132506789404873)) (lf 3424565))) (node (node (node (lf 112709673787525) (lf 3309943) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879653521) (lf 7527046288075924013086) (lf 11879653521) (lf 11879653521)) (node (lf 46734814781461) (lf 141300532953110) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440148023) (lf 1126008768561102870) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 954848888547205148) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261210) (lf 9371900847131911159852) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794139) (lf 115462009143329) (lf 1794139) (lf 1794139)) (node (lf 1153060609204125884) (lf 9076743947946906239044) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 51129237069845) (lf 1144030862041055299) (lf 51129237069845) (lf 51129237069845)) (node (lf 1450145) (lf 9150566947541339553850) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 7231763265011608305676) (lf 761945) (lf 761945)) (lf 3162391)) (node (node (lf 127005875364007) (lf 9372080980121890029592) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027432077) (lf 747686058225090572) (lf 14027432077) (lf 14027432077)) (node (lf 1007723) (lf 108861181018126) (lf 1007723) (lf 1007723)) (lf 3424585))) (node (node (node (lf 25840603766799) (lf 3441021) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796967) (lf 8043618172535514284062) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854716100) (lf 945844442769276954) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372063017957968363702) (lf 9076680874462378754074) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118208171532435) (lf 819747495654899752) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685107357) (lf 9150485876150976970798) (lf 12685107357) (lf 12685107357)) (node (lf 14967070875) (lf 1157552661676752978) (lf 14967070875) (lf 14967070875)) (node (lf 1056893) (lf 1126035160061395062) (lf 1056893) (lf 1056893))) (node (node (lf 52228882915351) (lf 5829873768000938803216) (lf 52228882915351) (lf 52228882915351)) (node (lf 125908377247941) (lf 9371900864724097204300) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105553) (lf 7231817308207136849932) (lf 2105553) (lf 2105553)) (lf 3490077)) (node (node (lf 11879653513) (lf 6641584557038233780252) (lf 11879653513) (lf 11879653513)) (node (lf 13893165199) (lf 725164211931660302) (lf 13893165199) (lf 13893165199)) (node (lf 15503843503) (lf 1125977980356362254) (lf 15503843503) (lf 15503843503)) (lf 3277139))))))
set_option maxRecDepth 524288 in
private def p29013 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca43bd887b0ed21f34413811703162894036817315a6001c06681450bce0bdc7b58cbb16520b54368418b81be1c1c3828b410df615bc1b1834f0a360be42b38169068a062c09281a114e52cde3828709167e1c2c59e8707168215fc2bd8575201e179c2f28ad31662404c808900507d20134032806d133a28940d7824f0a360be47ff874d0e4a1dec0b4816b200611ec25d84c9166e273c2218f7b200d404e3828709167e15ec1b1835d055a40347f950118e0a1c2459f8b350e0e2d04316870b167a403c2f38ad320222f0c5e485910cae19342c681b90ba140463828709167e2cd42608707168218b437d869710d21ca43c988650e4e1d3c3858b3d201e179459885e715a615fc2ba90091ffe0fa41bc83bb1a1e07cc32b81b915613ffe0268065133a06bc7ff500f978a34341d88ceaa01b0aac1568ab1006a273a805c62b08fd4026126824f156200cc4ce50078af60d8c1ae8122a00b1c143858b3d0e0e2d041bb8b310bca2f141dd8d0ca00704943828709167e1c2c59e870716821bec2bf857b0aea0d8c1ab847f02e618ac51286971ff6056c43285e70bca1c9c5698b310e9e0fa4032899d2003093c7ffc41d016d3ff6512806d02ed3dae3828709167e1c1c5a0857b0aea18ac3168f6a9ff70be428d86970dae3fe64318ff790fa21ea7facff1133a005c7f9c123139d3fc62bf836306c2019406347d9903e1f627f1c1b9161d3d16383870516821c2459f8b350c5a3f8c7a24fef8e5a1dba625cc4b0d1630fa7f6c6ab19212cce599854114e53fae7c688629fd3161c3ea886f105d3d1638283570aea0d8c0bb8a25188e3d140034fe397e61c147f38fe314493f9e2ba836306ae05da7f1cfe31fcb1c142bd836306ba0d5c064827b023e311c58780d1139d3f8e645815b188d3d16382857b06c60d747a2800b166a048c06989ce9fc3307c382857f06c60d845e480c5014626727efc357069e3d2c16f4fdd887e1c6600187ff108a1c627edc5a50c053f662d3839c9faf065c0a847fd8f3a1ff27eac57f0af6004400483c28e6321bc3984fd385063dca7e8c0cd000d3f3e38285530b053f3638084bb0a62159a7ddc4291f753ea67d4816a9f971c143024fc9869e15bc0d14fc7828a001a7e2c1b302e53f0e2b386e9110e20827e0c3050366051c0b94fbf8c42163a7dec25104593eee1bb83be8c3b134c23e442f8e1610bc30e4fb98c4a0a5a7dbc70b0c393ed628e851f07193ece3e483449e37161c78d821a9f4b3e941a24fb1850e2732342c61f0cfd1a06340858d0d093ebe396882c9f5b076c1494fab8e4e21927d4c5670ef621f4411482990fa20123f5c72b1052159a3d5c5170bd6089c1ed87ab10561faa7d3c29f0cc20d147c88fa58f8e221e44488868ec321c43b0477390ba1dca7d1c59307153e862e686a29f3f06d4090857b06c93e760b582750efa1efe43387be9f3718942c7411d836a04720cec1b103393e661bb83c28de31bc43024f97864e0b6a7cac8450f3d04860da8120865706c4195819c8e8b16942c746ed90ba1d12243c6fd0a761bb2241c4870906159a7c9c6ef0b4a1a1a7c8c6fd0dd93e3e37f851b068a05ac3e48f8d90fa1dea7c5c7030c2a0d14425884d0f993e263fe8f8790ba21ca7c2c5990b1d2036444880c8fdb22243f64f838f3220fe437883e9f031e64387883f0bdd20c641885868ec721143b14f7f8aea15bc1b1834f0292142406581a09ef715fc2ba8007001a2ae600483e8956f15fc1b1836100ca030a559c70b0e122ae455985b3156d3dc60248233043d3d5600780068e471c8c3d14f538e3a1e823c7c7230f1d3d2e0e7870b0e121c1c3828f550c4a169435b86b91e96180c33e867f09be0b0c240827d07fa32bc7a98ce48ee305ec09e808d0ee21d0e43887429eab0d3c38587070e0a0d5c7b88f549ee71c4c0ec4f71869e1c1c38283571ee23dcc280840507fa3dea7bec59d0b9d3dee6728cf718fa303c02382d306d23cf47bcc7b70e363dde38c80029eeb00340034b3b8e161c242db85b916753dce7b9870b0e0e1c141ab834f1eab3d543014f7387fa32ba7b8c2db0d793dbe1ba8f6d8faa1c3c386c70d00053dae23e8b349ed33c7410c4f6780220f8c1c64f6586d210f27b1cf2f0ff13d861ae835704f51d5e43787569eab16347aa4f5f8086056c09d4f5d86d218bc316826b1ea210f2400c81f10013d6e2c3843d106a3d6642287fe9eaf0b4c79b47878b0e1e1c43888309eab0b6c35c4f5386d210fc1368f519002207c3dc4f4f850a3cde2c38f3704d93d3600880069e971c24382835d069e19f433f84a305251c4e3c387130f6609b27a4c0d5188d3d1e2c4870b0e1215fc2bd85a1077e17627a2c57b0aea004c23f4f4382b603727a0c2690f661c4c3c381d69e7f0a0c6374f3d850a09b279dc8350b0d1cde43787369e7309c42c3826b1e6f20d479ac8450f6d3cce1108f1d04392c263308b089e631e6c389878703a91c5638a80029e5f21bc3ea449f8e121c1424f867c9e5b0b4c1364f2b8172026a794c1d91e473c8c3c3471f8b0e20dc38ec71f0e3a000a793c15b00b53c96025821e9e471c4c388c71100053c862c38f1b043d1e7642e879c8e2f1c5c78fc8330b0d3c762c38f1b8f3a21744194f198f363c5e438878688730da421c4f15883209342db86149e2715fc2bd838f0779) (q (ReplayFast.packedGroup 6 0xbdc113418b8e0a1c2c59e8709167e051459785b30e0e2d041ec862f161e062c59885e51a1a2ac6385870903862ca2512c36b08fd062e3828709167e2cdc4e782ad035a051459784c50e162cf420c8b39156201340368065144a26741278fff0e9a1d3c3a887250e4e1ca43bd87690f9a209c0c5811695632ce43828709167e1c1c5a083d90c5e2c3c59b89cf055a1c2c59e8145165e16cc26284190afe15d41f4836b03720eac55887e5049a07cc396879687b31c143848b3f166e273c1568a730e162cf40a28b2f0b66131420c870716821bec2bf85751a2e1a5c2f2886916621ca43f08b3907560f641b583e896731c1459b89cf028a2cbc00a80191fe2267259bca73068215ec2ba836306ba11fc23e811f00262cd606580069667081c0e44a738e0a1c2c59e8709167e051459785b3098a10643838b410df615ec2ba836306ba18ac53985910b9e16343278b3315a609242f382f70c2e211c42487250e4e21ec43286d70d2e146c2878517055a289459c8b31139e3f047bd8122966729cc2c887090e0e1c2c0a285cf0b1a193c594c1b90bb10f6602687050e162cf43848b3f028a2cbc2d984c508321bec156869710ca1c9c1ec81ad0e9e2894030899d049e02da1ecc04d0e0a1c2c59e8709167e051459785b3098a1c1c5a086fb1ff60f642f2899d00ca2cc2539c62b0e0a1c2c59e8709167e051459785b3098a1c1c5a0857f0aea34342f385e515a62cc453983e9009a0194036899d144a2ca41ec4a738e0a1c2c59e870716821c2459f8145165e16cc68685e516620f8c382870b167a1c2459f8145165e16cc3838b411a1a179c569837986c20d5c11643418e0a1c2c59e8709167e051459785b30e0e2d0459a862d0682004c1c58fa30b2e343a1a0c7070e0a2d043848b3f166a18b43858b3d028a2cbc2d9857f0aea0d0459883e9009a2ccc1bc8a731a2d2cce2ba857f0e0a1c1c5a0870b167a0514597834116620fa40268709167e16cc6868a738bce2b4c032806d133a28945398b2985560a9c7f18ab086f31c2c38487070b2219342c685ce868317941b68cd6828b1c143848b3f0e162cf43838b410afe15ec0a2801506f22cc42f28341166a18b468b892d0786335c2c8864d0c46340c22f8c42925b165c3f4c01307190d062bf8145002a15ec59983c10b6224b41b587050e162cf41bc8b31082a1c1c5a085e50a2e1c2459f86fb165201341ed87e70fd21c9439488471102185c1a08249049a1b5c5698ab10c5e3f8a599c92d06d61c143858b3d0e0e2d041bc8b310bca2ea420a8517028a00543848b3f0df60d841ae83ad1a1a16d455882090b5e079c594804d07b62cdc3f387251046211c2b38b33133a093c3094b338e0a15fc1b18361018a024c0478b3296531c141bc8b31028a00542bf836306c2031c594899c925b051400a857b0afe0efc382870b167a1c1c5a08379166217942ba836306ba310c091847b139e043c63380cb094204221bcc145002a1c2c384857f0af615d41bc892d06ee0f0c7a385d10b2211fa496c7050e162cf41bc8ab1028a00543838b410af60d8c1ae892d0bce3fd4569492d8e0e1c145a08709167e2cd4316870b167a0de455885b507a2343468b859112590de60a280150e0a15fc2bd857506c60d741ab8379191616c41e1837706f62cd46218123139e034c0878a2518ce3ea60b98f6b8192001a645c3791916345c1e88d0d0b8a3dac496c39f0e0a24b438487070cae09bc65d82690f621c3c3ea837119ae0eb46754f6b86f234342e285c11916345c2bd857506ee11ec7a2c6230b1d322e3828709167e1c1c5a0857b0aea18ac3168b3506ee11fa1bcc145002a1c143858b3d0e0e2d042bf857b0aea179c8098ad31fe226741bc83e90786013403685b1144a29cc59a8b3720160f6259bc145002a1c143848b3f0af60d8c1ae84c91fe50f66383870516820be428d870b167a107412781af0e122cfc37d836307b129ce383870516820be428d870b167a107412781af0e122cfc37d83630c5a13041ecc69710c6219439287270ef61d3c41281690166159c092818300f63f2453943798e0a1c2c59e87071682179c5699013028a00543848b3f0df615ec2ba836306ba0d5c1b58377166a18b4260851306f216c434b88630e4a20142358123139e034c7fe43798e0e1c145a08377166a144c3848b3f098218b41bd83790e162cf40a280150bce2b4c7f8899d083a06bc37d857f0af60d8c1b0835d06ae0f0410481b90b5e079c587865705e608f41168c1f1fc201b40038a251fca035c6458fc91f52060c53941458e0a1c2459f870b167a1c1c5a0857f0af62cdc2d885b5156205145e283c30bce17942cd8ad3166206e41bb8b0f0cae18bc5e441458e0a1c2c59e8709167e2cdc2da8ab10e0e2d0480480350066273c4ce81ad083a051459885170bca2ca402680b70e9a1c943f383d896531c143858b3d0e0e2d042f28bef00a63daa0a2c7050e162cf43848b3f166e16d45588033133a00d44e7802d201a40242bf8575028a0fa41bb837916523d1456980511ed73f9c5124f458e0a1c2c59e8709167e16d455887071e8a06e432b4b298e0e1c145a08709167e2cd4316870b167a2fbc5f985e70cae06e456941458e0a1c2c59e841d0e122cfc26481ad0e0e2d0437d857506c60d5c02680b70e9a1d3c3a887250e4e) (ReplayFast.packedGroup 6 0xd741a7859919160a4c326814501ca2e4c22184ab161e12b2132c70b0e121c1c3828b1b04ca1664645864e84cb1c1c382870b17421c245cf862f04c9322e38587050af615bc1ae834f0c3e188c14d84ad191534360728b92859b2e3c1668b1a97fb317c62a8d0d17fa1c1438584070b4e180a686c70b0e0a0d841a7807b048208cc5834d098e163f2a28bc5170acd32fe0d68119016e328e3b488670e9d322e5c980e502891f0e5de8ca30e5b037c38587050e0e2e843848b9f0df603c464580f501e6032c0648a9d14a62e4c0a286810976197c151831d191a34246608129024e3d745b386931fbe21b4145872d0f85328e003857b06c60d740048122991715d41b18357177a03240b94bbd86c60d742bd811e975321ac5c2c82b0ed9275e2db89d697070c741a24abf85f205aa3d2c7a51999099665f8ca306ba0d3c635829304c928fe3858705147e16cc55f4a3f8e161c1451f8b78828716d40a14b8196a620825b8c76910ce2092394c7290ea12d4e4448780967f046459c816a966f199c3d9885b90e2216a58ccc6719760d741a782971a360a1c0a24b0f8e121c142d5867e95bb1c24382835d069e0a4c14a861f0b56129c33e47a5977a0e8467345598e161c1c38285590f4a2e82560ccbb1a360d741a78f46957f16e45654a8d8b32072a51fc5b5157d275e00d8bc292a3277432f89d8906b12ac33e47a98cbe2e4a3d3c7090e0e1c145d1865f172d1e962f48aea8ab31c2c38285588e9b1c2c38485d70e0a2e7c4ed8acb16f216e400e8bc28e37330479f8ca48ab317942f58ae687b3197c63742cd8c5e3d22139c3bb071107f638587090b4607f42e84265850605120e1c72d0ea9050e00b8bc282831c143848b850e0e2e1c3858b83106a003c0a08ac10b6a050c56e81c90bce1654686414382860504384870b03862ca40a18265038609bc3848705170a1c2c5c18141158216d44a88707170e0d5c1a78d0d167e32dc2ee864d08b609cc35c86b70e360b6c2828cfe84e732dc3828357069e345416e82d516a509967b081438e121c145c2870b1706050456085b5106a003c3838b871632072c31785990b2a343a0a0c835001e01343828709170a1c1c5c3870b17061bec0a08b71098a10642d9814315ba06e40de8b19071218bc17982a70d2e218c39287bd04e6089c6878d210b9d089e38487070af615d432786510c4611ea0a1c2490bce2c3a0a0c835009a1c143838b870e162e0c0a18015006626940d7824f083a02dc3a687250f4e050458c81b915ba179c1ec41418e0a050c01a89d7006626943848b850e0e2e1c317814082871c143848b850e0e2e1c1ae8357028618ac317827b1631050e41a800f009a1c243828b850e0e2e1c2bd836306ba050c4d28227147e01dc28d82f903722c64153826501a22cda132c1ab1f39089e2bf836106c6031403d8835009a1c143838b870e162e0c37d857b0aea0d741ab806115ba09242f382f717522f1411387a50f521cbc39487811102048c62181730dae275c08781250ab2319c0c781971519050e41a800f0142050c0dc807282871c142bd836306ba2c6459b81418e121c145c282a70e0e2e1c179870b1706093c0d78835001e1bec2ba836306ba0d5c1a784c91916034451f81731fc61c943de887b04e605041a287cb0e4e219434986591f8e001c5a980c904ca0a5c0a241418e0a1c1c5c386fb1fca2a340a0814316a62e04166850f0da53f9638283171f8e2d4a7f1c7090e0a2e141538707170e0bcc3858b83049e06bc37d87c9068a3f1c0038b53027e0c5c5464c8b8e121c145c284c9054e1c1c5c382f30e162e0c20e824f035e20d402686fb0ade0d8c1a782750f7a1c943a687670f9202cc08a834500f6037c0c381a5151920d61b08357045a1c143848b850e162e0c41a85b316e216d45608fe1134a1c1c5c3857506c60d5c56e85e717de01446454fe18afe0d8c1b08033018d322e0bb8a3e906b322c38285950e121c2c2ba836306ae05dc51f8835165316742e848358e0a20d458c8c8b0e0e2e1c3858b830afe0d8c1b081b9037e081c56e80c7165226927e0c5950e161c242d181fb0ba120d664585950e121c145c28707170e1c2c1ae834f04de18bc41a8d170c9e32ec2c6861f0ba2346c0fd8f479e8e328241ac7050e0e2e1c3858b8306c20d5c41a4d2186ba0d3c2d1859f194634847a3c295050a0512645c35706c21c143858b830e0e2e1c68688358bce08b456e482f9fd20dd23ffc82f0b0d1c6e38387050b0e20d438d87b70ffe09ac21e82c30d561ae468a4b7f89761a5a59fc62319fe1c1461f863d125a2dfc22f8cd2967b033423e4b398ef621f43b3484b8e52212a59bc12313ad2cc62648ffa965f07040034b2982b208842f3805100f22fba569c70b0e12174401a85ce94e71c2c3848d0f0bb3081c2ebc5d90b12175a512c697075621a432bc84d0fc1194632b858b0ca1287e06a80d3143d273e0048006933b023c585434186c20d74104818b8016001a0a2c70b0e121c1c38286fb0af615d45a08b3d167e05145978419098a16cc1a08a7303162b4c12485e70c2e212439387df133a28941d5499d965201343828b37139e0514597857f06c60d8400a8019018e2672594c7050e162cf40a28b2f08321c2459f85b30e0e2d040c58ad30bce1bec1248b0f8c2e211c39287a707b3))) (q (q (ReplayFast.packedGroup 6 0xd8c1ae857b02461c14384870b173e12ec41187071742146c0d586fb006a00a45bc841b0ace14f454e80f1000d0296382870b0f921c1c5d082f903561c245cf86fb01f203ec54e814505460c741a287050e1600ac58d8783035601843848b9f0afe15ec1b1836106ba048c05280a9135200bc061818f0bae01ec61f8bed02b60632054c70b0e0a092c1238acb03722b9a052c70b0e0a00c401a89a904962b2a015c7c90f061d9c38387050e162e8417c81ab00c21c245cf86fb0afe0d8c1b082a701fe276c015855b097613145c98b79177a03e407d8a9d028a0c741a2819500f6030c4d480a90e161c142bd835d067a092c0528acb032a00d454e80f9024102a6382870b0e122e7c01584c516f212ec5c9855b0ece03fc4ed82a70f921e0c3838ba105f206ac03086fb17b203e407d8a9d028a0c741a28195049602a45658035175900ae382870b0e122e7c3b380ff13b60a9c3838ba10c5e218c37d857b06c60d7434986970246047c01580f5000d063e0178031147d029e41187830e0e1c143858ba10a3606ac0308709173e1bec2bf836306c2197c0a280f7153a14f42b3818f00f6029c06189a881eb1c14384870b173e03d40798b930cbe0512015c02b005228fa07fc2a703561324068811480c31c1c382870b17421c245cf804d0f86276c0d684c9055a018458d83d90f820f6400787050e1603fc54e87c313b606b42ba836306ae05cc0928fc70a2e001c5b38879028e0c5c3978b990f0214dc0c845178e0e1c143858ba10e122e7c0308b1b0c5e0bcc00786fb1f8e001c5b381471732143c35586d287b31c1c382870b17421c245cf8061163618bc00780ff153a1f0c4ed82ad0992013437d835d069e037c07180e11726051414b86590cea1a4c43187250ef6103452983d9000e03341668b830b2e193a206c1ad0a36034455f43d98aea0d8c1ab8172848704a47f641ef9896311a030c1ef1f820d741ab827b03de1c2c38282430afe0f642bd8ab7078216bc0f181e500c22b2c07f8a9d0e122e7c3e189db055a13240d6870717421bec1ae834f0c56165c50f82970cb2187c33e86930c9a0e3c432837717121c9c0a08541081a209428b4a1f83de16bc0e787050e121c2c5cf87c313b60ab426481ad01be287c4d480170496045c0f8876b167f21343c94a1f943e3d34080839c956f0184121800f0f8600dc7b080b90b2e090c00781ef03922adc496863d0f5316a42c7406184860f64382870b001e07bc3848b9f0f86276c15684c9009a1c1c5d0857f0af60f0c1de8015006e16bc7b0859903920184529851b05f21a140698b8f0c7a163a342c1ad167d0f6600787c3007a1d32121c00f0e0a1c2c07f8a9d03de1f0c4ed857506c60d741ab827b1f8216640fc81b90c562b9c6468243028a03841ec8d0d0d0a1ea408280c902e634561f180768d0b1c2438286848f531c14384870b173e15ec2b78c6f095a1ea2686c7090e0e11cc311864c87b31c1438580ff153a1f0c4ed814501c207bc3848b9f0e0e15ec2b7858d0b5e16b4326847309522e4c08583d884871c1c382870b17420bdc00780ff153a07bc3848b9f0f86276c15684c9035a1bec1ae8357069e076c583832104860d143e5872710ca1a4c105865916ce0a5c7b582da991b1c1c382870b17422b9c17b800f01fe2a740f78709173e1f0c4ed82ad099206b437d857f0af60d741a783c316f21e942d78399073632340ed8b070642090c1a287cb0e4e21943498659052e04040034c8d8e0e1c143858ba105ee03fc54e81ef0e122e7c3e189db055a13240d686fb028a079c070831d143e26a4123801919170d1408b87cb17fb219c3b44a1f8afe0d8c1b08093018903fe1ae834f01fe287c14b80fd1ea9287e50f8f5497071c24383857b0aea0b3423d8650943f1c14385834f0ade0d8c07f81ef0522068409286590e122e7c3e189db055a13240d6804d0e0e2e8437d813f019a294c166851b05f218ac0b48feb0d2503fe0f787050e161f0c4ed870901fe16b433f861f0c4e0b3638387050e162e843848b9f0af615d41ae835704f611f416640ff828a03fc7aa47c194a6146c0688abf16720452145c7cb068903fe38287090e162e7c2bd856f06c60d3c145865f172603fc25680cd03410a2e382870b0f86276c2bd856f051603240668c6f095a3432145c56f06c60d3c14581a0827f15d41b18357027e05ca145c0df03de073c38287090e162e7c3e189db055a13243838ba10df615d41b18357069e287c0b9862b14a61a4c28d82f910c2218c39787250f8221ec14586d306261a94132c2df16cd07be38587050e122e7c0078265000e03240f78a9d01fa03fc0a28b930d02197c6468ca519823d2c7ef8d2505ae2d9a0f7c7070e0a1c2c5d0835704ca003c00380c90aea0d8c0b98a5305f21f0c4ed8a1f0c56037c3848b9f055a13240d686fb06c20d741a78bfd0e4a1d9c3e48863022e1a5c34980150b6219641048295159605140f78b8297fb1c1c382870b17420d5c132800f000e03242ba836302e6294c17c851b0f86276c50f862b019606b402686fb0ade1dec43d81690da604a435285091731287e38387050e162e843848b9f0af615d41b1835d06ae032c064827b08fa05cc58d8b8f143e18bc6234265801e1c1438587c313b60d741ab8bfd000e099413d870b0e121c1c382857b0ade) (ReplayFast.packedGroup 6 0x276c15684c90afe0d8c03080c713521c1c5d082f90a3606ac37d857b0c5a034c05381670e4a1df43b388630e4e046434b8807003216c42358b7906d60f0a054c00708b61c143858361069e0d5c1ae802b01be3e7c4ed857f06c6018406389a901e206345cc850312d6091c5bc8019175a2f04029843d02821fe4054870f17761f541ba42478af615d41be847a831b1c2c382818d0a622e4c01580df0af615bc2998b89069e0d8c29b8a9d034a0ffc25584350e0e2e8428d80f1024a157403d8091135202545838245048e1cbc40b84f10d4a137c066815902aa0d5c16e42478056037c38387050e162e8417c851b03560d841ae8357069e1d2c3bc80b502ce00540878f9f13b5063638387050e162e840c68b670d56091a0c6c18d07a70d5c1a782dc86db0a8c18d834484cb0d741a782930b5a0a5a123c0f1024a1c1c382870b17420be428d8709173e1bec1ae835709de205c39788790da618ac317827b1635063626f802b01be1c1c382870b0af615bc1b1835d069e1adc3128629052e12b40a28b9301ca063a078c02b01be1c2c38387050ade0d8c1ae834f03422a740788b9902520db44ed80e1028a06346488fb90d6d063638387050e162e841ab834f0d4a1aac13240f18056037c382870b0af60d8c1ae818f0e0a1c2c078818d171e034c61540f18e0a1c2c1a7856f0056037c1b181a1153a0d5c0bf812716ce091c5c7836d13b6034c07886a505c10db601580df1779091e382870b0056037c1b1857b06ba06340c7c11f13b50636382870b069e15bc01580df06c6068454e870717421c245cf86fb0af615d426482ad01c603845c98145088212b428486590cf619d4352858f031a18ac2cd8478831b0be428d86d301eb3fe434940f18e0e1c143858ba105f2146c0d580610e122e7c37d857f06c60d8431684c10da621ec43f88830e4a1c9c39587671046201c3bf856708d62afc1e98141078a2e24209840f13522de40638fe10062005456589db05560462054c70b0e0a00341bd838116f22e3c05480f4814b19d42c7402b81e20294005802b0e4a201438387050e162e8428d80610e122e7c2bf857506c20d5c0c683e906d60ddc2cd8b8f0c5a130423580d313b600d411681c8831b0504030836106ae063c0c68bee831f0184385870506c20d5c02b8246831b08b42ac40f1814a002c015872510f6201438387050e162e8417c851b00c21c245cf86fb0afe15d45bc84c501e22e3c31686d701f20fa40a0836d0ab2336c23586510372063207cc59b071503c6052800b0e0a1c2c078818d01f22c6c06889db031e001a123c22d15cd063e1b1835d0af61cb408f418d814a002c030870b0e0a1c245cf8a3f0bae318c5f6815b1ed6320a07cc02b0e4a21ec38387050e162e8417c851b00c21bec2bf857503722b9c7b0862b0da61b5c2ac814107d211cc352802b0e4a1dec38387050e162e8417c851b035615d42b78357069e0b745b386ab17321424092822502d103c601587250f7a1c1c382870b17420be43848b9f01e22c6c07c862b1ec103e6382870b0e0e2e8401587250e122e7c17c87bd01e22c6c07c8ab1037228fc61f40f98e0e1c143858ba105f200ac392887b0a361bec36b81ab0ef62afc1128ae681e318bc1538274814b00ac39287070e0a1c2c5d08709173e0634315862f163603c407c80610e0a1c2c2bf836106c6031c4d487071742146c0d5802b0e4a1dec0c6862b0e122e7c3178b1b01e22afc0298141014e2e3c2bd80a51f3103c63858705014e2e3c2bf836106c6018406389a90fce1c1c5d0851b0af615d41ae80f1024611fc4ed836b06ee05040298417031e0f6a0c6c70b0e0a00ac39280a7171e15fc1b0836300c2031c4d4887b0ef61c1c5d082f90a361bec2bd835d0dae063409189db01a22c6c07880a507860ddc0a08053031f15645d681b9002e2b2a078c7050e160d8c1ae857b0246276c0688b1b0afe0d8403080c713522de43a680f103720144573418d8e0a1c2c2bf836106c6018406389a90e0e2e8428d81ab0aea2afc029814107d20ddc07ccb7901eb1c14385857f06c20d8c03080c7135215ec1ae8123176200644ed40a78e0a1c2c2bf836106c6018406389a9100a1dec3838ba10a3606ac3848b9f0aea18b426080a9157e11ac029836b014d02a638587050af60d8c1ae80d3015103c6382870b0afe0d841b18061018e26a42bd835d175a0064054c12313b50296382870b0afe0d841b18061018e26a401587250fce1c1c5d0851b014a0dac1bb814100a6105c1eb40a59f821c14385857f06c20d8c03080c7135215ec2ba83bf014a014c053c3e9028102962bd857506c60d745ec812308f611fc06584a115ba0422015c7070e0a1c2c5d082f9035601843848b9f0df615fc2bd857506c60d843b3886300562c6c05289db09920ab408b8115002a034c0638b8f1352005c00c8acb16f206e4573805101520f0c053847e8153091c1b583770282105c3d540a78c5616c434b40a58af60d8c1ae811f10c6018438287090e162e7c37d857f06c60d840528b93097602a44d480c7031e00bc0188acb0bae0aac5f68c3f0d2a056c05340a98e0a1c243858b9f014a2e4c07882ab01522b2a078c7050e1600ac58d80a51726218c2bd836306ba048c005835d0e0a1c243858b9f09761bec1ab800701ea09ec31586928153)) (q (ReplayFast.packedGroup 6 0x2e8c01586fb16fa10642d984c501f6032c1518ad1049a0aac34b886510ce212430b8b2f0ab23dec5c342a38e0a1c1c4ef8029000d03ee38387050af615d423d8379172103de382870702ce2c7452b81ab0c561c245d1802b0df60d8c2bd835d06d605a41658b7d083216cc2628c3f19fe122c00a867507560cec1a182a305560ab43ee87e30fbe2d0456889df111220ac433802f023e1e04435874f1356037c07d80f70d2202dc5cb8a9f02b612140c8448b80561c1c3828709174616cc1b1857f0af60d841ae81231786277c00e801915a226ac0dc80c7037e3452165c36b0e0a1c1c0b38b1d14ae18ac3848ba300561bec1b1857f0af60d7416581230782277c01282ad0992013400883e3170e01dc20a851903722b442da869710c621f43f383d685971c1c382870917460b2c241c2ab055a2b4401a89de85970ebc00a81690c561c1c3828709174600ac37d857b0ade0b2c4ef84c9090616d456880331356093c20e86d70d2619642548b9709162e1c1bb8b9101a630da245c1ab0a32014c05b87550ea21f4c426882d0ed6159c24581168daf00ac20e824f0e0e1c143848ba3099206ac432886b10ce20ac3a7876d016e046402980d3170e0ddc5c844838e0e1c143848ba30596277c26483af002a05a40d5862b00561bec2bd856f187e33fc34b80d310ca21ac5c8886710560ddc412876d170e045c20a851901be120c340c4ab172d0b2e1d787070e0a1c245d1802b006a2b442da8ce682cf1c1c3828a570b3218ac3848ba300561bec1b1857b06ba09bc153822706d6059c4ef8123002a19d41658b7c8ceb10642d984c514490b2e2cc822706c60d742bd8123001a00d454641678b321c24383826f0c9e187c310822702d21944178870517460a9c0d5897100561bec26480d1187e30bc62785b316fa0ddc5c385190cea310c06f86110bb604542c3876d0ed220cc415886710ba1f3c3be8873068a059c16586ae8a2f0a5c12344f19fa205ca1bccc3f19a6117c67f42658e121c1c382857b0ade12ac1328b410d020bda123c2f71681063630f85910b3e163a078c9d716f902a638387050e122e8c2bd856f06ba0d3c2568297172e051432f80e718dd00961bc818d0e0a15fc2ba836306c20d5c0bb80a90192091c0a080a501e2030c0638197000e1c14078800d004a145c25dc4a1020d091e07a84ba814b02940a040f58026001a054c57506f20d5c1b18177048e02a407a814506ba0d3c14b861f04ca13c233dc02b0e0e1c142f3805114ad02a61b1835d0af6047c1ab857502ee1c142bf8361028215646218c6717de02a428b85970cf6031c5e2810f12f919ee00683af0711145e2ac8d0318861c142bd857508f6335c22f8a4500ae2b7a123c18d0ade0d8c1a780cd0a06054427781a481eb0de413e824701ea05a425d81410ab22c6225dc57f0aea0fa20b4c5971a1903d613e824706c60d742bd811f06ae15d40bb83790c5600ac38487050ade12b407a82f70a2e179c0b48a550976292228bc7090e0a2ba457084bb8cbe145a0b4c27d048e15ec2b784ad0c560de41ab857506c605dc1ae811f01ea0bdc0c681250e121c140b48b9501ca319a17bc7070e0a1e9c28b8b9682d3132415081ad00561c1437d857b0aea1cbc28d82f90e4e034c36b85b50b6621ec44187250e56218c3bf869302d2197c5708b8d15862dd4028805708f63f841bb89a481eb00ac38487070e0a1bec4e189b713ba277c4ec867b05ee146c15185e7097603d436b474d835a0ab4264811517521a5a397c51b05f21b5c0b388830e5b20ac3bf4727855a2cc2387c61f0b1d1aee38587090b42174233dc7090e0a254233ac02b0e0e1c142bd856f06c60d741a784ad1632047c14b85e5028a1e9c5cb89df0a2f0394637443d87020fa20c6c43d031913c62bf85750b1e165c1f4443d86ae0d3c16d42cd8b2e163a121c24314a228dc09a89fc84870b34543812916c507065f68c8302b630fa0c6c57506ae0d8c0ba87090e0e15fc2b78361048613c428486230b32193c3268447000e002c0e0843d018e0632278c7070e0a188435c443d8afe15d41f483831a19090e12187070e0a188435d42438aea0d5c1b181750e0a15fc1b0843d07b62d8c27780c31f92268c543812917ba0144116824289df0ffc1e7441786ee0fa21edc3db05b2105a21ec7070e0a295c5288a370d560f6c20bc2d319890f6e64882d518ed090e383870515d6298c572824315b506360a0855903190f6601587090e0a2da42da8aba859b04bc0938a9a848f187c587418f85b208720c6c70506c20d5c5f7822d01e302a44c58057132d02a602980551415018664f8d11050a32da015c70b0e0a15d41b1835700c200ac0bb8a52814f0ebc01c40a58ab22fba015c02b01be1c1c382870b17420be428d8709173e15ec1b1835d01e204940538015014a2e3c0c784c103560ab406981191672059a052c0a701e21c2c382818d1732140c015857b0aea02947ba847a814b140c28380df0e161c142bd857506c60d741a78f7f023e11ec23e8a9d014a276a053c0f10e161c140c68b990a06141c092802b01be15ec2ba836106ba0d5c1a78f9f13b6029c5c780a91efe0b3423d8a9d014b165c07080e3028a2e4c14b8265014902a6385870501e2049405380a9171d029e38287090e162e7c1b0834f06ae0d7401580df1f3e) (ReplayFast.packedGroup 6 0xef40b4801506c615d41ab804d055605dc52b805101a22bac0dc8b1c85570134015841d0e0e1c143848ba313be132415681ad004a1bec08c876d1056213c3098fe714ae19ec0298aeb170e06e41bb8b1d172218c4623403194ae034458e402f8e0e1c143848ba3005e120c017816919ce0eec01887050e0e005415588510fa61e5c0f9820715a10aae01586fb0c2909363828707170e009401585e91a2e335c1238c4282cf15ec2ba847e8063005401287070e0a1c245d1802b06c615fc2bd857506c2158c2b0841d082a26ac5c380c3006600c40328063009a2b444ef8aeb14ae0aac17a868501a6059a0fec2ab03e505a601587070e0a09341278ad1006626aa017c015004a1c1c3828709174600ac37d8b7d083213140b489df03fa343c61f824707561f8c415884f0c2a3c541278ad1005e26aa123c0250e0e1c142bd857506d6119c0b341698e0e1c143848ba3055a2df4262801502d2037c0d68117005610643b787d30fca0ea20b4c7070e0a2df400a802506c615bc1a781a5153e2ef44ef81fd1a1e305c0b48c6283fb1c2c38485d882d306240d487070e0a1c245d184c5005616cc20c80250df615ec2ba856f055a038c5cb84b10cb21a54432886910d6219c426882b104a1f843b6856707560464232836b02cf11fc5c840f790561d4a059c24f083a02ca054c1a503122a7a012c0a90b62166431587070e0a1c245d1870b0df60d8c2bd85750ade0d741ab834f004a00540fe80f702ce0ec4165817714ae06ac0b489df055a132434b886b10561db408b80df06da3f842e8859f09620a6c123436d840e00da0b4c7070aea0d8c054802502ce0eec07b85990e1215ec1ae811f15a616340b4864c859702a40128167002a16c4383870500561bec02682cb13be00c44d581af049e107405b87531056213c30a42cb809a009400a80a90b6218ac38387050e122e8c01586fb035a0ab4264869710ca219c3a782cb200226aa165c7070e0a1c245d184c9055a009400a81ad0c5602a42d886fb0d2e21ac415876d022e037c0b383b10b321c2c1b1857b0ade0d3c05c8033034a174454f859f01c612c45cb41678b3202a407fc7090e163df207bc00b004b02a42d8862b0e0e1c143848ba30df60d8c2bf857b06ba048c4ef80f702ce037c3a680ff077e009400782658e0a1c1c4ef83630af615d41ab8f6b02e6295c0698b9102d32cd423d40ff8e0e1c143848ba306c60d742bd812313be1324156862b015216c437d869710d620ac3b681ad02ce037c08b80f710c621f43f3857f0aea0d841ab836b02d209941bb8b87059605dc0638a57135603fc00b8053163a2b4417bc1b901490b2e01584150e0e1c141b1857506ae01347b5817314ae14641eb42658e0e1c1437d862b015216c41b1835d0af6048c4ef87091746059c06f874d0aea0d5c5c880d314ae05cc113c0c901e905a61bd837d1259059e07b87070e0a1c245d1862b06c60d742bd812313be0ab405485b10df6132434b886510ce21242cc8169075a1aec0b3838f171600ac2088599044e02a42d887070e0a1bec0dc8aeb049218520b3c0a902d21684382870706c60d742bd812313be1c240b3416981ee1c1c382836306ba15ec09189df0afe0efc0b4826485471c24382859f0cf909962bd856f09561c24382826502cf050c30f867c82871c1c382835d069e145a07bc7070e0a1c245d1862b06c60d742bd812313be0ab405485b10df6132434b886b10561db443288670f961664385856f069e2df42eb85cf0b1a167c2d085a30c9e06e40df8aeb052a2b045a08559170e03dc25882f681ef1c1c3828b41005609243848ba313be132415681ad0df60d8c2bf857b0ade0d8406f8117003226ac06380c500c6001c52b80cb05ea12a41b6899d021502a638387050e122e8c01583630af615d41ae835701ee05cc0bb81430246277c0548b7d0b6630fc5e18019021e26ac631805d1ed502a638387050e122e8c1b1835d0af6050c09189df09920ab41ab857501ee05dc02681730b3218ac01586fb0afe0f0c7ea836b02d2001c09f814701922a7c5cd80a90cb2187c349864d10c60ddc43e8b870fce105428683d682870d5c2ba836301ee05dc0b981250b3218ac38387050e122e8c01586fb0af615bc1ae80150012001c7e380cd027e051c0648b6b153e2e6c08f80a9062e06a429b89df0cb2187c15684c90d261934430847b11120dac3c0867503222df407183af0d0103ee0a18ad081ef1c143838167163a1c245d1802b06c615fc2bd835d01ee0a8c09183c313be2df42d98c3f01f62f0c00e810f15a2318c06581bf000d0a8e07b87050e0e059c58e8709174600ac2bf857b054616cc2da8b7d15a20ef40168033004a06e403742a38e0e1c143848ba305461324156801501ee295c0d5862b0df60d8c2b7834f187e03ec34b80d310d62e44415876d022e037c1658009000e033422381a119062e6c0948a9e85970b2c383870514ae03dc07d81c1019a07e41a042cb8e0e1c143848ba30c560a8c15684c90df61a5c434884d0f2600540158ad1049a07ca151c01501ee1c1c3828a57035618ac3848ba300561bec1b1857f0af60d744ef811f05460ef40188035004a26ac568804d049e10742da82ab016e03ec3a984a110562e5c4358b7e85470d8c1ae857b0e0a1c1c4ef811f01ee059c58e862b0e12)))) (q (q (q (ReplayFast.packedGroup 6 0xc40d7824f083a02d452b874b02e63f1c09f8147111204945b58a9f17361e0418b853703250096012835d06ae1c14383857b005e15d423f8b910e122e8c0c487050e0e0d8c1ae857b0246277c012802f0aea11fc5c8800f06ae2f2462380d3021e295c7d48c6a80cf1c1c3828fe714ae00c601780250e0e1c142bd857506ba0d5c23f8b910062035c07f40318e0e1c14012857b005e15d423f8b910e122e8c1ae83570312311a017c013000e01e401780250e0e1c143848ba306c615ec1ae83570062311c1dd812313be019c1234079805e1c1c38283630af60d7401883bb0246277c0338b9101a6059452b4067804a15ec2ba847d0892110c06582a3028500c60178593004a1c1c382870b0e120d8c2bd857506ba0e2c2e7847d0b3e110c0658143023e277a017c02d00f6009438387050e122e8c015857f0af60d741ab802f00622e4426080670b6616d45be8ad1078200cc01a801502d226ac4ef81af083a02d41568751109a1dac08c80d501fd019e382870700622e443848ba3004a0294687403180f200bc016807b004a1c1c3828709174600ac2bf857b0aea16cc2da8b7d15a20f041bb837d006600540b48b87000e26ac20a81af016a1d543e9882d08fa110c2238b97173614347e6402f805e00942bd8575002603e40038b3d00561c1c382870917462df42d98c83196e1c1c3828357069e019a017c3af0026001c01287070e0a0d8c2bd857506ba0d5c01880c9019a047c07d827b08fa00bc4ef4031804a1c1c38283630af615d41ae8357024603ec0b9827b0062277a033c2db00cd01e60128d0f0e0e1c141ae8357187e09ec65b82711639019e1698b6a805b00b401287070e0a1c245d1802b06c615fc1b0835d06ae019c4d580c50186002c03c8b7d0b6629cc078859b0712019413d81cc80f3009438387050e122e8c01583af076200cc0788ad10b6a343a033c02d004a1c1c3828709174600ac1b1857b0aea0d5c033800b00f205dc52b80a9075e0ec423f80f11722343c6238bf301ae16d40288b1d15a206e457540a98e0e1c141ab857506c6019c005807902ee295c01580a10e122e8c2bd835d16fa00e401d85b3023e081c7b581c080f30054015841d049e06bc38387050e122e8c02680b70eaa1d443e9884d105a1f943b5807916fa16cc26283a880f3005401680250e0e1c143848ba300561bec1b1857b0aea15bc1a783af076211fc5c884c100f203c460f8d0f19b616d42318ad10ace00d44ef8265055a02a408b40f18e0e1c143848ba3004a15ec2ba847f172202961ae8357031101e66238c3303de11742d580f11875019e01680250e0e1c143848ba30af615d41ae835700ce013400780a516fa01e462380fb075a11fc123cb91031318c407fc27b163903ee0128c470e0e1c143848ba30af615d41ae835703de16ac13d8b1d0c622e4423e80f18c4e127a03cc7070e0a01340528b7d06c60d742bd812313be028401680250e122e8c015857502ca295c0698b9108fe0eb403c80fa814b1c14383836306ba15ec09189df004a1c245d1802b003206245e482471761019e382870706c60d742bd812313be00b4012802b0aea0d5c0bb824d14ae034c0688b91163a11fc2cd806700a2014c5758b8703720ddc56886bb01e1019e1b587070e0a1c245d1802b175a062400b8b7d15a20ddc17b402d8e0e1c141b1857f0af615d41b0835d06ae00b406289ab00ce048c0bb89df14ae09340698b9101fe3eec1e08b8700a602942ce8fbd1a1103fe03387050e0e15fc1b08363005a03144d58709174600ac5be85b301fe305c5e180a317d903fe155859b01fd0aae38287070afe00b438587090af60efc5be87a50b2a3df2126cbd51762028c5fc40678e0e1c141b1856f069e019c54f81a50346003c7b5418787c601c2033c7070e0a019c52b804d0afe0d841b1802d018a26ac3848ba3005615ec1ae812313be003c0c3836b03122df4126801715a201e461b424d805a1c14383857f06c20d8c06289ab00ce295c0c3857b00561c245d1804d06ba048c4ef836b03122df41e08593001e1c2c5d78bb100fe020403c8b0b171617fc2e841898992107412781af0b66006405b83ab0eaa1f4c3f241878e0a1c1c1b1835d0af6048c4ef80250afe15d41df847f16fa2e4400c80d31761019e3838705030e001c008806900ce093457541878e0e1c140c38b7d0afe0d841b1802d018a26ac00280250e0e1c141b1857b0aea15bc1ae8357024605cc4ef8f6b019a051c00c847d09562e6c5e08b91086e2e5a0c3c02d0af615fc1df801102ca0f04382870706c20d8c06289ab0aea15bc1ae8357069e048c5d8817313be005c7b58ad1034a309c2e08d09153e03847d68b4082cb0094383870506c615ec2ba835d06ae048c0b989df000e033430e827b005f2e4406a8b1c805b1c1c3828709174600ac1b1857f0af615d42b78357069e005401785b10b6616d45be8ad102d20ef401a8033005a277c4d581ad055a132420e82ab016e32fc3a987550ea220ac3e9884d0f9e20b43b5811701be069454f80e3172e12ac0b284f100f31c1c3828a5701a603445c88b1d06ee06e403c41658e0e1c142b7834f06c6037c0d28a9f0df615d41ab8bd102ee061c0c48a57068a05942b342ab8e0a1c1c0158709174600bc2d98b7d0b6a2b4401989ab006a277c2bf857b0b62) (ReplayFast.packedGroup 6 0xc7c7d3402d835a00b23a9c1ab1f1d1d4602e8fca83df130c0f740a98dfe02a23a6c7091f410dd61b383748d2f1c0434b46958e021a520b5c1ab02d51ba637e86e88dd71bf437546e58dfa1b92373c6fd0dcd02c60d780b086df0d9c1b7437386ce0dca1b8c36706e11a4e38086928da31bfc36840b7835e02da08cc1ad023104560d68114822f06b408b46d38dfe1b4a36ac6ff0da9184e38186128e9720ac3f9474990561e12001c7c500051cfe3e287ba8e7b1f143ae473b8f8a1cfa39ac7c50e691cce40f87768e5f207c3b2472b903e1d6a393c81f0e791c9642687f08e43219c408471b90ce201a38bc8670fbd1bee43e88188df3222440b46df908a215236ec8450ee91b6e4228758883f217420f46d790ba210235dc85d0e751a8e438883a8d4321c4399469f90de214a2c3c8370b0d159e41685668d3b209c2b34691904a159a342c8230acd1a064108566883f1fdc20f43458f9e0d1233dc7cd0689000e39080028ceb1c2c02e87050c0513c637f85350d4e143c278443b86d210ea21fc369087d06460d48190816b06bc05a4195835206520b2c70702c9064e0db8192827f06dc09f41878022061a327c01301f1191e17e8fbc816706bc059463980ba3422063c1b7018d03060db80c0817f06dc05f40c5836e0312061c1b7018505c60d9817082eb06cc0ba41a5836206920d0c1b10341048e0da8122823f06d408f46318e0e1b7a30ec7090d45185e38486a08c2b1c2434f45d98e121a720cfc1b1033d068e0d881a28a331c1437c44858e0e1b72241c7070db50f66433879086db09b41b6821c87af0d142b38faf0fa10ea63e3834486fb0d143e987d086f309b410f836d9f2a1eda1a0c5a7080e0e7217bc8890f59093613e826c83a319fc1488834831300247b54145903e1d22030c36919c901762d385a9090607442d8806106ae0d3c16e81890af615bc2d2805d096205141ed80cd09090186030818901960d020a2c34f06ba0a54384857b0ade0f5c25881451642196c59340618b5201842d381d18b3a339a030c06100bb0d841a7805d00f6090438587050b4a18246528cc10a32120c1198d2505aa0bda030c5a706fa19641a7835d052a16c41b0805d00f609040c4848300c20f6c281836d075209340e88c9a80c3017403d85b10cb2120c28c837d069e0d7414a836104821c241ec836d049a018455985d90cba0de42db8b4886fb19641a7835d052a06242c6870b0e121c1c3828357019603341eb82db0d720f6c1be45d9846632a22b1c68b0cc9158624787f1109a204a28bc503079d120e241818882971c1c382814a83a31c2c384870700c20744142865d159a2b1c28b86a719891566358848b908a21d20c4c5a70b5216940c4424d8e12122a0c4c34f06ba0a542bd856f0952017403d858d0e0e1c141b08241049a146435c8cfb193608cc0c482f705aa330228cc58d0e0e1c141ab834f05ba0b6c28386b6893f3c747b8448b8916127c55285b31541145e56285b3157914361b38ccc89e313ac374881d1056224221ec57f0aea10f2262c6b309831c5c439448b8e161c24245410d821a33da02ec5a50b520172086cce50912317a02ec10d00b9120e382858d0e0e052e28086b6821b169c2ce87050b1a1c1c35b86b90af615bc1ae8357069e0a5416d814b029a14141b683410952339c030810d07af120c62a871b050e32521d4c3d707510de61eb870b0e120de43548ab316ca16e45a343798e161c24383837887af1c24382802b147e0f5c2db8b7a893f16d42db8afe89172c1455185b915f912162c6850308b1119613e8f3688c71e8c35987c510ed0bde1a7835d052a1c2c383870515f62be457b8aed0d4e2bd41e28af30bca0bda02ec05d08c90186385870908c62cec59585b51659017620283cf0b52169c1ab834f05ba018402e8c9b0b3a16a42d285a719ce0d3c1ae82950906122c67d82d5195d01862d4834f0b4a0d7414a835705ba1c2c3828609045e169c2ce85750ade14241ed80610916121464d448b8b521674385870906c20d745928b270b6a16cc5548b1f068208247bf8033013112162d385a50b52167424180cb000e0d041b68ab303da1214142800b176d12160058bca89071c6c142828918b1018664f80611ee632da232c5a7181d118e3858709155a2abc2d98aaa882b1e1c0eb43d78e121c1451f8ace80bb065c04c80c90aea0d5c003814f00ba03ea0c4c7090e0a06241eb865d0cb62bba1ebc7050e1206240a2865f16050ec60cb809e87530d741a7829500c205121becb25164e16d4554437b9072161a1bccb9d159216e45bb436d8afe15ec1de8f7507810bde6508d1b050a32ea165c6ad0d560092155c21d06d23c72151cad5140e014c4ca427395ae1aa457142658102020c533424d8e161c141b0834f0c12180c123c5a9048107be0d580d3055204620e0c6390c8e163a0c9c25b018506265788b09160105de14282d503b205ce78c821882d3055c22c85510349059618686dc828f10a428f858282871c0c30a413f8862030a07fc7070576190434f40fb836605da078c25b045902a617c86d4814b00342c9827280f313342a684230b05019e2b38b81032900c60d780530a3205aa017c1ab05ea01440b5402d855a13242b38b7102290096033800f005a01ec383870500560d8c2ba8357004a005405c80071356)) (q (ReplayFast.packedGroup 6 0x15d4009802b07121dd41e683c1088a07e40e5863d08f900ae33a81670e0e0d841ab834f078a0f8c11682dd04e500960b385db0e0a0d841ab834f004a00ac2f38a8707c608b416e8ada8a1b14347b44a8793b21434385870500ba18141178f6894e70d7454c4a63825228d252bc0410e392956086805d0b1d08663e7821894a72be457d86a715e9294631b8f651493200442b4a3d8e4608624edc3670e3d270e2a183251f851fc613881d08ee328f4545812716a11d46066850502a109364f18a61025e29720a0c22f049900ae01581408e1307b40ea46b98026072231cc2d9043d15be391821c87b7129c14a435d96c2049c5274343808e276a165c74301150a8e7d5869083a33cec79a826882d32764675416793b233ea086c9d902d20da40b3858b00ba1c2c3828ceb0bba180c3028405045e277460781d100920a8c0868f1b0e161c1402e86050b16059c4ee81d119ee33ac0b487090af615d41ab834f044a2f9c007859b0b3216547b58ccd08f233bc6738c7d08ba1a2c16d8caf05a62d62151c1690b161c2c382805d0c0a180c2028c0f009208bc67585dd06d21c1c78f8f3b0f3a3d6410f82c30d72166c2cc8cfb199a33bc16589c283a3017438487050af615bc0e841758092022a0b4c16713b23392015c02b0bca00920b3c1750ea205a41b18167001e18e44ee82a3037a162c02e87090e0a0d741a7800703ca112c1a142a38aea0d5c7e2807682eb19d43a884df02d20d8c1f5816702960d5c1a787f105c218e411783db06c20d5c116857f00f6030c2ba817514921dc464382a317b929261b08357045a319c5ec82a3844a0a8a3b8c0470ee11fc633a840507fa303a3a8c16907990d8e28183cc82d319d43a884050afe15d42c58675078a033422b837f07d2059c1b1856f069e06940b4815100d23f1a3a8c67507d6059c0a5858b00ba1c2c3848705149219fc13e83db14a21d44117804914a6347c6398c910bba05ec792808d8fe20232529c0490bbe294c1bc8c5894a701242ef821f0f361d0c046817b06f231da528ca490e120174382858b0cfe09f433a84050c72306c600822f0bba012c1bc8c04949327640b3856f0cea0f142c5857b0aea12c4228837f0b3211fa250ca7d14de03944dc443d9e5e0dd20b3c1670ce90e161f183ca82cf032c00381670942128c065838508820f34007843c870b166c0a5858b08ae140c1e285950a1a3c4c1c2800b0f490e161ed8357069e0b7438587090e0e1c145a38b4b169a2d245a185e51a36347c65d865d0bbe3cda0b3c0cb0b16115400383850b32032c2c5816708a9291636783d6947f1c2c3838b6d0bce2dba51bc2d51e6d19961438664944b002c0fc803c943f002c5034a0b8d3e1ffa503c1f9039127f61b88f2f0f31268e4d1826a93bf07a442249dd80ba1c2c3828361069e09042028602829718a40a549db82f602324ecc05d0e161c141fe860288c7118c10f49d7808e1c724e1c45d087103f607e81a0936f3fdc34249ab88b61dba3b1c3690ec51eae02087aa8f2301043c849a985aa01141b649a58bbe161a4d1cf511ec9267679181d6932f07e40f14995808a086a1a1c67d052d06be0d7869d0d221ca45fe80b5068604624c5c013071125f6184822c92a30ccc0d14035806a0af4091492d980e30242c148898c521414066845690ff09540634465845e1e9a105c22f0416119243ec2af052d21ee0fd883b03ca072c157832d052d1d8e244876290f30a140eb446588ca079a43ac28903ad1f3e11087ce90e70d4c1ac827a90e30964116486f850e09b2433c1a1013d2196181825106c9218e2d3839890bf2fac5f4836490bb320463f83648de308ec37841c783d2071a42ac28504d1214e009859b106e09841c4884d88563eda424c4d7023d211613781ca90830a140eb880783d2201c0e5483b8b4607ec0f148399f4a1baa41bc0130b3610bc130825d039120d622f8e1a840b081413bc277151920ce26f8f64832710b40c9482d844a0162415c43b073e12041cd424d849a079a3f1c3bb0fc5209e3ec837486031b0435b83010c610a7615a861485330a741a48298904b0b4c79e482385a63ce2410c2871e6d207e0f681d6903b165c239838c9033115c002838c902f18a422c48119eda0dc2403c26f04d12016393805a8ff339f42308e1082df05440d9816f0b051fde230843a8fe718842c8c5910b1d1fc60a287a08fd31cec3ed47e7801a0ebc1c547e3801a3e8a3efc5a10fbd1d9e3b3885e8fc308cc0ec47df875a0e6a3eac4cf0c291f4e2c9858e8fa308cc10d47cf83d207223e6c68b0c691f2e3b385868eb3216c40087588ec7043c07687631eed1f2638e87b904d11f1e15882968f8b09dc0fb8a8c8f8709c413447c18b361d923dec22d03991eee297830d01f51ede4318ff70da508e62d4823903ea078a3d6c69f0f61071e13781c68f57028c02c4425884a09847db47a784fa079a3d1c7270f411e5e11e81e28f27117c3ae479181461c5435d8058859b1884166478585a61e0e135821d0f0309bc3bfc22103991996418885b0cc91df62d3875a8ef70bf411647798c22088c2f647778fd622423acc2c30eb11dd62cd838c8edf166c3f4476d8d16118431a476986d2000a3b3c80108751d9600981cc8ebb10ec7b183748eb718847c247598cce10fc37084df0d8105a606681688eab) (ReplayFast.packedGroup 6 0x2d5426480190836020434e81af0e52056c0584b3d836628bc2bb83550d4a12145b0851b05f206c453f8543064a06d44e981b713421bf40d3858106be2cf41a2837d112621b47c8865916822d747db85b116862d7c2e38b450836131c1eb4b43836628bc2bb83550d4a12145b0851b036229fc2a181b513a606dc4d086fd034e196c2648b5b0fd61a5c20d84130d8a2d145aa838f19d12d060d3837d10a206d44e981b7134215f41ad841d15b60f5c2d884c90c2e2d7a59ec1b114fe150c19281b513a606dc4d086fd0afa0d6c0d382a905420ab41528ab516462d7c58a8b3b16ba107459e8617165619643378b571f222d6c25b8776967b16c42e68143168a213c26387ea967716041af85c91f6d19ee05a87290cf529ce0d881b30d5a1aa45394b39836206cc3538a6394c62a123bac3e300221dd41c245bf89be0f3a291c5230b7d2cc638c8f648fa301243e84b2f89ae048a596c57b0a31040e0818551034101b60368aa096570aec322861c964f096c0634b25808e000a590c47508ee018258fcfd913fe218a58ec04b00050236046821e96370f3421083ce96333ddc36d8f3501ba04bc1354b0f800a3f5a40bc51f0c9e10a455743c987c60f22383c4210c52052c31488170e0e115a585c46d1f452c2622f8f64960f3d947c486b0905f0d9c4174b0586d23d6a581c00500e12b9e57383c515fa10145774afd836e06cc57e43db86b606c41a681b5020a0f6c0834b01808a2f92573c1b7036202645734aff801600e2573c04909be2b9c60c85dd00023cec7ac843f09023f646064afd801e01c257dc04517ad2be667c8ce90bb6161a57bc1b30362141c579c14f15e30d541a682dc95df01140248bce95db16542c7492d8afa15c42c08577009224b2575c1b703622ba61ff809895cf06dc0d881b300922b9c025804515d6003c574807095d70d6c1aa835f069a217c2818bda95d30f1404c4ae79822140c0258bfe897706c40da80cb09751a1e313868695cb06dc0d8809695c72ff41454ae185f21b4a56fc40501312aae7bc826c93972f3c0db81b101320ffc5f2499b836e06d455589cb002e266a560c42715810ade15b82af03c92b761b3871c95b7093c20e814289670ab42648117194602d2257c4b30ad612ba56cc57909512b4e26684a8832b01fc190819484a70ac412981db04112b461568692834b155c0d2422b89d23d92114c22904560172567c3ff07951d362d7874d073a13341e147978b521e5a566c5ad1f352b2e20283ca851b0a340f34ac98e7a1f6a09fc5a9001607e450f89970472072c11d813f004928fe0f2832d055e0092512c59b039504fe005813f05720acc51f81ca827f00dc09f8a24958f0cdc2ab81a2958b06fc0f144258b521092561c5990e1d2b0612a809301852afe22e87a4957b136426a864e95771af455bc6c10c4218c2559c3310a312ac6301860b04af095c7db4aaf8a8a0184556c4cd0996193a554c0790a9a193c2658060954f004c2cd87758eea0f344c584d30a8e14742118060954b0e641ce89ff8a8a27fa551c6c50c6d26de4db86d2954314b407d4a9f839a0adc0e4473b8e76210a54ec3a106e12a6e00581f914a92a2e2d4823d03cd2a1e292806094ab072418181ca947f16240f247358e6a1f6a51ec5af03cd28de0878022806b136c01a4a078a02205a4ffc4cd0219277619781030aa206924ecc5550aae182a4dfc1fb0b4617524cacbb3127306dc0da800b03f200da3d2c7a506e90b962d582e490ef200c432c04900051e967b18f648f470b740a7474d8b5e0e62385c551033d1c1e26587058a9a018233cc5df146d19d62d286ef0cf91096302860b084a078a31dc283133916fe1848fc48493179c1244583899e185a2bfc4cb088212b22bdc59d0fe50afe15f874c8aeb0a9c317869284930924309450d8a9e0cc433c8518889317744ca4445861612121e9c4dd0582048a1b2c263018d0d8626e811e86af3edc24285bf069f1fcc31842e5894e0e72171c225105a1e8c4ca4273937e2a9c06989fe82df18ec2c741698a020f320b3c6250e89052e28f852508ad00960128864828f00940b7410d804a051a03cc02500f10186012858280bb00941b2402b85c60d1c172402593b233ac2ee8675080a276460789d9009232bc01287070e0a1c2c02e8605045e00ac1b48f1f0f3a087c16186bd0a0e27641698c7c805700940a5805d0e161c1c3828d03196617740158f1f0f3a19d43028405045e304c024821f05860b4c35e8507190100ae012814b13b20182012c02502ce0b544ec8cae804b0094015816702d2176c385870500ba18141178675080a276478f879d043e0124607402b8e160d5c1a782dd127100964ec8ceb0e161c1402e860513ba3f044ec810d0afe15ec01282210bce17a401583bd07a628fc50f87a480572954385870500ba18144ee8fc113b204342bf857b0aea004c50381cd07820e2c31e8007089211f2012c02502ce176c383836106ae0d3c13984450056137c1e683e3045a0b7456c44458e161c1402e8605045e059c1e983cd09be1ac451e887687a715ec2bf870b0e0a017430289dd1f8227641de810d0e0e15d41f484450f4a0f4c5a54445801e281c0fc8065007509ce01281670bb61c2c382805d0c0a08bc4ec86a70a1a00ae52a870b0e0a017430289dd1f822764086857f0af6))) (q (q (ReplayFast.packedGroup 6 0x462018c0d30062204423542f781620bac09380af036206cc4348a9901521b4c31785e714da06e412642e98b020d7c2e58fb68593006420d8275823205ae0ad80b6826306c43818701152a2cec54b402f836202c409381b7132617241aa85810aee0d7c00c8a89005e1c0c37f8a9506ae2a62017c0b10362049c47c85c9036e264c09580030fb60064544801501a20bac057857d034e06cc2c08577068a1cb40188771005e2a441b7837719ba0f0c2e285c10b1e1fcc3148478805f00c40db81b10a2a00bc0b5879117ee2ba461a40b18b9206dc0d881a703660d542bb89f513120c5c0588a4f0c6218ac09886410c7e286c52182e7054a03542618ba7058e280c59d8a4b049e0a2c3df8274858f005c1258ae3023104c62bb8355036602c45278631036227d409883170b9216041af8a4d05463edc52582c905ee0ba417382c71412286c0dc8a030b6a32d217bc1b3036e262420e824f09920ab4380862b034e0df41d4834510da21445a982f701ee1a5c56885b30b6a28e430984e7036606dc4c481b113ea15f42c085410a7a060c5208a47016a0e3c00a83c089cf17740d988e306f617740d981b71312093c0d889f50f1e1c8c2738a11043618041128a41010202ca273c19500fe21d411b42c9836602c4527857706aa2adc24242a38aee0d54242857b0c6106362b8834d031a2cb2058c1b1036627d418b81b71312172436182ed0162293415684c905461af416485b109ce09141278a110bee292a273c4c9055a1bfc0d9835b034e0d541be886d0d2e18ac317827b14350b2615684c905461bfc0d981b71312069c2c0835f1f6e292c127841d06fa0d1407b8b851f16221436180af05921b443458d190943189435f42c983660d7c2c08fb7149616cc51c8885036e262420e84c9055a1bfc47181b113ea02bc0d385e50bc21dc416486d30ace18b4317818302fe0dec05981150e7a3d0a164c57d036616042898a4306ee0ef41fe83ce85471bfc0d981b7131206c44fa80af0ae2069c2c0835f069a347415185190486150c16485b11f6e292c1278838859306c40d989f50a861bfc0db8989034e0b24525824f083a0df41eb886d0d9a1a5a164c1b1036627d42a186ff036e26240d386eb111a22444498fab06fa1a5c12286cd14221fac2fc841314810a8e37f81b3036e262405781b1034e196415185b10d2a2184436888706fa09141278a11149617dc3738242854719640578d1d0dfe06cc0db8989034e16041af8fb71a26292c12785b50bce0df45018a0910da15d40dc8a1a81630bb437f86c3036206cc4fa8317036e26242e480af0afa0d6c0d3858106be02c435e824305463edc30b861d14961964315824f0dce222c4498ff706fa1b4c15285131436191452142a3815e34740d981b7131206c41518a4b0bca1dc41648bcd0032005c51c85cd14050b260db85810aee06d416485cd07762ae401b42c9836e06d4103803e854706cc0db8989036a2cec2e38a03035f00fc00b8bcc81631b0c2be857106b60d3405885190c2a188435f40b1836206cc4fa85c9015e06d4336866b1446042c07086ef18e102be2b8834d0d4a02c428c81af0cda19ac05782d9036206d4085857706aa1a9424281b7034e06cc2c0835f14fe26845b08a2f13a62d6c59186ff0a360be407384bd0a7a0a8418e8c650d8a31a434c8fb716ba093c20e83d6815f1a942b8834d0a3219642bb8355090a06c40d381b509c613a427382a3067e298c37f80af025226e42508a7d097a045e3488721092102be37f81b1036a042c0db81a7036627a44c28a21145a0384150831d097a12446328815101a1b2c7f783a90d0202bc08b42a3836206cc16441af816215dc1aa86a5090a06c40d981af05460b2609a812f0d5627ea151c6a50ae20d3428c8659036e06cc51982c9054626e40948985083a104c51885f514510a8e19f84c9055a15dc1aa86a5090a298c37f84e709c606dc0d381b30b020d7c15187eb0b6221ac7db86930d8e0f5c5298129130a093c5184a53836e06c44c7824f15010b262bb83550d4a1214531833f0ae20d3428c865914a60b22519c1b103662a0c0948a3294c706c40d98a6294a706dc0d989b902520c844c28a0d083a17dc51849b9836e06c44c7841d08262a042fa8a78867f06c40d981b5136204a44dc42c9867a0cec19f84e709c606c40d381b30b020d7c26482a30fd616c4435884f1f6e1a4c3628613150204a451841af8d4a15c41a680b10a3219642bb8355090a06dc0d881a70b020d7c0da81af1f6e2ce41648a7f13422d844e98b5f16ba1bfc17c82ad0992093c20e8a5303863fbc1be818102fa0b46059815b02290b260db81b1034e0b2416885c9024e2a5c54c899314e62a5259cc1b7034e06cc0da8a2f149e29344c489b514960b241688a738dfe0ab4264824f083a0df4529c86d10a21a4c3628612835f1a942b8834d0162146432c857706aa12142d882d9035d21a6093851b153117260d881b3036a26f409389b485471c0415684c905461a520d7c1b70362069c0d981b514fe26845b08a2f13a62d7c37f851b055a132434a886910d6212c56d8b5d0bea2d542a084130fd502c62bb83550d4a12140db81b1034e06cc2c0835f036a090c37e8a73167229fc4d08b61145e274c2a1851b167a093c125824516ba2ad45298fb70b92172c2fc8b5f168a) (ReplayFast.packedGroup 6 0xd542bb8ae1150a18c431f864114f629a415282f1059200c2017c1b7036600b40948985016228c420e824f0362019c12186fd005e14dc19f80af0afa0d6c0d383550aee1bac44788911096050c2d8812b090a298c28787eb099228cc08a861c82570d542bb8aba822b18ac4458ff71122069c0d9850f0da61fac17984c3142a191451540b1836206cc03382430dfa00bc0db802d0252261429b833f015e16041af81b51f6e16c415186eb14c61af444688911126143c68e8fab016228cc59d85c7035e2802058c1b7036626140d382ad09921a5c3f586cf08260df451482450bf22832033c02f036e06cc0168129130a14dc057857d06b606c40d3858106be019c5188fb70bee17c42fa82a3141a28a404e811514c6091403f84131832308c37f86ef0af6308430a8c1d14661a343478a4480cf00bc0d9802d02520cfc057857d0ae20d6c0d8834d036a019c0588a33059e05ac510810b01c231c43778130816306dc0d98129130a283403f841d049e1c0c46b81330a6e0cfc0d384c901621fac34087af109e2d4c11b8143032a16d4070899c816306cc2be81b703620d542c085770a1e142c2708a35145618c415181150b4e17ec04e8c15182216cc23983bd144d019e017802d036e06cc0948985083a1c0c29b833f034e17f43008a29010204540588a33059e05ac5108a2d01c212f403340b1899202c208ac1b306aa15dc287850b146a28ac07fc1c10c6102c60db81b3130a107438181a70d021fb41f8402f836e06cc0168129130a235c099833f015e06c419e8325030205f4190831d0486283451085f7059e28c4519841d0966005c38e8a010f1a076c0e98ca70dde04aa016c1b1036600bc53f802d16ba02c41928321048617dc57a40b1836600bc51781b114fe16041af802d16ba3edc151835d05f2146c0da89d301622d7c26482ad01fe06dc4d080af034e045412185430dd6224444987eb06fa104c1228b550bf22bd208ac1b7134206c453f81a70bee17d457a8b55048a150420983d681671edc34b402d836a00bc4e980b116be132415680ff036628bc0db89a1036229fc0d383550aee093c20e802d06ba18c408a80b305e20bd40ae8161162a2b5c65f801703722ad208ac1b513a606dc4d081b114fe06cc192818102fa0c8418e824309662bd4591818d002a005c1298ab4816705fc20e824f07ae0d140af816301ee2e14059817b022905fe127817e805b093c26482ad05f200b40bfc185030605fc1a280f7170a0b42016c2f90a36107412784c9055a0f5c2b3818102fa070c059815b005902c607f802f036a274c0d98a2f036e26840d88a7f015e15f41ad81a706aa15dc14e80b105520a841528ab516462c5459d82cf16ba090c20e854303de18c430a82bf06ba19645a2851b098e270a0f7c1b513a606cc51781b114fe069c31586450c822d5c1ae8515098626da07fc02f036229fc05781b306aa16042bb835f0e061bf437f8bab16ba090c1ae8fb70be20d3a058c02f058e0a7405881b513a606cc51781b7134206c453f80af0afa0d6c0d383451f660a2c5c28ff707b2099455a801703de2d5c07f861d0b6207ca132c02f058e0a7405881b7134202bc59d8265083a2d72163c1b114fe06cc192831d04860b3c591429d836600bc51781b114fe0d542bb82f105f22c5414e835c84cb06d44e981b3145e06dc4d081b114fe15f40d383451f662e147fb8265168a0afc07f8b570a2a130c06983d702fe0452132cb8501ee131c16440ff8c5618fc1ae851b0da502c60db89a10496093c55a8b3b16b900be05781b70362069c0d985c90162049c1758993005e156c2b2855f098612f426384c915222a4c5448a9701fe05ac1218265058e0df4125824f14b60ba454a42c78afa06c415482a514b629b432282be84cb15f41ad81b11126221437486590c2a18ac31f82f682d715f42b8835b069a19ac098c617165a185207fc1b103660c4c18c8a71059e090a017c1b10162049c0db899305d6172405781a7036600bc52d801704960aa407f824302622a54381841d02d60c4c53882cf152e16d413280b70e9e0f640fe42658552092c00b815b02321dac59f81fc82d70aa41258017068a0b1c07b816a826306dc0d88993034e17d42fb8a8f013a299c2098265062a2e9433d40ff8b920aa40db81b1024e264c125801705d6069c37e8319058e0df41a2815b112603dc05b855d0dd500be0d880b1024e06dc4c985c9015e069c0d983550aee04c4017833b05420ab41528a71152e29b459d8a95083a0b3c12180ff0cb219bc549853b0dd222443f58869053b190431840ff8362049c0db899305d615f41ad80ff0c2e0a744348a990b6218ac369888110962b6a167c57d0ae20d6c1a6866d0c2e2cb414e402f859e00ba095c35b069a0a52017c0b1024e04c40db81b1132602bc0d381b306aa15dc0178245049e299c54a82e90bf217dc5448a8f04862aec20d853f090a1bac4348776805f02c40938131036e06c44c982eb0b9202bc2be81a706fa0a2c1a2888517fa03dc1648a89005e29b40958a97057e18ac320886905ef1b4c54c412b8162049c0d8802f14da17240db8993034e04c4175828b17fa0d1407b82c915120ba454a872d06fa202c44288f902560d542bb82f70c6218ac3258a910a2a00c2017c1a70162049c09882eb05162ff42e480d1005e)) (q (ReplayFast.packedGroup 6 0x7ce1db8b0a83df15142bf41db844a11220e9c595137d07063128f928373189433a41af8b521bc2081c32f020501b6184806c834f135459541a58b5e0e720cac337034906362198364830b0b041b041818a5611120bfc59b13150596297816482fb0e841b9416f884e030a0b5c0a906e905862d7858e82bf118458241438b5a0a440f341378b120f741c48423079504c62be8581073a0f02097c4c9055a322a095c1b1036a001408341198b5a163a07fcf1f0f3a1f4207bc59d0fa502ce20283ce81630d7c1a68246815f0f4457e402d879e00b40d881b302a60ff463d40a987a20f32033c5fb079d00c61ad835504f500be1178096805b15f41ad81b70362069c0d983550aee06d4057802d005e04d409789ad12fe00c44fb8703049e107403380a9048604ac18c84850dd627ec445888f110e143c1768ff710961a043698143099218ac2d8861d13f102a603381b3005a00bc09a81b7036204bc4bf803113ee107438181a706aa15dc05880b301522b6c42780ff0fd502a6016802f026a04bc0588067036606dc0d8897f006227dc20e8703026e02bc2be835b034e0d542bb85b10152196437784851a3a27ec28782ed0bce1a14348824d1fee3eac369862b0c3a27e42da857513c206e44f340a98b6202cc05881b3036206d44d6857d0ae20d6c1aa8577069a146430b89f9055a16cc4f580f7015203fe287850b13f603fc4f840a9816602c40d981b7036225fc20e824f0e0606d44d688cd034e0d542bb86910d3a2ff4394884b023202dc30987150d7604c44fd8631015207044f380d513e104c612485e500b503de0d981b7036225fc20e8703119a15f40d383550b0215dc00a83c30e3a0b3431889fb0a1e0bb42c386850bc23fdc36a40b3836606dc0d8897f0b4e17f42fd89e5013a27bc0418c0c816306cc0d881b5135a12f426489f302d627e2033c1b3005a00bc0978135036214cc4f7853504860d542bb85fb00ce0bb417389fb13ce18c4054c64902dd019e017802d026a04bc0d881b30a6a090c29989ef0c02279418a85fb036a26b429889f302d627e415681b712fe00c44fb841d049e02bc0d38f8b0b6627ac1c780b319f100c6016802f025e04d40d881b3006214d429982430bea27ba018c02d005e04d409780a9006206c40d9858106be3edc15189fb05da143c37f85b1036e25fc0da89ad015e15f41ad81a70fd61a4444187950e2e1b4c315806713d600641d5836b016227e459d8615007e12845e640b18c5606c40d9857d0aee18b423f89f080cf06c40d9858106be3edc2d881b712fe06d44d6806705d227e44f08017049607f2054c1b1036a06cc4d684c7099227ac03389f8806300bc0d8802d026a04bc0d9858106be3edc15189fb05da1bfc0db897f036a26b405781a70aba104c20d89ef13d617d42fc8067048627944fc8319048a0ab441c402f805a02bc0db81b1034e06cc1aa85810aee0d7c19f802f13d2263c098803114660ab4054855d083a104c20d8a8114f229d42fa85f906ae090c5328a630646091417c8838815300b419f8031146613241568131036206cc01789e90a2206dc4c780af034e02a412185350fd6159c44881c31fde02c4375833d059203dc53a801705d22962058c02d067e00c451984c9034e06c40d9802f13d2144409880a9048614d43f5884f110622440db898f015e0d542bb8a8115b604ac37586e5090a0ce434586d314c502a60d8802f015229e4098802d067e00c451984c9036627a428881a7016204b634087ed07d902a6098802d067e00c451984c9036206cc01789e90a22069c05885671fde070c15681b7131e15f42c085f514a602a41648a7501ee005408ac3fd078103de7f781c304e902c60168031146606c40d9802f015e15c41aa8577069a14c42998a7d14f217d454080b10bf60ff405984851a3a14646898a630bce19c42da824d0b1e06f452c40b38dde15f42b883550aee12a4258862901961afc07f8456816300bc0d8802d0a6629e42fa80a98b6200bc52981b1150200b419f80311466132415681b313d214440db898f015e16741518adb14c6213c42382f901ee3fdc05980a90c5a18bc2f285e714f629a453b80b1049900c609881b1005e00b40d98115025a00c4298853514fa05ac1214131836200bc0d983550b0215dc1af87030dfa1bfc5408243150a3edc0c68630825b06c401781b313d200b419f857d06b6130c25e84c714f629f453a816b0486019c529812d0262185c30e8b2b0cde18fc5348a6f14c60bcc06882a5063e1d4a098c06714a606c45408115036e263c2d885cd14b2005c05b80f7109e050a096c1b1036e263c0d989e90b0215dc0268053082e29da033c58106be019a08ac1b1036e263c2c0835f083a106c5408a7500cf171c7db4031805a06c40d9802f13d214440db898f067e069c2c0835f0fd61a142b388830f2a3e3441481c31fde00c45408fb71676171c52c8a7504960aa41644031805a06c40d9802f13d204b428881b7131e0cfc057857d06b60d542c085770c1a093c018862b0c62187430a8a630b62167c05485e50bce29dc126806714f602c453482a5081a0b24026841714e902c60d881b7131e02c402680b7002e06e452c40b18b0215dc1f4859503720ddc2e94067836206dc4c7863314d206e452c8017055207ca018c1b1036e263c0d989e911e2) (ReplayFast.packedGroup 6 0xdce3dc87c31e5a1a3a176c2a107860d9c00187db04ce16641768ecf08ce0dca176c26705423b2a133c59905520a841b385dd0b820a0c17680cd04ce1c74024804b0fe21b546e842678b321e343dc87c3038e1b543f08dd0838f1ee43d0878d000a0b4c2af82670442071c0eb42ed8b32178c38e80490fe20bb22f1c78d0f721f0c3f082ec8b830a842b283c38092012c36a8de1019a3722154c3c30b820aa42f187771c35178e06683670dba03341b387530f5a1bac3a742a98b820f0c06683670b320aa42f18ead1d563a7c2bf8e6e8bc7165406680df0ed6165406680df0bc61d9c6ef45e38bba166406683670bc61ba474445e38b2a033415080df0bc61d9c3c245e384e2012c2f142a98b3217041e180cd06ce1cd437286d51b8e376c15488228b830f0c0668367085e170470d86dd9c26387c3758e328b8310bc2cc83c3019a17041b380491eee1b7477a8e871d86119c0bd82d304e22c6409e43738b120d9c7b7837307a20e7c1e6844b0735178e23383671eee3dbc36f86370bc61c7a3d7cf830bd917062ee85c0878710bc1e145658bba276a1e1c2a11d4e0a841e18049008a37a46cd85950b1215921e1c2a10b323ba475f8ee70bba165477283670b1238bc13884670992352c0fc83c303c91eb636a8db68f4b39d40668ebe8f2f119c0be4795821e036a3c2cde9019a37323bcc3a1146d1dde36a8db48ee30bac1fe8ae7079d1dae6f68767847a101421283cf067a027c2a481a08eab1b546fa47538daa36ca176c6d51bed0ab63c387e085430a8417683fd0559192628383cc85db16641768648854316641768ef505421d4c2028dec8ea70bb42cc8ef5068311741a0474f8daa36f2176c5dd05d91a3602183d502b61a341ba474d8f1a075a176c2ed0e5b117c152463388be18ca176c42f05d91b562c486d4885f0dac2174633808e0d9c59286331edd1b962c48c930dca3752176c2ed1c3d19ae16a826c880f039c13643578dba04f2176c40708ba19ac138835707a20bb422e827106ae0d9c5848a511eb2178c79d43578f260dd43ed873d0e7e0d5a383c489050e1d9c2b1466b86d619ac217c5950b120ff4175872d07320d341af8aeb085e090430346e78d161224332466b880e1174156840506ce19ac6dd44078dce12f41fe86e7097a166420384051bdd1b9e2cc86e70e0d1b5656783ff15d61b5239ac59506d61cb61fe82eb0b0224e43a647078b3238d2382c8030fb620ac1b9470381b6039421d440788be0d061b3866a82070d0411e8a8b080e040c04f470185a6172a378c2331ee51bae2ee86e99e3a1624105c2d30abe082c79246e7988a0baa372cacf07fe1b5655283ce8b830d9c2e046d393b20682368c4611ec91b3606680c91c9d1b1e73d80cb1c851af632b88088d57117413a455f8096157a347c68f019a166474946858d561a140658e048d57049406686848d2f01140258d7c8d2b166c6cb4693844a0872320c4670c811a4611285c88d1f1664781468d8fd2016a342ce0b0192385233dc6bb00b519d637786c08ce3010c001466f8eae1ec2336c04b0c6919ae024863482df097c0b7464b89d20b5c260c5db0982105a179c69f05e5192622f845d1c7919061388f428c7f09747db46359ede000c319c3d1100618be41983cc8c3b01040014613880a358a2fec0430e3917c639987b88bc31ee4135436184e20d822e6c5010165172e1198fd28b93177410e45c78a0e0f3a2e2c5dd0b83012438f457f8bba208a2bace8105a63af2158c1e70562078a2b3c1f90f2d159611e8239080a0ba4287455f85a608722a1c1e910f114fe16a821c8a7b116c5824533850e2cda290c29103c9146e13880da8a2b1184598411f823e00da289c4a11c65008e08783a102fa1cd4011450f9f6e181a273c45d08be38d2270c3d1104d13267b6817c8967117c25940b981723cac1998098898f137c05944c3879e3cac05c80990a960cce19981a0897b117c15644b3880a0ab21f8c45f07e112862ee8b1d06f5047e08e811f09b600ea235c5690ae612aa037c06f00e614b47e2446389020692224c2bb0c3911160d981b700dd0ef61828303077a0d4c1828303018a01ba20bc6c50d6110362ef87fe85eb162c2c482f487e3177415243c384fa07421dec077085a01ba1d5c32700b90b3e1ef82ce86fb079c3e381e286df0b6c7cb832914790d9617f8fc486c30b4c135435d879e2c6c382435784d20d3e07280da867b162411d81e70662182a19dc5690ad611fa19cc6ef0d6d0c865898a6901c6271a18ec54b033d0c5e7bc826a862b12c42a2854d079d0c4e12a80c48613148424142f98fb22004054c37501523d920b5c5dd02d50bde3d6863685eb1bbc33f416b86ce161c3ec815f09be05aa179c6890c690bc628e852507990bb626f83cc85d70ff41e78b1f07950ba61fb83df07950b8e28081690e0e0f3a168c4a707350b3e1f280608593142401642c7949218d2160c50102d20f9418042bf8bbe17746ff42ad87960f3c1e884df0f490a861e582a1079d0aa62ee8dd8854b2c1441780a989be02a2151c3d104cb0e7c13242a189be0f4455f429d80961e1213ac3690f9509961b38810849b1bf43aa412f835a04ba046c0490119092e02282e28493177c23141778bbe05da09fc939027d091e55383ca84870d9c38a4237808a20b20fec5dd0ef1))))) (q (q (q (ReplayFast.packedGroup 6 0x5d4043827f050207ac16982c50a820d143a481908f0b0f543c24755808e1d523c9c01314491d4e17887528f1f3ed428447878b3a3eda294c5291f891e0e31184568eef13642ec475d824604123acc58d079a115c22c85250ea7132c1ae451d8a3a132c2a280608e0f1c1c1c5474f96363f3c1e7473593fe0f8403c83ce8e0f0e344ff84568dd30e2c1c484cb150d099e1f18388841f0a0c1338213041d192e1b4864a849b003c12646df86d23f72125c5dd04951b362ef89a88d8f1b3436342c18c520b0231cc8170edd063e2ef818e8b57177c31c40a7801a029a168c5ab05a1099e38f81c784ce08440e346dd839a1e1c0e446d38b52078a185c259061608b2347c23d080a1b4c04f43f187fa3f62177c5950dbd0b7e10382158016072a011c2df00460854151872d0bba0bba1b9c2850fc10be672e80c91d150b7e011821505461efa011c3730d1e388c02582df05a6008c22f816b000a0be43d087b904da09ac13e826f039a088410b822f0b52079a011c2df08be0a8c17c87b900460fc44128eaa8047008c1f8c3f105bd008e01182a302d6059c77b46b189be2c22355c04b1ef220922f1c78f10810d3e0b38e3e85bf0a8c011816b05be386c2d4875b0ee238d4054c8030fb6117405442df85460b7c71b804b0e9d0b7e0b581670045083e14188310e3e3cdc78b820f03b10856011821505be0a8c1a78e1f004639d439a8ec6842b008c06f82a3086a178c10a80cf0a0e0f341e8879309120b7c319c5dd1ded085601182a302d6059c71b82870c6638d43ad85a9042a386a319c2a31c6e037c0b5800508ba1c1c3a986b08bc71cb4011834f0546178c71b8489050e008c15186ab1c6a188471b83670b0e20c43ac87768bc705ac56686e91c35144e67986df1de10d3e2f1845f05460d9c28942238b3e3e6a011c6330446008c1518e8d0192397a011c22300460a8c764402384460a8c71c845f02d600141b3834f0dba3ac42d480228dbb0a0c10a434f84ea082c1a784891d6209c477f81191df90d3e3ff827503a21d5c1a7402399f205ac00282b70dbe35540118ef284331e7479a878282e705cc137826b0f661ed478b879d043207520b9c1cb039a07a4110817303a913966e180c91b990bbe36e8e58849b072c0e681f7045106b67a88b08835306a40d680e884471e9415186330bbe387c16a877702d60d9c71985a50b1e187c71a845d0d8a2c1c26f84e5079e0f3420283d10eba0dd43eb87db0dae3e1c39f88650bde1abc135826d18160bbc111824c8eef1efc70f87771c6d1ac670d86b11c611efe70980c91c111eb62ee8e408c671eb41518e39097a10143198df28f6f177477c47698fb6200c054470f8b4a1c3a338c3670ce11b7e2d186de882f176c20b43c39e6a122c1e1826a8d63168c3b443c387861ac208cc61f0231063e025818e8f5b012c2ef89da8f4b177c396476b84be031210ac76b042708541098f728bfb0d9c2fe478784de07a47a0476b82d60d9c002876b1eed1e160228f6e8de30b4c14286f08eef0d9c41047718e7e1c8c002804b05a609b4135827d04de079c0e6822f0442085a3b5cf35100e18ea3a9c48908760a0c3a940ed821e03b23a7c28502d60d9c002871d0f1a1ee43a74769800a21ea3b3c1fb03911d560bd813c82430af4090449f8bbe0b5424f42df82d6059a164c34d0aee0d5416f82c8806b16ac01a417d8fb205f231cc04b0c710d5e023817b06ae3dda01ac0c900691d4e3fd88031e2e1cfc3a7c1d713be215239ac50709120f341e887928e0f117438346eb8f421baa011c023159205f2011c16b000a008a15bc939056d008e087802313be036a0a1c5dd028519f634c867c8547169c1fe877107320a8c1e546e982d61ba2375c7b905390ade54d899703f2287c0f281cb04a20cb415b805c8dd300141b3820a889b11342c746e59ef221ba36fc83b03f6072c51f81c88c6b09c45514025856e0092105c7870415138629583e885cb09e40e6420b850607444ef81d682870dec391820a806b00d40a184e105ca15544a845c19e3e0dec3ce873f05390f0e36183c2885f18a42c743c384de1952121c79d0485071e1418f2882d705ac2e0842f0192384c02581c70786166427386348b83071c217816b1c110f0e70480cb1c5d05ae21783c302d6170436ec0c91d0d17060e3842f1cb205ae0e3842f0786159422f85c1019216640b58e888b83071c21783c30aca117c2cc816b1cb515962b280c901963a0a2b2ce45019a39521e1c3c3085e3b0c1e1842f038e392c06583f11d7d0f0e2b2842f0b323bd402582d3078515962b280cb0b821a3e22f85e28c6b0d9c31a466d8f621a7c3e645e386ce19b22e0c42f06ce166416985dd1e723ba22b2c42f038e396421781c706ce16642bf8e5a89c30b9401a80950285128622f817d0ed21f6a1e1c27106ce0c5a1b9c367094100d614884a705a2079401a810a85530a0c3e442a185f609ea0e3c2a106ce0aa40e3842f1c3e0a0c71780cd1c66384c2ee8f5685db012c169826785062aaa0e3c26705520a841b3859905da0a0c0e385df0bba3be477a83731dce05a423384e0838f16640e3871d00960f0c06687f11d110f0e3f88ee8838f1ee40e387c31d12033477442ed84ce0a84761856500961e92133c2a905420d9c13382ed05060dcc38e804900961d5406686d51b9d) (q (ReplayFast.packedGroup 6 0x6d44cc898701a225e221cc01d18f2301c1ab8c5a87b706dc0da8bb9180e334464b8be31862028c0f6810f12e90f061ad81b706be06d457f8208871f00746368c53050a315a1b7c1b703660d9c0c38cc8867f188c22a42db9e460752099c023196104ae63d8c3502b62f92058c04d07d1007600e802d036206cc1aa834d0f460b6a035c7e11ee1007600e80c915ed007657384df003a06dc0d9833f19620da40588187195601ac0958481185a117c38c843880d706dc0d9844500d601c2058c01d18ea0cfc65884df036206d45f080b11956008c3388803026610fa058c01d17c20cfc1b7801d17c20d541af822d0026166c1ad8355039a09ec00e8c75036e06c41c78c2d02b602c404b85ff013102c60d881b313c606dc4c08c03016201fc502436f844a32e219fc01d097632b218bcc2d05a33d7c3b9871485930a540358afc852b003c22241dd836e06cc0c3410586aa0d3428081dc803b007425d80cb036206d4082827d0ea231ec67482d3009617741b682251eaa2f92139c5a315d909b62ca876683bb00b43a882da82530e0422b403582ce0b2200ec01d0252032401a877d0591007609480c9059200740118005006a0da42be835b036e06c42c0834d036a31ec6648597071e09cc085827d05a20a540ee85a303be00dc04b83c1181a2c941c580471eee200c22d8f351eca1f4c13642d18b2e059a139c5970afa15c40a7c167095104ce2408106825300740d881b5020a041c240827d02660b441aa834d05b500d600e83690afa0d6c1aa857708fa09ec0948c35188a053c614803507b616bc07a8c3108ba1c145928aeb17ed00d61ad81b706be06d400280231862029c327859b0f26089c1cf81e9041230f42d7803518921a2c2de87711079089e1d68fa2829f06c40da80c9020a041c13e8481026706c40d98133036206cc401873f04da0b0c0a74129803a06c40da8129019209cc1388105020e09f424082270876200c39f826d05860b4601684df15ce1b7a113c45f044e3362139c0c9003a06c40d981b5020a041c13e848104d21ee44008133887e137c0a84129803a04a463d8c8908c20da41aa834d05b62bac01687cb09be2cc2094c5770afa11f400e81b106aa0d340da812904e233b409980d101ae26ec09382db13a104ce13885770afa11f41aa834d026609cc26f87c684e706cc1b48a431eca2b9c38c413386aa0d6c13d85770afa11f40db81b103660d7c0da845f01aa33644b989ad0ede193c3c987af026626d41e28aeb1366020460e4133836a06cc0d889ad06aa04d41b7833e82530d541ad827b0aee15f423e8369036e06c40d9835f036a04a422f846119b233b40538bc705a226bc4c189e7002e00641398a170f5e1dbc231813502660c5a231c1b314362b9c1e284630dbd0b460db81b302b6061c5f84129836206cc50c8a6b0252049c4d1401d8afa0d6c0d883550aee06d4670801d05a209f408280c905460b2461c8ccf0ac6341423e827b04e231fc0d98355069a06d416d82d3138e2c440698a1485a30b441518cce85a330e40da801d006a06c416881070902129c2b1878b859206c40d98af28ac716bc16644a79a0e15f41ad8d050c2a1f0c3d9885b0ac633f41d681d285a300742d780c905a20e3e16682c98ae20b22168c01d006a341c2be835b03660d542bb81b51a0a11f413d86150f8609c43d8869f05a204043ef8cfd0d161f3450e80d313910b460d981b5094d00762be835b036206cc1aa8577069a06d41ed8c9d000a03241518c7f1872333c1688d07052a0a14085838f003a341423e827b04e2129e58689c501a6284a00ecc9d050a06d40db80a7177e165c1c5845b003a07a40eb878b1e6a209200ec99b108a09a43d987b91e2e1cac0eb801d01b50e3e64e81b5036e029c5df835b03620d7c1d687af071e33f404c81ed103e304447f89d70f190b460da81b707b60a8c66780a7177e30e40028c9d06b606c41af82d1094e0eb43d7810b19fa09f440f878b1e6a1f0c1348d0504de165c0e54035836206d401a84a7020d1fce1178f1a8fc33c643f047a3819205423a8c1b103660d541a680cd0ea21e8a3ebc1b703662c0a19cc625067114fe1aa835f00d608b2121c243031d06f65f08bd717b60b4c1ab406b837a01ac11081b103660d541a687d70a7e00b43f8875105b51fc6578802c8a7f0884280850315ce0d9c3f88f530a7e063c2af85dd1a3914fe6428c8f0bba14fa3f8cc7519861fae7a9818e8faf17141b38007004632746088d010bba03fa3e5c04b00922ffa2e2c1b703622b7a0dec1b7036206f411e8096837b01ac0de800706ce008c68085c5182106f60de80b100d6001c0b587cb0b1d06f63eb8589037a078a3ebc58106be1f5c3f4c83b1f6d1f5e1aa834d0b52181c302858f078a00b435a82dc8fa7137c161802c8f970d541a680cd089e1f1e16d802c85bf165416f47bf84b208223d7c3af075a08223d2c52508f91d362c985d48c2f2af430b425b8b36004c0ff825b007d1d2626b810a8893133c22446ed84be031a203c59516650eae13d86230b3219321a2c59b03910c1652b874c858b09644be425b84b6072207dc30501f50a36022871085030abc1d5427f86d21c7210bc5dd043d07ae20386de838f08ec14641918f5e086a0bac23300920da405180ff0e3a1c540e3878d0f421bb43f081d5042e) (ReplayFast.packedGroup 6 0x1ec3a88c7902f6021c21c82c3008e14040164087809a333c3a881b106aa0d3447c8501008e0b84478404d8aee160401780b117c6013421a8087036606c44fa81b5137a15f42bb8c3108f6034c5484087836a06dc02684350afa06cc2bb8c3108f632ac043897b1312034c4d3408780620384603804d005a0b0c03e83691eee3cd40f5407584663cc43e8404d805e0f145738cd506d216041af800f088a1774110804d180e03fc38e8c970f4216a410d822f0fd2181a026cae706d21fcc572402f810e06f4017835506be0134116402f810e00bc3248c79006201d40bd8c0701c32bac6644075810e06dc0d9807501c22f8a043c03106aa0d7c043804d022a04c40bd822d01c104c60178169005e192408a808700820d9c1ad835506be0d3442e8003100604c4614845f087504c624083f118f504561e583fd15963032043c02f0592272c3248bdb06ce0d6c1aa835f069a2c9440183cd09be140442f8b0917a5005e00b808681c303840db81b1036604544f68051132104560db81b10366015c02a897e81c306dc0d881b314be278c029898c815f33843a88c7a812f0d9c664404798f20b6466e402f8afa0d6c1aa8577069a0b7401780af04f611fc0238115026606cc0da8131012e3224622815b145626c406a8a14812f04c40708097185103860d980e1189a056c2338a2a826706cc66c8c79186209c4098815b142904560de8047005e15f42bb847f06aa0d6c13d80af069a0b7409982c9022a2fc2099c1b7036630a45e98c4d00ea08840a34047808e0dd208ac13317e903861b385fd134902be0238375005e15f42bb847f06aa0d6c13d8c2d195632f423385af19860d3416e8c7501c20b6408a4047805e0d541a682dd005a0d6c00287d7008e0334225844704f602bc0b58161197a330c5f08c75185a119c16c8115169d05860b08c29189a1dfc0a34161805a137c01881b1036a04c419082711912348c5f88f5f0bbe1ccc37540af86aa0d6c023827b069a0b74016844b019a00c40d881b519563364618813104e20c82023c355069a0b742be835b0aee11e4057827b02c2336466e8ccf18620b54230804682c3008c6828d0b187204ce16a809788ce011e1388b10805f0d541a682dd06b60d7c017878b0fae02bc023885f00462f8a023c02d15ce011c110809700460a8c670409799ba333c16a85df0555011e04b8cdd05aa011a04bc0231a160b5404b8d00815f04cc655402f805e0dd41aa834d05ba02bc070802d15ce06dc0d9813102c22f6c63c8c8f00ea0d9c2ef8f3282c305840decafd17c5058601684df00620d9c0b08cf906ae2bac6114161806200b40db81b30bbe051c110807502c23c9411781bd0f7219ac13e828317be28f45f241bd95ce2b720b0c367005a2b9c7a9414786ce00b457387ea81c30d541a682dd005a2b9c0db81b31956330c5f08c7500ea088412140af86aa0d3416e802d15ce137c0578cab198631d41b382d9062d02be09880af18f201341aa835f045a025c64240af826200b426f80af19ba011c110818f0f4230c43998f5e815f04c401684df06ce0134573835506be08b404b82d11881025e1ea822515a9011e018802d15ce06c40da8cd519ba176c112836d14ba03844e0402f8b32188c2c78355069a0b740168447019a1f5c002862315ce137c00e81b703620f2c057804717c22f6c5fa82d30bbe0f0c0de879f179e00bc10f40478c4600143eb83cb015e0d541a682dd005a112c0668031036206cc0da8097185a330c63a815b05b2011a04bc02d088e03343118ae709be00c40db81b10262051c2ef83c30f3e087410f8225045e025c60c83571909051e0988ae709be323c1688c4c82630b4c16a8c8e822b06dc0d9899f00a628aa057c031036e06d41b38cc915d60e440b085a1078200e41ed4047936227a40718a2c806302bc00e811507a200c4634804708e61dba023c01d015e011c63083691eee3d6408a83d10262116c3174131822a0f443b740af803a02bc5eb81150ac6316a057c0af0229011e08a83d1003a15f42b881b10b022b9c09887d7028e314462e804715d62fea098c01d15f5045600e826515f600741328bd709762fec08a8c5b06ce04c43c88bb3006231a44ca859900163ddc386870f184a3d6439b838f00b614fc0ad8c510ea20f343588c608263007413281dc822b00740188c690b2e15f42b8858100261c3c14d8221039a0e3c2d4893904da163c311863d095a0e2c08a8130871f007462b8c53071e1b7214dc01d006231a42cb870f09762fec0db81b508c60a6c5d980a718b90a6e1ad834d003a0a6c1328bd7036e028c3c8838f113d118e00e826517ae00c463485a9132a163c3c8862306d23182132c01d036606dc0c38c5b18ba2bac5fd804907fa099443141dd83ba2f5a1bac1b103662bdc0a841dd844a3192018c1dd0c5600c20eec62b003a15f40d881b30aee0d7c1a681dd094e12ec5fd83750b7a2f5c23f846300a6028c4f8899500fe09045074463803a15f42bb8c2508fe118a2dec1dd003a0b2462d4375894e00740ee8c5b06ea1f6c2de82c917ad16f600e81dd18b612ec5fd83670c3916be0d981b5162e28ec06889d48ac70f5463244a7803a077462d84671849077600e84a703ba2f5a253c04d06aa0d7c25344bb803a2bac62e44a78b36004c3de447d873e193a231c1b70366))) (q (q (ReplayFast.packedGroup 6 0xf1a21bc62708b104ee0c782d9027510ce05287e30776021c16f820700ca00fc15c8848846f1cdc11b44078ada101a1e4c4ff07910eb6009859b041506d61d681b486670264199809a803b165c00e4427884e3834728845f1cc1109e2138e0b08ce393a213c46108ba381a1fac66107e9108e20783ec880f100455843f99c42389422e8e1c87eb0c7c24343f185c612421edc43304c61e1a1e9c01301c10f062b6857909550ece7a186370e7a21621d0c3dd00610dde3bb85d908da0e2a196c38504ce3d9c211832c818b0014148837681270314049825f03c50e6e2398782805b0fd4016433d8b121a3c202833c80e7282c3e6407180e2148c03940438b32188c239876f0c9e193426c8042872b16242c68652870f0fe41e541b58b260e6c1cc81b50b260d32058c59708e6188c1c380b107150e460658497023604221c7c1e90f250dde08483d30d05024e213809286eb16342c5802583ca072c0f1802503910dbe11d84250662079a1afc7b504d50d76314859d0b1d0bee2a5895082330bec08c435b8d020d5e406848e86ab136430a434d8a9a06921a2c59f0cf90cd6138866d10a90cb6053837709fa0f32134c2690cde1e52190c3d5044a17ba18bc0130b361d940e4826f03d21e5451b845b08f90bfe313845708aa13cc24a803085df140c1f183dd07c211b401882eb0aaa145a175c15702a20bfc550409381260c4a0efc03d1092193a012c1df004902fe12f80be85cf0a1440f42e38e422232170c58b0a0611642c5850305a3061c22b42cf8a02115a0d0c33703410b2637e82e70d5a20e212ac25501850aae2cb862310310a6e19a8518852b0edc7d142818e1e146213fc2d51db909b62a581a2822f10dc29881168343155c0d04265961e3daa126c525085200c205ac41d016900961968024849311b4018424787c60132121c53310dd090626c8229884600c2113c54f0c05086e1d08eb283df11542a2845682771e84399813a83d707ac6c982d31b0d07ae16c82d51af902d612780b483bb0b6412441bd8a5e0c347e241b78c4a19d20dac42103670ecc1c4401d8c4611cc00e41b1899612a200ec455003a1c1a012c01d0049069600e86e8830f00743a94161803a1d3a0a6c01d06b9051e00e87588257007428e4119803a0a02086c01d0e69041600e824c81c3007417740d7803a0b8a068c01d059d02be00e82ea814f00745904097803a1dd203ec01d045101e600e89fe80c3007431c405d803a2aba027c01d1551013600e8246808700740864035803a01e2018c01d00c100be00e805c805b0f741e5401f803a0e5c28e83ce803b00bc0d981b7030e00740d881b3005a137c0a880cd000a013c02183d1006a049401781b7036a013405780a715d22efc0188c110146225438887910d42088400f81e90689013601684df06d21fc401a871d0f4206c40d9801d005a137c0a982c3009e051c026801c809f00740168be509be1fc4026c3fd0b8d010e01684df003a19243f84035836600bc0db81870b8a2bba018c01d019a00c461c810f177d00b6021804d15ce00740d881b302a2033401682c3005e00c40db81b5012e029c03e80e313ea264c0278035030e2f4a03ecae7036206cc0db81b512f626f44da807d009e00bc0db81b3030e2bac5e740978366013401781b7030e2c02026c043009a32b4021804d01a2000c04b40d1803a04941b480ae812f200c021804d003a04940578f6500860134018801d024a02bc2448cf306d200bc61a846119da165c04b82a90232326204bc043009a00c400e8125015e1224679846119da187c017859708b6025c0d981b504de035c32a89b50a0e1d940c0876e812f00bc0db81b3030e010c026803101c60074092835506be2f9405783690e2a1e74116801d008601340d88ce9044a1724530850719f20b54656404d95d61204017858106be0d342d383fd072a06941d682410a1d011e2cd86b8808700740928043015e00bc0d981b7030e2c0436f4043808600bc0d981b7030e2bac577801d0ea2011a021c02f036606dc0c38aeb15de06d4053801d0ea200c436f8375008630445f48c390146043c4bd8507029a342c16a8976808f1b7c65840438dbe2efa01ac031021e03440698096803b00bc0d981b7030e010c01a857d003a15c407084b1006206c40d981b5025622dc46680e311c1010e02680e1005e06cc0db818717ca010c38e80e1008e2be2026c0e118f5011e01a80e119e60384082802f036606dc0c3804d006233842448ce1005e06cc0db818717ca011c36f87a109be00b416181478d2233a2099c501079d04c613787c0809b012c02641298c521142070c02f00260d541a680e10f8d0456166863081c300d400e857d0ae2045428080e0822b0d3401a85710b020d7c28c85a707fa180c7db802f003a1f7c0f7822681c312b41f8404784fe338201ac02f0b3600d43138046816300140944097977e268c5da4047805e166c3a2402f805e011c2c0857705920fa2043c00b080d01360228bda808f011c0db81b115be24b2023c04d07d616fc023404d8aee160401783e9009a00c40d8836906de333c5758751180e31e40bd83fd11e9013638a879d19aa011c26f802d05860a5411085c8808f013466781050fe2011c6038aeb012e0134667875118f22b9c2808ae50e3a337411787a10b55011e0268ccf0062) (ReplayFast.packedGroup 6 0x1406d80cb019a110c25884cd07160534217422980aa11c421c8229071106f6499893d0c5a24ea0a1c0af037a141c0c388890c92050c2a7836706d23b4c2b38054837b06f406d80d7037a165c15541bd8286153c310858f0cee06f4057856709510aae1b383690afd06f6310858f028614041558187029b140433b86e106ce120416780cb079e0e4c73c8edb1d6639341698242828718841b384090ae215d428080d7079a1adc36080db0196033422183cf07ca06f4217814d0726133c26881431c4e3b6c7598e4d0ca60a1c28e88bb1252034c46a4575865a15c620481690812140415586210d6e1b6436087bb07d21084215851706ce02bc3048ed71b2a389c73c864702b6089446742ab8556043405844098c420d9c1b48585015e15c47738ed31b360b342b385a90b4a3a9c254854508121b0435b80b307a20b0c3618de9044a3e047b8457186ce0da40578ed3065b165c008832c8acf0d9c1b48aad1da50e8619980c710fe0d2c433405587c20e82029c05500a2014c487405591b6015446745638a9a0f1a2aec95f01aa034c49280fb11d5155646486a71195051e281814689f313e41e7454b8ce62aca2a0c3e907950ec60e48a5507610f661ea83d88a7f17742ef8f068a7715242034533844a157a28ac4fb0a6511262248ab0895715d416c82d51ce5112614d85190c0e0d2c42643fd85aa172a1a9c84d0c7e0d4c03743d993fa076a1ebcddd04663a721dec52507d10ec67de822d04ba181a1d4c2330e11041606d8005005e0ef4082439d83ea07dc017439983ea07dc2cc8105070b09e4017435b8a820fb219ac4cb0e910c361c587a507110bd600581c883372b2c05984050a3e0ec404f819b0a110b8637183d6822b364408a869505ea1cfc3dc83670e3a0c340258d8305c202a46d342f5861a0bd4135430d8b3236b208ac0db0b16162416182d305aa360c6d886490a0e2c6c35f8155061a14ac08a83e885ef036c0c542f584e235b2035c5df050a0b5403542f3819a035a178c45f0ed10b6e2168454832701940c942b18a7212e41ad428b899a12aa11ac5991e8908c6024823305b5085e2ef86b283e3011438f41c18b2a3bba0d5c58b060105ae37781c102ce112433f409781b6025a0aec0db1ece099c1c282f109a6100c018414388de1254228413986d2145206dc59b01b5044e02580451b010446200803081d71cac3ca40db81b605ac2cc856281b7050c066816b0aaa159c2c082b10a7601240a185710a9610d40b5858b02f60b4c1b087010f661ee43d887b50ec21a8c39587330d3e1e741ce813909be06ac288815d05e6085c2e48231046a036c22d80d308a2120407540db84e20bdc3ca863701b61bfc2f3811302220ea414586f907b21c5c27581f10aba0e942dd42b18286032c15841438a76050c2b842f382d606e60578ed6828706e40a1816b055b02bc75241b98b4206e41b4816b055a0b1e05785bc855b0a0c2b382ad0b0106e60dc80af0aed06e62cc85a102d60ac42a580af1dae3b64325846104e20cd476e8edb058e09f408087c303720bcc3d842c788c2070417a84810d120b1c3fb42b182d602bc726414387320ff40a1822f056215dc0b5857105a6152c2b38581009216bc1b08ed70f6a1e7410b42b182d63b4c1b485670b0215c42cc8ed90a9609c429f41438ae205ac76981430b12079c13e82b10b62171476b85990bba3b6421286e10dde3b7416a866b0d8a1ed47c386ae8b8b16c41b78296828716241b4816b01be050c2bb45bd8bba3b5a1ccc5670b0216841b4887707310e761698754873305ac2c4839909020e741e784df0a961b442d7439982d6152c3fb83990b5f166476c41438ae2050c76b45a182d615fe0578ed28aef05ac72680c91cf1159e36a85770ace15fc2c2816b0b323b642d08ed30a96032c73c82d306c21ed43ce8f25045e1624202809f0342182a2bfc16b0a96166476c8e790afe3b5a2d0c16b1cf2152c1b48ed70b3215fc76c457782d63b5c2cc8ed9019a152c2bb8ed308c209c417b847d1db916060b5857d815e378a2bbc16b0daa3aca2b8c0af0acf05ac7594563815e3b622abc0af1d6515560578e788a9705ac0578e268a77165429d453f88c201244328f770f92200c36d87028a7705ac0578ed4828b05143dc43998b120e642c4839d079e01e41e5453389e600c2297c61b165103f619780fc896f12e41d242f785aa1b1417b44498c8611220efc00d03bd045e25b8116832317740c8452386d21b9a243c62b090d0fc629d83f08277012c09d436f8b520dba19ac4610669077602581dc8437086c6a1401f87fe007a264c3670991108e29c84228877003421d43218bba0c82177c0cd05dd04fe2b3813e868b187c1a242ab88e60aaa167c629059d1476193887c84cf004413342b780160ada170c0cd05c10936269824c838f16a40e3450f8d06153c33f4033886200cc3b544bb922223b404080851136095448544ad86ce1e12253c005036b16840da424b81460f5412542278a9a089a204c54d07950fee20483fa89231d74258448787f211842338eb488ff1bec40741178a16045a23ec4050b8d11ee059819488f30f1405944639c8e3abc2448ea687f70fec018445d883610742098b7288ab147c2a2803087e319841f883f4888b08943d542f785ee09aa21dc3b90c9e135c01c44398a02)) (q (ReplayFast.packedGroup 6 0x1634313862309061014060819f01a6013c55986010a32079c1a38349069608241d58792809f05c404e80b111c2233402788b701c63972069cd6b1c6a34ec6dd80a3028502c608080b101a62574353895a820336940ad8e8c813b02744b78e371c6a1a2c71840b18aaa231204ec55d1195020e45788a30b6622c203cc7c1153e0a82030c46d0712114a027c8e111d6196c4734011815e013c1b3809d010600441e880010b0a02c4030860d085617b40c88455108608bc05987231bc61f443698ea480c30d9c02780611dba01e4370808302020fdc7ed86030c123b6c2d4822f021a3a92080c04f06ce02c40308edd010611540598de3020216942d48edb1d4a08cc086c1771d6504060278367016211540598de306d23b4c0308edd00f21b842c286030c0a089c1f5822f006214b40ab8eb3029e054416a8179011902c6027801106ce133426781010c1a02c2080c04f01060d9c0308edd013a0f4400085850bda210c39181d30b9102c60a685d71da901e60278079015e0d9c1b48ed300c23b742a7850d010600441e88001016214642d28495094603447268d9503ca3a9412185171cf2063c3d087271e4e389a058c3670002161437a8edb1d660b541b68287050a39340e38ea480f30274041804f00c20d9c1b48919030225c403c896b085618fc057859d1dba3b4c3628ed90c46164203cc061010624640c08971013a013c1b38369015e3b7476986c51db2188c03c8e2700da23ac0c3895f08ae034c06d80cb11960614326407980c2020c48c818112e202740278367015e3b7436486c506d23b4c0088909078a01e422089591296257c20885b7097e0e8c35e8468813b013c1b381b8810702bc110804f002201841b383691dae3b4c041844b08820f142a282251b2a003c1ef81c905fe16242ca84488107013c1b383691da63b5c1108011044a365400781c90b16036c168404f87ba04341f1804f0c9e149426580310aa20dfc1c0834d02560044057810101620bbc24d849d06ee29540e48fbd0c7e03c404e814d1bd6395c0418e84820302bc327837f0702013c00880ef034e1e4a077c3691dca053431f81c8809f0f8c327837f0702004452a81c9039608b41ac825d0ba6175c2cf86450fa900460778101028e00441f0804e802300440a3816d099a14541e6416d82fe03ba0a3c3f7020303bc55680ef07960f7422a83ce817f17944894011815e0044077846b0782013c02e83ce80e309643bd40338e4e0f92008c369006601c475380611dda004407781e900263dac741816d045e066a038c01101de126425283ff00aa0f2a019c01101de004c0038101151500461b480af1bd2004403880331d4d01c61b48d9b1dce07a42c2822500e900ce07783d3006602bc1b480111b3637a477380611dda03bc42981f903ea352c05f82250146226c116830b068e0bf445985a9044e228436286a91dd20a0445a40338b3603ba008c0ef00220f8c03080071ed6036c1338033028e01c42b1414780220f8c3c783cc81df02bc1b383691da603bc72680cb00c23b5c0a38f551b2a08941b383691da6032c76e8e7905b2001c0dd802b1219051e1b380ef1c9a0da476980cb00c23b7476b80010b0a001c75982d5028e0db4112800f1b29051e1b380ef1c9a06c41b48ed30196001c0a384a31db6127476b806104fa079c14d81fb03ee003c0dd85831b2a089448c865d122906c61b383691da603bc7268497093a018476e8ed703d23a940d881d502da1e2473c879d06c6076c0688d9483630d9c1b48ed3092e08bc1198de3159602cc20282db013505b60d881d481df01841b380af1dba05b40778ea504870d9c759836707fa10146f1414b819a051a077c0ef0b5a05b41b38369015e3b4c24a862709360fdc0a780310a2a052c1e6416d81de0d9c1b480af1da6189c0308edd01be05b475285ad0a2e163c73c833d1bc61c2c0bd824304c300ac478424386ce074e16a8eb282db07a405783671dae018476e80ef06d23b4c24d849502da365428b8e790b4a0d9c2c2822505b201d40c78de30f3e02cc2458ac309be105c76c416d81a20f2a077c36701de02bc76d40ef80c20d9c07780af1db903be06f80af062a037c07780af095e098403085730af213342678fb70b3a170c0e980df06ce3a94144858f06ce3b5c31184831db20a64362892a82af0d9c1e6852b095600ac49f893d0d4e24da0a7c0db089903be1b38481015e03bc3708eb305aa090a077c367015e3b5c06f84af03d2018424084090a9a10141fb84b11bc615cc26780ef1d4a16a411a81fb09063b640a78ed481df02bc43a82890f1a1cbc077817902f639e41b180cd0a06051c0a8815707d218140b6832905b9102605783670a2e180c3048e790b5208bc752887503631e243ce85aa8287050c454414f8d8a1a2c4b6414d829a259c4a385b7120d05360a689030b6624120a6c5b90b6a25120a1c8b10c5a22ca041c17b11ea226404188ee80c302bc0a680610c52050c27a86b70a5605a20a1c0610c5205340a183010a0201861b483671da6166c03085690ae6053a030c36906ce3b4c2cd84090a8a01840b381b088130da41b38ed3029a050c1808625079e153456c804e87cb3c9c71743b5876a00c20a6c36706d2153c377814d1da606c4569864e87270da41b3864f1da50e2600280db07150536377854f01ae) (ReplayFast.packedGroup 6 0x2d403d895111ea060c0bd848e8163103c25b40ad8a3e13ec1f489cf019602e204ec2ab006702bc019405b8302121418387c080a322ac4a9808111ed00ce0048033079d010e02182d305b23b22021ce7505aa3a32019c0090066145c1f083e300a204cc1ee84fb0a2a11b407a800501b6113c065838903e6163c26c83b9074205c402d8043072a0256183848480b70c74060830901a6016c25d80910f26096411683510b520822048c87301130c0c116405187c60024019813307ba0f8428b805100b314541e7405182e2166c0098221153e011c3e0846d157a07cc327883707721bb4028848507550146183827900b2022402888e911be239c47285e70c5a3bd2044c8b3028622bc2f38ef480b300ac0f581bd1b4100ce1f183691dce366c112808907c60da46cd8ee700120f4400085851d7e01643d087990e4e20fc2f780330121016600083690b0a17242af82d51d06141c776403387ba0f8c1b48d9b011202542cb8ebf09be338c66f8ee707a200042c280331d06141c27f8eed00aa1b2416a86cd0d9612d410e87a10f321e7c393883f1e6a122c1e180590bda09ac10b861f083a093c14f831f05c23baa019c00106d21614019855e812b137c1b480a71c5e13f427f8eed1d06056c09d40919dd21b1477685c707ca3a0a044c009079d00ce01987a080b737cc6f68d611b9a37bc0ad86c511d1013e239862308a100262008008807311642298623067500261b380af007200441e283691da63acc21080091a8a013c06d80cb019a389c7268e7901123b6c02d82870252116c2928269006209c42378ed881130d9c1b48ed300c3189c3a2405b86ce3b7416b8d451c4e39340878edb050e21bc3d9876101d205ec0598de2809f02bc1b380391dae0da476983c508420044503843708b2114c76e8edb0c46149476c848300621b1426a896312da197c32d892b0a9625c2004c367015e00e400883c506d23b4c2108009000e02bc23c803906ce378c1b48ed301b6032c0668e4d1cf2067c0bd805b11e2013c1ae802a80b702bc1b38e7905a63aca027c0af00720d9c76a801108f20da476980cb019a067c7268de31cf205ec47b83c511f214c471384210012005476b8eb31996331c1f5800111e2013c466851102b6365406884b500b623ec308860f0d3a1a04394880d016e1234044814510dd016e426826306a5013e29683648013001400483bd08a500e605783c5084200441e883e307c2015402d80610122013c25a859b00262af404a83b90c9e03bc26b81ff0072030c21d409586d202547734091815e004421083c507c60f8402a804f06d2016c77384b507a2024455e809581660da46a58d9b07d637a406080a3012a22b445588b5116214dc192865b1f220b8c246409180aa00341dc8007002210841e280af07c60f8402a804f0139018602a83b700c21f8c26a859d040e1d3201cc091007101860088421078a02bc1f183e100aa013c1b48d9b1dce0fac1e88d4b00c205e404a80b31bd1025600080a3011208dc3a0406180aa0edc0088421078a02bc1f183e1009e027404a82eb00c102761f083e3071211d404e406186d2352c717810f01be366c741817102b6238446688b701ce047415988d480b702bc1f18369002210841e283e100aa013c6cd806100b602b472a8e2f05d63a0c0b8815b11c2233407180e7116e23541598f75023902b62fa80ad09b6041a056c36901be02547728d9b1c5e0bac741817102b6236447285b311ce1374083409586d2366c25a83670b620edc71782eb1d0605c40ad88e111c62364298848f1026195c1d383a3002a106420d88e5031a225a02dc0af06d2004421083c507c60f8402a804f0bea17ec02d8ee50b260edc2e784d50725016e23c819501be108405786010bf617d41b48011078a0f8c1f08055009e37a404a833700c2366c773805b0a32196405680b10b2e0a02058c3691dda338c66f8ee71dd2120c362896512c625a42c7860f06fe045c4ae40ad8cb20da47768ce319be3b9c334861f1dd2120c362896512c625b44b4860f0b66045c4a4824d12b9016e37083d100020da416686ef1dd23bac3458225015a163c35a8ebf02aa056402d87391e2e216c1b986630f4e3a9a056c383000d02561e280b3158d018605783e306d2004421083c507c201540278d9b19c63b9c1e8806108b6134c26a84d708ea38bc774809d1d7e09c40568e8302e22b1c0d080fd02b60ecc04a809101be235446c88e711a222dc44b86cf0636091400c812e815b004421083c5015e0f8c1f08055009e0f440308475013a032423d409d815e0da47748e2f09ae134c22d83c50022027409285651d7e02b4461851b11721cac07387b90f8502b61b480af0aca00141e2810f1a9600f401c80b302dd02761b48ee91c5e135c6cd8e8302e2056c45b88e111c6233407181351caa235c19a8ebf04e2234c439811880c3036c0028369009e3b9c25a83eb052a0e2c772839f0772090426d8d4b1c5e0da46cd809d024a056c0b8806111be238447188b70a1614c408784eb08fe123a04ec36706d2159408788c3118a230446385310a1613b440d871b0e4211a4345848c80c30da46cd8ce319be3a0c0b8815b11be238447188b70a160354298810f091e203475f868105ae183c056841f06bd013e030846d0772090426d83b708a604a422880cb019a)))) (q (q (q (ReplayFast.packedGroup 6 0xd9c1b480af1da6015c03d8d9b014a352c040c0a3159637a203fcb27086205fa03dc001015e0da47738001015e0da41b38ed30036002403d891f106e05fa03dc0af00020da477280090036247402b83671da617a42f2890b12460c2c47e87930ede16d40d3892080c7165c23a8f6680af00041b38369015e091c7694001815e00241b1800100120f2a000c0570002020202fc62703de0bfa02bc3eb00c6006c00483671dba39e42d5879b0e86015c72683431596378a02bc06306ce3b7400d8e790b561e7c24582d91dae0fdc00080cb00be137c28a8417092e0cfc76c400180ae00040098447000d015e000847108da002402b400180c60d9c76e81d306ce3b5c0318edd003600042c2821f0f421e7c399848b00be137c28184171cf23b642378e270a2a3d7c1748d9480af0f1c1fb811080a7002402980570bce17ac4a640578012253c2f4896880a7002448b80bf121d00ae02988a5112e015c44d401b80f60d9c0578009045e006c5658de3005616a44cb402b84663a9200dc00907960fdc1e6854706ce0da40578ed300c60d8c2558e791dba2b2c6f1802b04663a942d48093003601fc47881a3038e0c72040c0090edd01ee004804c80c700240b4405f80120f3202cc4f3079901461e583cd07ee1452019c5250491009e2c68395012a193200cc51f0a4a114a008c25f085a017c01380c680130064004809d0266145c019836700a20044255802b06ce23c448d8931010a15f2008c05100320024008809d0266145c019836700b200ac25580cb01be2b1c0318927065e09b422c858d0c15018e1b4893f126224d4330853907ea0b8c249405980a20044004809d0a2e2b1c099803306ce0da418e819f033a0cac2b48311068e0cbc2558927127e24dc49a866109e2121449e40518032002404d8019001210b404f807b00320024008809d0266145c019805101be016425a802b06ce0da42558931126a14e424788130e4a0fca028c367034200ac255891b127e24c449a83230a720fcc3a588911f220fd432c865b124e24ec19782b5052d00660048011013a04cc28b803306ce018c0578e791dba0064040842d10fe023c02f8eb305ae0144045893511e2039c00380cb1c99020600c8033001202740998367015e3b7428b8e79045e000475982d7013205e42d587a10e6616fc09e40518266145c015401b85b2228200cc0330012004404e8367015e145c73c80631bc602ac00c8429077e0f3c26d82fb003622640bd8e4d0196041a00dc0110012018c055803306ce02bc6f1809d0a2e00641e782fb00a239e40998edd1d660b5c21483bf09b602c4045836704fa03940858e4c8033018c055803306ce02bc6a28009002202740998edd0a2e39e46658cc706d202042b584fb008600ac4988937126a24bc450841309c6006c00c82b1120222f406f81208103018c055803306ce02bc6f18d450022002404e851712a2014404080d11b2a02b405184b9114502060418009013a145c4a88063015600cc1b380af1bc6351426e80a1016200644a0808111e502c645c8081117d02ae21683128107002404e851712a200cc1b380af1bc6018c04183130022002404e803306ce02bc6f1851712a2020c02c84b500c635140998edd1cf2014405080ab01623acc16b826081630d9c1b48183010205ec247894112ae204c32b83a30b6216cc12b8954814302bc1b38033001212d40088de300a2027428b8e7906d20282056c011001200cc1b380af1bc601440318d45013a145c73c83691b2a028c050c8a3114e226429c817b091e204c39284228107018c0198367015e35140088009013a145c73c8369081610ac21683df00a2365405188a3114e226404184b9074614e40bd83570fb9018e05780630852002404e81330a2e00cc1b38e791dba0284058856b09b60f3c75982d7011602b413e8de312a20e44726817b01ca22e2058c00900b20272050c36700660024008809d02663b7428b8e791d660b5c015893480c700540088009013a145c1b380b90142016425a806312a6250c20783a50fba1fb41f7835b00f6254447b40638022002404e80b9072e0d9c019805902663b7428b8e7900c617dc2f98eb305ae022c13e83911c9a0a1c3438eda811708bc000858506f1018e0088009072e0d9c01980b9014202740998edd0a2e39e404580628143027400484fb079d022e1b3822f06d202cc11e84df0a2a3a9425a85ab03ba1e6c3708f171fb6076476d828907e1018e0088009013a145c00a803306ce0e5c73c80b1016a028405c81331dba08bc00085851bc609540c980d100c63b5c1e784b509be02dc4aa88f50116244446e87470bce049c2ac40b786ce030429c8369128a23cc208835b02f6158205ac08f12a102c61b380d508ba02dc29c83ed0fde1fd438b81c30162251405a807b12a2034a06ac3671146229c060c40f0182108a069c36708ba02dc29c808107da23cc060c7ef0e2e12da05cc367006600440048397013a04cc76e85171cf2332c6638015081615b4215842d05d2365476b80b70172156c1f687f50386030425c8945114602d403d808112a223ca060c9611156030405a40b986ce02e44a183a50fba1fb41f780c180f6254402840b986ce14e409683ed0d92058c3f78717016225240b288d8816f0d9c1b489531282255445384b9074a1f743f2880d0386) (ReplayFast.packedGroup 6 0x3e401e8f170f72018400485df053e3bfa150c04504ba011400182f1037238e208cc11908ce10f214fc2851e7a08440ec429b8096049a14bcd5901a635ba01bc1c914aa03c401b4295857e177c2ee824d00c21bc478842918a0602ca086cebd1d72043475d40538506014a146c20903910a2607280d50d09086605a80b705aa086203acec11b1e377c03a8ec28503059c771426d809201146af426b80fa0722134c5dd01c9099e08b8df084cb015c6f742619dbe0dcc6f240f5850a044c37880f51b0100ae0ce802b0111066605f8f17034505d6130813b02ea0a142ee82131b3e03d46f6417599ea33c46f88d531b4606640ba426381aa03947224261816206740ee8df0843b15ac10e425f81ca06746e64195833a377a038c1cd0f2606540388154842f0b5410b41df840e0eec0ef41a185aa0682006c59b040e003203cc01300f100a6065802880d3032403442178bba085a0edc1db1f060c8202fc5a50de6101a028c6270b4a163c12f805f0af20f74028425f88da0dfc028425d83723bb212bc5df0bba399212ac3cf079614ec1ee844884a3177c3db41ab8dde18a40d58456849f1bbc21241bd8bbe1774770418d8bbe17746d8414788e214040de8147031909362ee85df1d2d05860258160849317742ef8f0e848b177478641ab8672149c0d540ad8bba111439b80ac8487177c2ee8ed084833bb40118edc82f705ec0118e26844f089c774423788b61322118c0db030d08ae2d482cc845309c43b6422780463b6200dc6050036181a0c3c5a9085d04862d481868177048454e406f817601ba0f1c66710b602820c7c697001103f611587fd031d0046008823d0b522a2c0598405013e05244ec80fc82d3012c0b441b38bbe046a0b7cd8d008a05ba0d8c5f11ebd00460088006832f366c022813d1dcd06460d885d2802316a4202823d00222b2a04dc4f90a81004604d801103c506160658226828b035c0a2803482fb117c0be410988c2146a062c0450321007e00f80db1ee9007e1d787e7005a007a051c3e70365010602080a280d301a40cb402989460a440c280c5005204220cbc503032e0bac1b140698a0601a2062c62709460312034c06906c5089e25184368147028c16580be82531774094421f88ea11dc053821d87f613f41e74217808a1a4a107c4e91ebd04a602281288417011409641ff819a140c1cd41fb88c218d20fac403079104b609681da83e718343044191850e1d8a03ac3d5046608941ec81910b6e01d20f8c23302e507be06a8e5283d7117c41740f581ea277c08041a1850606820eec73f0bc5075e2b780b0817b0fa405e833283a7088418b41d183fe0bd20e3c4670959070e2ef803d026106f601a8a068373177c00441b186aa1742041c5df010506861b682210db9022604489df010903a66e082711c01034606881a101d1069e0e587bf0399068e0a78879034309bc1c7419f8b32067607181998f9e045a0cac1cb058a07320bec17d014904c63dc87a105aa08741358221026101e62cd8078831b11b411441838632060a0bbc36b02ed009e2c48026829b18940a6405b8a56016a02cc3e100b1061e06d8fbe830b16b429041838a6a0b22062c5ad018906063bc8731017105fe0b38daa82f738bc1518e2882ef0fe4243845f1d9905c60b38e5c82df04f475c4169825a157a039c1671aa5015e024807306e500d63148501000a036c0b483cf00ae0f842288035071501a67b5806904c905b62ee811a82d7177405841658cf602da0b1c0c91ee905860228d5a82530894094415d880a130a0abc5dd044a038a0a8c1671c59053e1428100829b16940b5405787ba14942808056828f153c180414587c60e1c0ae41438bba353a09ec5dd001104ee2ee8ee6826b10bc06d80d68267169c742412f8b52169c737412d807a1e82041c2d5025a020a04cc287013104b623280fe8257165c387412981621c8c2e44127807a1782006c3bb0019048679780ac80e700f43c64001800201ca08dc00103e10466000840c822f0004118411180020eb2086c0010981042e00086e4820f0004262410180021f2207fc0011e4103e6000828c81eb000418240ef80021aaa074c0010551039e00082ec81cb00042e040e3800203fa06ac0010415034e000849e81a3000431d40c780022192060c0010cc902fe00087108173000438640b780021c5205ac0011eed02c6000837a815b00043ff40ab80023c7a052c0010b0d0286000883080070004001409d80023ce204cc0011e6d02560008f4e812707b4044403d80021c72006c00d007a046c186408f8002083a045c001050a1f2438e826f0f1a150c546408980021052040c69901020d12042c00103a1020e000867881031a0c1988205052501fe00684fd09ee03e41dc83b480f70f3458d84e080af18a41f4847308da058418040538e26075a015c2851bcd00860cc809e8037154c2a540098e3e000603d802b04a20004057836900ae366c1b38ed3003600247738fbd0112076c0bf859b0f261e6c1cf81e90d423c5c0ea8ea71536352c040802080570004057836900ae366c03f802b0f760004057836900f6002477380530bf20f2a015c009005501fe004807b00ae2b041e5407b800202bc1b480571b36006c03d890b044a3b9a03dc00106ce0da40578ed3001201ec052801b00ae01fc44e80090002)) (q (ReplayFast.packedGroup 6 0x3a2a02fc08f03323dac0b8401d81c603bc2ef801d009601146c3401d8bba177c00180170016066400e8e970bbe014c0388e030e1e03a200ec5dd0bbe002c788801d00bd03be0718113002e038c00581b901ca3a3202fc0b300be01843c740e38006005c071808f02c6095a071c009008a000c00b816301bb023c6b94053822e277c0384003815e014c0018d951c4e059c76d80571bc611f40598e7909be0b4c0d8882480e30b4c14d4003802e002c001808f1ae6001c59a80231b35000e0298017000601c42ee800b008a059c2e682f31bda03d408b8e8b03d20b4c422812680e3002c7e88b3504c5000e00b8053000601c2068c0230ac901c6022803d0f1a02d479a800b011e01c41698009053e08440ec81d504fa07a40e5814d05f2001a038c045016a3cd479e8070813f059c6f840718016001c0b380231dd5000e00b82df04de0114001814f02d6007477b405380e2014c00b800b1b4a3f4408981b880e3014c00b800b011e06cc59a8e5e80a7005c005805300e236642ef82d503e205cc6af822f0152012c00380b3080a35fc0a4809e80e3014c00b800b01a2366a029c07101b9007600e805281bb01140dc8edc80e3005c005807101a3008c00340a98bbe086204ec1270f02075a049c18b002d01c6022825c80a7021c04882de803b002c10380870d322954297822c802f02bc00b8d43002e02a400e859b1a5e05b46a3401d803a005c054805300e202bc6984071815e011406880711a7e03bc03940718026049402ccd3d1ed634fa029c0af1a8901060ff80cd00b1007605480170082014c00980711a5234d42ef82d503e2349c04981a11a56032c00e809d1a65024e02582911a5901c6022807101f23c5c0d180611aad01c602281c280a7005c05480af1a62010402280d1008a004c69d8d551a9634f42ef82d502621ccc7b5820f1a7d01066978d49008a177c16a81d7044a351a01ac035003a037200bc0af002e02a42cd8041008a3652020c5bd0011005e05781330082014c0548017002601c404980dd8c5200d40a382ce81a701146b040938026059c0ba407980920582038c0a90082014c00b801300e2012c022816700f20a14109808880f3004c6c28daf1ed617740888d7680e301c40b38013007a024c3c68f6b0346385c1348e3e80e3004c0a2800301a200f4401878d0f72068c038836102ce02cc23e84df0da23a3a038c0711ed601e437581670489024e01e80d10f1a068c0b38e0e80f3059c74c407182ce399a00bc09304da005c038807904e2389a00bc2f30b8e3b641f580171ad20aa46dc4017807a1e3413881270586005c0b382608127024c23e8e1101de0542049c47d00e209c403c804b008a35fa03cc127029e0b4c0b38e7e80e339f40778280802f09c40a780bf0e8602e43ab813908c2137c28d80dd02b2054c0bc80710466005c08b4071836e379a02cc0590026140c038809101f601e40aa40538126014c0228d8e80a7014c049c0410252024c022804b002606340698d8702220612069c04d07a20114009818d0096012416a8173041a034c14b809d1ac9034e009818d05aa05cc11784050166137c05580d5020e1b5c09586e103e617b2049c1290082004c01e80d10f7200242ef85dd0492095c72083611ed60932020c0af012601040698049008a1a5c23e8d5c81a7010406940938082090c08d8d8e80a7090c004404181c6014c0208049008a044c31080130b8e367c2ee8169050a024c07b861282d31774310817f0506024c0b4417f8e1e3dac6bb40418026073c0458041027a18840bf82d3024e09bc3e0879310e209641a880f7041105fe3878e948083004c01e878d011604f42e383eb0c4205fc11983a9008203dc6d4417f82ce11f46fe416981ee05fa095cd831ed635d208acf6b1cc5014e071812b0bba004c0ce8115008a17746d281131ac20b547b58d730506014c04981e9080a36742ce83b0822b004c068803d011604c4375870f022904ae6cf8045002605a404585df02563c420b4c01301a200f409886eb1cca3dac74b40e3838202a40b785bd1dae3654112816901c639e423e8de2838302a40948eb2835b167411a412981523b5c6ca827f025106167b58d78822b39a47b58e9a815302a42cc8115015e34c469d8d51038e353a08ac0af015216542cc8185022a177405287d91ad636843cb8d9c830b166402289db000617743ed81c11c661e5c77a40e7800a035a054c0a903da06b405480af1a76039c6a5807300ae12cc69b40e785e634fc0738d3d030a03bc6a941ed815e350a0d6c0a9015e35540d98d30830b14040c240a9815202bc099cd8f008a034e001816b1d8502a605780d3026606b46cd80a90092044c23e8d60835b14041798d8101ce03bc6b981851b4504ce0698045026602a601e87b90f1a059c0548009053e38dc2508ef08153059c00188030af6139c7b284df016602a41328efa8267011401e878d02ce0a8428082f3085e0d74059813303da0b9c1334133808a02e43ab81ad0266190471842a182ce1ee43c68e2f1dd60a1417387c3035b059c0d682f306ba3a140778ef0835b3b942bd8ee881a70a8406980af1b1d034e0578da51ad6034c6b082d50bbe02cc56584df07a202ec08c8d9d1b42167438782351b46366c0d68f3c85430a8405782ab83663b22154c23300810a8605780450542) (ReplayFast.packedGroup 6 0xae00185a70b5200ac1238d8b008a04f4755402b800600ac2d385a91d4a00bc097802d0b4e16a47588e1b0b4e16a4752845f0b4e16a4752864907a2009c417402d8b4e16a42ef802d09be0f341e881eb1c3500be2d385a90b123aac2ee816b0e461cfc74f85331b16003c14e402d906a2c12015c5a90b4e3a9a013c5dd1d550086724824702da35c200ec0af1c8d005e03080db00a1000e0578027003a000c2bd80f6800700ac0108017000637a43968dba8007019c0014017804e00742bd8017005e008403a8edb1dba01ac6f14021803a009c2bd802b003a000c013807f0b3a101411f8021005900be001802f048e177475c402f8006003c00e85990056065400e8003004e01fc1a3800f0b323acc75f832d1ece018c0518477005e3b2422d8031044203f40fa8e74805f0f8c7b38063014611dc03b83fb014e0f24294402b8082009e00b802f004e00ac01a85dd1bf6015c7844035803a00ac01780170006003c029402b815e009c0178017005617746f680490c660074001800f011500ae00e802b004e00bc001800f0b3202c40ce81dd013d00ae07b802b002e009c0178003001e00742cc80d501ca067407782d5012a37c2015c0f70056009c00b8035005e000c007801d0b32067404482851bf236fc0be8d388057000c0158247037900ae00b8027005e000c007801d0b32091c0154035804e000c00e802f001e1664027829504bd009e0578035000600740e78059080a009c23e803f00ca177471d84bd1e0101960178003001e00742cc80e51d09016601a80590bba177c7854059805e00d400b8003001e0074029c59901aa028405880e51e2e1cfc4208052807f000c1238ed4806b02bc001800f005e019400b801d0b32091c2028acb07a200fc03786a508fa01c404780590bba00d414280d6806b00d425e8f0480e316f401780170006003c00e8599016203940ee8e7e80df00bc0328acb07a2101400e8003001e1664038808f00b201bc25e853e80b302ec072805880e300bc0328003048e06f4038822f033600bc001800f003a166406a8e4c805f01d40178eb7054601f2033c00f00cd01f60178ec080cb000c00e81cf004f03d4013804f02b900be057802f00060074007859901f60652017c003003a00bc01fc03f080a037201fc00f007e166403e82e5012500be03a821b01f62b2c1e8802f08fa00240258e74805f090c05287d906e23aca013c0f50c46003c2cc82e901661014565858f009e140427d84f30a2a11bc013869b034e09e40178333069601941464075848e000a038c01d0006003c2cc817309560b547b581ee802f00742cc870e8007000c00b8e2302da359a027c14b0469005e00180af002d00ce73b80231ce5005e01980171b1e3afc76180c31d65005e00e859900e2005c02f8d8f1d86055c6ef4033806601060d6801c8067007400b803300160104179804f017a1a5c76185dd00e902f60e78eb91b1a0f5c10540418486005c0058040809f02cc2028b35159613ec27980bc8067002c01f86230b322074239801f0066016c27d864d009e126c30b40eb808a02a206bc213011501fe00782050b3201f407481cd04020e12033c19f0039014e08a8e90807f080c13b400d840e0b7c1dd800d05760ae42eb85d507b600fa019c3dd0066014a01ac34f1c81007e2cd8034803b007c078801d003f007c033800300fe035c2ee80af1c65035e0078f5500460a2203fc0670006007c03f85dd048e38aa03fc00f01aa039412380ea80cf007c0578e1e803f007c001806700fe177404780f701ae3d541518023027503e62ee813b1dea0d046f640d7815e035c0658e5881ef02bc128407f801e039404782a301a2001a033c01f0006091c1638067003e000c123800f01aa0674072807f015e378c05984df160a1fe47b5842680cf007c0018067086a007c001800f048e06f403fc0d501ca1b1c003401f803e01fc07b8177001e02bc07c80fb8bba3b0a07cc19d105e0f4456582a51bc103de03f80f700cf0b042808067085d03de057807f001e007c1218ec51d9204641e8819d1596377a03fc01f00fe05dc0578d8f095a3b0a03fc01f015e363c7618ec5044a0f54233868d023239d41798ec8808300247e88696803f010400f800f00fe3ae475d8eb50bba057c0ce84df1bba13bc759407f848e007e020816f002e007c038800b1d863afc2ee807f03290106020800f048e3ae42ee819d1bba02cc26f85030a0212ac0864041815e3acc00b800b006a0104121818e81eb032c7aa40f181b63d52077cdd303123712075ce071ed6384203fc0b309be14f403f40e9801e09aa006c00d03bd038e1e0828b0349030e22f84ac805b02cc5658405047e147c30586f70a11007e005859b005a0ebc00f87e7061a10ec26b825b0185037611f8f2a817f02d405f81d70db61a840e9406f8bbe1eb2017c00f00fa01bc0174093805e01f40e8408781d6215a038c0031b1e000c155405f859a002c09b804d043e0f8410e8053871a0e2c1dc80548007000c00ec0db0125000e05780170016000c00e805f0bba023c0388e871c660b4c02980dd02ce1dcc31987b5104901c60b18e5880bf0074001801700be002c08980708077002c103808707762954078803a81bb367c6f684c71ebd017e00e8003002e058c02f804501b9017e005805e80e300f40cc86eb02ce))) (q (q (ReplayFast.packedGroup 6 0x3146a64015800600ec06d8015004a009c75882d5006e3abc015870f013900ae001801f00463a9401d8247009a00bc6c540278006007c01180251d4a00ec21a802101b6059c0318032804b007c21a802b0076008406d82b7004e00d40128d5500e608ac0428d50804b007c21a802b004a003400a803510a6009c01d802101b60014020803d09120a1c03a8079012600dc03b807f00b21b5c153845b0e5e20041c681a9087e0f440fe81828083010401380db02ce1c3c77e4041803e10d40158025001a005401a8853004e00ec01080db010a00f40b38041048e3692020c0210076007c02280b90eae38e413884610f2900f6010801f086a00ac01281f701b60adc11c80df1dfe06bc020837d020a027c1178da3009204b201ac0270076007c011802101b63b740b381211db6021476c4027803e10d400a803b01b6001416a8037004e00f4075803502f6091c6b5403d803e10d401580db056e00ec0118d45048e0134698802f87a201c2013c0db00760014075801f086a008c013803d044e3b6c0178d94807b091c01e402f851e00ba01ec0db1b421c3c6d14027803e10d4015802503ee036c15b823900462a2c0f3823b020a0e746ca80271b4100de01d808f004100d601d801f004209c4230808703f500ce04e80851d5d005600f803b0046036c0028ed7002a3be407582471b3d005600f80231dae000c755803b0042036c0b3822b1dee021477a400d802a003406d8222802b00840018055002a001402f81b51a82386c087801f007610d406f80db0532118c75784af050e273401a811c802b017c01080df01b600da006c00500be06d40018055003e10d400a8033001a3502019c0550006001402f81b51c3601540018015013a01bc002805f036a00ec00f8021021e0424395885703f63aaa00ac00500be06d400180550076007c21a802101be020400a8205007a386c08780330532118c0358eae80670084087801f086a037c02f8005040a033c0da805501b60144019848101c611ac1e0805d0aa209f414980ed064e1d7c0a987310eae01b418b40818042000c02a800500be06d406f820503be3502037c055000a017c0da80031d61017e0018055003e008c156403b803e008c01d855680b701846c4403b815e091c099401f8006007a012c0db000a009201bc4330075007e01b80cd015e036c02d8e1f1d3e39d402582310086007c6a180ab143d007e01080df002a025400f82211d6600140708ec10042036c50f81c91a8607a40c0405b80b602c400280cd015e036c2d4842f0086026402480111b99016e06680af01b600140448e6e806f00dc05780031d4d014630f802101be00142cf8080806f00fc01b80af008a091c6cd4037815e008406f803700de031c0208de8806f02bc75f80db015e00140b38241015201240088de8804f00143e280e101b61c3c30b80268067167c253802101be036c002861f0d32143c0718682804300840658003006e03240198e7101623a8201ecb2f0246136c1c44037806600840648003006e008c7368247014500de05880030066008406580a11d460324735804b1c32091c6c4804d044a056c1e8816480670084019805b01923a1c02d803301623b0a019c0210192016c0288113006600dc008804d07a2017c06d8005012200f46ef8dbb01163582048c0db000a350c69d8d310117022c0ad8225100900f606d8005007a02dc04586bb088a363a02fc033004201341e8801100b6014401b80c91b0234fc05684e480b7014401080c902060084064800880a3091c019403781b600140fc8a1f153600dc7de80f303c100ce010805b0192032c028803280b7016c15180b101a1016e0588021019201bc06380111b9501062d4823d00620df2010c021015e3962013c04d004e16a4115827900b609543288401014d008602080b300060082020c0b3012e02bc06d8011027e01341e88d3d1ae602b46e1402d812e036c0208a1f0122013406d800500be00b2038c6c5044a085c7c18070816702bc726805100460a8c2b240b1800a036c04440a3814600fa055c2210129029602580491cde0a446eb40a3808a35ea050cea100463a72000cec51d8e0004760401f9a86007c725402d943e07e43e2802c80db056403689ab01b102760578eac809f0334282804e803f007c05f4099803e027204ac01f03ad024e00f81e2811f007c04c4001803e0002046c01f01fd022e00f86ea8113007c0724085803e148a03fc01f010901f600f808c80f3007c0604077803e09d203ac01f015501c600f85ee80df007c058400d8b360032035c4af1f61019e024803e80cb16643d44009803e0022031c02b05990186022803e80af117c02b4059803e029202bc01f0549015600280e080a702bc6eb4051809600fa004c0790011013e0d58060808307e410a403f803e002201ac2b9057a072a013c5790ada0154026401f8bba02bc76180af003e04ec2ee80f700063aac2d480110eb63bd46f680271dae166c56683d30c66031c7778859045238ca013c0af003e177407b80031d5616a4008875b01f1007e2ee80af01ee000c75580111bda01242d48027006a007c21785010c523bbc2de80db046e115a01ac5a30269007e0738247003d00c611d883b06dd00be00785990f8a0e640744027800602bc0a180270b520bdc15b402d8326047a013c0af004d) (ReplayFast.packedGroup 4 0x4c03d8001006216a400f81e5073a06ec1e68b1b07d214b418782c303ee15cc05783cf08020064002817907d6079c1178011007e01f4069401f8022004c007801b16360f341f4801913ba007c004401b801e00442818008800316a400081e5037e001a000c001038a001a000c029055e09ec18185a9030e0adc3d4800107a6011c4298253003500063d485a9056e061c00080e106ea094c212854b0a1a15240104001805216a415b82af04fa09bc057800f158a06fc117823d0002064430c85f9005604046a18d8f1d66008c1258ec2805702bc04d8112800300a4057807f1d8a387c7598467000100a63118064804f00a459a4025807e0124022804b00a600340348d7a803b009c00880af00c200346b080af00c200340248027003a0bcc0a580831b4900760578061001a36041698049003a009c05a808d02163cd41178da30b52189c139824f015e010c0124027800602bc052803e803b02bc001801d0022019c6e1402582820232011c0af1bbd001600284908043001401c4019800a006200fc00505d500560098006801b00147aa4007800e0016057800d002a0084779801f00463b5401d80db000a03ac1238d9c8043003400180151d52036c0028021159a144a010c00d002a008406f801f00463b540018ea91c6200ec123802d1b3a)) (q (ReplayFast.packedGroup 2 0xa000c001001a065a001c00d00c235aa000c003000a00740008024800b003402d8001801a004400280010052013c00440058002005c0008027003a02bc7618ec900523b143628d8f0b5200147598997045e076a002c0af1d92363c6a18ec51d86008c75983d50d8a111439d83208003001c00d800b001e) (ReplayFast.packedGroup 0 0xaf002a00fc0228001001a3652000c00100ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29013 : (runProg 6 (evenMask 217) (s29013,get4 s29013 0) p29013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 44] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h57 h67 h69 h74 h82 h85 h89 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s29013 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3704,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z1028 82),Z5077,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u119 (R u101 Z2017 101) 119),Z6112,(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,⟨(R u119 Z2833 119),Z7171,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z309,Z3877,Z309,Z309⟩,⟨Z1371,Z5264,Z1371,Z1371⟩,⟨Z2189,Z6324,Z2189,Z2189⟩,⟨Z3048,Z7452,Z3048,Z3048⟩⟩,⟨⟨Z554,Z4271,Z554,Z554⟩,⟨(R u96 Z1549 96),Z5574,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u101 Z2338 101),(R Z6634 u118 118),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7818 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z738,Z4753,Z738,Z738⟩,⟨Z1756,Z5810,Z1756,Z1756⟩,⟨(R u112 Z2485 112),(R Z6937 u35 35),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3758,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1095,Z5127,Z1095,Z1095⟩,⟨(R u112 Z2058 112),Z6162,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2924 113),(R (R Z7241 u74 74) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z353,Z4007,Z353,Z353⟩,⟨(R u32 Z1419 32),Z5330,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,(R Z6432 u118 118),Z2230,Z2230⟩,⟨Z3103,(R Z7581 u89 89),Z3103,Z3103⟩⟩,⟨⟨Z616,Z4411,Z616,Z616⟩,⟨(R u32 Z1580 32),Z5657,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z6704,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3327⟩,⟨⟨Z773,Z4854,Z773,Z773⟩,⟨Z1834,Z5871,Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R Z7006 u35 35),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3813,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u85 85),Z5167,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2110,(R (R Z6214 u74 74) u118 118),Z2110,Z2110⟩,⟨Z2985,(R (R Z7286 u74 74) u118 118),Z2985,Z2985⟩⟩,⟨⟨Z401,Z4095,Z401,Z401⟩,⟨(R u96 Z1458 96),Z5389,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),(R Z6528 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3157 u117 117),(R (R Z7699 u35 35) u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z647,Z4559,Z647,Z647⟩,⟨(R u32 Z1633 32),Z5707,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),(R Z6809 u35 35),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3382⟩,⟨⟨(R u82 Z926 82),Z4955,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1869,Z6004,Z1869,Z1869⟩,⟨Z2664,(R Z7052 u74 74),Z2664,Z2664⟩,Z3572⟩⟩,⟨⟨⟨Z287,Z3858,Z287,Z287⟩,⟨(R u96 Z1245 96),Z5217,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2146,Z6266,Z2146,Z2146⟩,⟨Z3018,Z7380,Z3018,Z3018⟩⟩,⟨⟨Z518,Z4167,Z518,Z518⟩,⟨(R Z1516 u85 85),Z5498,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2302,(R Z6574 u35 35),Z2302,Z2302⟩,⟨Z3211,(R Z7762 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z679,Z4679,Z679,Z679⟩,⟨(R u96 Z1656 96),Z5745,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R Z6892 u35 35),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3424⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5057,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u101 Z1955 101),(R Z6058 u89 89),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2736,(R Z7121 u89 89),Z2736,Z2736⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1040,Z5097,Z1040,Z1040⟩,⟨(R u119 Z2023 119),Z6132,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R Z7179 u35 35) u74 74),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R Z322 u3 3),Z3881,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1380,Z5272,Z1380,Z1380⟩,⟨Z2205,Z6338,Z2205,Z2205⟩,⟨Z3052,(R Z7458 u35 35),Z3052,Z3052⟩⟩,⟨⟨(R Z562 u67 67),Z4311,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1559 96),Z5585,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,Z6648,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7835 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z742,Z4763,Z742,Z742⟩,⟨(R Z1761 u97 97),Z5834,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2506 113),(R Z6960 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩⟩,⟨⟨⟨Z181,Z3762,Z181,Z181⟩,⟨(R u82 Z1133 82),Z5140,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u112 Z2067 112),(R Z6174 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),(R Z7250 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z359,Z4023,Z359,Z359⟩,⟨(R u32 Z1430 32),Z5352,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2236,Z6448,Z2236,Z2236⟩,⟨Z3109,(R Z7599 u35 35),Z3109,Z3109⟩⟩,⟨⟨Z622,Z4487,Z622,Z622⟩,⟨(R u96 Z1600 96),Z5662,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),(R Z6714 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4900,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1843 u35 35),(R Z5934 u118 118),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7022 u118 118),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3531⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3828,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1216 32),Z5182,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2119,(R Z6226 u74 74),Z2119,Z2119⟩,⟨Z2990,(R Z7327 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1476,Z5413,Z1476,Z1476⟩,⟨(R u48 Z2261 48),(R Z6534 u35 35),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3166,(R (R Z7704 u35 35) u89 89),Z3166,Z3166⟩⟩,⟨⟨Z657,Z4583,Z657,Z657⟩,⟨(R u96 Z1644 96),Z5714,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z6847,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3388⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4988,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6020,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2672,(R Z7071 u89 89),Z2672,Z2672⟩,Z3615⟩⟩,⟨⟨⟨Z291,Z3862,Z291,Z291⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5236,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2157,Z6282,Z2157,Z2157⟩,⟨Z3026,Z7397,Z3026,Z3026⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4183,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5507,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,(R (R Z6582 u35 35) u118 118),Z2314,Z2314⟩,⟨Z3234,(R Z7779 u35 35),Z3234,Z3234⟩⟩,⟨⟨Z695,Z4715,Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5751,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2472 112),(R Z6907 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3434⟩,⟨⟨Z989,Z5062,Z989,Z989⟩,⟨(R Z1976 u118 118),Z6074,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2750,(R Z7138 u35 35),Z2750,Z2750⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1057 21),Z5110,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u48 Z2038 48),Z6142,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2853,(R Z7192 u74 74),Z2853,Z2853⟩⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,⟨Z1406,Z5293,Z1406,Z1406⟩,⟨Z2212,Z6348,Z2212,Z2212⟩,⟨Z3073,Z7477,Z3073,Z3073⟩⟩,⟨⟨Z568,Z4339,Z568,Z568⟩,⟨Z1572,Z5601,Z1572,Z1572⟩,⟨(R u48 Z2352 48),Z6668,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,(R Z7848 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z747,Z4775,Z747,Z747⟩,⟨Z1797,Z5852,Z1797,Z1797⟩,⟨(R u113 Z2550 113),(R (R Z6987 u89 89) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3510⟩⟩,⟨⟨⟨Z185,Z3767,Z185,Z185⟩,⟨(R u21 Z1151 21),Z5144,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2074 112),(R Z6194 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,(R (R Z7259 u35 35) u74 74),Z2962,Z2962⟩⟩,⟨⟨Z375,Z4039,Z375,Z375⟩,⟨(R u96 Z1444 96),Z5362,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,(R Z6506 u89 89),Z2240,Z2240⟩,⟨(R Z3130 u57 57),(R Z7604 u35 35),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z632,Z4523,Z632,Z632⟩,⟨(R u96 Z1605 96),Z5679,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R Z6722 u35 35),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3351⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4910,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1854,(R Z5964 u74 74),Z1854,Z1854⟩,⟨Z2628,(R Z7030 u118 118),Z2628,Z2628⟩,Z3553⟩⟩,⟨⟨⟨Z261,Z3832,Z261,Z261⟩,⟨(R u96 Z1229 96),Z5186,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2130 u97 97),Z6234,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2995,Z7359,Z2995,Z2995⟩⟩,⟨⟨Z471,Z4135,Z471,Z471⟩,⟨Z1482,Z5417,Z1482,Z1482⟩,⟨(R u112 Z2275 112),Z6546,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3180,(R (R Z7726 u89 89) u118 118),Z3180,Z3180⟩⟩,⟨⟨(R Z666 u69 69),Z4619,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1648 96),Z5720,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R Z6853 u35 35),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3395⟩,⟨⟨Z941,Z5005,Z941,Z941⟩,⟨Z1924,Z6032,Z1924,Z1924⟩,⟨Z2676,Z7079,Z2676,Z2676⟩,Z3619⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3868,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1317,Z5253,Z1317,Z1317⟩,⟨Z2167,Z6290,Z2167,Z2167⟩,⟨Z3037,Z7416,Z3037,Z3037⟩⟩,⟨⟨Z539,Z4211,Z539,Z539⟩,⟨(R u32 Z1531 32),Z5529,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2320 u37 37),(R Z6593 u35 35),(R Z2320 u37 37),(R Z2320 u37 37)⟩,⟨(R u119 Z3252 119),(R Z7785 u35 35),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z719 u74 74),Z4731,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5760,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2476 112),Z6919,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3443⟩,⟨⟨(R Z1010 u18 18),Z5066,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6090,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u119 Z2818 119),(R Z7143 u35 35),(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨Z159,Z3735,Z159,Z159⟩,⟨(R u21 (R Z1064 u17 17) 21),Z5120,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u48 Z2047 48),(R Z6150 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2872 119),(R (R Z7216 u74 74) u89 89),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3983,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1410 u89 89),Z5305,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2224,(R Z6414 u35 35),Z2224,Z2224⟩,⟨Z3080,Z7486,Z3080,Z3080⟩⟩,⟨⟨Z591,Z4367,Z591,Z591⟩,⟨(R u32 Z1576 32),Z5624,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),(R Z6682 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3323⟩,⟨⟨Z764,Z4831,Z764,Z764⟩,⟨(R (R Z1814 u67 67) u97 97),Z5865,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 (R u82 Z2557 82) 113),Z7000,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3517⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3774,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u119 Z1181 119),Z5152,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2105 u9 9),(R Z6206 u74 74),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2978,(R (R Z7264 u35 35) u74 74),Z2978,Z2978⟩⟩,⟨⟨Z380,Z4055,Z380,Z380⟩,⟨(R u96 Z1451 96),Z5370,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),(R (R Z6514 u89 89) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3153 u117 117),(R (R Z7692 u89 89) u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z639 u9 9),Z4539,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1627 32),Z5701,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2406 48),Z6746,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3373⟩,⟨⟨(R u82 Z920 82),Z4926,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1859,Z5990,Z1859,Z1859⟩,⟨Z2648,(R Z7043 u74 74),Z2648,Z2648⟩,Z3560⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3849,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1238 96),Z5197,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2135 u97 97),(R Z6252 u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2999,(R (R Z7365 u35 35) u118 118),Z2999,Z2999⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4151,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u21 Z1486 21),Z5462,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2285 112),Z6558,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3190,(R Z7738 u35 35),Z3190,Z3190⟩⟩,⟨⟨Z671,Z4647,Z671,Z671⟩,⟨(R u96 Z1652 96),Z5735,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),(R Z6884 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3417⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5046,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1948 u37 37),Z6040,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2680,(R Z7102 u118 118),Z2680,Z2680⟩,Z3639⟩⟩,⟨⟨⟨Z299,Z3873,Z299,Z299⟩,⟨(R u82 Z1351 82),Z5260,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2183,Z6310,Z2183,Z2183⟩,⟨Z3044,(R Z7444 u35 35),Z3044,Z3044⟩⟩,⟨⟨Z545,Z4235,Z545,Z545⟩,⟨(R u32 Z1535 32),Z5540,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u101 Z2330 101),(R Z6598 u35 35),(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3260,(R (R Z7790 u35 35) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z724,Z4744,Z724,Z724⟩,⟨Z1750,Z5785,Z1750,Z1750⟩,⟨(R u112 Z2481 112),Z6931,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3451⟩,⟨⟨(R u82 Z1018 82),Z5070,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z2007 101),(R Z6104 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u119 Z2823 119),Z7156,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3706,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u82 Z1029 82),Z5083,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z2018 101),(R Z6126 u89 89),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7172,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z310,Z3878,Z310,Z310⟩,⟨Z1374,Z5265,Z1374,Z1374⟩,⟨Z2193,Z6328,Z2193,Z2193⟩,⟨Z3049,(R Z7454 u35 35),Z3049,Z3049⟩⟩,⟨⟨Z557,Z4275,Z557,Z557⟩,⟨(R u96 Z1556 96),Z5576,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u101 Z2339 101),(R Z6636 u118 118),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7824 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z739,Z4755,Z739,Z739⟩,⟨Z1757,Z5813,Z1757,Z1757⟩,⟨(R u112 Z2487 112),(R Z6941 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3759,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1099 21),Z5133,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u112 Z2061 112),Z6166,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2927 113),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,Z4011,Z354,Z354⟩,⟨(R u32 Z1420 32),Z5336,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2231,Z6440,Z2231,Z2231⟩,⟨Z3104,(R (R Z7583 u89 89) u118 118),Z3104,Z3104⟩⟩,⟨⟨(R Z617 u74 74),Z4415,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1581 32),Z5658,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z6706,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3328⟩,⟨⟨Z774,Z4858,Z774,Z774⟩,⟨(R Z1839 u35 35),Z5872,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2605 113),(R Z7007 u35 35),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3817,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1203 32),Z5173,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2113,(R (R Z6216 u74 74) u118 118),Z2113,Z2113⟩,⟨Z2987,Z7297,Z2987,Z2987⟩⟩,⟨⟨Z403,Z4099,Z403,Z403⟩,⟨Z1466,Z5407,Z1466,Z1466⟩,⟨(R u48 Z2255 48),(R Z6530 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R (R (R Z7700 u35 35) u89 89) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z648,Z4567,Z648,Z648⟩,⟨(R u32 Z1636 32),Z5708,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),(R (R Z6830 u35 35) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3384⟩,⟨⟨(R u82 Z927 82),Z4965,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1870,Z6008,Z1870,Z1870⟩,⟨Z2667,(R Z7059 u35 35),Z2667,Z2667⟩,Z3579⟩⟩,⟨⟨⟨Z288,Z3859,Z288,Z288⟩,⟨(R u96 Z1247 96),Z5221,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2154,Z6272,Z2154,Z2154⟩,⟨(R (R Z3021 u51 51) u57 57),Z7386,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z4171,Z519,Z519⟩,⟨(R (R Z1517 u85 85) u89 89),Z5501,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2305,(R Z6575 u35 35),Z2305,Z2305⟩,⟨Z3223,Z7766,Z3223,Z3223⟩⟩,⟨⟨Z680,Z4687,Z680,Z680⟩,⟨(R u96 Z1657 96),Z5746,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),Z6895,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3427⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5058,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u101 Z1957 101),Z6062,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2742,(R Z7128 u35 35),Z2742,Z2742⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3715,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 Z1044 21),Z5101,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2030,(R Z6133 u35 35),Z2030,Z2030⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z7181 u74 74),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z323 u3 3),Z3882,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1385,Z5280,Z1385,Z1385⟩,⟨Z2208,Z6340,Z2208,Z2208⟩,⟨Z3054,(R Z7459 u35 35),Z3054,Z3054⟩⟩,⟨⟨(R Z563 u67 67),Z4315,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1560 96),Z5586,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),Z6650,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7836 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z743,Z4767,Z743,Z743⟩,⟨(R Z1762 u97 97),Z5837,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2508 113),(R Z6962 u35 35),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3503⟩⟩,⟨⟨⟨Z182,Z3763,Z182,Z182⟩,⟨(R u82 Z1138 82),Z5141,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u112 Z2070 112),(R Z6176 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,(R (R Z7252 u74 74) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z360,Z4027,Z360,Z360⟩,⟨(R u32 Z1431 32),Z5353,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,(R Z6494 u89 89),Z2237,Z2237⟩,⟨Z3115,(R (R Z7600 u35 35) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z626,Z4507,Z626,Z626⟩,⟨(R u96 Z1601 96),Z5668,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),Z6715,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4903,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1844,Z5951,Z1844,Z1844⟩,⟨(R u113 Z2615 113),Z7025,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3829,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1218 32),Z5183,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2122,(R Z6228 u74 74),Z2122,Z2122⟩,⟨Z2991,(R (R Z7344 u35 35) u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),Z4119,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,Z5414,Z1478,Z1478⟩,⟨(R u112 Z2269 112),(R Z6535 u35 35),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3167,(R (R Z7713 u89 89) u118 118),Z3167,Z3167⟩⟩,⟨⟨Z660,Z4587,Z660,Z660⟩,⟨(R u96 Z1645 96),Z5715,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R Z6849 u35 35),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3392⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4992,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6024,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2673,Z7072,Z2673,Z2673⟩,Z3616⟩⟩,⟨⟨⟨Z292,Z3863,Z292,Z292⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5240,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2162,Z6284,Z2162,Z2162⟩,⟨Z3031,(R Z7412 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4187,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5508,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2316 u37 37),(R (R Z6584 u35 35) u118 118),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R Z3235 u55 55),(R Z7780 u35 35),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z697,Z4719,Z697,Z697⟩,⟨Z1712,Z5752,Z1712,Z1712⟩,⟨(R u112 Z2473 112),(R (R Z6908 u35 35) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3436⟩,⟨⟨Z995,Z5063,Z995,Z995⟩,⟨Z1977,Z6076,Z1977,Z1977⟩,⟨Z2754,(R Z7139 u35 35),Z2754,Z2754⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3721,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u21 Z1058 21),Z5115,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u48 Z2039 48),Z6144,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2864 u55 55),(R (R Z7193 u35 35) u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z336,Z3886,Z336,Z336⟩,⟨(R Z1407 u89 89),Z5298,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2215 u35 35),(R Z6406 u89 89),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3075,(R Z7480 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z569,Z4355,Z569,Z569⟩,⟨(R u32 Z1573 32),Z5602,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z6670,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3320⟩,⟨⟨Z748,Z4779,Z748,Z748⟩,⟨Z1808,Z5859,Z1808,Z1808⟩,⟨(R u113 Z2551 113),(R Z6991 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3512⟩⟩,⟨⟨⟨Z186,Z3769,Z186,Z186⟩,⟨(R u21 Z1160 21),Z5145,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2076 112),(R Z6196 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,(R (R (R Z7260 u35 35) u74 74) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z377,Z4043,Z377,Z377⟩,⟨(R u96 Z1445 96),Z5363,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2241,(R Z6508 u89 89),Z2241,Z2241⟩,⟨(R Z3131 u57 57),(R (R Z7688 u35 35) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z633,Z4527,Z633,Z633⟩,⟨(R u96 Z1606 96),Z5686,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),Z6728,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3352⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4913,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1856,Z5966,Z1856,Z1856⟩,⟨Z2645,(R Z7038 u74 74),Z2645,Z2645⟩,Z3555⟩⟩,⟨⟨⟨Z262,Z3842,Z262,Z262⟩,⟨(R u96 Z1232 96),Z5189,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2131 u97 97),Z6242,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2996,Z7361,Z2996,Z2996⟩⟩,⟨⟨Z472,Z4139,Z472,Z472⟩,⟨(R u21 Z1483 21),Z5453,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2279 112),Z6548,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3181,(R Z7734 u35 35),Z3181,Z3181⟩⟩,⟨⟨(R Z668 u69 69),Z4627,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1649 96),Z5724,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R Z6854 u35 35),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3397⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5007,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1937,(R Z6034 u74 74),Z1937,Z1937⟩,⟨Z2677,Z7081,Z2677,Z2677⟩,Z3620⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3869,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1329 u18 18),Z5257,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2170,Z6292,Z2170,Z2170⟩,⟨Z3038,(R Z7434 u89 89),Z3038,Z3038⟩⟩,⟨⟨Z541,Z4215,Z541,Z541⟩,⟨(R u32 Z1532 32),Z5533,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u101 Z2326 101),(R Z6594 u35 35),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u119 Z3254 119),(R Z7786 u35 35),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z720 u74 74),Z4733,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5764,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2477 112),(R Z6923 u35 35),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3445⟩,⟨⟨(R Z1015 u18 18),Z5067,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R (R Z2003 u35 35) u37 37) u55 55),Z6092,(R (R (R Z2003 u35 35) u37 37) u55 55),(R (R (R Z2003 u35 35) u37 37) u55 55)⟩,⟨(R u119 Z2820 119),(R Z7144 u35 35),(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨Z160,Z3737,Z160,Z160⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5122,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u48 Z2048 48),(R Z6152 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2873 119),(R (R Z7218 u35 35) u74 74),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3991,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1411,Z5306,Z1411,Z1411⟩,⟨Z2227,(R Z6416 u35 35),Z2227,Z2227⟩,⟨Z3094,Z7488,Z3094,Z3094⟩⟩,⟨⟨Z600,Z4379,Z600,Z600⟩,⟨(R u32 Z1577 32),Z5649,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),(R Z6684 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3324⟩,⟨⟨Z768,Z4839,Z768,Z768⟩,⟨(R (R Z1815 u67 67) u97 97),Z5868,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z7002 u35 35),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3519⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3794,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u119 Z1192 119),Z5158,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6208 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2979,(R (R Z7278 u74 74) u118 118),Z2979,Z2979⟩⟩,⟨⟨Z382,Z4075,Z382,Z382⟩,⟨(R u96 Z1452 96),Z5372,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3154,(R Z7694 u89 89),Z3154,Z3154⟩⟩,⟨⟨(R Z643 u9 9),Z4543,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1628 32),Z5702,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),(R (R Z6755 u35 35) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3375⟩,⟨⟨(R u82 Z921 82),Z4930,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1860,Z5992,Z1860,Z1860⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7044 u35 35) u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3561⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3852,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1241 96),Z5203,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,Z6254,Z2136,Z2136⟩,⟨Z3005,(R Z7367 u35 35),Z3005,Z3005⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4155,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5463,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),Z6560,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3205 u118 118),(R Z7739 u35 35),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z676,Z4655,Z676,Z676⟩,⟨(R u96 Z1653 96),Z5738,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),Z6886,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3418⟩,⟨⟨Z967,Z5053,Z967,Z967⟩,⟨Z1950,Z6042,Z1950,Z1950⟩,⟨(R u49 Z2686 49),Z7104,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3641⟩⟩,⟨⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R (R Z1356 u74 74) u89 89),Z5261,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2184 u74 74),(R Z6314 u35 35),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3045,Z7446,Z3045,Z3045⟩⟩,⟨⟨Z548,Z4239,Z548,Z548⟩,⟨(R u96 Z1546 96),Z5541,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u101 Z2332 101),(R Z6600 u35 35),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3264,(R Z7794 u35 35),Z3264,Z3264⟩⟩,⟨⟨Z735,Z4746,Z735,Z735⟩,⟨Z1751,Z5787,Z1751,Z1751⟩,⟨(R u112 Z2482 112),Z6933,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3452⟩,⟨⟨(R u82 Z1019 82),Z5071,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u119 Z2013 119),Z6106,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2830 119),(R Z7158 u118 118),(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1030 82),Z5088,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u119 (R u101 Z2019 101) 119),(R Z6128 u89 89),(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7173 u74 74),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z320,Z3879,Z320,Z320⟩,⟨Z1375,Z5266,Z1375,Z1375⟩,⟨Z2201,(R Z6330 u118 118),Z2201,Z2201⟩,⟨Z3050,(R Z7455 u35 35),Z3050,Z3050⟩⟩,⟨⟨(R Z559 u67 67),Z4299,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1557 96),Z5581,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z6642,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7825 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z740,Z4757,Z740,Z740⟩,⟨Z1758,Z5815,Z1758,Z1758⟩,⟨(R u49 Z2500 49),Z6944,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3465⟩⟩,⟨⟨⟨Z178,Z3760,Z178,Z178⟩,⟨(R u21 Z1105 21),Z5137,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2064 112),(R Z6170 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),(R (R Z7245 u74 74) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z356,Z4015,Z356,Z356⟩,⟨(R u32 Z1425 32),Z5337,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2233,Z6444,Z2233,Z2233⟩,⟨Z3105,(R Z7588 u35 35),Z3105,Z3105⟩⟩,⟨⟨Z618,Z4467,Z618,Z618⟩,⟨(R u32 Z1582 32),Z5659,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z6712,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3331⟩,⟨⟨Z775,Z4875,Z775,Z775⟩,⟨(R Z1840 u35 35),Z5883,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7008 u35 35),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3527⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3823,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1209 32),Z5177,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2115,(R Z6222 u74 74),Z2115,Z2115⟩,⟨Z2988,(R Z7298 u35 35),Z2988,Z2988⟩⟩,⟨⟨Z404,Z4103,Z404,Z404⟩,⟨(R u21 Z1471 21),Z5409,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2259 48),(R Z6532 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,(R (R Z7702 u35 35) u89 89),Z3163,Z3163⟩⟩,⟨⟨Z650,Z4575,Z650,Z650⟩,⟨(R u32 Z1642 32),Z5712,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R Z6839 u35 35),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3385⟩,⟨⟨(R u82 Z929 82),Z4979,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 Z1899 101),(R Z6012 u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2670,Z7067,Z2670,Z2670⟩,Z3613⟩⟩,⟨⟨⟨Z289,Z3860,Z289,Z289⟩,⟨Z1255,Z5224,Z1255,Z1255⟩,⟨Z2155,(R Z6274 u118 118),Z2155,Z2155⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7391 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z522,Z4175,Z522,Z522⟩,⟨(R (R Z1518 u85 85) u89 89),Z5502,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2307,(R Z6576 u35 35),Z2307,Z2307⟩,⟨(R Z3232 u55 55),(R Z7776 u35 35),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z690,Z4703,Z690,Z690⟩,⟨(R u96 Z1658 96),Z5747,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),Z6898,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3428⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5059,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u101 Z1959 101),(R Z6066 u35 35),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2748,Z7130,Z2748,Z2748⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1045 21),Z5104,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u48 Z2032 48),(R Z6134 u35 35),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,(R Z7185 u74 74),Z2840,Z2840⟩⟩,⟨⟨(R Z326 u3 3),Z3883,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1403,Z5284,Z1403,Z1403⟩,⟨(R Z2210 u35 35),Z6344,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3055,(R Z7460 u35 35),Z3055,Z3055⟩⟩,⟨⟨(R Z564 u67 67),Z4327,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),Z5591,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R Z6656 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,(R Z7846 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z745,Z4769,Z745,Z745⟩,⟨(R Z1763 u97 97),Z5842,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2512 113),(R Z6982 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩⟩,⟨⟨⟨Z183,Z3764,Z183,Z183⟩,⟨(R (R Z1145 u85 85) u118 118),Z5142,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2071 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,(R Z7255 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z366,Z4031,Z366,Z366⟩,⟨(R u32 Z1432 32),Z5359,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,(R (R Z6498 u35 35) u89 89),Z2238,Z2238⟩,⟨Z3121,(R Z7602 u35 35),Z3121,Z3121⟩⟩,⟨⟨Z627,Z4511,Z627,Z627⟩,⟨(R u96 Z1603 96),Z5669,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z6716,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4904,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1847,Z5956,Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R Z7028 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3536⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u32 Z1219 32),Z5184,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2125,(R Z6230 u74 74),Z2125,Z2125⟩,⟨Z2993,(R Z7353 u35 35),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,Z5415,Z1479,Z1479⟩,⟨(R u112 Z2273 112),(R Z6536 u35 35),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3175,(R Z7715 u89 89),Z3175,Z3175⟩⟩,⟨⟨Z663,Z4607,Z663,Z663⟩,⟨(R u96 Z1646 96),Z5716,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R Z6850 u35 35),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3393⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4996,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6026,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2674,(R Z7073 u35 35),Z2674,Z2674⟩,Z3617⟩⟩,⟨⟨⟨Z293,Z3864,Z293,Z293⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5242,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2164,Z6286,Z2164,Z2164⟩,⟨Z3032,Z7413,Z3032,Z3032⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4195,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5521,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2317 u37 37),(R Z6590 u35 35),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R Z3236 u55 55),(R Z7781 u35 35),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z705,Z4723,Z705,Z705⟩,⟨Z1723,Z5757,Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R (R Z6912 u74 74) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3437⟩,⟨⟨Z999,Z5064,Z999,Z999⟩,⟨(R (R (R Z1998 u35 35) u37 37) u55 55),Z6080,(R (R (R Z1998 u35 35) u37 37) u55 55),(R (R (R Z1998 u35 35) u37 37) u55 55)⟩,⟨(R Z2757 u50 50),(R (R Z7140 u35 35) u118 118),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨(R u21 Z1062 21),Z5116,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u48 Z2044 48),Z6146,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2865 u55 55),(R Z7195 u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z346,Z3975,Z346,Z346⟩,⟨(R Z1408 u89 89),Z5303,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2218,(R Z6408 u89 89),Z2218,Z2218⟩,⟨Z3077,(R Z7481 u118 118),Z3077,Z3077⟩⟩,⟨⟨Z588,Z4359,Z588,Z588⟩,⟨(R u32 Z1574 32),Z5603,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),Z6672,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3321⟩,⟨⟨Z749,Z4802,Z749,Z749⟩,⟨(R Z1812 u97 97),Z5861,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z6992 u35 35),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3514⟩⟩,⟨⟨⟨Z187,Z3771,Z187,Z187⟩,⟨(R u21 Z1162 21),Z5146,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2083,(R (R Z6198 u35 35) u74 74),Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7262 u35 35) u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z378,Z4047,Z378,Z378⟩,⟨(R u96 Z1446 96),Z5368,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,(R Z6510 u89 89),Z2242,Z2242⟩,⟨Z3144,(R Z7690 u89 89),Z3144,Z3144⟩⟩,⟨⟨Z634,Z4531,Z634,Z634⟩,⟨(R u96 Z1607 96),Z5692,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),Z6730,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3359⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4916,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1857,(R Z5986 u89 89),Z1857,Z1857⟩,⟨Z2646,(R Z7040 u74 74),Z2646,Z2646⟩,Z3557⟩⟩,⟨⟨⟨Z263,Z3847,Z263,Z263⟩,⟨(R u96 Z1235 96),Z5191,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2133 u97 97),Z6244,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2997,(R Z7363 u35 35),Z2997,Z2997⟩⟩,⟨⟨Z475,Z4143,Z475,Z475⟩,⟨(R u21 Z1484 21),Z5455,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2280 112),(R Z6550 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3182,(R Z7735 u35 35),Z3182,Z3182⟩⟩,⟨⟨(R Z669 u69 69),Z4635,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1650 96),Z5727,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R Z6855 u35 35),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3399⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5022,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1943,(R Z6036 u74 74),Z1943,Z1943⟩,⟨Z2678,(R Z7096 u89 89),Z2678,Z2678⟩,Z3632⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3870,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1333 u18 18),Z5258,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2176,(R Z6306 u89 89),Z2176,Z2176⟩,⟨Z3041,(R (R Z7435 u35 35) u89 89),Z3041,Z3041⟩⟩,⟨⟨Z542,Z4223,Z542,Z542⟩,⟨(R u32 Z1533 32),Z5537,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,(R Z6595 u35 35),Z2327,Z2327⟩,⟨(R u119 Z3255 119),(R (R Z7788 u35 35) u118 118),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z721,Z4735,Z721,Z721⟩,⟨(R (R Z1737 u2 2) u50 50),Z5778,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6927 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3446⟩,⟨⟨(R u82 Z1016 82),Z5068,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z2004 101),Z6098,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u119 Z2821 119),(R Z7153 u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨Z161,Z3739,Z161,Z161⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5124,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u48 Z2050 48),Z6158,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2892 u118 118),(R (R Z7238 u74 74) u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z351 u67 67),Z3995,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1412 u89 89),Z5309,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2228,Z6422,Z2228,Z2228⟩,⟨Z3099,(R Z7578 u89 89),Z3099,Z3099⟩⟩,⟨⟨(R Z612 u74 74),Z4387,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1578 32),Z5652,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),(R Z6686 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3325⟩,⟨⟨Z771,Z4848,Z771,Z771⟩,⟨(R (R Z1817 u67 67) u97 97),Z5869,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7003 u35 35),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3521⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3800,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u119 Z1193 119),Z5160,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6210 u74 74),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2982,(R (R Z7284 u74 74) u118 118),Z2982,Z2982⟩⟩,⟨⟨Z386,Z4079,Z386,Z386⟩,⟨(R u96 Z1456 96),Z5377,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),(R Z6522 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3155 u117 117),(R Z7696 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z644 u9 9),Z4547,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1629 32),Z5704,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R Z6770 u35 35),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3378⟩,⟨⟨(R u82 Z922 82),Z4932,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1865,(R Z5996 u35 35),Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7048 u74 74) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3564⟩⟩,⟨⟨⟨Z284,Z3854,Z284,Z284⟩,⟨(R u96 Z1242 96),Z5211,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,(R Z6258 u35 35),Z2144,Z2144⟩,⟨Z3006,(R Z7368 u35 35),Z3006,Z3006⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4159,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5480,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),Z6566,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3208 u118 118),(R Z7740 u35 35),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z677,Z4667,Z677,Z677⟩,⟨(R u96 Z1654 96),Z5743,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),(R Z6890 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3420⟩,⟨⟨Z971,Z5055,Z971,Z971⟩,⟨(R u101 Z1951 101),Z6044,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z7118 u89 89),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3652⟩⟩,⟨⟨⟨Z302,Z3875,Z302,Z302⟩,⟨Z1360,Z5262,Z1360,Z1360⟩,⟨(R Z2185 u74 74),(R Z6316 u35 35),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3046,Z7450,Z3046,Z3046⟩⟩,⟨⟨Z550,Z4259,Z550,Z550⟩,⟨(R u96 Z1547 96),Z5547,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u101 Z2335 101),Z6630,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7795 u35 35),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z736,Z4750,Z736,Z736⟩,⟨Z1753,Z5788,Z1753,Z1753⟩,⟨(R u112 Z2483 112),(R Z6935 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3454⟩,⟨⟨Z1025,Z5072,Z1025,Z1025⟩,⟨(R u119 (R u101 Z2015 101) 119),Z6108,(R u119 (R u101 Z2015 101) 119),(R u119 (R u101 Z2015 101) 119)⟩,⟨(R u119 Z2831 119),(R Z7165 u118 118),(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3710,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u82 Z1031 82),Z5091,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u119 Z2022 119),Z6130,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7178 u74 74),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z321 u3 3),Z3880,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1376,Z5267,Z1376,Z1376⟩,⟨Z2202,(R Z6332 u118 118),Z2202,Z2202⟩,⟨Z3051,(R (R Z7456 u35 35) u118 118),Z3051,Z3051⟩⟩,⟨⟨(R Z560 u67 67),Z4303,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1558 96),Z5583,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u101 Z2341 101),Z6646,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7826 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z741,Z4761,Z741,Z741⟩,⟨(R Z1759 u97 97),Z5816,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6945,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3500⟩⟩,⟨⟨⟨Z179,Z3761,Z179,Z179⟩,⟨(R Z1121 u18 18),Z5138,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u112 Z2065 112),(R Z6172 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),(R (R Z7248 u35 35) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z357,Z4019,Z357,Z357⟩,⟨(R u32 Z1426 32),Z5345,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,Z6446,Z2235,Z2235⟩,⟨Z3108,(R Z7598 u35 35),Z3108,Z3108⟩⟩,⟨⟨Z621,Z4471,Z621,Z621⟩,⟨(R u96 Z1599 96),Z5660,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),Z6713,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3333⟩,⟨⟨Z777,Z4884,Z777,Z777⟩,⟨(R Z1842 u35 35),(R Z5887 u74 74),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7017 u118 118),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3827,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1215 32),Z5178,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2116,(R Z6224 u74 74),Z2116,Z2116⟩,⟨Z2989,(R Z7323 u35 35),Z2989,Z2989⟩⟩,⟨⟨Z405,Z4111,Z405,Z405⟩,⟨Z1472,Z5412,Z1472,Z1472⟩,⟨(R u48 Z2260 48),(R Z6533 u35 35),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3165,(R (R Z7703 u35 35) u89 89),Z3165,Z3165⟩⟩,⟨⟨Z651,Z4579,Z651,Z651⟩,⟨(R u96 Z1643 96),Z5713,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),(R Z6843 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3386⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4980,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z6018,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2671,Z7069,Z2671,Z2671⟩,Z3614⟩⟩,⟨⟨⟨Z290,Z3861,Z290,Z290⟩,⟨(R (R Z1275 u9 9) u17 17),Z5230,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2156,(R Z6276 u118 118),Z2156,Z2156⟩,⟨(R (R Z3025 u51 51) u57 57),Z7395,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z531,Z4179,Z531,Z531⟩,⟨(R u32 Z1520 32),Z5505,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2311,(R Z6580 u35 35),Z2311,Z2311⟩,⟨(R Z3233 u55 55),(R (R Z7777 u35 35) u118 118),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z694,Z4711,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5749,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2471 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3433⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5060,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1963,(R Z6068 u35 35),Z1963,Z1963⟩,⟨Z2749,Z7135,Z2749,Z2749⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3718,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u21 Z1056 21),Z5108,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u48 Z2035 48),(R Z6136 u35 35),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2852,(R Z7186 u74 74),Z2852,Z2852⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨Z1404,Z5287,Z1404,Z1404⟩,⟨(R Z2211 u35 35),Z6346,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3056,Z7472,Z3056,Z3056⟩⟩,⟨⟨Z567,Z4335,Z567,Z567⟩,⟨Z1570,Z5597,Z1570,Z1570⟩,⟨(R u48 Z2351 48),Z6664,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R Z7847 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z746,Z4773,Z746,Z746⟩,⟨Z1796,Z5849,Z1796,Z1796⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z6983 u35 35) u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3506⟩⟩,⟨⟨⟨Z184,Z3765,Z184,Z184⟩,⟨Z1148,Z5143,Z1148,Z1148⟩,⟨(R u112 Z2073 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,(R (R Z7258 u35 35) u74 74),Z2959,Z2959⟩⟩,⟨⟨Z372,Z4035,Z372,Z372⟩,⟨(R u96 Z1440 96),Z5360,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,(R (R Z6500 u35 35) u89 89),Z2239,Z2239⟩,⟨(R Z3127 u57 57),(R Z7603 u35 35),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z628,Z4515,Z628,Z628⟩,⟨(R u96 Z1604 96),Z5671,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z6721,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3341⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4908,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1848,Z5960,Z1848,Z1848⟩,⟨(R u113 Z2617 113),(R Z7029 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3542⟩⟩,⟨⟨⟨Z249,Z3831,Z249,Z249⟩,⟨(R u32 Z1221 32),Z5185,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2128,(R Z6232 u74 74),Z2128,Z2128⟩,⟨Z2994,Z7355,Z2994,Z2994⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4131,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u21 Z1480 21),Z5416,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2274 112),Z6542,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3176,(R (R Z7724 u89 89) u118 118),Z3176,Z3176⟩⟩,⟨⟨(R Z665 u69 69),Z4615,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1647 96),Z5718,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R (R Z6851 u35 35) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3394⟩,⟨⟨Z936,Z5001,Z936,Z936⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6030,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2675,(R Z7077 u118 118),Z2675,Z2675⟩,Z3618⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3866,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1307,Z5247,Z1307,Z1307⟩,⟨Z2165,Z6288,Z2165,Z2165⟩,⟨Z3035,(R Z7414 u35 35),Z3035,Z3035⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4199,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5526,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2319 u37 37),(R Z6592 u35 35),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u119 Z3248 119),(R (R Z7782 u35 35) u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z706,Z4727,Z706,Z706⟩,⟨(R Z1734 u2 2),Z5759,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2475 112),(R Z6916 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3439⟩,⟨⟨Z1008,Z5065,Z1008,Z1008⟩,⟨(R (R (R Z2000 u35 35) u37 37) u55 55),(R Z6084 u118 118),(R (R (R Z2000 u35 35) u37 37) u55 55),(R (R (R Z2000 u35 35) u37 37) u55 55)⟩,⟨(R Z2759 u50 50),(R Z7142 u35 35),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨Z158,Z3733,Z158,Z158⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5117,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2045 48),Z6148,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2866,(R Z7200 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3979,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1409 u89 89),Z5304,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2219,Z6410,Z2219,Z2219⟩,⟨Z3078,(R Z7482 u118 118),Z3078,Z3078⟩⟩,⟨⟨Z590,Z4363,Z590,Z590⟩,⟨(R u32 Z1575 32),Z5618,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),(R Z6680 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3322⟩,⟨⟨Z761,Z4812,Z761,Z761⟩,⟨(R (R Z1813 u67 67) u97 97),Z5862,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2556 113),(R Z6996 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3515⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3773,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1173 u55 55),Z5147,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2084,(R (R Z6200 u35 35) u74 74),Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7263 u35 35) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z379,Z4051,Z379,Z379⟩,⟨(R u96 Z1450 96),Z5369,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R Z6512 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3152 u117 117),(R Z7691 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z638,Z4535,Z638,Z638⟩,⟨(R u96 Z1608 96),Z5697,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),(R Z6739 u35 35),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3372⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4920,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1858,(R Z5988 u89 89),Z1858,Z1858⟩,⟨Z2647,(R (R Z7042 u74 74) u89 89),Z2647,Z2647⟩,Z3559⟩⟩,⟨⟨⟨Z267,Z3848,Z267,Z267⟩,⟨(R u96 Z1236 96),Z5192,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2134 u97 97),(R Z6250 u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2998,(R Z7364 u35 35),Z2998,Z2998⟩⟩,⟨⟨Z478,Z4147,Z478,Z478⟩,⟨Z1485,Z5459,Z1485,Z1485⟩,⟨(R u112 Z2281 112),(R Z6552 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3184,(R (R Z7736 u35 35) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R Z670 u69 69),Z4639,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1651 96),Z5733,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),Z6883,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3412⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5028,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1946 u37 37),Z6038,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2679,(R Z7098 u35 35),Z2679,Z2679⟩,Z3635⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3872,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u82 Z1348 82),Z5259,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2179,(R Z6308 u89 89),Z2179,Z2179⟩,⟨Z3042,(R Z7437 u89 89),Z3042,Z3042⟩⟩,⟨⟨Z544,Z4231,Z544,Z544⟩,⟨(R u32 Z1534 32),Z5538,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2329 101),(R Z6596 u35 35),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R u119 Z3257 119),(R (R Z7789 u35 35) u118 118),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R Z723 u74 74),Z4740,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1749,Z5784,Z1749,Z1749⟩,⟨(R u112 Z2480 112),Z6930,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3447⟩,⟨⟨(R u82 Z1017 82),Z5069,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u119 (R u101 Z2006 101) 119),(R Z6102 u74 74),(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,⟨(R u119 Z2822 119),Z7155,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3756,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5126,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2053,Z6160,Z2053,Z2053⟩,⟨(R u113 Z2921 113),(R (R (R Z7239 u35 35) u74 74) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4003,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1414 32),Z5312,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,Z6428,Z2229,Z2229⟩,⟨Z3101,(R (R Z7579 u35 35) u89 89),Z3101,Z3101⟩⟩,⟨⟨(R Z614 u74 74),Z4407,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1579 32),Z5653,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),(R Z6688 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3326⟩,⟨⟨Z772,Z4852,Z772,Z772⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R (R Z7004 u35 35) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3522⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3810,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u119 Z1194 119),Z5164,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6212 u74 74),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2984,(R (R Z7285 u74 74) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z400,Z4091,Z400,Z400⟩,⟨(R u96 Z1457 96),Z5381,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),(R Z6524 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3156 u117 117),(R (R Z7698 u35 35) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z645,Z4551,Z645,Z645⟩,⟨(R u32 Z1631 32),Z5706,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2409 48),(R Z6784 u35 35),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3380⟩,⟨⟨(R u82 Z923 82),Z4939,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1866,Z6002,Z1866,Z1866⟩,⟨Z2660,(R Z7051 u74 74),Z2660,Z2660⟩,Z3566⟩⟩,⟨⟨⟨Z286,Z3856,Z286,Z286⟩,⟨(R u96 Z1244 96),Z5213,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2145,(R Z6260 u35 35),Z2145,Z2145⟩,⟨Z3009,(R Z7369 u35 35),Z3009,Z3009⟩⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,⟨(R Z1515 u89 89),Z5493,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2295,(R Z6573 u35 35),Z2295,Z2295⟩,⟨(R Z3210 u118 118),Z7752,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z678,Z4671,Z678,Z678⟩,⟨(R u96 Z1655 96),Z5744,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),Z6891,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3422⟩,⟨⟨Z980,Z5056,Z980,Z980⟩,⟨(R u101 Z1954 101),Z6050,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7119 u35 35) u89 89),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3654⟩⟩,⟨⟨⟨Z308,Z3876,Z308,Z308⟩,⟨Z1362,Z5263,Z1362,Z1362⟩,⟨(R Z2188 u74 74),Z6322,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3047,Z7451,Z3047,Z3047⟩⟩,⟨⟨Z551,Z4267,Z551,Z551⟩,⟨(R u96 Z1548 96),Z5548,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u101 Z2336 101),Z6632,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7796 u35 35),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z737,Z4751,Z737,Z737⟩,⟨Z1755,Z5801,Z1755,Z1755⟩,⟨(R u112 Z2484 112),Z6936,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3456⟩,⟨⟨(R u82 Z1027 82),Z5075,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z2016 101),Z6110,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u119 Z2832 119),(R Z7166 u118 118),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29013 ok29013)
