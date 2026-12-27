import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s37262 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3424567) (lf 8559964868217642598414) (lf 2113546)) (node (lf 26940786647049) (lf 7527109335172172431384) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044953874296258696) (lf 7600896323561772761134) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8255299691) (lf 891795194289332246) (lf 8255299691) (lf 8255299691))) (node (node (lf 25839664226315) (lf 3211625) (lf 90163309215764) (lf 25839664226315)) (node (lf 16174686383) (lf 7822230220953321111580) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 7896107283534492270646) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 1126008769299300422) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118207768879251) (lf 6420169578360718196752) (lf 8781596017478249103382) (lf 118207768879251)) (node (lf 4094124083) (lf 7379481342685233922078) (lf 4094124083) (lf 4094124083)) (node (lf 5973385289) (lf 7896161338824648720460) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619388) (lf 1098953083653881864) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85837127537679366701088780) (lf 6346382606463792283672) (lf 9003083054849314373668) (lf 85837127537679366701088780)) (node (lf 9371806279240076607646) (lf 9371846801737359360040) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054815) (lf 1157507577001721868) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 891789696731086860) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110510650499205) (lf 3342661) (lf 8781388847497343172622) (lf 110510650499205)) (node (lf 3959808045) (lf 8043699234030272217112) (lf 3959808045) (lf 3959808045)) (node (lf 14832738445) (lf 9372080992216517935150) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574799) (lf 891797393312587802) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113261375783055) (lf 3309941) (lf 1044943972181000212) (lf 113261375783055)) (node (lf 64324987412517) (lf 8855274910680699322396) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820693) (lf 9298122883533751631926) (lf 6241820693) (lf 6241820693)) (node (lf 140204444672183) (lf 1157555961688080488) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 31337759301641) (lf 8043492064049366286352) (lf 9002749782979330211866) (lf 31337759301641)) (node (lf 104466222637210) (lf 7822239229252087496734) (lf 104466222637210) (lf 104466222637210)) (node (lf 9150562459341049888920) (lf 9371927890719907987540) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711704186634747998) (lf 9224065665972369047560) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 52228882915343) (lf 6420178589958019465240) (lf 1126015363751493682) (lf 52228882915343)) (node (lf 1564857) (lf 6862999537914772619308) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 1157559254048997388) (lf 778321) (lf 778321)) (node (lf 3244315) (lf 8559982881516640485388) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1812062219) (lf 3162451) (lf 8560235084195285319694) (lf 1812062219)) (node (lf 11068316686594672459788) (lf 9372026936926361485336) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13893165199) (lf 7822320306140008218676) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132323209296) (lf 945846087204503585) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 79724190736521) (lf 3277179) (lf 1126030756914511892) (lf 79724190736521)) (node (lf 65425170161715) (lf 7896161312436369653788) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426781003847) (lf 8043708259921224646714) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238713) (lf 5239505895649074839560) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 50029859676187) (lf 7379508356586416799760) (lf 8560235090792355086362) (lf 50029859676187)) (node (lf 8389107741) (lf 8043681222930297585694) (lf 8389107741) (lf 8389107741)) (node (lf 14698569883) (lf 10805583892) (lf 14698569883) (lf 14698569883)) (node (lf 2105593) (lf 9002902895471056437256) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843104910) (lf 6641602569237720039448) (lf 8781695123058330501190) (lf 8191210140627843104910)) (node (lf 178126521466952) (lf 8043618180232095678508) (lf 178126521466952) (lf 178126521466952)) (node (lf 2105567) (lf 1098956382188871694) (lf 2105567) (lf 2105567)) (node (lf 3195173) (lf 1107962482066341900) (lf 3195173) (lf 3195173)))) (node (node (node (lf 86321394720901) (lf 3539291) (lf 891795194289242132) (lf 86321394720901)) (node (lf 16040583343) (lf 9297870667660967264284) (lf 16040583343) (lf 16040583343)) (node (lf 5436416017) (lf 9371900851529957670964) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 115459526115378) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 5756068777307456864272) (lf 9002749780780306956310) (lf 46732801187861)) (node (lf 3825639449) (lf 7822176178857304195102) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 9372062984415078187066) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243499579) (lf 639585917232857096) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120409073885339) (lf 8043681215233716191248) (lf 1107975676205875236) (lf 120409073885339)) (node (lf 8523341883) (lf 6641602578033813061672) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 891801246032773128) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 9224470989938833129480) (lf 3482023) (lf 3482023))) (node (node (lf 160532187676709) (lf 7379508360984463310872) (lf 9076897078030818508882) (lf 160532187676709)) (node (lf 5436416071) (lf 7896161321232462676012) (lf 5436416071) (lf 5436416071)) (node (lf 62129453998121) (lf 115459526115348) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391789) (lf 675618010907705358) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 11074084997) (lf 3350935) (lf 6051225688587089690638) (lf 11074084997)) (node (lf 89464347826477860678565896) (lf 9297996766251510611992) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14631420108) (lf 9150422825756193669166) (lf 14631420108) (lf 14631420108)) (node (lf 16980517037) (lf 945844442500841494) (lf 16980517037) (lf 16980517037))) (node (node (lf 25840603750411) (lf 3244399) (lf 1071946878649925652) (lf 25840603750411)) (node (lf 11879653521) (lf 6863008536317934354460) (lf 11879653521) (lf 11879653521)) (node (lf 120410819158163) (lf 7600977392753112088630) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 1157552661676752978) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 7895909104260166680592) (lf 9003056025554968707094) (lf 100615985488019)) (node (lf 67624059232283) (lf 9297942726354516951070) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973286937) (lf 9298140910026889052236) (lf 5973286937) (lf 5973286937)) (node (lf 16980599029) (lf 675614714251886600) (lf 16980599029) (lf 16980599029))) (node (node (lf 103914386186381) (lf 7379400274593406222360) (lf 9224471005331995918372) (lf 103914386186381)) (node (lf 516129) (lf 8043699242826365239336) (lf 516129) (lf 516129)) (node (lf 14967070935) (lf 1157515273583230988) (lf 14967070935) (lf 14967070935)) (node (lf 3277077) (lf 1098955282677137420) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92919001391241) (lf 3260743) (lf 891790796242960398) (lf 92919001391241)) (node (lf 3959808011) (lf 7896134288639582126104) (lf 3959808011) (lf 3959808011)) (node (lf 61029271330887) (lf 7600878312461798129716) (lf 61029271330887) (lf 61029271330887)) (node (lf 13503521126143666798638) (lf 1044923634571608090) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9346855575561) (lf 3309943) (lf 1126008766681628692) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 7527172387765978988572) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 120960776315090) (lf 9372080996614564446262) (lf 120960776315090) (lf 120960776315090)) (node (lf 16577650871) (lf 1126027460996972648) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054252200188107210760) (lf 7822176171160722800656) (lf 945840589646479386) (lf 84628054252200188107210760)) (node (lf 137451571470490) (lf 7379535385880762466334) (lf 137451571470490) (lf 137451571470490)) (node (lf 12765696389844770185298) (lf 9372081013107238862932) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 115457138711701987074490430) (lf 9076536749378697986056) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 86441664234464075638292494) (lf 7526983234382605828120) (lf 1126027458379579442) (lf 86441664234464075638292494)) (node (lf 1548473) (lf 7822230229749414133804) (lf 1548473) (lf 1548473)) (node (lf 761937) (lf 1157562552583929868) (lf 761937) (lf 761937)) (node (lf 3391773) (lf 9224065668171392303116) (lf 3391773) (lf 3391773)))) (node (node (node (lf 15944059559947) (lf 3293523) (lf 9224317870850037137422) (lf 15944059559947)) (node (lf 103915460010125) (lf 6420178592157042720796) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 9371846808334429126708) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194345) (lf 1071946878649925665) (lf 16175194345) (lf 16175194345))) (node (node (lf 114908697043081) (lf 3416479) (lf 6051225692985136201750) (lf 114908697043081)) (node (lf 11437512784544570728470) (lf 8043744272225569259548) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426780905495) (lf 9298113878533520130106) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812229816) (lf 6051162634893771505672) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50029859659787) (lf 7379517363785671557136) (lf 9224317877447106904090) (lf 50029859659787)) (node (lf 16980091067) (lf 7896161313535881281566) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 725156514947497992) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 8781596009781667708936) (lf 3195139) (lf 3195139))) (node (node (lf 270365) (lf 7895981166252251250712) (lf 9076870049835984470086) (lf 270365)) (node (lf 1630279) (lf 7896107278036934131756) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 1157562552718147598) (lf 2105565) (lf 2105565)) (node (lf 3326245) (lf 8781541968785162420236) (lf 3326245) (lf 3326245)))) (node (node (node (lf 112711552868493) (lf 3440993) (lf 1098960780235292692) (lf 112711552868493)) (node (lf 3288719401) (lf 8043537106642709839900) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 9298140896832749518900) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 135247849472033) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039680132513813) (lf 6420151563962208682000) (lf 945838390623223830) (lf 1243039680132513813)) (node (lf 8120639513) (lf 6420241643651337650206) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 8043735289215570313288) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114833147) (lf 8781289765007005958152) (lf 17114833147) (lf 17114833147))) (node (node (lf 837756402579759250) (lf 7822347307946563190800) (lf 8781541981979301953572) (lf 837756402579759250)) (node (lf 4228243487) (lf 7527082322370501181480) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 1157540562082611208) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 6051171644292049518604) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499013) (lf 8043591147639215128600) (lf 9224471046013926146158) (lf 99517413499013)) (node (lf 57729259986953) (lf 9371900847131911159852) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551554600) (lf 141302814277652) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457327) (lf 891790796242714638) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 22541666230281) (lf 3473729) (lf 8781343811501069385742) (lf 22541666230281)) (node (lf 15637749925) (lf 7896107267041817853976) (lf 15637749925) (lf 15637749925)) (node (lf 1786062) (lf 7896161322331974303790) (lf 1786062) (lf 1786062)) (node (lf 16913399980) (lf 1098966829831716886) (lf 16913399980) (lf 16913399980))) (node (node (lf 9961593105863934074890) (lf 3408241) (lf 108856349179924) (lf 9961593105863934074890)) (node (lf 1378133375436881971) (lf 7896026204447548293148) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14698569875) (lf 9371864823832450269238) (lf 14698569875) (lf 14698569875)) (node (lf 69826975031351) (lf 1098993768604794962) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 819742003801809042) (lf 6346391609265000529936) (lf 9224443976037650251798) (lf 819742003801809042)) (node (lf 67624193450011) (lf 7527082316872943042590) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885015) (lf 9298122896727891165262) (lf 16711885015) (lf 16711885015)) (node (lf 16980353213) (lf 9224047651573859532808) (lf 16980353213) (lf 16980353213))) (node (node (lf 990895282853224602) (lf 7895909108658213191704) (lf 1071965570347876402) (lf 990895282853224602)) (node (lf 499745) (lf 9150539916047970631720) (lf 499745) (lf 499745)) (node (lf 14967038159) (lf 1157533965281181708) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 6051207673089068548108) (lf 3277079) (lf 3277079)))) (node (node (node (lf 756688309946753156) (lf 3457353) (lf 1098956382189010958) (lf 756688309946753156)) (node (lf 1342130966965370924) (lf 8043735262827291246616) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12322848423588720590862) (lf 9371765743541136310324) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132507191861423) (lf 1107974029354909722) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 44531361898505) (lf 3424633) (lf 1108000964973576212) (lf 44531361898505)) (node (lf 134702859460773) (lf 9298059818845317169180) (lf 134702859460773) (lf 134702859460773)) (node (lf 134155184308437) (lf 9298059835337991585850) (lf 134155184308437) (lf 134155184308437)) (node (lf 66528440393833) (lf 1126030756914511905) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 828750302635278472) (lf 7822194185559232315408) (lf 1107970178647736346) (lf 828750302635278472)) (node (lf 4094124077) (lf 7896044219945569435678) (lf 4094124077) (lf 4094124077)) (node (lf 12765696388745191374874) (lf 9372081014206750490710) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445881518900173848766) (lf 1044909887320375304) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 87421577519247) (lf 8043492068447412797464) (lf 1108019656671526962) (lf 87421577519247)) (node (lf 1515697) (lf 9150395803058917769260) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 725164211931660302) (lf 1056857) (lf 1056857)) (node (lf 3522845) (lf 8781388846397831544844) (lf 3522845) (lf 3522845)))) (node (node (node (lf 42334217674763) (lf 3490133) (lf 9076870019049658892302) (lf 42334217674763)) (node (lf 846773498580074636) (lf 7379409283991684235292) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465229) (lf 9298077846437966217268) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464106941382832) (lf 1157559255659610148) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 8781343815899115896854) (lf 7674638256168252833928)) (node (lf 16577454263) (lf 9298140883638609985564) (lf 16577454263) (lf 16577454263)) (node (lf 119311441748167) (lf 9371909862027747311674) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979499) (lf 8559919828922833928200) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 10404368998033204142090) (lf 7822257235954015617040) (lf 9076870025646728658970) (lf 10404368998033204142090)) (node (lf 12684992669) (lf 8043744273325080887326) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 88519813005320) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 8781695088973470040072) (lf 3260675) (lf 3260675))) (node (node (lf 1319069) (lf 7379481339386699038744) (lf 9224480031222948347974) (lf 1319069)) (node (lf 179226167279687) (lf 9298059827641410191404) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777825) (lf 141297579147284) (lf 1777825) (lf 1777825)) (node (lf 3457321) (lf 8781596011980690964492) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112711552966797) (lf 3539297) (lf 84665750994964) (lf 112711552966797)) (node (lf 3288702993) (lf 9297933718055750565916) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 7379535399074901999670) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 945864784204152902) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47832447000599) (lf 7526956208386795044880) (lf 1125982378402398230) (lf 47832447000599)) (node (lf 16711622839) (lf 7527046288075924013086) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 9371900862525073948744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067032763) (lf 675614712372822024) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 981886983952621714) (lf 9371900831738748370960) (lf 8560235096289913225252) (lf 981886983952621714)) (node (lf 12819325103) (lf 7896026211044618059816) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 1098966828892192776) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 8559928838321111941132) (lf 3178765) (lf 3178765))) (node (node (lf 98967322140804) (lf 7527091320773662916632) (lf 98967322140804) (lf 98967322140804)) (node (lf 99135754527527676485877768) (lf 9298140892434703007788) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803241) (lf 141303619682324) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277107) (lf 1098956382188765198) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1188989886728896521) (lf 3178821) (lf 738668407570071566) (lf 1188989886728896521)) (node (lf 15637881001) (lf 9371846792941266337816) (lf 15637881001) (lf 15637881001)) (node (lf 1495245659191222284) (lf 9298122879135705120814) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1957999) (lf 738675003700289562) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 3506545) (lf 134148203626516) (lf 113811198713999)) (node (lf 1482805) (lf 7527109337371195686940) (lf 1482805) (lf 1482805)) (node (lf 6241820755) (lf 9150539923744552026166) (lf 6241820755) (lf 6241820755)) (node (lf 17114800375) (lf 1126015363751493665) (lf 17114800375) (lf 17114800375))) (node (node (lf 963870386419851410) (lf 7379409277394614468624) (lf 7305649328194964455450) (lf 963870386419851410)) (node (lf 8254873627) (lf 8043591150937750011934) (lf 8254873627) (lf 8254873627)) (node (lf 14564368537) (lf 9150548947436481200212) (lf 14564368537) (lf 14564368537)) (node (lf 69827243728991) (lf 7748326140072920563720) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 17044242358287) (lf 9297861658262689251352) (lf 1044950569250865202) (lf 17044242358287)) (node (lf 401441) (lf 9372080988917983051816) (lf 401441) (lf 401441)) (node (lf 14966972575) (lf 1157552656979132428) (lf 14966972575) (lf 14966972575)) (node (lf 3424537) (lf 6051225687487578062860) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812294652559497) (lf 3457357) (lf 8560181040999756775438) (lf 900812294652559497)) (node (lf 1417261) (lf 9298122867041077215256) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 7896044232040197341236) (lf 16040730831) (lf 16040730831)) (node (lf 131957436039342) (lf 90163309215777) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 82209907356971112272592904) (lf 3539321) (lf 1108013059601661972) (lf 82209907356971112272592904)) (node (lf 134152768102564) (lf 8043699236229295472668) (lf 134152768102564) (lf 134152768102564)) (node (lf 65426915254343) (lf 8043699252721969889338) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445145505848) (lf 1126034058066739316) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972878685320454280) (lf 9150359758868735950864) (lf 8781541976481743814682) (lf 972878685320454280)) (node (lf 4094074909) (lf 9297996769550045495326) (lf 4094074909) (lf 4094074909)) (node (lf 14967070931) (lf 9372081028500401651824) (lf 14967070931) (lf 14967070931)) (node (lf 1056889) (lf 1125974681821003784) (lf 1056889) (lf 1056889))) (node (node (lf 122606218076303) (lf 6715371531134182948888) (lf 8781596043866528170054) (lf 122606218076303)) (node (lf 2105521) (lf 7527091331768779194412) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 891790796242821134) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473695) (lf 945832893065084940) (lf 3473695) (lf 3473695)))) (node (node (node (lf 42334217805837) (lf 3473751) (lf 9224480000436622770190) (lf 42334217805837)) (node (lf 11142328850567662002190) (lf 7895918118056491204636) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436448841) (lf 9371873829932193398836) (lf 5436448841) (lf 5436448841)) (node (lf 2056439) (lf 1125990077601628196) (lf 2056439) (lf 2056439))) (node (node (lf 115459056910483) (lf 3441023) (lf 7305649325995941199894) (lf 115459056910483)) (node (lf 3825655861) (lf 6420223629252828135454) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 9371927876426256826426) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732002875) (lf 639585915219591176) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 102815008792731) (lf 9371783738148436525072) (lf 891802890870865956) (lf 102815008792731)) (node (lf 1564735) (lf 9298140884738121613342) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 725164211529007112) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 9003083039456151584776) (lf 3326211) (lf 3326211))) (node (node (lf 29140078370853) (lf 8043564126041450856472) (lf 9224416987425234813010) (lf 29140078370853)) (node (lf 13826064583) (lf 8043699245025388494892) (lf 13826064583) (lf 13826064583)) (node (lf 2900074) (lf 10804936724) (lf 2900074) (lf 2900074)) (node (lf 3244331) (lf 9076870017950147264524) (lf 3244331) (lf 3244331)))) (node (node (node (lf 918828892453732493) (lf 3260771) (lf 1071941381091704852) (lf 918828892453732493)) (node (lf 7583703057) (lf 9371729701549977747484) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 8043618185729653817398) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 1157555959406379078) (lf 16980549845) (lf 16980549845))) (node (node (lf 1252047979033067543) (lf 9297843639466133225488) (lf 9002902903167637831702) (lf 1252047979033067543)) (node (lf 12416524441) (lf 8043555122140730982430) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 9150666034429723279432) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 891787497707831304) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069845) (lf 9372026932528314974224) (lf 9224317882944665042980) (lf 51129237069845)) (node (lf 17114325175) (lf 9371783751342576058408) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 725157614727577612) (lf 8523604059) (lf 8523604059)) (node (lf 3260687) (lf 9224011624975863758860) (lf 3260687) (lf 3260687))) (node (node (lf 1425576) (lf 8043600154838469885976) (lf 1425576) (lf 1425576)) (node (lf 128107668906121) (lf 7379508373079091216430) (lf 128107668906121) (lf 128107668906121)) (node (lf 136355549880488) (lf 137449758998548) (lf 136355549880488) (lf 136355549880488)) (node (lf 3391797) (lf 6051207674188580175886) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1204357) (lf 3522871) (lf 8781325797102559870990) (lf 1204357)) (node (lf 57727112224777) (lf 7822257240352062128152) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 7822257252446690033710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 909419) (lf 891801246972297238) (lf 909419) (lf 909419))) (node (node (lf 25840603766799) (lf 3309929) (lf 891802890870751252) (lf 25840603766799)) (node (lf 11879686313) (lf 8043591149838238384156) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 8043681236124437119030) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641074869) (lf 1157562556476244038) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100615985504407) (lf 6862891436130552741904) (lf 9002956946363166375958) (lf 100615985504407)) (node (lf 33539064487963) (lf 7527055295275178770462) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901717) (lf 9298113888429124780108) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 1107960283042840584) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 6420169582758764707864) (lf 9076870031144286797860) (lf 85837127663781805736280084)) (node (lf 516157) (lf 7600977385056530694184) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 725164211797442572) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 945832893064839180) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92919001325701) (lf 3162439) (lf 9002749776382260445198) (lf 92919001325701)) (node (lf 7181033517) (lf 9298077831044803428376) (lf 7181033517) (lf 7181033517)) (node (lf 1679501) (lf 6863008549512073887796) (lf 1679501) (lf 1679501)) (node (lf 69826572574767) (lf 891801247240732698) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927837191354318991) (lf 3211639) (lf 1071965570347876372) (lf 927837191354318991)) (node (lf 64324987412501) (lf 9150422815860589019164) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433429) (lf 9371909859828724056118) (lf 7852433429) (lf 7852433429)) (node (lf 136905775308983) (lf 1157559260223012968) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84626873552489231146975240) (lf 9297870661063897497616) (lf 9076536759274302636058) (lf 84626873552489231146975240)) (node (lf 137451705696443) (lf 7896026205547059920926) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 9150666041026793046100) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747966) (lf 738665109035188232) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52231030431771) (lf 6641539518842936737816) (lf 1071984262045827122) (lf 52231030431771)) (node (lf 1564849) (lf 7379508371979579588652) (lf 1564849) (lf 1564849)) (node (lf 1056863) (lf 1107974028415385612) (lf 1056863) (lf 1056863)) (node (lf 3277083) (lf 8781343810401557757964) (lf 3277083) (lf 3277083)))) (node (node (node (lf 122891) (lf 3195219) (lf 8781596013080202592270) (lf 122891)) (node (lf 97318390243469) (lf 9372080980121890029592) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 7896107282434980642868) (lf 16040845519) (lf 16040845519)) (node (lf 13577380161132323012656) (lf 945846092506480676) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 97316511015049) (lf 3342715) (lf 1108019656671526932) (lf 97316511015049)) (node (lf 65424633258007) (lf 8043735265026314502172) (lf 65424633258007) (lf 65424633258007)) (node (lf 47834326425623) (lf 9371873833230728282170) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641107641) (lf 630578715964833800) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 50029725442059) (lf 7822230214356251344912) (lf 8781596019677272358938) (lf 50029725442059)) (node (lf 12685107381) (lf 7896125284738862252062) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 88521021857818) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 9076689871766028861448) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843072142) (lf 7379472332187444281368) (lf 9003056051943247773766) (lf 8191210140627843072142)) (node (lf 21743894600) (lf 8855274919476792344620) (lf 21743894600) (lf 21743894600)) (node (lf 1826977) (lf 1098956383061966862) (lf 1826977) (lf 1826977)) (node (lf 3227941) (lf 1125976880844259340) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112709673787525) (lf 3318163) (lf 945838390622994452) (lf 112709673787525)) (node (lf 16040452239) (lf 9371657643955939688476) (lf 16040452239) (lf 16040452239)) (node (lf 7583965201) (lf 8043744285419708792884) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 127554154201138) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243022086335823893) (lf 5829855753602429288464) (lf 9076536757075279380502) (lf 1243022086335823893)) (node (lf 8120639541) (lf 7895963155152276619294) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 9372080998813587701818) (lf 135804116164759) (lf 135804116164759)) (node (lf 67627146502203) (lf 7305550239107557474312) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 102815008776339) (lf 9150485859658302554128) (lf 1125990074983792676) (lf 102815008776339)) (node (lf 4228309039) (lf 7895981175048344272936) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 891787501667663880) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 9224479997138087886856) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 7527082313574408159256) (lf 9224471030620763357266) (lf 99517413531813)) (node (lf 7047028807) (lf 8043735273822407524396) (lf 7047028807) (lf 7047028807)) (node (lf 66527500509225) (lf 115457378631700) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457325) (lf 693632409685622798) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 11074117765) (lf 3375425) (lf 693632411296284686) (lf 11074117765)) (node (lf 11879653541) (lf 9371783742546483036184) (lf 11879653541) (lf 11879653541)) (node (lf 14631420108) (lf 9297996778346138517550) (lf 14631420108) (lf 14631420108)) (node (lf 16174915757) (lf 1157540563022135318) (lf 16174915757) (lf 16174915757))) (node (node (lf 43432789794827) (lf 3285391) (lf 1098968476816801812) (lf 43432789794827)) (node (lf 16174686377) (lf 7379517370382741323804) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 7822338321638029361206) (lf 14698602707) (lf 14698602707)) (node (lf 69827109511255) (lf 1071972170840522834) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118208171532435) (lf 8043483056850111528976) (lf 9224416954439885979670) (lf 118208171532435)) (node (lf 67624193450035) (lf 6715425577628246376478) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901657) (lf 9372081008709192351820) (lf 8120901657) (lf 8120901657)) (node (lf 16980598973) (lf 7305586267904576503816) (lf 16980598973) (lf 16980598973))) (node (node (lf 121508719730843) (lf 7526974227183351070744) (lf 9224480012531250675748) (lf 121508719730843)) (node (lf 1056831) (lf 9371864816135868874792) (lf 1056831) (lf 1056831)) (node (lf 14967070927) (lf 88520081686540) (lf 14967070927) (lf 14967070927)) (node (lf 3293461) (lf 1107962482066096140) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110511187435657) (lf 3293511) (lf 945833992576712718) (lf 110511187435657)) (node (lf 7181131823) (lf 9298086838244058185752) (lf 7181131823) (lf 7181131823)) (node (lf 61028197523471) (lf 7822239241346715402292) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584176538449985582) (lf 1071945232335880218) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 26939175854093) (lf 3342711) (lf 1044950569250865172) (lf 26939175854093)) (node (lf 93091568025198314593337364) (lf 7822320292945868685340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854716114) (lf 7822320309438543102010) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310192311) (lf 1157562558757945448) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84628054252200188107194376) (lf 6641602564839673528336) (lf 1044919782925025306) (lf 84628054252200188107194376)) (node (lf 137451705688218) (lf 7527109338470707314718) (lf 137451705688218) (lf 137451705688218)) (node (lf 12765570287955625000986) (lf 9298140915524447191126) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 140204578824383) (lf 9224110701968642834440) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86441664369572614550798358) (lf 7600770210677578252312) (lf 1099009158747635762) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 7896017206044386557996) (lf 1548465) (lf 1548465)) (node (lf 1056861) (lf 88520215658510) (lf 1056861) (lf 1056861)) (node (lf 3440925) (lf 738667308058443788) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42332338626571) (lf 3342675) (lf 9003056021156922195982) (lf 42332338626571)) (node (lf 12684992677) (lf 6641539521041959993372) (lf 12684992677) (lf 12684992677)) (node (lf 131405532684431) (lf 7822338320538517733428) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194321) (lf 1071946882073083940) (lf 16175194321) (lf 16175194321))) (node (node (lf 6493974569610265067656) (lf 3441021) (lf 693636809342795798) (lf 6493974569610265067656)) (node (lf 12416639127) (lf 9298122869240100470812) (lf 12416639127) (lf 12416639127)) (node (lf 103366625961301253300994070) (lf 9371900854828492554298) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445854497302006923448) (lf 630578717978099720) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50031738740763) (lf 7527091316375616405520) (lf 9003056027753991962650) (lf 50031738740763)) (node (lf 12685058221) (lf 8043735266125826129950) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 1157502079175065608) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 9002956938666584981512) (lf 3219847) (lf 3219847))) (node (node (lf 270361) (lf 9297933715856727310360) (lf 9224444002425929318470) (lf 270361)) (node (lf 47834058006599) (lf 8043681230626878980140) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 88520752545812) (lf 1810593) (lf 1810593)) (node (lf 3375401) (lf 9076689873965052117004) (lf 3375401) (lf 3375401)))) (node (node (node (lf 95118293049477) (lf 3473761) (lf 1107967979624251412) (lf 95118293049477)) (node (lf 3288719377) (lf 6641602571436743295004) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 9371927873127721943092) (lf 14027448465) (lf 14027448465)) (node (lf 1675407239156768852) (lf 141303753916466) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1237015) (lf 6641512492847125954576) (lf 1071939182068645910) (lf 1237015)) (node (lf 12416639157) (lf 6641602572536254922782) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 8855392028460266979400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140443) (lf 9002650693891923230728) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 981871590655615122) (lf 7896161305839299887120) (lf 9002902910864219226148) (lf 981871590655615122)) (node (lf 8523341871) (lf 8043591156435308150824) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 1044923633363648520) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 639588116256112652) (lf 3211529) (lf 3211529))) (node (node (lf 810742502202318980) (lf 9297969744653746339864) (lf 9224480053213180903534) (lf 810742502202318980)) (node (lf 7047094345) (lf 8043744281021662281772) (lf 7047094345) (lf 7047094345)) (node (lf 1621361843598065704) (lf 130852689133588) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162419) (lf 945833992576466958) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 40133852274697) (lf 3506497) (lf 9002704740385986658318) (lf 40133852274697)) (node (lf 11879653513) (lf 8043681219631762702360) (lf 11879653513) (lf 11879653513)) (node (lf 1679437) (lf 8043735274921919152174) (lf 1679437) (lf 1679437)) (node (lf 16107798700) (lf 1157559254720086038) (lf 16107798700) (lf 16107798700))) (node (node (lf 9961593105864873598986) (lf 3441009) (lf 115454224252948) (lf 9961593105864873598986)) (node (lf 168228903354419) (lf 8043600157037493141532) (lf 168228903354419) (lf 168228903354419)) (node (lf 981902380739747986) (lf 7822347328837284118582) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1684415537923154006) (lf 1157559258746617938) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 963857191877664914) (lf 6420178585559972954128) (lf 9224470997635414523926) (lf 963857191877664914)) (node (lf 3959840795) (lf 7600869293167915466782) (lf 3959840795) (lf 3959840795)) (node (lf 14564384921) (lf 9372026966613175435342) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 6051225685288554807304) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615939724) (lf 8043483061248158040088) (lf 1098987168514752562) (lf 8117414157133615939724)) (node (lf 466993) (lf 9371900844932887904296) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 945844441829752844) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 675616913275142156) (lf 3326231) (lf 3326231)))) (node (node (node (lf 900803498022609028) (lf 3490121) (lf 1107963581577969678) (lf 900803498022609028)) (node (lf 1342130966160048138) (lf 9298113859841822457880) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 12322920488879407095822) (lf 7379535397975390371892) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 140203773255855) (lf 1157560354500165658) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 26939175837705) (lf 3449251) (lf 1126015363751493652) (lf 26939175837705)) (node (lf 103366442524836) (lf 9371846795140289593372) (lf 103366442524836) (lf 103366442524836)) (node (lf 1761367) (lf 9371846811632964010042) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 1157562559160598638) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 972865490711134344) (lf 7895981161854204739600) (lf 1125984577425653786) (lf 972865490711134344)) (node (lf 4094124061) (lf 8043618172535514284062) (lf 4094124061) (lf 4094124061)) (node (lf 14832853203) (lf 9372026973210245202010) (lf 14832853203) (lf 14832853203)) (node (lf 2105473) (lf 1071931485487251464) (lf 2105473) (lf 2105473))) (node (node (lf 105014032031895) (lf 8855148807692109463576) (lf 1126034055449444402) (lf 105014032031895)) (node (lf 1515681) (lf 9297969755648862617644) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 1157509776159227918) (lf 729121) (lf 729121)) (node (lf 3359007) (lf 9076536751577721241612) (lf 3359007) (lf 3359007)))) (node (node (node (lf 24740957921293) (lf 3539285) (lf 9224443971639603740686) (lf 24740957921293)) (node (lf 1433647) (lf 7526983236581629083676) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 9371864822732938641460) (lf 5436465225) (lf 5436465225)) (node (lf 2023669) (lf 1107975676205760545) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 3359103) (lf 9002704744784033169430) (lf 10403111059)) (node (lf 16577388695) (lf 9371927859933582409756) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748119) (lf 8855419042361449857082) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979483) (lf 9002641686692668473352) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10404369013426366930954) (lf 7896044212248988041232) (lf 9224443978236673507354) (lf 10404369013426366930954)) (node (lf 16980091053) (lf 9298122870339612098590) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 74775447896072) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 9003056017858387312648) (lf 3285391) (lf 3285391))) (node (node (lf 1319065) (lf 7527055291976643887128) (lf 8781695129655400267858) (lf 1319065)) (node (lf 179226167328839) (lf 9371846803936382615596) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105553) (lf 90162369667092) (lf 2105553) (lf 2105553)) (node (lf 3506473) (lf 9002956940865608237068) (lf 3506473) (lf 3506473)))) (node (node (node (lf 774704907479523460) (lf 3162467) (lf 891797393312530452) (lf 774704907479523460)) (node (lf 7583703085) (lf 6862972507520915324956) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 7527109351664846848054) (lf 16174948553) (lf 16174948553)) (node (lf 16980582645) (lf 1157540566243360838) (lf 16980582645) (lf 16980582645))) (node (node (lf 47832447049751) (lf 7822104113566684741648) (lf 7748524306153106620438) (lf 47832447049751)) (node (lf 12416622761) (lf 7600833264370896437278) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 9298122893429356281928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114816731) (lf 693629111150739464) (lf 17114816731) (lf 17114816731))) (node (node (lf 1286173) (lf 9298122862643030704144) (lf 8781596025174830497828) (lf 1286173)) (node (lf 12819325087) (lf 9371765736944066543656) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1157559253780561928) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8781289767206029213708) (lf 3244301) (lf 3244301))) (node (node (lf 98967590576260) (lf 7600878297068635340824) (lf 98967590576260) (lf 98967590576260)) (node (lf 128107668906183) (lf 9150666019036560490540) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 135250735710228) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309875) (lf 1107963581577723918) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1188989886728962057) (lf 3195205) (lf 7305649321597894688782) (lf 1188989886728962057)) (node (lf 15637749897) (lf 7600977376260437671960) (lf 15637749897) (lf 15637749897)) (node (lf 1712333) (lf 9298140893534214635566) (lf 1712333) (lf 1712333)) (node (lf 69826572574827) (lf 738678859909857306) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113811198828687) (lf 3539313) (lf 135247849472020) (lf 113811198828687)) (node (lf 31339638579237) (lf 7600896313666168111132) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433491) (lf 9298113876334496874550) (lf 7852433491) (lf 7852433491)) (node (lf 16712130775) (lf 1126015366369067090) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 7526983229984559317008) (lf 7748371185964799000602) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 6863008537417445982238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 9298122900026426048596) (lf 16711885001) (lf 16711885001)) (node (lf 69827243663455) (lf 8559982879317617229832) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 34636696870935) (lf 9371648634557661675544) (lf 1071972167417741362) (lf 34636696870935)) (node (lf 1056817) (lf 6641611587432091074604) (lf 1056817) (lf 1056817)) (node (lf 17114587295) (lf 1071933684510367756) (lf 17114587295) (lf 17114587295)) (node (lf 3473689) (lf 693631311784656908) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006739467) (lf 3539277) (lf 9002902898769591320590) (lf 1006739467)) (node (lf 4094009381) (lf 9371909843336049639448) (lf 4094009381) (lf 4094009381)) (node (lf 14027448463) (lf 8043618184630142189620) (lf 14027448463) (lf 14027448463)) (node (lf 1144046262788145326) (lf 90168610930724) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 1126027458379579412) (lf 82209907429036952849072140)) (node (lf 134153036538020) (lf 9298077833243826683932) (lf 134153036538020) (lf 134153036538020)) (node (lf 65426915254295) (lf 9298077849736501100602) (lf 65426915254295) (lf 65426915254295)) (node (lf 113643749955257345633878072) (lf 1157562559563251828) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 9297933711458680799248) (lf 9002902905366661087258) (lf 1269787)) (node (lf 8389107765) (lf 9371783745845017919518) (lf 8389107765) (lf 8389107765)) (node (lf 16846151899) (lf 9372081032898448162936) (lf 16846151899) (lf 16846151899)) (node (lf 1056881) (lf 7748524298456525225992) (lf 1056881) (lf 1056881))) (node (node (lf 7010483411371519295630) (lf 7379454317788934766616) (lf 9002956972751445442630) (lf 7010483411371519295630)) (node (lf 2105505) (lf 7822239236948668891180) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 945844441963970574) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 1044912086343630860) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9887652997286160605194) (lf 3359067) (lf 693636807732150292) (lf 9887652997286160605194)) (node (lf 11879702671) (lf 8043492070646436053020) (lf 11879702671) (lf 11879702671)) (node (lf 7583965261) (lf 7896161325630509187124) (lf 7583965261) (lf 7583965261)) (node (lf 2023635) (lf 1157562554194542628) (lf 2023635) (lf 2023635))) (node (node (lf 29139004497941) (lf 3473791) (lf 7748371183765775745046) (lf 29139004497941)) (node (lf 3825655833) (lf 6862945487022662680606) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 9298239979323086733370) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727731871803) (lf 5534662808028219293704) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120407194837147) (lf 7527172381168909221904) (lf 945846087204618276) (lf 120407194837147)) (node (lf 4228341815) (lf 9371927861033094037534) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 738678858701897736) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 9076870015751124008968) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681447624741) (lf 9297942723055982067736) (lf 9003083080138081812562) (lf 1315079681447624741)) (node (lf 14362935495) (lf 9371864818334892130348) (lf 14362935495) (lf 14362935495)) (node (lf 1908841) (lf 17247387668) (lf 1908841) (lf 1908841)) (node (lf 3260715) (lf 9224443970540092112908) (lf 3260715) (lf 3260715)))) (node (node (node (lf 918828892453707908) (lf 3309923) (lf 1098962979258581012) (lf 918828892453707908)) (node (lf 11879702701) (lf 6862999529118679597084) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 9371783759039157452854) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549813) (lf 1098987168514752545) (lf 16980549813) (lf 16980549813))) (node (node (lf 1252047979033116695) (lf 9371630615761105649680) (lf 9076689879462610255894) (lf 1252047979033116695)) (node (lf 16711622825) (lf 9297933719155262193694) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 9372026963314640552008) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084829) (lf 945830694041583624) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 33537051025421) (lf 9372080975723843518480) (lf 8781695104366632828964) (lf 33537051025421)) (node (lf 12819226783) (lf 7822320299542938452008) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 88520081440780) (lf 6376087583) (lf 6376087583)) (node (lf 3375377) (lf 693631310173995020) (lf 3375377) (lf 3375377))) (node (node (lf 1491112) (lf 9297978751853001097240) (lf 1491112) (lf 1491112)) (node (lf 1044953874766045382) (lf 7896017207143898185774) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131957033337000) (lf 725164212468531222) (lf 131957033337000) (lf 131957033337000)) (node (lf 3424565) (lf 675618012786769934) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1196164) (lf 3391803) (lf 9076473702282449567758) (lf 1196164)) (node (lf 10920724719606218129416) (lf 7896044216647034552344) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1044953874766045320) (lf 8043618181331607306286) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1007723) (lf 1157533965952270358) (lf 1007723) (lf 1007723))) (node (node (lf 43432789811215) (lf 3342697) (lf 945846087204503572) (lf 43432789811215)) (node (lf 11879686289) (lf 9297969746852769595420) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 9298059833138968330294) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 1044950569250865185) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171548823) (lf 7379400270195359711248) (lf 9076743922658138800150) (lf 118208171548823)) (node (lf 4094124059) (lf 7822203200455068467230) (lf 4094124059) (lf 4094124059)) (node (lf 5973385241) (lf 9371900864724097204300) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 1125974681820758024) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736280076) (lf 6641530511643681980440) (lf 9224443983734231646244) (lf 85837127663781805736280076)) (node (lf 516153) (lf 7822338313941447966760) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 738667307118895116) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 1044912086343385100) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110511187370117) (lf 3211591) (lf 9076536752677232869390) (lf 110511187370117)) (node (lf 7181131821) (lf 9371864807339775852568) (lf 7181131821) (lf 7181131821)) (node (lf 1695823) (lf 7379517383576880857140) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 945844442769276954) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113261375897743) (lf 3252619) (lf 1098987168514752532) (lf 113261375897743)) (node (lf 33538661720085) (lf 9297996768450533867548) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 9372026953419035902006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783959) (lf 1108013062487457896) (lf 17114783959) (lf 17114783959))) (node (node (lf 84628054144109948558278664) (lf 6346436645261274316816) (lf 9224110711864247484442) (lf 84628054144109948558278664)) (node (lf 1126004373065261210) (lf 8043600158137004769310) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195803) (lf 9372026969911710318676) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634616894) (lf 7748371176069194350600) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882882575) (lf 6862900447727854010392) (lf 1099005860212703282) (lf 52228882882575)) (node (lf 1564833) (lf 7527082324569524437036) (lf 1564833) (lf 1564833)) (node (lf 778273) (lf 1157560353560641548) (lf 778273) (lf 778273)) (node (lf 3293467) (lf 9002704739286475030540) (lf 3293467) (lf 3293467)))) (node (node (node (lf 221195) (lf 3227987) (lf 9002956941965119864846) (lf 221195)) (node (lf 11879686309) (lf 6198817663272125448220) (lf 11879686309) (lf 11879686309)) (node (lf 14966972559) (lf 8043681235024925491252) (lf 14966972559) (lf 14966972559)) (node (lf 111225898279995991730552880) (lf 945846090358997028) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114908697059465) (lf 3375485) (lf 1126034055449444372) (lf 114908697059465)) (node (lf 11437260579666835947542) (lf 9298113862040845713436) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 65426781003799) (lf 7896161328929044070458) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812360920) (lf 5534653800828964536328) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738724379) (lf 8043591143241168617488) (lf 9002956948562189631514) (lf 50031738724379)) (node (lf 12685107373) (lf 8043699237328807100446) (lf 12685107373) (lf 12685107373)) (node (lf 16846119067) (lf 134151224172660) (lf 16846119067) (lf 16846119067)) (node (lf 3162371) (lf 9224263824355973709832) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 7527046284777389129752) (lf 9076843028238220197958) (lf 1318945)) (node (lf 21743960136) (lf 9297996777246626889772) (lf 21743960136) (lf 21743960136)) (node (lf 1810649) (lf 1157559254183215118) (lf 1810649) (lf 1810649)) (node (lf 3260709) (lf 7748524300655548481548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 95118293082253) (lf 3375457) (lf 1044917583901540372) (lf 95118293082253)) (node (lf 1071961176731410574) (lf 6862945485923151052828) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448525) (lf 9298122882434240004148) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 134151224066098) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243039678521868309) (lf 6198790635077291409424) (lf 9224110709665224228886) (lf 1243039678521868309)) (node (lf 3825541145) (lf 8043537107742221467678) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 9298077857433082495048) (lf 135804653068487) (lf 135804653068487)) (node (lf 13946297033705294348346) (lf 7748272096877392019464) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 120407194820755) (lf 9298059812248247402512) (lf 7748524313849688014884) (lf 120407194820755)) (node (lf 4228309023) (lf 7527055300772736909352) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 1157533965012746248) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 639588114242846732) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 7822230218754297856024) (lf 9224444021117626990696) (lf 95119098552453)) (node (lf 4899528713) (lf 8855392013067104190508) (lf 4899528713) (lf 4899528713)) (node (lf 1621361844068098120) (lf 141301337702420) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522861) (lf 738668406630416398) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 90169349832837) (lf 3408193) (lf 7748326143371455447054) (lf 90169349832837)) (node (lf 12416524453) (lf 7527172385566955733016) (lf 12416524453) (lf 12416524453)) (node (lf 1687756) (lf 9371783754641110941742) (lf 1687756) (lf 1687756)) (node (lf 16980222125) (lf 1044923634303172630) (lf 16980222125) (lf 16980222125))) (node (node (lf 9961448981879765196810) (lf 3309935) (lf 1107975676205760532) (lf 9961448981879765196810)) (node (lf 16174686353) (lf 7527091322972686172188) (lf 16174686353) (lf 16174686353)) (node (lf 120410953375891) (lf 7896125297933001785398) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827109511223) (lf 1157555960211685458) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782145171) (lf 9150287701274697891856) (lf 9003083047152732979222) (lf 118209782145171)) (node (lf 4228341787) (lf 6862999530218191224862) (lf 4228341787) (lf 4228341787)) (node (lf 14564384981) (lf 7896161339924160348238) (lf 14564384981) (lf 14564384981)) (node (lf 139105067049149) (lf 7748308125674411048968) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 846764701413228684) (lf 7600761203478323494936) (lf 945864778902454322) (lf 846764701413228684)) (node (lf 499769) (lf 7896161319033439420456) (lf 499769) (lf 499769)) (node (lf 17114587355) (lf 891789696731193356) (lf 17114587355) (lf 17114587355)) (node (lf 3326229) (lf 1125976880844013580) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110512261177481) (lf 3342663) (lf 1044913185855258638) (lf 110512261177481)) (node (lf 7181131787) (lf 9371873814539030609944) (lf 7181131787) (lf 7181131787)) (node (lf 61029271330831) (lf 7896026217641687826484) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735759) (lf 1098966830100152346) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44531361898509) (lf 3375481) (lf 1071972167417741332) (lf 44531361898509)) (node (lf 93091568025198314593222676) (lf 7896107269240841109532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134154915848402) (lf 7896107285733515526202) (lf 134154915848402) (lf 134154915848402)) (node (lf 1144050661371592886) (lf 1157559260625666158) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 119307280507017) (lf 6862963493724590800912) (lf 1071941381091901466) (lf 119307280507017)) (node (lf 1548349) (lf 7600896314765679738910) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 9371927891819419615318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099733975230) (lf 891787497708077064) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664369572614550798350) (lf 7822131139562495524888) (lf 1108016358136594482) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 8043591158634331406380) (lf 1548449) (lf 1548449)) (node (lf 761889) (lf 141296773791758) (lf 761889) (lf 761889)) (node (lf 3473693) (lf 7305649320498383061004) (lf 3473693) (lf 3473693)))) (node (node (node (lf 24740957888523) (lf 3391829) (lf 9076842997451894620174) (lf 24740957888523)) (node (lf 11611185293) (lf 6715326497336932417564) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125265038) (lf 7896125296833490157620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175145169) (lf 1098968476816801825) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 7305604289999667413014) (lf 7674638256168252850316)) (node (lf 16577405111) (lf 8855419025868775440412) (lf 16577405111) (lf 16577405111)) (node (lf 103367511432038939215151126) (lf 8043744288718243676218) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854496202495295672) (lf 7305541231908302716936) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50031738707979) (lf 9371765723749927010320) (lf 9076843004048964386842) (lf 50031738707979)) (node (lf 12685058205) (lf 9298113863140357341214) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 725157614459142152) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 9076743914961557405704) (lf 3227907) (lf 3227907))) (node (node (lf 270353) (lf 6641611576436974796824) (lf 9076897071433748742214) (lf 270353)) (node (lf 1468220762757857351) (lf 8855337969871575646252) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 88521021014036) (lf 1777873) (lf 1777873)) (node (lf 3408169) (lf 9224263826554996965388) (lf 3408169) (lf 3408169)))) (node (node (node (lf 112710479093893) (lf 3490145) (lf 1125982378402168852) (lf 112710479093893)) (node (lf 7583703087) (lf 6862963500321660567580) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 9372026952319524274228) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768820) (lf 137449758998578) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 30238650343447) (lf 6862873421732043227152) (lf 1098960780235522070) (lf 30238650343447)) (node (lf 12416639145) (lf 6862963501421172195358) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 9150539933640156676168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599003) (lf 9076437670186895654920) (lf 16980599003) (lf 16980599003))) (node (node (lf 981886983952629915) (lf 8043735258429244735504) (lf 9076689887159191650340) (lf 981886983952629915)) (node (lf 8523341855) (lf 6863008542915004121128) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 1157552656710696968) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 7305550241306580729868) (lf 3293449) (lf 3293449))) (node (node (lf 98967590600869) (lf 9371756720948718764056) (lf 98967590600869) (lf 98967590600869)) (node (lf 5436416009) (lf 9298122878036193493036) (lf 5436416009) (lf 5436416009)) (node (lf 13282196226605859799080) (lf 134148203487252) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3195187) (lf 1044913185855012878) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 40134926016521) (lf 3522881) (lf 9076491716680959082510) (lf 40134926016521)) (node (lf 15637815465) (lf 8855337958876459368472) (lf 15637815465) (lf 15637815465)) (node (lf 5436448781) (lf 9298113871936450363438) (lf 5436448781) (lf 5436448781)) (node (lf 138554572898476) (lf 1157560354231730198) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 96217938927759) (lf 3457393) (lf 127550328553492) (lf 96217938927759)) (node (lf 168229171789875) (lf 9371765730346996776988) (lf 168229171789875) (lf 168229171789875)) (node (lf 1744981) (lf 9298086854736732602422) (lf 1744981) (lf 1744981)) (node (lf 1684412239320891446) (lf 1108000967859552338) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 963870386017198226) (lf 6641539514444890226704) (lf 9224480004834669281302) (lf 963870386017198226)) (node (lf 8254873651) (lf 7822230222052832739358) (lf 8254873651) (lf 8254873651)) (node (lf 14564368585) (lf 9372081009808703979598) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 693629112761401352) (lf 2089087) (lf 2089087))) (node (node (lf 990895282853224588) (lf 8855139800492854706200) (lf 1107994367903711282) (lf 990895282853224588)) (node (lf 466977) (lf 8043744278822639026216) (lf 466977) (lf 466977)) (node (lf 14967038111) (lf 1157540562351046668) (lf 14967038111) (lf 14967038111)) (node (lf 3375385) (lf 7305586270103599759372) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294115631236) (lf 3539273) (lf 1125977980355887118) (lf 900812294115631236)) (node (lf 1342130966965354506) (lf 9371900836136794882072) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 100949364644900102929432590) (lf 7527109350565335220276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654084813006) (lf 1125988427864424474) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 44531361882121) (lf 3473785) (lf 1071984262045827092) (lf 44531361882121)) (node (lf 1098981675520925860) (lf 7822338307344378200092) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106587207) (lf 7822338323837052616762) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 1108019656671526945) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972878685320454294) (lf 8043555114444149587984) (lf 7748524308352129875994) (lf 972878685320454294)) (node (lf 8389107771) (lf 8855274911780210950174) (lf 8389107771) (lf 8389107771)) (node (lf 16846135515) (lf 9372081016405773746266) (lf 16846135515) (lf 16846135515)) (node (lf 1056895) (lf 1098953083654127624) (lf 1056895) (lf 1056895))) (node (node (lf 122606218076311) (lf 9297870665461944008728) (lf 1126035154961088562) (lf 122606218076311)) (node (lf 2105529) (lf 9371756731943835041836) (lf 2105529) (lf 2105529)) (node (lf 1056849) (lf 738678859104550926) (lf 1056849) (lf 1056849)) (node (lf 3408159) (lf 9224110704167666089996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42333143965709) (lf 3359063) (lf 9076897040647423164430) (lf 42333143965709)) (node (lf 7449600047) (lf 7600770212876601507868) (lf 7449600047) (lf 7449600047)) (node (lf 7583965263) (lf 7822347327737772490804) (lf 7583965263) (lf 7583965263)) (node (lf 2056437) (lf 1157560355171254308) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 3383707) (lf 9224065673668950442006) (lf 14161207443)) (node (lf 1107989974287310998) (lf 9372026939125384740892) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415303) (lf 9150566947541339553850) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979451) (lf 9076428662987640897544) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10404369013426501148682) (lf 8043618164838932889616) (lf 9224470999834437779482) (lf 10404369013426501148682)) (node (lf 16980091037) (lf 8855419026968287068190) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 141296371138568) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 9076842994153359736840) (lf 3293443) (lf 3293443))) (node (node (lf 1319057) (lf 7822203197156533583896) (lf 9003056058540317540434) (lf 1319057)) (node (lf 118211393167559) (lf 7822338316140471222316) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 90170758299668) (lf 1712289) (lf 1712289)) (node (lf 3522857) (lf 9076743917160580661260) (lf 3522857) (lf 3522857)))) (node (node (node (lf 918820095555379332) (lf 3195235) (lf 945840589646282772) (lf 918820095555379332)) (node (lf 3288670225) (lf 7379481341585722294300) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 7822257256844736544822) (lf 14027399313) (lf 14027399313)) (node (lf 16712114389) (lf 1044943976006484038) (lf 16712114389) (lf 16712114389))) (node (node (lf 1252030385236410391) (lf 7895891089861657165840) (lf 8560181045397803286550) (lf 1252030385236410391)) (node (lf 12416622745) (lf 7822194193255813709854) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 9298140907827865796680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578660539) (lf 738665108095533064) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 15944730714125) (lf 9298140877041540218896) (lf 9002956954059747770404) (lf 15944730714125)) (node (lf 12819292335) (lf 7379535391378320605224) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 1107974028146950152) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 9002650696090946486284) (lf 3211535) (lf 3211535))) (node (node (lf 12282355881) (lf 7822239225953552613400) (lf 12282355881) (lf 12282355881)) (node (lf 119310502125705) (lf 9372026947921477763116) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835670185) (lf 141303753916436) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326259) (lf 1125977980355641358) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 84122371432581) (lf 3260741) (lf 7748371179367729233934) (lf 84122371432581)) (node (lf 128104447385737) (lf 7822338305145354944536) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432077) (lf 9371927869829187059758) (lf 14027432077) (lf 14027432077)) (node (lf 62129856929871) (lf 88521021210650) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95668115996815) (lf 3178869) (lf 137447141163028) (lf 95668115996815)) (node (lf 64325524299827) (lf 7822257242551085383708) (lf 64325524299827) (lf 64325524299827)) (node (lf 5704933397) (lf 9371900852629469298742) (lf 5704933397) (lf 5704933397)) (node (lf 16712130743) (lf 1157562557281550418) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 7822131135164449013776) (lf 8560027925209495666714) (lf 13745439023113)) (node (lf 138001394393243) (lf 7379517371482252951582) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 9371909876321398472788) (lf 14564270233) (lf 14564270233)) (node (lf 69827243663423) (lf 9002704737087451774984) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 52228882915351) (lf 6198817661073102192664) (lf 1098993765584617522) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 7600842279266732589100) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 1157555955514064908) (lf 778333) (lf 778333)) (node (lf 3490073) (lf 7305604284502109274124) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1812045835) (lf 3359055) (lf 9076689875064563744782) (lf 1812045835)) (node (lf 3020201997) (lf 9298140881439586730008) (lf 3020201997) (lf 3020201997)) (node (lf 14966972615) (lf 9297996781644673400884) (lf 14966972615) (lf 14966972615)) (node (lf 139654017433774) (lf 891802890870751265) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 1099009158747635732) (lf 82209907429036952849072136)) (node (lf 1098981675520925860) (lf 9371864809538799108124) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65427317907539) (lf 9371864826031473524794) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775554777) (lf 1126035157578367094) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 17044376608779) (lf 7379481334988652527632) (lf 9076689881661633511450) (lf 17044376608779)) (node (lf 4094009373) (lf 7822320294045380313118) (lf 4094009373) (lf 4094009373)) (node (lf 14967070875) (lf 88519813898248) (lf 14967070875) (lf 14967070875)) (node (lf 2105599) (lf 8560181037701221892104) (lf 2105599) (lf 2105599))) (node (node (lf 8191075032088930599054) (lf 7895963151853741735960) (lf 9076743949046417866822) (lf 8191075032088930599054)) (node (lf 9445588753034933305504) (lf 7379535393577343860780) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 1044923633766301710) (lf 1827033) (lf 1827033)) (node (lf 3522847) (lf 1071933684510507020) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9887797121270329483274) (lf 3391835) (lf 738672804676943892) (lf 9887797121270329483274)) (node (lf 16040468655) (lf 8855148809891132719132) (lf 16040468655) (lf 16040468655)) (node (lf 5436448785) (lf 8043735278220454035508) (lf 5436448785) (lf 5436448785)) (node (lf 2056403) (lf 108856349179937) (lf 2056403) (lf 2056403))) (node (node (lf 46731190542357) (lf 3506559) (lf 8560027923010472411158) (lf 46731190542357)) (node (lf 8120639543) (lf 7379454321087469649950) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068499) (lf 9372026955618059157562) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243630683) (lf 5682236760618164142088) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 102814874558611) (lf 7822320286348798918672) (lf 1071946878650040356) (lf 102814874558611)) (node (lf 4228341807) (lf 9372026940224896368670) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 88519813251080) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 9224443968341068857352) (lf 3416479) (lf 3416479))) (node (node (lf 160531650773029) (lf 6715425574329711493144) (lf 9076870056433054236754) (lf 160531650773029)) (node (lf 14362984647) (lf 7822347323339725979692) (lf 14362984647) (lf 14362984647)) (node (lf 66528037642313) (lf 108862456250388) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 9224470992137856385036) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1171471) (lf 3342691) (lf 1107970178647539732) (lf 1171471)) (node (lf 11879702697) (lf 7379508363183486566428) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 7527172402059630149686) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16443416757) (lf 1157559257941311558) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421443301523) (lf 5829873768000938803216) (lf 9224263832052555104278) (lf 87421443301523)) (node (lf 16711622809) (lf 6641611579735509680158) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 9372062992111659581512) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084797) (lf 1044909887320129544) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129237069837) (lf 5829873772398985314328) (lf 9003056033251550101540) (lf 51129237069837)) (node (lf 17114325167) (lf 7896107275837910876200) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 141296639574028) (lf 6376054863) (lf 6376054863)) (node (lf 3408145) (lf 738667307118788620) (lf 3408145) (lf 3408145))) (node (node (lf 1491118) (lf 9371765728147973521432) (lf 1491118) (lf 1491118)) (node (lf 972891882211819656) (lf 8043591159733843034158) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136355079848104) (lf 738678859641421846) (lf 136355079848104) (lf 136355079848104)) (node (lf 3506485) (lf 7305586271203111387150) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 9463472261) (lf 3522875) (lf 9224047654872394416142) (lf 9463472261)) (node (lf 10920940896786848227336) (lf 8043618169236979400728) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 14698537165) (lf 8855274920576303972398) (lf 14698537165) (lf 14698537165)) (node (lf 16980517069) (lf 945838390623084566) (lf 16980517069) (lf 16980517069))) (node (node (lf 43433863553039) (lf 3211631) (lf 1044925280483049492) (lf 43433863553039)) (node (lf 16174686381) (lf 9371756723147742019612) (lf 16174686381) (lf 16174686381)) (node (lf 118211795902611) (lf 9371846809433940754486) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982617780) (lf 1044950573076250706) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782161559) (lf 7822122127965194256400) (lf 9224317875248083648534) (lf 118209782161559)) (node (lf 8254890043) (lf 8043564129339985739806) (lf 8254890043) (lf 8254890043)) (node (lf 8120901705) (lf 9298122895628379537484) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824769596) (lf 6051207670890045292552) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85837127663781805736230924) (lf 6862891440528599253016) (lf 9076897052742051069988) (lf 85837127663781805736230924)) (node (lf 516145) (lf 7896125290236420390952) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 738678858970333196) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 1071933684510261260) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110512261111941) (lf 3227975) (lf 9224110705267177717774) (lf 110512261111941)) (node (lf 7181017099) (lf 7822347312344609701912) (lf 7181017099) (lf 7181017099)) (node (lf 61028331806791) (lf 7527091336166825705524) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 1157540563290570778) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1187857) (lf 3277175) (lf 1107994367903711252) (lf 1187857)) (node (lf 64324987297813) (lf 9371783744745506291740) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716114) (lf 9372062982216054931510) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 17114783927) (lf 1157560359734657128) (lf 17114783927) (lf 17114783927))) (node (node (lf 84628054252200188107210772) (lf 7379454313390888255504) (lf 891797393312727066) (lf 84628054252200188107210772)) (node (lf 1126004373065261210) (lf 9297978755151535980574) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694811) (lf 9372062998708729348180) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186097745982) (lf 8781388844198808289288) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86440483642843358226989070) (lf 7379409281792660979736) (lf 1108013059601662002) (lf 86440483642843358226989070)) (node (lf 2105535) (lf 7600869300864496861228) (lf 2105535) (lf 2105535)) (node (lf 761945) (lf 1125988426924900364) (lf 761945) (lf 761945)) (node (lf 3375389) (lf 9076491715581447454732) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1155085) (lf 3277139) (lf 9076743918260092289038) (lf 1155085)) (node (lf 11879686285) (lf 6346391615862070296604) (lf 11879686285) (lf 11879686285)) (node (lf 16040714383) (lf 9298059832039456702516) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161131920359472) (lf 1157552658589745188) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 97316510998665) (lf 3391869) (lf 1126035154961088532) (lf 97316510998665)) (node (lf 93696104730989123407855638) (lf 9371900838335818137628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907527) (lf 8043735281518988918842) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812360888) (lf 5682227753418909384712) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 32437673615371) (lf 6863008529720864587792) (lf 9076743924857162055706) (lf 32437673615371)) (node (lf 12685107357) (lf 8043708244528061857822) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675162) (lf 137449759055994) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 8560235080896750436360) (lf 3187075) (lf 3187075))) (node (node (lf 270367) (lf 7822194189957278826520) (lf 9224416980828165046342) (lf 270367)) (node (lf 21743960140) (lf 7822320301741961707564) (lf 21743960140) (lf 21743960140)) (node (lf 1810641) (lf 1125988427059118094) (lf 1810641) (lf 1810641)) (node (lf 3309861) (lf 8560181039900245147660) (lf 3309861) (lf 3309861)))) (node (node (node (lf 112710479126669) (lf 3408225) (lf 1071939182068416532) (lf 112710479126669)) (node (lf 3288719405) (lf 7379454319987958022172) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 9371909858729212428340) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 141303619682354) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1243039680132481045) (lf 6346364587667236257808) (lf 891795194289471510) (lf 1243039680132481045)) (node (lf 8120639529) (lf 9297915704756752678942) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 7896161336625625464904) (lf 122609976533143) (lf 122609976533143)) (node (lf 13946306040904549089338) (lf 8559928836122088685576) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 120409073901723) (lf 9371846788543219826704) (lf 8560181053094384680996) (lf 120409073901723)) (node (lf 8523341879) (lf 7379508369780556333096) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 945844441561317384) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 5682236762817187397644) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063557) (lf 7896017195049270280216) (lf 9076897093423981297774) (lf 99517145063557)) (node (lf 57729796874311) (lf 9298113870836938735660) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621361844068098088) (lf 127554154201108) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359023) (lf 78068681179150) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1122313) (lf 3440961) (lf 8559982882616152113166) (lf 1122313)) (node (lf 11342749833) (lf 7822320290746845429784) (lf 11342749833) (lf 11342749833)) (node (lf 1786060) (lf 8043699246124900122670) (lf 1786060) (lf 1786060)) (node (lf 16913400012) (lf 1157552657650221078) (lf 16913400012) (lf 16913400012))) (node (node (lf 9961593097067841052682) (lf 3375473) (lf 1125990074983677972) (lf 9961593097067841052682)) (node (lf 32439284441139) (lf 7822239228152575868956) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134419) (lf 9298077847537477845046) (lf 14430134419) (lf 14430134419)) (node (lf 66528440148023) (lf 1098993765584617505) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782210711) (lf 6198817656675055681552) (lf 9076870023447705403414) (lf 118209782210711)) (node (lf 8254906427) (lf 7379508364282998194206) (lf 8254906427) (lf 8254906427)) (node (lf 14564384969) (lf 9371900865823608832078) (lf 14564384969) (lf 14564384969)) (node (lf 16980549821) (lf 9002686722688942260232) (lf 16980549821) (lf 16980549821))) (node (node (lf 990879889489084556) (lf 7822122132363240767512) (lf 1044943972181000242) (lf 990879889489084556)) (node (lf 499761) (lf 8043735271623384268840) (lf 499761) (lf 499761)) (node (lf 14967070879) (lf 891801246301208588) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 5682272791614206427148) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110512261243017) (lf 3424585) (lf 1071934784022134798) (lf 110512261243017)) (node (lf 1342104577880981514) (lf 7896161310237346398232) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 12322920488879407095878) (lf 9297978767246163886132) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 140203907735727) (lf 1157559254988521498) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 26939175854089) (lf 3408249) (lf 1098993765584617492) (lf 26939175854089)) (node (lf 134702591025317) (lf 8043681221830785957916) (lf 134702591025317) (lf 134702591025317)) (node (lf 134155184283858) (lf 8043681238323460374586) (lf 134155184283858) (lf 134155184283858)) (node (lf 2039929) (lf 1157560360137310318) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007063) (lf 7379472327789397770256) (lf 1098962979258777626) (lf 119309428007063)) (node (lf 4094124085) (lf 7822257243650597011486) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185242) (lf 9372026971011221946454) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 9445881521099197104318) (lf 945830694041829384) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86441664369572614550765582) (lf 7895918115857467949080) (lf 1126030756914511922) (lf 86441664369572614550765582)) (node (lf 2105533) (lf 8855247897879028072492) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 725162012908371982) (lf 729169) (lf 729169)) (node (lf 3490077) (lf 7748371178268217606156) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42333143932939) (lf 3424597) (lf 9003083042754686468110) (lf 42333143932939)) (node (lf 12684992653) (lf 6862900449926877265948) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 8043699249423435006004) (lf 1712209) (lf 1712209)) (node (lf 16175145137) (lf 1098968479837356068) (lf 16175145137) (lf 16175145137))) (node (node (lf 7674638256168252850312) (lf 3506557) (lf 8559982887014198624278) (lf 7674638256168252850312)) (node (lf 12819292311) (lf 9150566931048665137180) (lf 12819292311) (lf 12819292311)) (node (lf 103367511432038939215052822) (lf 9298122885732774887482) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 7748263089678137262088) (lf 2056315) (lf 2056315))) (node (node (lf 10404224882845128286218) (lf 7379535378184181071888) (lf 9224416956638909235226) (lf 10404224882845128286218)) (node (lf 16980091061) (lf 9371900839435329765406) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 74769005445128) (lf 8389369947) (lf 8389369947)) (node (lf 3252619) (lf 9224317867551502254088) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 6862972505321892069400) (lf 9224471024023693590598) (lf 1319071)) (node (lf 179225630408775) (lf 9150485875051465343020) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105561) (lf 84671052595220) (lf 2105561) (lf 2105561)) (node (lf 3424553) (lf 8560235083095773691916) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112711552835717) (lf 3514795) (lf 738675003700232212) (lf 112711552835717)) (node (lf 3288703017) (lf 8043555121041219354652) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 9372080995515052818484) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 141304022384690) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47830836387863) (lf 7379382255796850196496) (lf 1107967979624480790) (lf 47830836387863)) (node (lf 12416639129) (lf 7379472335485979164702) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 9298113886230101524552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980598971) (lf 9224011622776840503304) (lf 16980598971) (lf 16980598971))) (node (node (lf 981886983818403986) (lf 9298113855443775946768) (lf 9224263839749136498724) (lf 981886983818403986)) (node (lf 12819325111) (lf 7379517376979811090472) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 1071945231127920648) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 7748272099076415275020) (lf 3326217) (lf 3326217))) (node (node (lf 94569275629700) (lf 7379517368183718068248) (lf 94569275629700) (lf 94569275629700)) (node (lf 7047028745) (lf 8855419034664868462636) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803273) (lf 134151224066068) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227955) (lf 1071934784021889038) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 40134926082057) (lf 3547567) (lf 9224065669270903930894) (lf 40134926082057)) (node (lf 12416524425) (lf 9298059816646293913624) (lf 12416524425) (lf 12416524425)) (node (lf 6241755149) (lf 9371900848231422787630) (lf 6241755149) (lf 6241755149)) (node (lf 16913105068) (lf 1125988427595989014) (lf 16913105068) (lf 16913105068))) (node (node (lf 113810124972175) (lf 3482023) (lf 130849266090004) (lf 113810124972175)) (node (lf 168229171806259) (lf 7379535384781250838556) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973385299) (lf 7896161326730020814902) (lf 5973385299) (lf 5973385299)) (node (lf 1684415537855774774) (lf 1157560358258262098) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 963870386419859607) (lf 6862900443329807499280) (lf 738675004639838234) (lf 963870386419859607)) (node (lf 67623924949019) (lf 7896017198347805163550) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 8043744303011894837332) (lf 16711885013) (lf 16711885013)) (node (lf 69827243729007) (lf 7305604282303086018568) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1302559) (lf 9150287705672744402968) (lf 1126008766681628722) (lf 1302559)) (node (lf 1056825) (lf 9372026945722454507560) (lf 1056825) (lf 1056825)) (node (lf 17114587343) (lf 1044912086343491596) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 7748308127873434304524) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900812294652502148) (lf 3391821) (lf 7748524301755060109326) (lf 900812294652502148)) (node (lf 1342130966965370890) (lf 8043744270026546003992) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 14027448519) (lf 7822257255745224917044) (lf 14027448519) (lf 14027448519)) (node (lf 139654084812974) (lf 1157562553523453978) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 44533509398537) (lf 3506553) (lf 1099005860212703252) (lf 44533509398537)) (node (lf 134153036562613) (lf 7896125283639350624284) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426915254355) (lf 7896125300132025040954) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950812216) (lf 1157560360539963508) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7969822190145161576584) (lf 8855211853688846254096) (lf 8560181047596826542106) (lf 7969822190145161576584)) (node (lf 4094074925) (lf 9150422816960100646942) (lf 4094074925) (lf 4094074925)) (node (lf 14832853147) (lf 9372063014101892137072) (lf 14832853147) (lf 14832853147)) (node (lf 1056893) (lf 1107960283043086344) (lf 1056893) (lf 1056893))) (node (node (lf 105014032031887) (lf 9371657641756916432920) (lf 8560235114981610897478) (lf 105014032031887)) (node (lf 1450145) (lf 7379517379178834346028) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 88520215904270) (lf 663585) (lf 663585)) (node (lf 3440927) (lf 891789696731332620) (lf 3440927) (lf 3440927)))) (node (node (node (lf 42334217707533) (lf 3424599) (lf 9224470993237368012814) (lf 42334217707533)) (node (lf 7449468943) (lf 7822131141761518780444) (lf 7449468943) (lf 7449468943)) (node (lf 5436465169) (lf 7896134304032744914996) (lf 5436465169) (lf 5436465169)) (node (lf 2007251) (lf 1125990074983677985) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 3408255) (lf 738672805616582678) (lf 14161240211)) (node (lf 1515577) (lf 9372080982320913285148) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 9298140900131284402234) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732002907) (lf 9224002615577585745928) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 87421711769747) (lf 9297996761853464100880) (lf 9224480007033692536858) (lf 87421711769747)) (node (lf 9298010295745849426076) (lf 9150566932148176764958) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241820701) (lf 725162012505718792) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 9224416946743304585224) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 7895990173451506008088) (lf 9076843034835289964626) (lf 1351717)) (node (lf 117661570236615) (lf 7896125292435443646508) (lf 117661570236615) (lf 117661570236615)) (node (lf 9445732885817342951584) (lf 141298250317844) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162411) (lf 9076842996352382992396) (lf 3162411) (lf 3162411)))) (node (node (node (lf 918828891648401540) (lf 3228003) (lf 1044919782924828692) (lf 918828891648401540)) (node (lf 7583703081) (lf 8043564128240474112028) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 7896044233139708969014) (lf 16174948497) (lf 16174948497)) (node (lf 16712114357) (lf 1157552660871446598) (lf 16712114357) (lf 16712114357))) (node (node (lf 1252047977422454807) (lf 8043465042451602014224) (lf 8781541974282720559126) (lf 1252047977422454807)) (node (lf 16711622837) (lf 7895981169550786134046) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 9371927884122838220872) (lf 1777753) (lf 1777753)) (node (lf 1144052860663316666) (lf 74770146295816) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 33537051025429) (lf 9371927853336512643088) (lf 9076743930354720194596) (lf 33537051025429)) (node (lf 12819292319) (lf 8043618178033072422952) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 1125988426656464904) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 9076437672385918910476) (lf 3244303) (lf 3244303))) (node (node (lf 12215238824) (lf 7896026202248525037592) (lf 12215238824) (lf 12215238824)) (node (lf 128106595147913) (lf 9372080991117006307372) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355549880520) (lf 137447141023764) (lf 136355549880520) (lf 136355549880520)) (node (lf 3375413) (lf 5682272792713718054926) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 92918464454789) (lf 3293509) (lf 8560027918612425900046) (lf 92918464454789)) (node (lf 8560118009301034107016) (lf 7896125281440327368728) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1810637) (lf 9372026949020989390894) (lf 1810637) (lf 1810637)) (node (lf 62129856929839) (lf 141297579343898) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 113260302041231) (lf 3277173) (lf 945864778902454292) (lf 113260302041231)) (node (lf 29140480991253) (lf 8043618171436002656284) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 8043744286519220420662) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672215) (lf 1071984265468428392) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 31337759301653) (lf 7895918111459421437968) (lf 8781388854094412939290) (lf 31337759301653)) (node (lf 138001528610971) (lf 7527091324072197799966) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 9298140914424935563348) (lf 16711884953) (lf 16711884953)) (node (lf 69826975227999) (lf 9076491713382424199176) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 34636696870927) (lf 6346391613663047041048) (lf 1108000964973576242) (lf 34636696870927)) (node (lf 1564861) (lf 6715425585324827770924) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 1098966829160628236) (lf 778329) (lf 778329)) (node (lf 3522841) (lf 7748326142271943819276) (lf 3522841) (lf 3522841)))) (node (node (node (lf 106507) (lf 3457359) (lf 9224263827654508593166) (lf 106507)) (node (lf 4094009357) (lf 9371927857734559154200) (lf 4094009357) (lf 4094009357)) (node (lf 16040714439) (lf 9371783757939645825076) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 891802896977936420) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849055752) (lf 3244411) (lf 1108016358136594452) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 7896134307331279798330) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456473) (lf 1157562559697469558) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 32437673631771) (lf 6862999522521609830416) (lf 9224263834251578359834) (lf 32437673631771)) (node (lf 8389107757) (lf 7896107270340352737310) (lf 8389107757) (lf 8389107757)) (node (lf 16846119123) (lf 88520082333708) (lf 16846119123) (lf 16846119123)) (node (lf 2105597) (lf 8781541966586139164680) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843104918) (lf 9371702677753190219800) (lf 9224317901636362715206) (lf 8191210140627843104918)) (node (lf 5704884297) (lf 7527109346167288709164) (lf 5704884297) (lf 5704884297)) (node (lf 1827025) (lf 1157552657113350158) (lf 1827025) (lf 1827025)) (node (lf 3178789) (lf 1098955282677383180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9887797121271134789642) (lf 3490139) (lf 82466727706644) (lf 9887797121271134789642)) (node (lf 12819226767) (lf 9150296715071022415900) (lf 12819226767) (lf 12819226767)) (node (lf 7583965257) (lf 9298113875234985246772) (lf 7583965257) (lf 7583965257)) (node (lf 137455464251602) (lf 108862456250418) (lf 137455464251602) (lf 137455464251602))) (node (node (lf 46732801155093) (lf 3539327) (lf 8781388851895389683734) (lf 46732801155093)) (node (lf 3825639465) (lf 7600815249972386922526) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631447) (lf 9298276008120105762874) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243630651) (lf 6051171642093026263048) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 120407060603027) (lf 7896107262643771342864) (lf 1098968476816916516) (lf 120407060603027)) (node (lf 4228341791) (lf 9372080983420424912926) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 891787497707937800) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 9076897037348888281096) (lf 3449251) (lf 3449251))) (node (node (lf 160532187643941) (lf 6862999526919656341528) (lf 9224444009022999085138) (lf 160532187643941)) (node (lf 1646665) (lf 8043708252224643252268) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 115454224113684) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326251) (lf 9224479999337111142412) (lf 3326251) (lf 3326251)))) (node (node (node (lf 17043571204107) (lf 3178857) (lf 1125984577425457172) (lf 17043571204107)) (node (lf 11879702673) (lf 7527082315773431414812) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 7822320307239519846454) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 1157560357452955718) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 100615582834835) (lf 6198808649475800924176) (lf 8560235088593331830806) (lf 100615582834835)) (node (lf 1531963) (lf 6862972508620426952734) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 9372081006510169096264) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227619420) (lf 1071931485487005704) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85835946946058649289785356) (lf 6198808653873847435288) (lf 9224416962136467374116) (lf 85835946946058649289785356)) (node (lf 17114325151) (lf 8043681228427855724584) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 725162012774154252) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 76969169551372) (lf 3440913) (lf 3440913))) (node (node (lf 1384489) (lf 7379535382582227583000) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747592) (lf 9297969756748374245422) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117024664621220008) (lf 88520752775190) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3359031) (lf 7748308128972945932302) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p37262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22dc3cec86f0f394bfe1368646a5fb0d040c34a958cca2a52976c7430e7e1842975c7430e7a4bac2ee92eca5d71d0c39e92eb19f54bee97a8864a5f316e497bc799116621a23b0c7610f014bd646a87b2a5e704ac3d48186a5e31a5c977c7ed114722f445152e7a4560a4a6b2cd6507de4b9a976c5e3172d4bae2ef8b80a5d31d0439f873d1a761a3c69852e787ca39da972c7430e8217fc39e8d3714822e5c67d85e3002e35b2913c665244d4b8e96181dea5c31d943c252dfa3fe176296ec7410e7e173c2e486870cae12a296dc5d307760ee401680d0a5b31d0c3a082110bf14b5e95c83c690e721cc2ec52d589fa1aea3d4c7a911921e5a969c76111294b4600582bca5931d0c3a085f9005e17da728c7430e823a8c728821d0bfd35966b283e31ad920c644b8830a567037c06e8a86a563002c00252af800e00123eac7650fa9329e0698004994b482441147c384f2118c05f44878e7a1d0465385cf0b92121c3e18503095232725b9c27908c6191a54ac33b0e0d1f0e24387430e7e183c308873d0b920eec1d787c316e62a54038819496e74abc39e8741194e1d0c652873f19521ccc2e783bb076a15741a087071946231c1c982e705d21d745b989fd112204e4323802f08be321a3e1c73d0e82329c39f8ca90b9e172433086630f85328e1a0855d0d761c1c457894d9192231a243c7430e7e183c30892af0e7a1d046538ca519521ccc2e483bb075e4ac45b982e704ee4b2424386bb115e22c43ae875f118e224c32385a908c61c1c4a6834100d24aca243c73d0e82329c2e783bb076a13f428185070a16328c64e8c8713fa121c09c802500094b2639f873d0e82329c65485cf0b92198433184b119394b0e3e3881f90c6207a958c7430e7e184439e8741194e32a41da83af074e195c32e926b1862199495f92c2a55f4b2432b92c90e7a1d0c6528741194e177c5b9873f19520ed4308926b18621994957865d257e31ea733ce6725623942965c61904c94b263a1873f2592184439e8743194a1d0465385df16e60ed41d792cb259f078c15e52cd8eca1e7a965c73d0e82329c39f8ca91862199474985cf0b92129c64e849d1be14b263a1873f0c22173c2e484a90e7a1d046538743194a177c5b9873f076a0ebc34392c783c60aca962cdf50d6237a2961c32318f54b060a286db1c6d4afe75d83151ccd4af692e88aea5770f0c95cc5d910324ade45d8872a47f0ee41d7923ea56b17241dd83af03294ace0ca8a94a5630a7c6f852af875e0e9c32e8322a55b1d0c39f860e908f120c3a8c001108e222c3a852ab836205aa954d1f910894a9e2e985cf000e10123a2c00100361d143b4c8bb0ed14a9627083dca547035c00252a1854e078294fc73d0b2e175a94ec5f10d994a6e2a8857524f129c694d8335066229c294dca6d067e2a9294cc4fd0e720b741b1868f252f0e7435c927b101d4a5623683fca4f349e40c35293874e17040e0415d82ba0012948c1d103214a3639a854b0dc216e49468724a51f16e492f928da4e62192945c34d03a2057c0c848d391a62354462528983a20d1c1b783bca50f145425552858cb20b52941cdd71baa0ef2940c80d073947c62ec91f1046549d693a839ca4ff078c10f527da4e61e9a914c76510e11e3e914878ea4f71d7c45852798b721ea44648866a4d349a40bf42a986b60aa2426c8c9109921b63b1886d0b7149de16c8691073a497c93ac80b24e7235446947f9917a1e3a154c32f05b20a3c1ce87f9055149c6156839d0ff31fe4464880ca4df146c36547a1914a1e826c4c5f50d99361e6c48d870779396e141834b03c6094272cce591cb60ef2936c1d3026e173c1de47fb91661fea935c1e306960ad2098c1d3026106ee0e781baa4d31ebc1ce87631025499e1b78320a4cb222c3ed413783a604da931c8a50eed1ca639a857f0e51498639a85830e51497e39a8728a4bb23243d4525b8e76191443ac39d112a225c4084855914a22fa41ec8d510a91e4646a883c8dc721d42ec46dd91161e4236bc73f0e7a1b5c36c86df0dc634d236bc73f0e7a1b7466c86d719c51b7636e86d119ad20ae431882aa4b3011492a9202a4af1d343d0475b8eb61f7a92ac7550fb91dd645e87748ea71fc43a992538ea20002928c7430e7a18d2927c4c1249b0f4c925c483104b209445e8842a4930f1c923c8190e8e49163a280008fb3206445d87ea8f8712ac64e474f8fb207743a787c2a487126c91847c98eb61f22920c60323f548fe12886108faf078490f87d6a47b4824420523b876a0ebc15b5205800248140f0478791761e1a91cc03d02ea054a91bc6650cc648d614a922b090148ce431884890f321e42ec52318bb2120443cc879245f222c423522d89060a5c915c84910c61fca914c8bd0fd9484e2ec9213052d489e06f8df0a44b05d4074522390f21762910c7eb243f22ec3df521da432486e90985d8a4330a8414a477191761dc290bc2a3242b176414a921390f2484644587f08e9b22943a6520fa3e608d2906c0c10141482e3a68000a41322ec40c520786260a5a3abc5d910f61d563ab8755000148163df88bb0e89480e0228236a4030f4c3a5c8250e961d263a48000a3ff21d48fec8bd104947ee2ec91f1046d47e645287d8a3ef1d3c8fac8770bb147ce2ec91f18fb247be4528876a3db117c13b85e10c89) (ReplayFast.packedGroup 6 0x1d74463873f1a720d042ae87330e0d04de39e8743118e1cfc69c83410aba1d0469b87330cc61c1a080ca9518d903f639e87430392042c3a08d370e66174c2e785c907760ee43cb88af01fa290428582e90252049c00780dd01a234944bc801319f6101425886610bb61aea07ec5cf07760ed409a88af02161cf43a087431a6e1ccc2e983bb0772069c69784fd01fa25e406886ad005200ac5cb85ff05ce36646f486b902ea06a207ec73d0e821d0c69b81a71a5e040417380fd172d040639e8743026e31b40d38d2f0e7a1d0c39988af0e8234dc27e85cf07760ed41d781390202002433e82bd0cc21aea080c3b50e7a1d043a18d3709fa1ccc1d7800502020adc33086b681fb0eec1da85cf02721cf43a087431a6e13f4433873f1a7215740e48733005e008c67d84610b7216045ae80fd0009069e39e8743101a1cfc69c834103921d0469b8733020a041c5ae848705ba0d941ce873d0e8604dc63687b50392042c3a08d370ba6173c1dd83b9076a04e4160875f12f200a406686ad0bfe01f46f48d9902ea069a3afc10b0e861cf413a8271172e396c5fa42c18e861cf4015802f12f209d45cb4137901a1ed43cb873f0e7a1d0c69c83410392042c3a08d370e66174c1dd83b905c60b04520875f0b3e13f42838d2f19f64c0c082810716ba121c1b2839d035e01f406689791a961d0c39e85cf076a0e1c13a80ab172e06bc0178b5d020a04da6a5c73d0e861d0469b875f0a0e33ec27e8d2f0b3e1e5c1608a4105c620343da873f1a720d040e4810b0e663604082810716ba121c1b2839d035e09d40578b97005e352a3afc73d0e861d0469b879705822904171873f1a72199445787330b9e0eec1da86b70d7604e409a867d02020012356c02900564baa0d4c8670f6a1cfc39e87431a7215740e4810b0e8234dc39985d307760ee4347848702062d742c085b9035201f405680cd12f1040639e87410e8634dc08080ff1a5e1a3c243467d804a008c97542c185c6072428580db024d042e39f873d0e8634e43a08d37008e1ab452081cb0a160ba433e8c6d246e1d7c91b82c10e7a1d0c0858b5d0d5a29040e585c907760ebc0c8813b02ba4af40028cdd118a057c1af87671a661ecc2bd81aaa57b1cfc39e87431a721d0469b867d18da199419d82c10e6605740028cdd02be34cc2a786db0e0548de39e874302162d743568a41076a0e9c07580ef01da34bc24386a905a9489e0e5855d01b64bf23f0d2c51be119f63a187410fc217e433e4e6b8ca60b526fac8970fa119f63f08df50e7a1d0c16087411a6e1ab452082e90a16011c39f8d390ba6173c1da83af080a003c018923b056607bc0328ad50aba0d0473380dd0cfa3492733c1cb25e537d616086ad006e4b923f0c3b5075e0acc0eb92d9041e078c39f873d0e8634e45fa833f02162d743a08d370d5a290417481cb008e1ccc2e985cf080a33ec6b283d91bea07d460f836904ce0e74406875d0fc209026fac73f0e7a1d0c69c833f02162d743a08d370d5a2904174850b03961ccc24381fd01da0d946fa897904e2004c407c39d0252203c3ccc8b30f3137d62e983bb0772026406742c18e7a1d0c3568a41076a0ebc00582c10fff0acc96e42c18e7e1cf43a18d390e8234dc2e785c9076a0ebc91b410b8e861cf439f8d390e8234dc1da83af074e042c16082d50212001400582b318da199496e8e6685831cf43a186ad14820ed41d787ff000a002c159865b0e821cfc2e785c9058212a434347ff8e7a1d0c1d385c10776042c16981bf02761a243a08d370d5a2904174850b0396011c39f8d390e66395406b8ad5058215741a08661030a4af435b410b8e7a1d0c3568a410216194c32d82c18e7e1cf43a18d390e8234dc2e785c9076a0ebc15b84ab244d042e243873d0e821d0c69b86ad14820ba428581cb008e1cfc69c85c907760ed41d7810b000a002c00382b318da19943ff80eb058206443afcad50aba036c97e87a9024d0b06075873f0e7a1d0c69c83af021600141da800b056631b419d8df5000e1d0469b86ad14820ba428581cb0e66174c1dd83b90362033c4bc8e6b024e376c6d68d550f320b04057875f2567203c1ce4e6b8e861cf40858005075e0ed400582b318da1ab4520873f01b62b54035806d0c291ffe96e8e131ae604746f8410b8e7a1d043a18d370b9e17041dd83a70ffe1a3c697810b09de035c0df47ff8e7a1d0c3568a410b9e17043ff80d301ae385427793048fff17041dd83a70ffe06fa72ac5c907760ebc0ab81909beb39ac3a1873d076a0ebc00582b31caa37d414f8c6c8fff03ac39e87410e8634dc3568a4105d2142c39f8d390e6617241dd83af074e4acc0c8866115aa1adc2ae8341115a22bc3b3875d0ffe231c164870306b61b3c983c32519b94ace39f873d0e8634e43a08d370b9e17241dd83b5075e035406982b7095606446368d25256619946f8530581e234ba91bc4b1057a489e692922718d938ce0e5812b017e21463cc88b30efd1d8e252876310a11ab6981930701d61d0c39e873f1a721d0469b873301fa4c1408080ff01aa034c5ae8ad51a5e121c35684fd0d1e0b741b28e331d2e39ac0a0813f246e1adc985c8b90592200e3b28802a60f4c1c002530991aa1ffa983c5cf07760ed40038138a60b17241dd83af2606034c0c8530387760ed42e78134a603)) (q (ReplayFast.packedGroup 6 0x199c69447c3896234a23c1c86f0f05121e13c8463017506960e181a516bd042e24385db0cc21cfc39e87411a761d0c39988750f86042c52182e90a161aec45888b31126203496d85f8901b176c07e873f0e7a1ccc5b9897a8217121c964810a8fa321bc44c8b728f87121c085873f0e7a1f0c9648a428f87011c085800f090e176c330873f0e7a1d0469d80fd0e66072c174850b0d7622c4459877f0fa21f0c4bd47d18e82042c24388750e8600b42fc47478e821f42085c4870bb6198439f873d0e8234ec39983bb0ba6173c1da83af0272290c43a874701d6203496e83fd021629e400582b294f31cf439f8a430776173c2e483af194e064456b80dd1a5212a4463c0d500091d1e43a873f0e7a1d0469d866107760ed42e7813914860ba424385db0e66142c35d88b11166224c46387650e8e0f5468a80fd08aa4b7424385db0e7e1cf439983b5075e0acc0f18bf704e6191a3a3c73d0e7e0eec1da85cf02721d1c52148c78e7e1cf41dd83b50b9e04e452186570b9e170427687478ca61cfc39e83b5074e1d1a43ac741090e1f463a185f6890f1cfc39e87411a7603f41dd85cf0b920ed41d787d10322065443a81391486121c67f85dd1bd235b4009811d12f6383c0308ca6890f1cfc39e83bb075e17243e8819503224a9c2434875875e17241dd87d1032a064439f873d000e121e00280d71caa034c5af8653090d1f4639e873f118e31bc3a08d3b01fa0eec2e985cf07720ed43e88139080a290c67f85dd1bd221d46b68017023a2e64707821f01aa29060f380048fa31cf439f88c718de1d0469d80fd0ba6173c3e885dd0bbe33fc5cc83fb004e00b408583b5075e4b1c03947d18fa21cfc39e88c718de0ed41d7820f05651f4639f873d0e8234ec3308a4105d2142c39986bb116a225c3e8800f118e31bc07e83b5075e2e6413b820903ae0aca520c00f0e7e1cf456b81c90cc21d0469d80fd0e660eec2e985cf076a290c09a8a4107f600ac017810b12f62e64023827908c6177c17380bf10ea1e0c270886f1a6222dc96a4a4187760ed42e7873d0e7e290c09a86610e8234ec07e873319fe117c2ee850710ea03545208b9904ee0b9c35d88b11166224c3234a418e7a1cfc5218023000921d639f873d0b9e172425488751a5125e617382e9173200bc52148c785324b723a3c2d50e8d21d66f4849d1d111d1e3a38ca8890f1cfc39e87411a76173c2e083b5074e13bc16a8d31090e1a3c0798e148f5f157497e87af0e0d206627081128217042c97647478e7e1cf497487471a61042e08583af077209440f4800501a60ed41d38819057e07ec72d92dc903339ac243480d83960ba4285812726021aea3dec55d06821c1c0c187af919e1d9e43787ae8ecb1d0c3a085f883d307a496e474781e23852085c10b075e0e9c19042c185822b4c553814b14c50b061608b3b02823362085c5c90b82042c32a86570a8d042e32a85c9075e0eec0c9873d0ba60ee41d387650e8e33643af80cd2526256459d81411b6602140418cc3021610fc132475f888210423a3c74706321d7a3b2c73f0e7a2b5c5698aa70db61d1c3afc3131cdd1d763b287bc8e8f38dc18a8e1e8a6321d432342c1828a04fc5ad41a983c64b72085c73d021629e20d3c3190469042e39f873d184230749608c0c81fb1d0c39e85c907760ebc08580fd032a2b5209bc1c90a6103f607e80eb0e7e1cf43a18d39068215743a08d370b9e0eec1da81a7027604dc00781a91a4a0b04356c50303920ba406e853182561ea40c141378e861cf409b81a91a4904de39e87410e8634dc1dc83a7075e0ed407e80eb24da2904174850b0ba60eec08580d112f21cfc69c81c90e66173c33180dd026e1d743cb88af02561aec00985db080a33ea0d4c73d0e86069c0d48d330a8214c233ec4810bff21043a38819078d14c62e785c9095106a63a1873d035215d469780fd01d6173c2e085771a260e9c1dd857b16ba070c22084ed08f21cfc69c855d034e04ec2d0807d012e25e404d8c1f04d617fc3b3885b0a621b3c29180d702e605bc1d783228bff03f4075873f0e7a1d0c69c83410aba07241dc83b5075e0e9c3bd87a7017a060c007811d24da29020d4c73f0e7a1d0c69c81a919ba1b6c2ff41a983520ebc1d383228bff069c09d873f0e7a1d0c69c83410aba1d0469b8733076a0ebc297885b0ece231438186610cca0adc63641a981fa03ac39e87430b9e17041dd83b5074e196432e82d509de121c69780f10581069e07e80eb0e861cf42e083bb076a0e9c0df8b5d034e34cc0a0867d148203b424381a9250a38da0d4c73f0e7a1d0c69c83af074e1b3c36d9306834f03f4075873d0e86173c1dd83b505821cf43a181a70352349406e8dd0834f1cf43a183a70b8203f407583bb037e2d741d7819d027e33742ff8d250cfa290406e81a70d9e0c9a33ec0fd01d64c0a2ffc73d0e8603f407583bb0b9e0ed40d482c1826a29020d4c73d0e860e9c2e080fd01d60eec0df8b5d0b9e03bc0768d2f090e121435484ee834f1cfc39e87431a720d042ae81c902161d0469b87330ba60eec1dc86630a061c0c463875d0f2e219c2dc92ad080e344c22b845312f233ec06892db0056003c5cb8a4105ce04aa080c485095103f607e875d118e1cfc39e87431a7215743a08d370e6604040d386612475069e3a1873d01fa) (q (ReplayFast.packedGroup 6 0x205c40a4c6d852e08dc3f8d2650fe122fe0d8809e90ef034c0d8817090931764909887b10ee218c4528849117e31b424148898bb247bc4444d138c02344a3f3c8d50fcd187615f829681fb189430e80fc9baf035416a4cbf966232fc04289529ba3180438b8d4a9b8b044435481129b7f001c6534db38e960f3a6d6c4c907a51d36020874c9b031ac434a4d7d8a8210426b9c6951052229e44588a69183222c4604cc399863aba668ce8319a23afa6b6ce771d4e13047444cd189823a72661ce7909823a323dfc1e10bb24adc3df4c1f8e7e1cf46618c1f19a21b4c6674d69914a22226aac7170dcd330e39f873d198633326a5c6e723ee22fa69cc52710f134ce6998d4b1cfd34ce69c8d329a9739cc2628e049a7313042648e0a9a6f130c9004d339d2e130c70a4d2f81a606c408c4d2d89924802692c2bf24251f7e3ef86e71012230a085c6d90dbe042a43cc8790905344e38b862a99f706c40524887917a221a661cd2b0daa34b243ec87d0bb131b634886e6983f1b8436d810a97eb0c6492c4b99810a021c58347778bb247fc1e7474d8332024c000874d0eed2e5e0e480dd05ca04aa3cfc12b07e22e5c3cf4b5d802609c40298e3295af1cec13b85e10c8d06562e885c5069a065256ac28501992b4e2c68730880311dc14680ce87ff0ffc2e6840094f3001c0c7497988da15842eb46458e76191244ac475019921d634285690e2520d639f82f70d021b22406c1d103291f861a08704820f041c17781908fa3143c2c884670bad1f0e2dc92fb035d1ece0e48333028a060a3c2c4ff01de049a3c0c1cd00aa156c0c3476583920cf402981868e8f1cdc2aa86690e0d1cce15082a72121116e0009257029d0eee174850b034b16e497b81268323144c09a410b8e661d1c0d2807d0e7e1cf407e83bb0b920ebc085800f018200144bd845b039a09e423180bd15ae1dec0c8815d1caa057c46a813b19c62d7c69a87b306be15ec0d6410b82160ed41d7873d0e7e173c2e484b11a521d0469d88950e7a1cfc1dd83b50b9e04e4521810b0b9212c46948747075e35cc6f880dd023a2b5c7098ca703211d1e003800b0ec91cce39f873d256a2b5c22dc10b0e7e1cf42e785c9076a0ebc2588d2908b6038443a445b8e7e1cf408585cf0b9212c469487411a760ed41d788951be106960d2845b0e8e1ccc1fb876582161cfc39e83bb0b9e17241da83af057a04e440684b118de290c3c08df08e671d1c0d2810b0e7e1cf43a08d3b01fa173c2e483b9076a0ebc15e873318de177c5cc821f005e1d942588a430f03037c6944747834a1cfc39e87411a7603f467f85dd0e8e1cce0858ea31c8e1cfc39e83b5075e2b520d2c1d708b6042c39f873d0e8234ec07e83bb0ba60ee40d2897b019e1ccc67f85dd12f23942399c10b0e7e1cf43a08d3b01fa0fdc01689791732177c75141a588b6042c39f873d0e8234ec07e83bb0b9e17241d787c3001206940ca8ad70e660fdc25889791a523a8c6f88da101c2177c0298c6f1732078c5fb47338e7e1cf43e1800f01fa118c22d83c90e8234ec3998cff0bba141c1f887d11065069600780fd08c609e40e6845b07921cfc39e87411a76011c05f87850f02205c44b8871106a1e6c0d28cff0bba141c1f841a5801e116c085873f0e7a1d0469d80fd0e660eec2e785c90b820e9c1fb84b11a52140c3f089791b8a3a8c2ef84a1173216e40178a4314f20ba40d2812892f31cfc39e87411a76042c2e785c9096234a41da83af11291f866f887e10936196c6f247c382161cfc39e87411a76173c2e483b5075e25e400587c31be212c469488958cce21d615b8c6e8f871cfc39e887519fe0eec1da85cf0272290c08585c9112a1f0a43ac73d0e7e0eec1da85cf0272290c08580131ae621d46aa49798e7a1cfc1dd83b50b9e04e4521810b0b920ebc0ca8b5d0f871f0c56b445b8b9e116c4bc8ad30e7a1cfc2e983b90776116c067897b0e8234ec07e8cff0bba1d1c6df8d6d015236625aecd7d1aaa02a46d64ad38e7e1cf45698ad70ba60ee41dd845b019e2d744bd4b97902e20d25aec73d0e7e0eec1da85cf0272290c08585d30b920ff42588cff1a52004c06e8d5495a71cfc39e8ad3000a01b40358b9717ed2b4e39f873d15a633fc2e983b90776116c067897b0006042c39f873d0776173c2e485c1076a0ebc09c81911486329c06b815f002612ac2768d351ad234a423d8d3095a7116c2e789798ba60ff2458c1f519512256085873f0e7a0eec2e785c9076a0ebc09c81911486001406b9287056e34a406f8c6e88b71cfc39e87411a7603f42e985cf08b6176c2ee83fb19fd1d96085873f0e7a0ed41d78df1057a375c63782a11bb5116e39f873d0e8234ec458897911622b4c5ae845b0e7a1cfc5fa8895112e22d43a08d3b0e661d945cc802f043a290c285880d0d752fd607e87330c8d1d960ff8764972f1cfc3a182390c2916be06e85571ccd116e007810b0e7e1cf43a08d3b01fa0eec2e985cf0b920ee42d785a908c6116c4bd8d0b019a00b4015806900ce011c5cc8a4317ee2b5c173833d1cce1f0e06e87c296bb22c42e985cf07f52b566f482bd054e31ba569c0fd0e7e1cf413b8279173200b44bd48b182161d1c7518de910eb042c39f873d0b9e172425187c2901b042c39f873d0e8234ec2e785c9076a0ebc15e84b118de) (ReplayFast.packedGroup 6 0x10141ed810d00093a5e01d8e968fff180c9c441a983520ed41d787fe83531cfc3a18611035207e29c4c87d1b521d6c9b853878c3617623f8c315007e1fc29c2c6050bb14e0e1da83a705a94e0637188710bd54dfe96988daa6fb083c0fc537b9d060f8c7554d999b320f8c6c85379884610326b2cd9d1ac94dc601f8232a6df00fc8f84d9d8e861d0439f85d30b9e0ee41d785f70c22183c2fc83fd084608741284d65a6e24dbc3a1873f0c1e108c6b28e791d4236741f1803f262135961d787430e7e18441dc860f084609440fc9371041e359430192baa6ef0f8c9895375994a0f3a989c3cf2626208a9b9c3e325754dc63a1873f0826183a9b7c7430e7a18da9b6c6330e614dae17886caa6d309fc0668dbf019d4d9e0e6886710ca1d843cc80bd072604aa9b2c26504fa07ea9b1c37b03814d8601782f90271179e35885e6a6bf09fc068535d8fba48cc24151ff84a647fa692c253044234929adc4c107a54d66108932903f607c4175935786ea0b52707c3df07b538367078e0d07794d560db825f01494d4e08893518a2604e29a7c94d25014d3615f81faa6971dcc905534984a60afc6364d259a4a07f29a3c42507a54d161d583b1056d4d0e161829682a3494c3d18150a6830d2c13d83bca67f3e0c2518fd29b2b36546c983bc9c4f389c71283bca67b126c338533b89d6044a99cc51902694cde14c81f0a66b044428984eaa6670f9476e533187ca3b82997c3e51e354cb626083d0a65711a41ec5329842207e293ad2750e4d0abe15781f0a64f148c240528b898a4a2a992c47f07be12cc1ed461d8c3a07f294ac4b325291f663ec8294a6470dd413253218a960f1a98fc2f10d914c761e1931ba586077298cc3e307854c5e1619212a62b12cc1e85313a4120f0a988d24707854c3e10c930d859607ea983c29905254c169088296a6070974980c21503f14bfe16192c8a5fb0ba440a52fb84ae08ca97bd22f08fd4bce12b91f0a5d71fe407d52e98f760e72651cca311514b9e41f8866a5cb4b7c1e852db8a221b2296ac52309054b261508292a58f362439352c587d20f42960c2bf257b07fc0fd4f1787de3c5a95bc20f03d54ad6358866ea54f1ac4151866ea53b328c2ec529b87a22096412847ea52b0474949c0f9251b1b74929528b85863aba943c7550fe60a4a93cc1fd03f206dc93bc2ed05a949ae18e926aa4df0abc10681f0a4db0a8c149526b863e0ef2934c57106aa2032932c25d24b3082c0fc52578cde21ac3f5523b86ee070a91bc3e507a148a626084c521b1422e24e908aa443080c0ee51ff857e07f28fbc1ff03f147be91987c6a3db098c0fc4e6f853e39ba757c49f05464b9c23f474f83fa07ec12981ff0e9e08ca753c63f0c7133ee1318cfa9d3b127454a4e978152482c3b9805c9cdf0a4c735d22103c1396e0ee823303fe395612981f89ca30c4c723c295046a0a6471bc23903e5387e37188a30d29385624d847e9b1321b446e4ca3a46611fa5cbc74916bb47f41e84a958bfe11fa3c7c2930f1e03e246ac7150d25232632188bda5a6219a45dc36724ed1e7e284879e9167072493c48a5839249a244fc1c9253522761b0928c912f11845ae43bb83960eea3d7c1c90f5d222e39b8ca28b5f14142d746ad8aae1ab23dec1c90f7922062828b968f0b072c3c247e18e6e1f8243fc739152921be39d92fe90c7072497e485f8e824a7240bc7411b111aee39c86ba8d731ce435c4185839206120c1c1c9030505fe0e4817e830307240c041878392061a392c7350e491c9e39a87268e431cd439047238e6a1c8a05cc1cd01711ade39c86b68e031cdc38040bf839a02fa05dc1cd0175190639d86408c8f1cec323412b839604aa092c1cb0249049e0e581268247072c0914129839604a2381c7370e051c1e39b87068dff1cdc37f47058e6e1c12321c73b0c85201e40b88068fcb205c3f247b1902e1ec2419c86f10bd202643788328f7721bc3dd4001901200023fac8090fe91e4e40487928f1b20243c6476f90121dba3d2c8630f491e2e431878a8edb218c3b6483f912e20fa41cc89710711fa644b87e88fc7225c3f148579166215a427c8b3109d20be459882e900322cc400485d9192217241bc8c9106d2016464880490b7235442d487b9116227a3d1c88b0f451e2644587888ee722943b94871917a22023b5c8bd0ed521ae45d889c90d322ec43f45d990f617622dcc8710b71219e43585b890cb21a42dc481390ce16e2408c8650b710e76409839c8eb320441ce40018eb200020d5c1c7035506b60e381ac817b073405e41af838e06ba56bc45f15ad29e60e88a7895a71cf456948758e7e21d2709c74124dd2b560ea8ad4912b075444a419183a606423a3c33b0e8d121e0e684868f6715443d94b738e762dca705c51525293816179926a81a3075406840cb83aa032a067c1d5019d03360ea80cc831f07440c7418d83a206320c9c1d10325070e0e781c2837f073c0df46518e8619426f8c73b23d904e60e981388267074c099413583a604d2366c7410d991cc639e87308d971d0436546c98e821b22363c7410d8d1b163a086c4837b073c0de41c1839e0702397c73d0e5d1cb639e872c8e271cfc389440183aa1002083c1d3020d37a62b2928a8f9f22cc3e747f1852e1fc411a4815873a16e491488149017202c1ce4ddb873a)))) (q (q (ReplayFast.packedGroup 6 0x166c31e53af85060d1419453ad89460f129d5c2110bf94ea66fe8d57274f07540e98009041e00c29d2c84b08fd4e8e20983c6a743010c000539f898649329cec32302d14e6e3088613069e4e662b68712a72f11a431882810ca14e561f185e9079e20ac441539188de19429c1c0fb07a61e4e3c9882ca6f7164419546938c0a1a4a9b7c69d263d4d76351931ea6831444365481785f6205a99bc0db09fe049a98dc35b05b24a02976c55d129a4974382831903091ade081813485c70b8c33286b6a5c709cc32152dd80aa060296cc59306f21aac39652bf8a3e0bf409c52ad851a0342944c51f026949ae003880ca4a3196c256523f89d20f728f7c7a9024d3afe28f86cc9d7714fc2074eb78c9218e2759c07b00ea0a140674ead8c92184a755c2191d470b340fd40fd81fa4d024bcc0fd24d51f4607e89788baf03f43e843bd81fa4a22195c0fd0bad0ca607e83bc85770ca41cf832a85730aec1d482b89d4313041e64e93a48e0f12746c4131d1310942064cf999f22d62741cc5f13d603745424e7f9a3e31a406f8a3c981b05045524c0b981630343698c049cfb207c4504e798ce2120473bd233114139ce0f08e2fa3de120270fc7f50529379697183c49b93083c0fd4da982ae027a6d2c36d0e4d368624d8a949b3b0a8c60f4d99a4e61c9a6b6cab9168a04fc65c454381ae150c0b54a47948e2be40a28aec9acb121c699c7610f591876129861c9a4f0ba428586b90c8a348e96988b49a33001c9514cfd863208da67cccd7027e2b42676c31518d933ae02191fa99a3487c0ef4cc3a4f62192444c8891a25326624d83c4983f488c90882929723207c1e248798826209e29184088e874c6c1e24741898a21e239fc541081d1cf65988b1b01e22692390c6d316751b4630292128d270c54909461b8586387a2e9c6890e49173e32c84ee8b930024107803684ef002413b45c183561d742dc43b98e2e1a4a1d3c86b10e509de10781ee83d349549b841a9854e077a086c1ff266d042e90483c481fb03f430283b881fb03f42e785d3021a36741fd81e90cc217242e086d102163aac32e84a709d635b491f8ce6821707a40868d9d01fa1b4439f83b9074e10942e785d307f606a412987430e821cf430d865d1d7e042c3588603088e33e467e8dc900860f3c411882710d2498c2f58093012209dc1b6858708c61c9c35ad37f0c85186e36883b901fa06a408685cf0ba636741fd81e90cc21d0c3a0873d0b92170425384eb1722339c6788ced19d634cc2bf86b10d6a186c2ef80eb0e422dec46c81f5100231fc1b382c8972337940f4473f8b9e174c1fd86610e8217247418e771cfe197435884a719a239ca368c0fd035204346ce81e90cc21d0c3a0873d0b9e17242e0937b0cba129c27586d11cee39cc73f849b0d62348c6938d190bc21a445c881f519311b460f4810d1b3a03f41dc83a726f61974330842507c635b4744923f075f20941e943a78b9e174c1fd9251074e180c75083e31cf10e9e92886610b9e17242e0810b0cba129c27586031d1a330c60f410b8c063aca07ec10d1b3a19641dc83a7021649443028d6501fa3aca1d3c60526f5042e08683af074e196419183b90b9e174c6ce83fb0e7e1cf46cc810b19661b446584d99884a043432c8e83079e208c90493932559359608683b90cb23674302937b021a196474193951d65334624d8cec983f126c67347ff8982120a1dcc10d1b3a06a412987430e7e183c3088413084608e4439936f241236641e143b587c61dda086c1a9076a174c2e785c107720e9c3ff8d6504ca110496c83d907ba1014107800903f60014354810d09dd1ffe0d483b507720e9c132844107ba122c20843b58e861cf421f863483d306a41dc83a7076a307c1da84250ffe07a46ce8e7d1d460f8c3028776876b49440d483b9074e0ed413246d783fe08e40ee43b58ffe07a49bc81a9081a104c1da83dd09660f64208852324a23ab43008da10d9e094c2e785c1007e1b5c75b87170fbe0c64717854119a213ba3efc7df046d1b5e32d92bf1d264d7411b43b58ffe07a49288ead0c02367473e93731d4507a636787430e7e17242e083b9076a0ebc1d392ed0c1e195c32984230dae0944208854725ba07a40f18ca71b230b540fd4cd18ba617242e083b90822151c65381b12706027a36bc1a907720e9c36b8c1f887e110413246d78e7e1d0c30784070d9e0ebc1d383230dae108c97683b90ca6195c11c81a904a6173c2e083b509d6307c9b78d911b2a13046d247ff83521d0c39f873d1d764bb43078239084619546d486570ca600fc3ff8635084a10fc7418cd124011ffe12987ff1d653aee75d87430e7e1cf49c88ead0c6a109421f8d9d1cfa3a8c1f183cf10464824307939388260f0a9c8c61903520ee41d3860304ca4e446ce8e7d1d460f8c9c98425272b180c3bb5393881a104c95d5391888210441ee85230a7e12cc43c8e92a71f18043ab538d80821d529c5d2b907894e2608481bea70700840684c3f929a204a15ac2b5054230fa91fce8909363a8a6f2c49b094637926b2c73f0e86183c211923e83531cfc3a1860f084606a43088d6503f24e242e985cf07720ebc128820f25b207f420283db0d524e0c270865ea713359439f87430c1e108c0fc86110ba6173c1dc83b5075e0e9c32c81fd05aa09440f2820f25b2) (ReplayFast.packedGroup 6 0x27fc509800b0f820c9c37886f5142e233c3b38862864f074c0e88989039e269c058813b027e27fc1d683a5064d26ee0418daa8f830ecc1d685cb03a6198424d82bd1bc2278429f86690e26285a058c1d100de000c0e78dcd02d6150405846f58d9e1bc450b83410e0502c603781d303a226240f385d10b9612a45078557030249746f084970006073c6e6816905fe05ac29189a71a82001c6a881c50a8a37e430286f5010601fc05887df0b0e204a37ac1cf03a2000c0378dcd02d615140b481d3134e170c0ea83a51b56027c04e84470dea1cbc4dd406f83a6073c3e089a703a226240f38bf9027a002c001806f1c3605ac50a8a0f093a15047214a15839e07440b585d10b963522037c1d3039e1f044d381d11312079c5fc813d000e000c2e885cb00de35640b58a15141e35262a084a8942b12742a08d6680df074c0e787c1134e07444c481e717f204f403f800b07660eb46a483c5103620843b5878d0036039c13a833903b2270c0378a0d0ab611740c28d3301751bd60e981cf134e0e943d387ad25ea1d840d684870b0e285450c86310dea4f2a5fcc00b03a607444c48bf901c23a4a5fcc3b3075a074c5fc53e3a48a487c0ea81d1262207842099293847201e26a4c0e117f30acc4f047c183ce07540e880030016001c3e08bf901b603741e288210f92078411c80791a92004494981d5039e07449d08d4d013e01146ac840702d52fe600181e70016001c6a480110f820ecc0e883ad17f23572949c1d503a2000492293111042487c20983c500f2037c11c81e09a931f041d981cf03a20eb40e9944714a2299c6a481f502222a2c07682b303a229f414f8dfe9a9307440e78a510f820ecc0ea83ad013a29d40418db717f30acc14f8a7c8f8307540e781d103a6356c08e80111bfa04443e08a5114ce07d404e8d4914e91f060e981cf1ab604746fe81110022075406d87c116ce2c3c0fa809d17f235260418db48f830ecc1d682b283cf0ecc0ea81cf03a20eb41db83a525261f0448c8a51260a2b746bd80db288e2c3c0f38d8697230d741ce47c1a526000c1d981d5039e07441d683b7074a35ec3e082ff27c605a448294411b064c146a481470012511492247c19af64a4c0ea81d1287e24143e080dd1b16510c5c887f2a88b51146c3543fa5264c146bd83b303aa0eb41db83a503a651246a493a70072361ca23943ea89335eca2692930006073c0e99441023a1f046bf944b02261fcc2599448a89f1d4c14b544da52607540e888292422513498289050f824f8ca258d7aa89b20a4908882325260ecc1d683b7074a35eca228d8700123524a2087c127c6512ea218d8aa88b482490f83c501be077aa21c0db05214c160ea81d303fe004401c8d48a52707540e781d103a623bc4c489a70f8227bc98282d31afe4a4c25983db1b1e130c32d8d928217042c4115293a52603e403f86dd1af220a4a22530583a607444c481cf134e4f8c3e089ef1b16510c291800307660e9416a8113096648b46c984e11b1e0f449828828a7c7000c0e781d105fe04fc0b48d8293770db450c47c1857e4af400181d3039e0afc0888d7f13761f0410781e71a9235ec08e801b13c21dac07093e28f83000c0e981cf057e04446bf83b303aa0eb41db83a51b0e35eca2388ef134e510c0798a110202283c07081df0f821f1c8fe94498eaa01fca228d78a88f037406d8de4a88b07540e7809f084a0f342208d8e9377073c0e98add01da26ea080c5d10b960402a21c1d3039e269c00181d102d6284c0a08d82a88307540e881d3120a26240088a67287f50fc0fa81d303a226240e78a510006044454580ed1afd50fe0e881cf14a20754482809d14ea020c6bc543d8a82101ca0b84ec809f07540e8804b009e2412a1dc3ef07c635829f9c46b27e550e617982eb03f550de1a5834f0c2d50d6005824d03e550ce2938482a86306c443b80d3285f05a42b2880c8cef17e417b8677056d50b6018803708ea2b52a15c2eb03e150a621583e3079d214613c84630c8913d6174850b0252214405e44f189ea16f427854278b36070aa12c5270901508e28a850d07b5508626d83dc8493092c12283288487090c1248328a83f126ca0ec47f283748f41e25419903e220aa0bc44108194cae9eb932b0ca150561ec83dd0a1e1012a09c94d0f995046140939727ae0f62a07c4470819503616781fca817130c23f54098f1a2082065d2650195501e004820f04ee4df493281f104c24ff407e540583fe0062a01c20f00124ca40f88277280307ec1ba82eb01f94ff600493fd27ff0bbc0fd53fd806222542e453fb880a0f6a9fcc1e703f1372695b82eb1b914fde1f29312a7eb084417881faa7e709fc04c80cca7e3163437a872ca7df0df49b653ed86f21cb29f5c3d907ba4ee62c493b8a7d316549b153e7987e1c0a9f2c56f10194f8e40d83c4a7c307cc17981eea7bf120473b92b4a7bb0fbc1e153db815200629ecc40d272218429ebc4730ca14f56004820f279d4f4e13181fca7a30f948c753cf83de0d2c0f853cd842207ea95bc009256d4f2e2cb872ea7931dbc41053c787ca0f0a9b6c59726d94f1617c8110a787085c0fb53c187d24efe08e801aa6c314749b053bd87c60f129ddc21b03f12b4e3558ad2a773143c3e853b78d3a4daa9dac34702c24a429d9c377021e16540e153b18b32)) (q (ReplayFast.packedGroup 6 0x1bd600882750dea04aaa2ec00f0805516e3418ac2a8b34c24163545790ae1332a2ac1cf03a2052c0a286db14c1514e0ea81cf122e09e459a5451839e074459b8141154530360e781d118192b460ea81cf122e118c22b8b350c5a2cb2567c1cf03a2074c4c3814113490c462438175024d0c260ea81c503a2074c54f8ad1159e242c4c98acd06120c4439b82e904f2118c6ed889b0c852d5e567813f16ad513609f855d16b1512e0e781d103a626c409f899299871ce4174850b19861ae2a24c0ed05b64ba40d75445839e074437086d519f151060e781d10da630366068b38a87f086c0fd80370bfa0bbc9445423a8460caaa1ec3d907ba0f7c259941ca117126c84553fb8ea212029f8c23d03b94f8e6d193faa79707240e681c711fa00ac528531d8396071c26180f6a5cb0f8c972405b8392073401f805aa60b146409c52ab84ae180c3144e699cd20a84729529382b615940c952838caa1cb2926c10f0b2a06fa8f7c4fb0afa16e2749c2f70d061b32739c28501a1383602080009bcf01140004dc585a64f4a6d1c3db08ce0f726c3c35304f60942085c10b0799352620784650821350620d873e9a6711a43284d13a4a61e2490880e9028a0a525fcc003255528562cd872c9293180c2ec47c5893a1202193c23d244a07843c487c4811308442fd4051800601d2027c32708f217442e584a90a460c9c4b184070112252401f8425076607540e883ad076e0e9492684b30986013c03a8d871b160acc6bd849d00a1013e1e485d1039e17540e98003022635fc00383fd1aae0f9402749498112258c2038425064e148c4a4803f249a073c0e984b3098613046bf8da305a6045a4a4c1d503a2002c03a4089811228544a44b1d84a6344a554c1d103a6270406e8a6a80a312044209209243e07540e9829f078e2aa41e289e51286077c02883df260928564318a148113258c203832703aa0744291807900ea08e4005808910c638fc6ee849d1552397a044c1d503a20c9c23c8963080e01d400580790472148c0218dab011236d45548db695a70edc1d2826495530a7c7394a75853e127491a4a679af600ec6d54a15807e363a4b1c1d5039e027c4b149ff893a379a4ddc5d50ba2011c00384051a9a0fbc0374967800e00ca4b1d3791291013e027806e92bf131474e495b8966044a4a4c03f008635e249ec1cf03a6034c6e2492783aa073c04f404f83aa0744027895b00922aa2477c5d103aa17540e983fb0071218e0ea81cf1033110404f47c19b7615046d84685853e3782193c043064e011401f86850e870ecc1d683b7074a36542a08d828d0b17440ea81d10baa108c03a9417000e0ff403783830a8239c41f28d668707388c1f28d58864f36ec2a080451b610806735829483cf0f940374181853e0a520bfc1cf03a6035440c412183aa073c04e4101830606ac97a87a6811312746dd408187660eb41db83a5093a3652037c5d103aa073c0e885cb03a6000c0f3800b000e01bc48288ef1232020406e80db12ba250425886830d0a19844b1896505d2142c1a0855d011204040b58961028206146ac8e1b0f56511c93d82030d7502260ea81cf1232074c47781d1120a0ecc1d683b7074a044c4af80ef1bfa355ca2381ff040617f4706408183aa073c037891903a623bc0e8890503ce001c005800307660eb41db83a51aa23504941808102420404044895d1b96155c282811102fe0e0c10081ab1b9a161c0b4818112cd08060ea81cf1232074c47781d1120a071409e832727c60b941008339024e1bd63cc92b287071ed43db925d0f32061c1c6812683031aac9f8417f87060e148f78186824307540e7891903a224140b5896102823732044c3b303ce0eb41d283b700164a0c0038d5100de02240ff81f904a608040ea81cf1232074c4778121000602046a081d1120a0714080895d0aae05fc90593e323f20ce40ec81870ece0e741af822e82ff07440ea806f120a079c0018081020225742ab83a5001602240ff81f9039e24640e988ef01da252409e81810f4e4bd40218dab04c62b4c4b380b18b0e0db40d6408983aa073c48c81d311de03b44a483ad07660edc1d29283124e0c9c0fa809d127a02246d5408183aa073c48c81d311de044c4af80ef1b9501be0f380070016000c1d983ad076e0e940378d51250602c400887c10dea16a42a885571bca1d0c19c827101020c9c03f813d017634cc0bf40819aa200441d683b3076e0e9494181cf15ba02045a046f58006079c005800700de02c43e08d5100220eb41d983b7074a4a0c0e781d110c61bd40b58b411b9a050c19348638006079c005800700de02c43e08d5100220eb41d983b7074a4a0c0e781d10dea05ac193813d1b991f066a88011039e07440e98a5114ce1f040fa8111151603b46e547c183a2073c52881d5013a26ec53a46f583ce001c0378d51016200441d683b300160edc1d292830006073c37a8add01030c9c2e885c303aa073c0e9808103ea044458e8dcb01e22cfc0218dab013e0114a1e8dcc810307540e7809d160202046d546f5875a0ecc1db83a5250607540e781d1064e01fc09e8dab0302027c3d688390dea4c7411c840700f11bd622e8418864f07540e892452622487c209929303b902c60e781d103a626244d380b1027a3a4c2ab81e700de02c40e981cf134e07444c48141027e) (q (ReplayFast.packedGroup 6 0x17bc01c897b127e004400b896092f7073c0e88a69027e2b924a9c65312a5255e00882e5017e05ec6ed49538ba20ecc36581d512aa074c50386490be217bc5bb89478072004449fcd771aea1c5c6b742b58b860e9415a46fd81461bf466a48758146073c0e88cf890330d8439247db8ba20ecc1d685cb01ba036c15b84ab186d1c7609f8a828dfb073c0e88b568c6f028c0e781d118f22c6c0a08a888c47073c0e980030225028e051840e860f0fec01940a3839e07440b680a30caa38b41d983ad076e0e942098307078e207440f922f0cba19647138e31082211fc2608e23087e252471543078946373214ec649061e1ba430740a38c46073c0e8816d014638d414e8307039e07440b681d51c3a0c545998955010651d46d8844719810c1e0e781d102da51dc60240a3875a172c183871301450c1e2e183a510320ad6329872c8147073c0e8816d1c6a170c0ea83a503a6028c43a872d1c3a0c5448b86a50d4e045c4a9894701e637ea051c623053a073c0e8816d1c6a170c0ea83a5056a1cb41838637014636c231bcd430d3251dc30c81cf038a07440e98aff139e29cc2bd80850aa230043168c06860f073c0e8816d060d028e22380a2860f073c0e986a50d4e387408b83151bf61cf4a3d80831b610ad630c82b5039e07440b68e2d1a8617441d987db060e1b34187c6490c6d0c1e13581cf038a074c37e830f060e1b6c5218b5f1a7615ec041871d03591bf613581cf038a074c59d8a0b19c633842bd808306d206b437e871d85d24ba215ac1cf03a205b471685d107661c5437085790da6302c59c836b010606b43dd88dd24be1a2436482b48c470a740e781d102da38d42e183ad0b960e94397887510321c4c311871d18161b843edcc0b0db6308238ec71d1c55188e0e781d102da38ac3118e310e2e307438ec25728f636c2311c1cf03a205b47168e2b1a8617441d981c50baa0edc0e986891c3a0c546058a0719ae33641b5826b0c461bf466986510bb607e45ad885f19a90ad60e781d102da38ac6a181c503a6335c5528a0919be1544358850b1c5223243248cda853b32fc43a81cf03a205b471a829d039e07440b68e1d062a094c30282b5154e47cc49f42b5839e07440b68e311c3a0c5438b8e2b056a098c6d842b584a61814675429d839e07440b68e351c3a0c5465f88191c5a0eb42e5871310ea094c30283b7074a074c34494791c56099403e9365056a15e4369871d154a282459c81ad0aa224fc3da87b70fb64974400921112ae0a44a21829d0305255e07682db05910ad67168d430ba2073c0e281d1076e074c59d8aa71416338c2bd85510dfa0ad49d38d590022004c5bc8cb303ea08449eb881718f63374670836512f50ad670e8e2d07660eb415a8e1a927f08c449f805312ad4d9665f936519b151e60e781d102da51e2a41c447082151e670e8e2d04a6098c6d88043046e1f6c908829524320a6470d9435274e360c0548d58997f073c0e8816d1c6a170c1d981d5075a0edc1d281d30e5e1cb431994791b62387418a865b0d4a1a9c71383dd022e32fc71184c31bf551e62e183a50e5e18cc4935365839e07440b68e35075a172c38a88190e264d94a3bc3151c394d960e781d102da38b41d983ad03a62ccc54f8a0719ae0db42c3855d0dfa06b43da925d0306036c97ec2b71875302613c8642980f301c604850b119309e423188c892f709e423189778a164bf24bac7170d2d20660e781d102da38d440c887492b3108c20749578846360a49fc23903aa074403c8d8300ae014c54c4819839e07440b686530cae387418a8819081e0e941d683b3076e389c2e881d10b96108c6c180530952373424e8a9c90330e940e781d102da38c430285d10b8607540e9840f0822108c6c187f1057e0b0c6fd811703fa13ac40c843f26c921d60e781d102da38d443a8e1d03aa073c0e8816d03a60c54476890328ee24fa43ac3ad039e07440b68e3503aa25644ab81d310ea387418a88ed120651e44a84959839e07440b68e3503aa0eb40e9890b11ee25544bb86d512ea256443a947912d925660e981d511ee074448581cf02da51dc4a2495792ae1b6c369895892af255c370897aa903004c5de547f8ba217541c1947d87fa01baa3dc1d5039e094c04e421d843a07ba94bc4c1075d2d6e174850b252d1c8639086db0daa2d6a390c721166551d612981d5039e1094a3a547981ba3732a3ac0a328e951de06d8dcca8eb021c6d85473929a1c12a38c1d1039e074c4be84ff0a162964a2f8a5ea8df1d2c1e65461a59a4b84a304da58b0e36920d1c1a308c609e440a839d02f205f43c1879d090e066409341a384f2068a188c2790a160ba41a0946f0347068c0d0819d073a1e0c3ce8310a8df0d042ae846304f2142c17488150b72067c0cd92e1090e05d41dd546d839e2ccc0e8836d06ca0b04a338c78a8d71e743c1850928c551a62e881cf05ca0b845728b190d06205aa32c5d10766073c46f88d10e4a1a2436486610cfe5192a2fc5d10b860ecc1d2869f25074a0c3644ebda8ce0b0237ac2e504ea00441ce86f50f06517a38fc1cf03a204fca3382c103aa248423183330ba20ecc0e288350d964c7ca268b590dee176c3308ebd0e06233446792d310da1c7c42854678ba2170c1d286a125064c7aa32c70316b1518e009846128c304aca2fc175017d) (ReplayFast.packedGroup 6 0x519c160817710ea513437b94450fc2233c462927302f215fc5a886a3127e1c7c4b0417983aa073c051813d027e24840e2886d08c61c944b08689127d05de2e883ad0b9620d434086590e2502ee0ea81cf014604f409f89210666512c2e881c503a217543ac8ddb25020e743f192d311a249743ce946b168205dc37a80bb02fa2054a26855b02f235b40958607001e258420285db0a6105f6051813d027e073c5728b4103aa248419985d5076e16740be864312c217cc32881a310ea1c14390862d0c5e2e645a341a383aa073c051813d027e2484199944b03a2182452380530482511c3b2417d80fa073c051813d027e170c0e885d5074a18642168b47089a0f545a8857f02f60b0205dc1c5027a0ccc94081771bb623443ac92d30ec207540e780a3027e24842e181d1074a05f405d859d00a601545238d6d0c1a182c43a89610e0a302436787210c321cba0bbc1d5039e028c09e813f12420ccc0e8845d08c635b44b086070c1621d4523805325d904f605181d5039e07140e885d5076e074c5998a0712aa04f42d886630cca1bf439c850b02ee195415a82c106da068c669867b0bb6194430c831119824e5c602826b01061d643f482588623071405181cf166607544aa81d3140e199437e87390a16198c09e81d102ee195415a82c106da068c66985870b62115c042817d04e22f0430488750aba21b4467870682fb1d6440a876102fa02ea0bbc1d3140e199437e850b0e72198c09e81d512aa073c59980a3038a07441d685cb02ee334c18881a319ae0db438989578dd20b020bbc1cf1666028c2e181d1074a05dc1b68369058230144a9c62f02f71cbc32c873082ef074c50386650dfa142c39c86630b6204f40ea8955038a07442ea83b70cf6176c328817b1bb605dc4688bc100a6367c03c860710ea222e2ae870682f7074c50386650dfa142c39c85b1027a07544aa81cf1666028c0e281d104e209ac5e08c0502f6182c317887519720b042ae870708ba161c61f467b8e72222c35d8cd7117218246ed82711781199633185b1027a07544aa81d3140e028c2e883b3038a51b43328d450d9a176c2988cd310be17bc5bb8039002235c2332c0a328da198c2d8813d03aa25540e98a07039e2ccc0e281d10caa0ad416087350cca334c13c81a31bb6169c28288d1198e1c1c33f8cd68ccb073c0e880a30caa0ad44a982c08cc716c409e81d512aa074c50381cf1666028c0e281d1072e0b6c17482e10c6e1bf461d94670582161c33186810d0621d4663855d0a0a037438387af119e014c02a886d178235b4231860b19a5198e0e98a0705d21bf416d86370ba24dba2d8c1d3140e174433085b105b60ba431b936f0df916c61d685cb0cc2198c66b871303a6281c2e885b101ba255a2d8c1d512aa19945e08271027a074c50380a3038a19ec2d885a70a161d9437e876728da0e7233dc3ad0b9619843318cd70e26174433d855712af331c32e84a68cf707544aa81d3140e19945e08897195e014c1388661027a073c59980a30ba207143b28e670f561d9c008879916ee049c40b819b0dfa1ce41ce46638cf6198c37e48398ba2172c258467b8cc207544aa8665178209c433d8cd30e6e04f40e98a07014617441d981c50d9a51b442f85ef16ee32bc172946b0739198e33085d10b96198c2588cc68ccb19840ea89550ba20ecc1d6817b10ea05dc13a827916ee334c42f86fd0cca4b3c61d417782f621d42ae81d512aa19ec669860b1972117402a817703aa25540bd88750cf6334c3058cb900aa074c50383b3075a1eb491392fc8cf7157439b813d03aa25540e98a07039e2ccc05185d1076607140e8831108c61bf4366946d0bb62dcc44c889b25a61e0c6ed895705b62ddc31b881728ce32bc16085090b0e219a0bdc13d03aa25540e98a070c1218346698cb900aa156c0bd87ad030e076c06d8c3a83b70ecc1d682b682f707544aa846302ef20e420c413d8146073c599813d03aa25540e98a07071a0e3c19e817b067205dc1a08bc11876335c3048cd30cf600440ed8b770cc2381233dc1d512aa118c0e98a070ba202fc71987830a0a142c44c8cc70dfa191c2ed8e9283b72f0461d81d512aa074c503801116ee1d540f187c703b619ec7274aa78e0e117461f453184f2118c2984aa583a207544858a9f014609c413c8a6f0c12258233cc1d303a2264c33c867b15862a0c06f8dd89513181ca2048bd88c622f45b9483788ba015440988370831251e0e781d10146195452b86ff02820ad416085790e6a075448b8551159e19840e2867f0d022cbc586850501ba0b844a346ff8146295c56786550cc207540e781c503a2240c52782b50af60b0439a86ff0cfe1a0454e8a7b0a96141417080df128f37e429384a512b2214c4268d7b259a204c05a812a8dff073c0e88a4f06da15ec0ea8903159e17441d981d3181a51042a786ff118a233493992d30e4a1c9c34486190d96176c5b98aa10be217bc4a38a6494af195433080a30ba20ecc0ea81cf03a2074c0a2814b11fa25f415a82c10dc215e41b08a5714c20cd438088c5119a49cc96987250e4e1a2430c86cb0bb62dcc52e85f10bde251c5224a57839e074c0e8897d0cfe1a0452b8a4b139f037c6fc4961839e0744566813f16a924fe0e781d10146170c1d2872d058217441d986cb289607540e986490be2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b342ed80a303aa073c0e281d103a605340a588fd12fa2974528873b08c62dcc28492d3000220840d088670a9a4c820d0c0af0146073c0e885790aea0b04a2f8a58833b073c0e894510296297a0bbc0af0ba20ecc37f86c8817702bc2e883b303a202ec55186ff10bd02ee05780a30ba20ecc0e781d10296297c52b885e815f028c2e883b303aa074405d8a9f121605dc13a827914d2258405786fd10be17c40bcc6530d9502be05d81770146074454f81d5121609e44b080af04ea29a41358a770726073c52d81d31326142c0bc812901da0c220bcc0bb02ee2a9443a81d103aa242c1388a6f01462a7c13c89610c162ae42ac845d071e0e6c0e78a5b038a1e5c3cc894d10ca1c142c28179157d05f60cc81a125f204a2057c1d103aa242c13a8a6904d629dc1388a6f03a6264c1d985d5076e003c00980b3015e2abc2f9821f0ca209341318d7882ef073c0e880bb14b6074c4c981d512162a7c05183b3075a068c0ce819906220e341988303065e29bc54181770dfa142c0be8129002229a40f18679057905f60e880bb0346067403e81cf14b60754485808314ee021455f8431153e0c441978a8302ee1bf4051833114de18244b082c1060a06840be835f0f2a1e6c93992d30b4e191c2ef897a8623073c0e880a30176068c0ce807d14b60754485808314ee021455f843105821cd418281a103322a7c1af81d3132617441d981c5085a16c437e831110164acc93987990e4a04a434485050d9219fc56145b18a160ba44074431876e0e943198264885b0c140e880bb039e296c0ea890b033a020c53b80a30342068c54f814706be074c4c981c50022004c5348aaf0eaa10b437e873905d2202c959927324f610c44ab85a783a21c94346830983ea2a4a182c1d10176073c52d80a303462a7c0a383ad0b960c120cec1a303a202ec54f80a3039e296c0a383ad0b960674182c6cf0e260ad416086df0ead06760e880bb153e028c18281d303a202ec4c981a303aa242c0ce801114d2004c557842d0dfa0ba439c8a9f0146073c52d81470eaa0d7c0e2839d10164acc3dd927324f610c437481d101762a7c0e78a5b06be074c4c980a3076607141d282c10cb2161c0d7944901d60c22218c1d303a202ec4c98a69155e10b437e82e90a16220c54f81cf14b60d7c05183ad0b961c4c33082b50d760b042c38727270e17a2216c1d303a202ec4c985d1102e1954340867f1506273c561419d834605f40e880bb153e073c52d835f03aa242c2e883b3038a02f43c1819d085a1bf43648311106a19545418d47065e0e72216c1d103aa02ec485817d039e296c0e9899307660e9427a80eb01da0c2616a8a92833b07440ea80bb121605f405e877b24e61e0c54f81cf14b60d7c0e9899301461a2418486fd09ea03b4077819d15262b2439286ab05810c260d181d101762a7c0e78a5b06be0714188842d073a0cbc184442d83a2028c0e7873512ae351a188c1d303a202ec4c982e1061305dc54141a382fa074405d8a9f0146073c52d814706be07544858875034616742ac830906220b0421685a7017a1dec21892730ba5169e0e981d1132607544858013262110c618481d101762a7c43a83350e6e073c52d835f03a6264c2e883b3038a1df43c1894d073a1c0417486610d921bf2216c3110dee073c0e880a303460c2405d88750aaa2b0c52d81d5121617442e185d50b9601f40cc80851c2e2afc216844d02fe12a2216c0bb03a2073c52d81d51216021455f808314ee028c18882c1061205f454f86190c62369435a8960862307440e780bb14b6075448585c3074a0c4455f842d010629dc319936d0cb21cba216c0bb03a20c4455f88750346155456181cf014615646b6859d153e0cd439b817d14b60d7c0e9899303aa242c0e294491526519c37e82e90eb20e743b087bb017a06bc007801301de2abc56483d51c150c460e880bb10ea068c2aa8ac3039e028c2ac8d6d0b3a2a7c19a873702fa296c1af81d31326075448581c5010a512454994670dfa0ba43ac8761107e02f40078013155e382c1e484308613074405d8a9f0632028a0d1c1d101762a7c43a83350e6e05f40e78a5b06be074c4c981d51216028c0e281a30daa0b040bc8abf010a1614a2489771526519c37e41798d9e170c1d281cf03a2028c43a80bb153e1b54160872d0e5e18640bc86990611068e0e880bb153e0cd439b817d039e296c1af81d31326028c2e883b3038a1c1446288cf11a249cc6ed82db05d20b8454986fd1506519c16085870e4a21b4344850528b61b220bec1d101762a7c0e78a5b06be074c4c981d51216028c2e881c50b6a16a422e846308ae35b44b08abf0c16181c43a8a7102f21c144688ddb05ca0b6c1748a6915261bf42f893b682f3028c2e181cf03a20e9436786d5027b0b04316872e8177028c09e817902fa0c3405d417d83aa073c051813d027e24840e8873b0e6e25845ac86070c122d1403c80551a7d05e60ea81cf014604f409f89210b860e941358279160e25844a981d5039e028c09e813f124209e44b081d104e2291c30488750dee1c841898e6c8177073c051813d027e0ccca2581c503a20eb42e580bb0b3e169c27f85050a1614245a88b4b0dfa2d04a2f94690582376ca3286cf288a19fc38940bb839e028c09e813f2896074405d82db05d20b8459286fd1632) (ReplayFast.packedGroup 6 0x7140be88c9102221b4532930903360e7419b819f14e6187c3ab419f815e028c0a4805f159e0ba40fa87550c6e1fcc07682950589066e02f80a3015e2b3c28581d503a202ec0a08903027a2a8423187390af60714174817d14ca0da41b28a7303ea18da09ec1d503a202bc05180bb0282240c2bd805f159e0ba428587390b86073c0e283a5034204f4532819b0b7221b497088cf060629b413882a51532181c0cf8c0d14e21b3c369881505820da4397862f14e50c0e0d081d107660eb43048c0d10fe4b3c53d42a583aa074448185d10baa09c402b80bf001e004c54b85f30809067e0d081d10c16181c53887051819066e05780a3017605040e8813d14ca0754481805f159e0ba439c81cf08ba115c2308a9915362a5c30585f314da067c13882c106da0c0c091413d814602bc0a081a103aa0744481857b00be2b3c174850b0e72170c0e781c5074a05f422e845715322a6c3038c0d03361b3c369813c833705040e881d512060714567857b034205f422e8a990c0e30343058a71002209d409187050336232c3cc8128834307442a7854d181a181c54c417d802209d40bbc17d0b724b8405e412383aa074448181c50b52117454c860b0c0e29c46068ddb11a21c1205dc05f014602bc56782e90ba207540e781d10b96245c527817715b6004405d830508ba118c5958b350c16291c19e80530b5e048a05dc1cf02ee2b6c02f80af0146170c1d280bb15a205ea05dcacf039e075448b801104ea0744527855105d2142c39c81c5075a172ca3088d10b72149405d4177839e075448b80a303a217541db817728a609c41358a4715fe182c595845d060a0684317865082ef02bc0e781d1149e15440ea891700be028c56782e90a161ce40e28177058215e415e8b29054a0c0c182845d08c6115c5958b35165a182c3039397148e303457f833d0e0a0dac9a74305814602bc0e781d105820c0c2bc8a4f0aa2017c567850b0e7217442e183b3038a0eb42e583a503a621b446787e1181a1c4c32c865d0fb60eec07582d509de1cf2181c3ad0b961b3c3899440854b073c0ea8917038a176c2f982a4857b004c230819da8c216e20bbc0af039e0744527855103aa245c02f80a3159e0ba42858739038a05dc0ce85db03420a9645e8b348343170c1d2864902f506760e781d1149e075448b85d1038a17541db819d166a19440cf861915a218bc59688110b722bfc3c892e1259a5184043843528c6003c1e48403165106762e181c5074a232430c817a82ef073c05180af159e017c2e183a50b4215dc2ba8b2d166205dc0cf8b35033a073c0e88a4f03aa245c174850b0ba2175430c843f1812226444d946b28c25174594419f8baa0edc316865082ef073c2ba8b310b42170c1d285db02ee191c59a8649033b1a943984177839e14940e88a4f0aa20eb42e58891129a02ee3f08c0d0dd21c4a02fc0af014617441d981d5039e07140e881d300be05042a88145122e269459b8177033a205c366885f1652176c05d8b3528a6142439d8b73113251ac43682db0af23af431b419d82ee02bc051805f0282073c0a28b370aa207442ea83b70cc2195415a8947058230342bc944106821c1c4629273033a0e1ca2987270be21864328419d8cc2017c05180af028a05040e78b37128e30341a085510e0e233496988c524e6074432a82b5058251042bc817703aa245c2e883b3033a0e1439286890d96176c2f880bb0c8e2cd20cec66100be028c05781450282073c59b8947181a0d042a88707119e05dc0e781d3134a075448b85d1076651ac59485f502f105de05780a300be05040e78145166e074c4d281d5122e15440e88adb002205dc3308655056a251c1608c0d28820d0438388cb0f3222045978683161a036c6fc4177814602bc02f814503a6073c0a089a503aa245c0088275166e17441d981d10d921b3405d8177017e014c02a8a471656183460686990d3a1a6c32c87210e7a045c70b4177839e075448b85d103a6269400885cb0efe1e64440812389622cba05dc46308c22cd42f78b2880bf02bc05185d1076607540e8819d0dfe05dc36680bb00be2b3c4818123033e118c2308aa10bde2a5a0cfc1d503a2240c532801104ea068405e412383aa07444818a65002209d417281cf149e0ecc2e886cd0bb607141d6807d033202140cf8a9b06062a8439d8b730a62226444d879d0faa048c10481d7054a0af453d43038b8607542ea81d30bde192401c844d1aae068e27483da834307540e8890314ca004413a81cf149e15ec1d985d10d9a176c0e285cb03a61e0c97088990c8e2a842f78039152e34f428485b90a9612c454e405f8766174405786ff0d9a176c0bb8689014607540e781d103a6052c47e897d0342291417282750022017c52e85ef0c9200e45288d6f03461f4c10341a383a207540e788fd08c2074c4be85090b8617543c18809017a0fc403e83c90856113452a405f839e074c0e880a3015e052c4be81d511fa004413a82e5029a071439d846316e6223c44c889b24e61e0c3ea80bf0412494c90587890ee6017ca3882c10dc2206202fc79d05ca21b4095854d0a9648940ec805e8177028c057819d0766174437f86cd0bb602ec40b81a303aa073c0e281d1159e240c5278aa1152e05242bd873b08c62dcc284889910da15342a5924883470ecc2e880af0dfe)) (q (ReplayFast.packedGroup 6 0x20962ec881f106a209241bc3e3058120d6259929c904b383c1e244af99a21faa256c4af0b8a12b240cc4c325c9205e02283130fd31d4c90c47e38a46207c3f0d3a3081d1f7e21282530c791f6e18b852724591086210832a8f7b151c02f47af85421e5a3cfce770cdd1ad626186b48f2f0c5c29392348f0710fc3bfc3d907ba10343bdd3b908211d962518fea8eb30114806473d881a104420985230cf91c8629f89588e3f48c496b86ff8a461bfa380c4c31bce4e9237fc413081d1bf607492a102e705cc11c807a8deb104c36fc3df26211ade24d849d1fe11ad623f8843108247f490483c71d1a0f4a355c0451ca11a0e0e688368d03072c4bb467b8e6a22ea33cc73b117916c60e585b08ccb072c5ad46638a324942321c6050fbd18de0e5879e8c4b15e444e461f8396330a306c45323dd17d610793fc8197032c2efd3a7280d174e197931a8b6b142444b43bb8e720eea2d3c3410f5d14c6176942a8a4b156c96e443185c24cda216c7370f7905de34081768147142c051440385de1ada1eac55d0fc10e3e17d885e870f0ddc926438586fe28521b2c37f284d0cf69d394028623146c40b430d85fa3afa184c51126b90c1623b92ac86070bf494442c588261032160c49b057b4cb42608824856b0fbc1e242a588d603320f1c6490bf1068615881ec833f13241e8419d85a607f20cdc5070bba1ae20bbc34f05ee050e38985c50d9904f62b1871281770d243778712816f002c12681ee815f09b432240a385d21ae202fc5c3039e07441d280a3015e02dc0a2814b01760b040a1805f0b3a16842bb8a55027a298419a8705119a4b4c0bd81d103aa073c47e86190c5a302452e413d839e074405180bb05821ba41d685cb0279050e1d685cb0d9e515409ec2b50e25017e05180b7061a073c0e880a301760b0402f80af016e05140e9814b12fa142c0ea88fd0e72170c1d28143113605dc523833104e204f42d4854f0a9a2984529860714ba05f4321413d91a2073c0e281d10b721c1409e8a6082ef07440ea81cf11fa07140bb85b908ba118c529860b14b905de0e781d10335050e02f80a3015e02dc0a281cf03a607440a5897d05d2075447e8739038a05dc52381430337153c2a68a610c1a294a0a1c0a303a2073c05780b70296071402f8739028a075447e81d312fa0ba40bb8a4701760b0428585c3074a050c530860914ba23240bec6190dd21cba0bbc33104e2376a0a1c05f014602bc05b8145039e074c0e8814b12fa0ba428581d511fa1ce40e283350e0a376c467827904e221b452e8a4708ba182c52940bb80be028c05780b7028a073c0e981d1029625f4174850b03aa23f439c81c50dc215e41b080bb14c2153c19a8705119e23444368ddb08ba118c1388a5314ba182c52340bb816e0d8405785790dc2017c0518145039e074c0e8814b12fa0ba40ea88fd0e7217440e285d50176153452986070c1a29745238279066214c46ed85db0bba237c52887270e4a188434583fb14aa0f5452c40bb814602bc05b8145029604f41b085790dc2017c0e781d303a225f4285814d0e72071405d8a51102249cc42d87270e4a1a243458a59028611e42944143839e07442e885c309d60f5452a86250ead04f60e881d5039e23f422e846314a6181c52e40bb816e0d8405785790dc2017c0518145039e074c0e8814b12fa0ba428581d511fa1ce41d981c5074a004c23088110b7249cc966872502521a2434680eb05aa293205bc05f0e7202bc05181d5039e07140e88acf0a160ba405d86610caa02dc0a08551122e0ad416085790286004c23082bd027a21b41c78271119e1c1c52386091819050e05781cf03a2028c05d8655016e050415a82c10af2075448b855100be2b3c2858739038a20dc05780a3016e050c988413d839e075448b81c5166a514c231819c824721343cb40b7814602bc56781d5039e07444818a4f0292048c00980b70a9a4c4205bc0af0146073c0e88a4f03aa240c567812302921d5400980110176195415a82c106da15ec330805f05d2142c39c81c5016e04f445b88b910da376c22e846315322a84305860714e104f644182e90a161ce40e286bb0bd24e1c46440b783a2075448180a3015e2b3c091801114ca073c52780bb0caa0ad4160836d0af6017c2858739038a09e4138826b016e2a845368a73102221b43049309119e303443f819e8247073c0e880a30176195415a82c1015e293c2bd81d51206198402f8acf05d2142c39c81c5027a05f45508123071e09c4536860b0c122a645538c0c824707440e28acf03aa240c0e78a4f0af605f4550836d02ee11740918a89153105f613c846302ed04f605180af0a9a152c1e38de7104102ee02f80a3015e2b3c174850b0e7207540e281d1017615ec0a08903027a2a8413c846302fa29b40cd81770a9e1534606860d1531066e0e880af014602ec0a0817d14da0754481813d154215ec02f8acf0a161ce42e881c50baa003c0098a97033630343068a990a9a22f42ed8404833702bc05180bb0282074456781d512060044532800f02fa29b409e8aa108c609e42bd805f05d2142c39c83b3038a0edc2a788bd0b72066c2ed8ddb043e0cec0f18a7a82fb028c057817d017605040e8854b10722a720bec1d503a202bc05180bb0282240c09e8aa108c609e42bd814900be2b3c174850b0e72) (q (ReplayFast.packedGroup 6 0x1fd44b053a389464e8aa38c11d01cd51b61f793bea3ef080c8fb49638f0610fc4b1444988920f72a35c54512b151a620994669637126c1508b1aa8cf151420754658a4e48c237ec4230df922263008888a8c7180c69246838ab61a0a58dc957248914ee42592490dfe1f1229ac0c100e9107658d853b0a6a1072a30c0012895517e18a829699ab112c13191ed28be3354050545f8896098c8f680a1005a0f62a2ec15501e60a5aa2dc7a302a936061f78c4094e33a741e388210f1a1fd45384ca3898a0b0c6518d809637104458d840e89ab13541fa54558d62131430d5453857e0a6460f477b90c61deaa28c43f0f061754a26d3a72829512e42588211665512624e9447903e48cc5994835893a20d4a0551f3898a4a72692d1f3062635146929202a7d7101c9f55445858625d2a21c3f309aa0f6a3bdd41708820f643bd83dca883127c240542ba256035c8cc536fa6de035c06a90caa84f509c06b80d52191509e88d80d321b550861518a60a837034c89050d3a6f6035486952c182760362148c7c70fe6077c9608290a81712749c55407862a08da83bd07701ae42aaa01c49d25394ff624d929ca19f4ff406b80d5219d4ff68a080d321fd35160228d44a793417406a9084a78f0f8c5a3536d81ae421282dd3c726da035482d53c78276035c9b653c5909e12923a5c74b168d4a0601f80451f35421e9409086a77b0a8c14a53a580023af29c3c4a3249135ce6b9819ea6f7440c0699144a6eb00fc11e9204a6df43a40699128a6db418c0699074a6cb15bc0c7535d847a4a829a7c49b28154d3601e800096ef0f8c5bb534980864c825a8cb511b6535b624e8d6ca66f20cc4675327893a126c7c44b7796ee2d62992c6ff108d4c8692480010826212c993840ea63700ec000531385420c4c11e8200a613111c16252fda59a2342978c49b0e3d4bb624f940aa5d71f5444d52e989364ef296ec03d0ea94b3e46292ad90b614ba931c8210fc31f843e2408f811e498c8fa52898eea023a940c2a3152549de1f1882b103e3a4a928c58d0a8d493615080430eaa48143f99219044a1762925c2a3215948ae2a28410a44f095c3a651f7853e077a8f7c0410ead41961f19310966f104c59b4ebf80861d5a744c4131d120f3a75ec3e3105a2084749c3cf1d1a4c62728c3131c3d38ce0218c0c9c630a7c4664e0f89863816415923310be2e6266ac28919a937a697587ec9bcb03040184d91841e47b266cc3e3168e20a491784c310be33842918cd9081d35b624d90b696832d042074d47a0be034c8384d45862608d26a1c21b198134fe0fd934903f134f682e80d320dd34ee83480d320f503de07b80fb05b604aa689c00119f320b4425887499c7447406990dc99c3130c9258b4699bf4194069907699bb419c069907899b74dd49e34cd988264c4a66bd0df01a6447a66ac1f903fa0bb410f4cd3893a334624d9098828f210c91687f9028e03ea661c2c325e12cee21180778006103c206807708d6033c75983ab02be2cea660c2d303f52cde212937680ef000c660807700ea0d4459b4cc18006103c0af8074997f1fd44614cb98002344c4258480995f0f949d64ca587ca126c5a54c7b87ca12745a54c7987ca0f3a61dd2df1731308601a8030983b01145534c0d8c061d5a605c3e51e8d30261f28838980f09fc1944c05893a080c600c11d07de0ad49e4801a9733130c1e946fd80060a9c37e4b79893612748524b77884a20e25b9d24705692d6e1bd81be96b3127439e4b578ea2502a5aac49f25392d4621282c526212d2e1e28ca5168f130c1e84b459bce21f25a0c41326312cde9488071166d2cee9488067166f15942074035826204d428e8034966b14342544b33a64a0f12598c4e107b5107620e832b086e1032596ce7d0cdd2c96208840d0b1215842a34b1b887a107258cd2b9056901ce0e881d500e5273e1f189ce895f07fc2574421869a0d2c21083ab069a0d2c0678072960f10342c5854695ff255c4394ad1a8160f94a0d4acf87c64e2a566d22b08fd2b261f28de4957f37a403d4ab99bce2abe301887c954f0f949884aa584c207f21d1c3a3076208546c8442180f611c4039441d883a1082551c43d28412a860fe927703f12a7e318861494ef0dbc53b4a4b8d62186a38eca9f0e3a292c0a28b188e3b052c38e4a9f94f630ec0a08b0c87eb0fd41ed4a9b868e4a4254cc7c904a647dc0ef46f18de20d243894a9386260a52544c4111a924dea541c2cb278a07ea53bc37103f929c614980f101cd29be2dd85bd096129b62e385cd0961085e10b81fa94d320841e249dd985a2c2c07789dc94cb30e458680ef13bd29863a9829494a7294c58b80ed13cd295e177813494a703cc07889a294a30dec0e14a4f84fe033a49fc93f1fe20a7c8184a4d89a20fcc1ed4a1584a607da123c24f048e0ca24e7c3e51dcd25ee301904292ef1f243fa88c892c30a844644957a43e482443581df078a178c33749558fe6254e40f9233128f0f1c37f8480927f0a841538fe6919b1f1c3f988c983be07fc9a68292917b180c302905291770f941e2483587be20d41ed489d89824a7244bc3f309ae0f6a3f0c5230fc122462af8567081d1d963b286b720891d9624d8764911f148c4ac488181aa3f8243fc11b003521d61e9885f884a4b54208484d87c60af241cd3750789) (ReplayFast.packedGroup 6 0x488c60f86930c3612641809233114e1acc2418697055a15e495687f6904f04cc03b80eb00064df415c9451217e252443e9233104e11049d08ff2826720d43bd8d25026517fe2ff87c489cb1fd43ad8003008a0c4c14b8295057e0a640fe81f304a608e411744afa176195485b40f9823a03e215cc00326b1068e10881ee82673afca66407780ee3e2432c89631ca101de91f8f89034603ac03b80d90006194c25682b9095e510c1fb84e50266359c7218e91023a0a7c25189e4895f01dc7c4923f0ca619643bd8aff008612ba57fd01d20822bfc822523f80ee3e2499e800326fa19640d186530ef62b4c91f8315287a21f2884d43f23b644247a4543d8fea4e8414a82a320894cf633b94509f1301dc32c8f8929661dec21f948b2583181430193a120a534fe21f94b2895f34fc18a92c1053e12ba960d42122e934fe8bc91e315fe4762257c3151a7e12bc14a523f9e9e478c8ec9109894604327d4c29f0546408a33bc0030c9219da7c4c83500ed3946302860323bd01de0d180eb00ee394432c92c129aa378430087838f06534a728c1a301d64b043bd865900ee53547f583150086258c3aa94d30fba08da70fc49b295d18763f987dd062618725b9c3170a4e0114599d20b24a6211c3d0921128b9299e7d186011f5108de12b823680ef19640d180eb01b201dca218a6712c613946fc86011bd5299e03b9443034603ac06c877b0eae1394533804f12b1139659d83d907ba104420684e50fa1135624d944a80ef068c07580d900ee2ccc30286530cb23c146fc90c509aa126ca1e8b3b886e10f4195841f0a6e103a599c6530ef62cca03bc6530cb201dc30290bb218a0fbc24d83c516e6207491784810a461dec4ac8ff500763e3203bc00f0ca61dec3ab80771fda00ec59d8f8480ef003c1f785d90e3e207c24d8765078600ec20980771f112cce43e871f27421d923dec49b16651ebe18a944e8b9f104c30944e9800634f49be94ac834713a40d187bd0cb2441c32991030f5e04ec18b85cf2202180490e4cdf8df2185a3d7c7bd034619643299103220e524488086010f2f0a84a6c41a38f7a19643298e1f19be48fc0d18e510f5e1e5c3bd843f1fe2539c85e4e5187be1dec884829f1ca11ebe24d87ae9c3f194c32c87bd09d2522470f8d3b09360a844a989770fe622844258295267a1b6c2404e1f853e387aa44d06d26f70a7c4bb948a8f2f0a7c24e87968fb30a8c25183c5062a1f62884d0c51fea126c7068a689ca33944a454e1f862a387ca454cdfa58219643bd91090c0a194ca6e8cdea213401ca5b906c99bf34ec24d871f12c6180466e47bd89d24b0466f4325874a172c1d683250f7913a606984e899bf4dec0018cdf284e433c704940099bf19649bd94e10ef6194c66f948b29661fd421f910900062b4c9d08ff8a21344241519488a9c3385ca704cdf9b96337aa70c003221650048724cdf8006337ca008d3ca6f74dec09d94e0a9cf01049c754e58c06538e30290c0a6f74deca70c4e901b14dee32c937aa9bf1fd4a44c31505294dee06986530bb6000ca4494df284e416c883937b22024df4251860116323c32a6fc5db01a652243bd94df29c2522c3018b24a9c341b43009066a9bf537406992f120d1522630c94512911537624e871e99fb011467e54db85a603626f2c0031bc953664bb887ca9af0c5c9a154d5a166035c83f54d3a15a035c83c54d1a162035c83e54cf80820664a5fd4bf24a553367f080d31fc54c969929310963b109458e54cb81a641faa64c527298f0c5ca2dc0410332516c929523d87b20f741ef84b32479531696688dea1df44c406990eea9871514262840f08263a72a60d07d01a641aaa5fc6dd01f552f689180d321c552ee91188a712e950569d09024a813422c8f94ca38936328a355c7dd0d5504360869409056919dea008211075a19dc0f8410d80060432569d40115a64ca2592d3a11649209e1ec83dd282a12cc2368826a95b3bc40698ef2a6fb4e9c9be4c01893a52b2086c11d1802043407354b9a1ca034c89254b7a742522aa5acdf30f0552ce24e943ca96343c40699132964b400c06990108b9f10fc3c183dd164a170c2e885ce904f209c24154af9bce512aa56c2a314e152ae8e991731d1650024b1c43f12c60f6437a840ca87f474c74387828c3b187411b43f787ee50fa355c7f30d554df69ea937d041e09dc0fd81f104f60dd4a1c83288ea71d4c9a15401a65208440f8940103dd52a6236941481fb50e407e54a79bf21e0c86054879baa521aa52cde10f05528e00194a0a927390c3c19172a89b1e0c21f85d5289a390aa29c00303e207bc0fd81f928a650e41ba94928c734e8480680d31ffd112e22582630c71524e73080fc89d313a40ce9493247e16649b154a1a3ea21f48fc87f50d55514e0f8945303f5527e18a9342a93b0b0c349549b87be4e4aa4cd49901a6035489a5499a19a035c8795497854645aaa4ac7eb10d64ad2a49d23f09d2026c0ce5491887e1e0c2088dfb0a823822a0dd41b21c1523ea4780d301aa450aa47d0d101ae4402a46c6032179085e1658216a6c342b406a906689d30b4c2749361034548f6241923d07854d860fd9361022d522e24e944aa91337f43c190dea90f1e0c8445485868e0632a3dc3ef262151e60228b72a8ef01545404aff89460a9c57f54758f92)))) (q (q (ReplayFast.packedGroup 6 0xc85d82b9164a194c65290c481f703a42e7810d2606126c24b90c50ca6336486382c3098603ec30190c11a2608b4021922d1fea148ca4140fb8586130c3718757183e186c8fe87f911460a6c35d8b9901f61a5c456808b25ea02c2983c69507be1abc2fe53038d6a0432592d37d1aee2c92086c0e90d664c0c8b790a9093a0432981c6b301d242a4978c49d1d03254c718410d9d02000c9be94011e8a04348e34e47a3f2484472352c1a24e034c87350d9a232034c86c4e43a1ee034c89c4e0583e207cc10682429bcb0b4412f81fc99db00d46f2478b838e072c07a44bf89864a72074ce4319d9039e24e82a31d5e300493684bf0fe61fac3c5881f10d603a407383c50cde156c22c861e99db18142e78ced1c0a17644158d47062a4bc432994c109824b044244e0599da130c3028e050bb14bc62e792f11a754b062919347082133b635985cf0c0a424418a8ced1972424498b90a6a2130ae48504ced8d66181432992f1214932e683980d320c12c96a00937d1ead173e02291090b9e427424e87570c0646bc5ac8447206a383494a45cf86260114692910919da32e430185cf284212745ac84252582139459252c1a312194c90084c12315173e1898045000637e484790c12802139485d88212582173a977c4c108fd3f76022853b893a000429d4cb9808a3f7424e829f19713f768848ced1a4a180c189804521824ab47ee90bb0b9e207c960d38d26324c247fa45cf87c61f743f98883052e0afc0fe81fb04a607fc11785e904724c4431f85ce9fbb37e418980451fba4e347fa8263088e3ada7eed3030c921f1c3ee87f3052e0afc0fe81fb04a609840ff8219045e0ca49f882390c22184c38784231fb933b688486b3232e42a424e92c122de000ca508ceb16b2111c676903ea5830c4c14f8327246a223c7e652ad893651d494ac8211096251a93ec7b524c72534383523fa4fa497a0d3c045034d47ce3028d38a21301147d4c6050ead390e30294dc9aab1814a324ceb8c0a180c8e54cd58c0a43f2359c4790d6532fe2b18546957f1c243074aa992b23e2a3c1c9590846093455f94348d67258c03b86b30c06425ca4585ff274240ba359c8350ef621f49d08fe68c73180c302911087ef19242fd4133997e1b9a03bc0770f060a7c4bb8e310266258c43e86030ef61d54021904287e72aa45d440778f0618e407580d9026601dc00186b305720fdc72191771e4a0b0c3bd877f167640741f98043252a0f6a359c7830c7204cc03b86b322ee45c4161869322f219548ba82a30946525493646b399aa000c9be8639026601dc67586b323ae52ac161877b2082010c979875504721fcc98381f299d71e0c0998e510c06195488446b380064df43c1813328a61b8c43e81ff0ed64e84a36877b1dc918e631c813300061acc2ed8ceb0266186433b94928d6718e40998cd50d66518c8b946b399aa1acc31c4ceba8c652aa359c7830266528c72886550006011418986b32842476a66ac133289929a62518a688c7304cca138133267a523c301887d0ef618e23fbc4230c2d1e0e3c18cd5008a0c4c3a9813300ee349430194b523b91e0e3fb81331bc233ac301878299d704cc03b94d119aa527443e94d528ea195485747f799d61fdc6aa8d3d19a9355609994d30c061dec43e93a11fd51fde09986192926335407587f69a7b0114189875299d704cc03b90b099ab04cc82d9463294a4d821bfc37f0e612b36262849b159a4bfa0a5c4c50586494c42386dd242203ec0a5934292eb108c309461d8c023552225c70f0d0d04ce09980770c3a25d49bd849d19aa0b0c262847f109648cc3fa93a126860a4c18a844b19d625248c24ceba6f60b0c2628eaf093a11fc42593a10fea0a4c9a18315089648cc32a89492301112e67586550896409a675c44b1f5133569bd8cd51a7e460a66ad37b08965054a4549758c3a04cc03b897512c6335266ec601297533567c48cd50c0a180c85e8655218133567c4877b19aa195466e949d10fa4e847fa4cdda17e431c7f9831504ae33aa66ad0c323e621f49d086b68c5318fc314444b99aa19242254975a11a0b0c2628cdd2112180ca048655211e0c544ba92ef2685337630c9486904f484430192228c3b34f466e8133104e4deca2480450626508430e86030c0a461491ec6552301209e9bd882719ad34fe30188349a7b34fc66ec13319ba04cc91e8d250c06539484486551f1242f266ed23d1a7a33747c486030ef634ec8fa94cd0caa47e412b8043280e41b291ec43f082210342918413247941b6a65906c9f13126ca3a944a99db12740208e0d0a752c9642592628bff127422094170822104c29185fe95ff00fc67648278c065372359c603294104ce03b81330ef61acc07587f7104e522c3fa860327424b048288655058649b482748278d6603ac3fb81330ef601dc3028603104d2b4e3768616904f000c85f90c115a6195485a8ca321791fde03b82b928a11ace099877b0d6652cca45843f0c06139459246b3826601dc30186050d66034ca53933d20f2195427284d521791ace30182b928a23374a7284e50caa13548864301807e3de2099c8350266209c18084c5262e17649198483029a1d52180c133104e131416180eb03ae01dc18082b90ef63fb4a288043216a095c636831527fa12ba180c4c5058647cca2a93170bb2) (ReplayFast.packedGroup 6 0x377c2518e8e99b3126c24e8dec99af04240024ca386a20ca41418ca299a7056465cc34724cd328e14280308f174a343c54c01869a20325ccc1cb039207340e3897d003a23f25bbc1cb0392264c4cc86d313352dce12d925894a70984a0649dd94a627722afc55f0b1a0caa10ac25d042a07da5abd423089913be27884ef0a1e0f625a8c32f16a1200e40188de96a30b7c4054b33901a05ba592c28d01992c6e14987ed23fa067a140c37505020ca2566c51b0d892aa61f48db294e3157c2868589065526ee2c7816e92ab00fc606495396b242d24a3c49d211121ae24e90968fe3110491547db80da4f9233dc57f0cf51c060058e048cf3073433c46ff8c0a1fc22fac3b10be91a962ed89ba8b4f1cdc2d341a78c0a069a1e6c60519f905360cb81708297148c0b8410d8c064bca072c14d079a03940868e0d2916512c24d86a50caa01040a590c28d4b01040a594c9218d04363bd8045021a052c32a8946821b0434435429b89365182072c7010dfe0f3404580050d4a0a6c24d80e5194651e47a140e5808a039237fc6ff0e0319541898045079a052c905925323a21e84908852728ba255237fc3cd01f61bfc14d804516351bfe8e28acd23850f361e686530dfe3834a45944b0936532432c90c48dff0114329877b08f21d94a3046b387de080c9ed4015802a01721e6c0452642127424d83cc8d53420c0048ef881cb03ec8b380090016428479e8fc7093a494c08e81750f1203921e6c6532149051e21f83dc81f71acc07d83cd0caa1aa402281470986211c29387091ec51aa61e686550d6603ec0a384c30d6a0afc3ed86a90e010f3635980fb0dfe01140a384c300022d5c423882d0936148c7af83e5079a4c4237fc6b301f6051c075821b03f21ad41ba82d505e217f41ef8b4b093a1bfa1e6c413079a109420446b381f619644a986530d65255629388468d671acc261895507ca130c022932492ab47cc7b049538cb203ec261821b03f21ad412982bf299e1f6c359865320ae01141898c6d23da180c8f447bf88e6143c1fe470987ca1d2a359c49b0e0103ee086870901f61acc32a877b0f7e251e5b990588e131acc07d870901f61acc435c77b1c3e41523dfce0d2992522c86347099c1a512ca4586ff8936430a359c10d0d6603ec18980451666149c32a91d08d6b086c0fd46b381f6473418980450eaa1fcc14a82a3214d1aa624e90c68d4b00245bb908281f7196407d4677801207c2274ce4b083a3ec207dcb7301f6194c33b843f09d119de18991cf093619dc8b7821123da40fc02092490dfe2cca33bd1cf09360a8490c87eb243e21ac0ef866f03fe1abc0f144e987b20f7435486a503f617cc31a438b85463fa207dcab916e6472c022800129164302074c7090c2d022e07480fb01162c9487786b3258213046a3849d07162d62074c0e909d22d64212849d252e13a404580fb093a254c4a48b2516b21ad44a3853b088e173c01f80431eed03a6274849d01d2254c45086b501f6022c35986590f7e252472186550cee25540699137254e44ea4aad0f9254e43d24a3d15101a6443a3dfd0fb01a644f235ac4e9093a03a407d808b0cb21ad43df94bd0982213423f8ce3108248cc904886b0caa506c151866f12920f143578cd707be1fe632485f68f7f4bc427446b589d2127407d808b0d663a0486c44e981d203ec04586b319721ad432c94c109d2195426092371a7620a424d92f68f0720ac74446b581d203ec04592ad0caa34ea2e7c0030f05052631f860e81f703a40a480fb0caa334a1e0c603047a1efa0a4cfdd02910e2e21283ae82930e2c0a480e90caa03a41c585cf0ff2251c32c90c32172126c1f186b5078212042918aa88783210c42091fd24120f041e74947800619646f994008de7104437986348ff3196484646b5807a2d4224cc6f90931173e1c585cf029313040a445cf81d20c4c35a86550b9d1ad624d89552431186e15f81f68b9f1964861438b8d660e2c84180e90caa139485284bf9096208424d8946893308e430b438b81d21acc95685ce81ef127425f408b94e2186c0458a7101d21ad424d86552131022e538861b164a022c53884c301d21ad46898e0f09361fcc07b822d268503de32a90c2811729c4261940314e2130c3fc80e90d9e4a7491185d90eae126424b86dd245e20ac98e848317322d1c2bb845307ca14bc430885b259a1d7440880f70716022c0d64b77a2da4a2c8b54b258cb203a2538c0e914e2196435987f9212203a489394c3232929c607480eb0d6611e45388b2501b21514207841318023a7426286590caa4732592c0e90d66420c32c85cf0d66429c0758ca3221129c6074865514e203a432c8b2494e303a40758479093a0a7c06c946914e12c9635990a7159a42923fcc7f9029b130c0a4c0451a25051e26182c30296051c0a681491bd24d0a0a3c4c3028e120a1e0ce8d07811fe607486b301f6127424d85cf8caa429214dd1cd021b01140a540fb808a4c82074c5cf01d203ec3fc86b3021a41b424e8003053652e4a008b7716491fe671a80d31c2d0a6e2e780e901f641b424e94b1053e1fe4a6e92950f920a6a592d10b01a6453a3fcc5cf01d203ec29d906c821b44fc06990fc81f703a407d909d093a1acc35a919681f7043407d861b893a1ad214dc22703c103ee07480fb211e043466c80eb01d2)) (q (ReplayFast.packedGroup 6 0x3040c78007160205744d28241081507ae0e681c7039601c4471818f038a1594004853103d6267c1a8828506520ef41bc89a5136e1c0c0f88b01254626c4370880d056e15ac32a89ad1d3212746fb4703841e15920f5c5650012071c0e58071031e07ac0ae89a503ea1f920f5c2390aca002429881cd038e072c03888e3031e07140f5834d03162684110815d134915960e381cb00e2063c2b2890f133e226c489834706aa0d344d289b5134608844d081f5133a07646e987031c72395c48ac2a30caa3932489c18f00e2071c0e58565121e267c44d815d031e01c40e381cb0aca243c4cf889b039a238c0e289a5044226840c582eb05da268c4ce81d916024a8c0b8808b1c81243e1a882509137071c0e581cd11c6007c4ce8021134e000c0e2800f11360d1c1a689a502e2268c11081d91342374c10493f3136626ac23b890f135a29c44d783d712230f2c71e490f893a1504720489b8396071c0e6889b11c515960e681c7039601c447183ab050a09fc4cf89a1044226942b2889b804249ac9f289a70ad626a41df89ac8acb05740c7420987320e542f08ad725d608220c5c375180d01c603892690aca00a400e889b121e07c40c5490f85de37223d7c0cd164a11c430a418b8f5e1594015801d00e2063c08382ef038e062c406839f06a20d1c57b8afb15ea2bb45808a9f15f2064e66c847b0db6195474c418b8ade062c0c9828504a1064e0e38aef03262bc244dc5650052007403882ef031e0d3460081950b8e04d415981c503de226c124836f28611ebe2b2801d00e20bbc0c787af032a329c09a47af847215940158029003a01c4083818f038e003c0f58911068e1ebc5878b17161a088457e93f316260f5c48749118aca01c4177880d0b8a2ca23d7c23903d6071c1a387af15ce2ce40ec8dd31c720a8c18a8e4d0caa395a3d7c347047207ac0e382bf12222b6c0ec8dd31b0a38e4151803f1c9a19543d78e56922308e40f585ad07320e541c882210e061c1446587cf122207641024911838e2b7456c8ae327e60f5c56f890f8796363411e8e3c8e0708e40f581c7062a1b6c71c81d916022b922b2c071020e0bbc0c781cd038e247c2b289131232062c1a8834706aa0d344888917122a1c0c28c8135194e002401184a9121e19740ec8e57062a38e248ec20528261c12381c1c7039a2454491813b0b5a0e4448e866915c22c0449086db15364cdc3814b0182be0012570c1c7039a2454491891d0cd20024011890f03b2374c726849d0cae390254dc5ad0b4a1b6c48dc47b0a5924661ba81c5101a4f9414083290ae209ec30a456580e207340e38a9b12362464012802f0ac92a6e1a883471222088448b491b838e0734406856b1a7624722b2c2ef197101c60c782ef00e2159400381cd038e246c653815d006a245c0fa82211225246e0c782ef00e215940c481c50056031c03383bd06520dd40e38b0115c20bbc1df8b030a3236fc09a4565839a071c488802b00ce36fc5778af12672064e1df8af480e3063c17781cd038e01c4032891b1b7e04d428e851912320efc48e418f839a071c0c985651536063c00380c112220d446eb418f8aca2a6c17781cd038e06340c783510b8a2444594c135003a344a54dc565039607340e388e3133e019454d45658326072c0e681c70aca001c06088e3013a001417780ff03ea00d22b2c18f0ad617142b282ef039a071c09a80ff1652247400280251a762462594c01d000915960e581cd038e238ca4289a5044226849f9818f0ade26a40c784130aca102a580cb2904422c02581cb2f04422c12570cb0304422caa54dc3510319064e54d8193003a37b417781c71bae0e7c1aa834d15c2001407f933915ea338c67e8cd895c32a6c0c9801d15c2375e1778de895c337b40c98a9b005200740f5802b073e0d541778ae11b9314646e44ae1820e0f6c0e38ce319fa33645a48ae1000a03fca6d8dd703b22c526ebce412452394a67ec10705de2a7c248800499c71a1c6898302953f124c32d8dd69537064c0e681c71536041c0c6818f123e0d1c1aa834d0ad6159448b8923122a247467189210cd211ec36d8e990caa3a3a54dc1cd038e2a7c48d856f000e37b4488819305de2a6c48b8221122607d465cccfd00092a7e0e681c7153e32e448b4a9f9bda001c0c981c7039a2444110891303ea243c1778e05069a24540f58a9e9c0b104c0e28281252237ce2b886149bdb064c1778351031a001c6f4d2910b8a372668981348327072c0e681c711c637241a880651136171c0c94dc9839a071c0e588e30b6e0e641ca83890b4a0714007899f1972269411089a103ea0dd413f8265133a18646e48329069a268c0ec82050f9e4adc70c88d911260c6439392e3136e18bc4d94dc9838e072c4cf82eb1b92268c54fc1d91c320c4c71c489b80ca2b52120c1cb038e09043f2c221134109063f281cd038e072c471827f27e6011c12047e5839a071c0e588e308d60e7c1d58351068e0d54066899f134a019c11089a1153e0992120c5b707320e440e581c5038e07d41ba82650c6226741948619287226cc4d192e303b2226c3f282409bbf16ec0c74a7986ee056c2c78565037e29e466b4d4780620bb46514b2588ee2c9269dc1cd038e15bc1df891a9a2703fc0024cfd81fe00d2671c10705de063c2e28565026a03fc2494cd999b2) (q (ReplayFast.packedGroup 6 0x23fc482890d0bc61f5435c40c3811e016c1778071039207340e3800f11fa2e649e580290056030406180c501ea0dd49f98a55000a03fc8f682d50392071c52285b70b660e641ca80c714ba19442ed85fd040e1a8c3e98a5910120f2c1f840c78d1207240e380ff0b660e641ca85e1018e081c4498df51be222d431086b914c61a8452f40f5839201c40e3805b039a23f401481f881930f2c21a40c7a4f607240e385b3072a1ae41818a5e811f016c03885b7073207240e681c7001e023c0ab88fd279600a45928a4514ba178406387cf1126191a063c399072a081a047c05b018e023c1bb81030b32070a047c05b00e207240e681c711fa4f2c0148a45011e176c2f18a5f0a3e4eda047c1c900e2071c02d81cd11fa00a406493cb018e001c00781c9038e29142db85b30b5a0e641ca85a5040e1f2c3e987cf24e61f9c42d880911260fc41e4808f089a162c0028a5b011614ac29480450632116a047c1c9038e29142128399071216940e686191be22974318862d1492298c12c87270086181404740c781ea07240e3807100b6031c0838a5881eb12cc1ee805b00e207240e38157279629541e58db900b6073403881c7039223f40148e5500860afc04687790dba1e8c07a8dbf1c423974189814e81eb072c0e380f51c01055e02d80c786ee040c12081c280b701c40e581c9039a071c4be88e106ee016c9d9899102ae05640e183650b7e163c2cc815d018e2604034840a818f072c03881c9038e25f402d837702b206ec9d9899102ae0d940e185bf0b3205740e688e1018e163c4c9899b0b7a0e641ca83890b4a062c4c1826507ba001430c8163130e1b8439388d90f9e07d4007897f006e081c2ed83fa8317055c0e581c9038e25f4110898702c600120aec1c9039626344cd81cd11c22c940668ad5132a0a2413f89810c4218ec6cd823d03de39220acc07100b607240e581c712fa4ecc4c88cd702af07240e581cd11c216dc2d9800f000e007c0108b2512fe26244ca85e102ae2604104823d0bf6365a0abcb25132a178414282a5131a2b5c1e5889910120fc202dc1c9039601c40e688e1038e25f40608097131a055c084810f036200144c88009004226241eb83cb1c42363471e8045047a4d2c02d41578392072c03881cd11c2071c4be80951306055c4c08221130e0ddc0ac82d503f2007c00281630cb20aea0acc1c9039601c40e688e1038e25f404a898302ae2604110898706ee0ea417582ed130a25fc0ec92670646058c00280091ba6245471c41578392072c0e6807111c203040ab83a904f5055e0e481cb00e2071c4be8377039a238406181c506520d2c4c28345130e0d4c4cc80950b6616b41c883890b4a0b540fc8689003e00140ab81bf02ca264c36d8705118a232c939927b0e4a0b8c4cd86a1132d055e0e481cb038e25f40e688e1012e263404a89830b1e166c32c899b16ee18f43138eb080e301c41bb818f02b204240ab87e482b30014038837702b20d340e282eb065205741468285031e49ac9f28df282bb062c0ae8071069a072c0e68cd306ee071417583291136328c2b2418b869a0bac00482b282b3057403885ad07320e541c881cb039a003c0f58159068e0d540c6818b11d6239c47688e511f2076453c820511ee1f3436d9472831706340c5870300e106360ac834703d605740e581cd0319062e0ac8355068e0eac0f5815d039607340c5818d83ea159400f8004831701c40ae818f0b5a0e641ca8391039607340078a790f5e23ac47388ed11ee239447c81d90db624720acc15d031e01c41bb81c5252605640c693b30cce0ca4109800524d6062c2dd85c50ad615c40e1849305a6064c9b5828d004217ea333c37707620bb41658666831b063c0ae818d00e2056494981eb256e0ddc0e581c5039a06e447482ed059a47b41bf88b9012a23ac47388ed11ee00c447288fb24d6076437085710dee395a45cc1592526072c0e688b90ac923a619488e38426096c0fc41938396073447b88ed11ea23cc0c988f8913709f4018418b80e2063c0ae8159252607ac0e581c5039a49ac9f2856b0ae2124c3438cd911e6271c501818b0042226a0acc159031922e604b93e50815226e0e5822113a627441df89d48ccf070c2dd85bf24d60334018456591d2239c11088ec83d707140388377031e0d440f5827b87620944004853082bb01c41bb81c505de05740f5c3510652084c13d81f882bb01c408181eb031e238c0e285650b660e641ca81cd001e05744958005004600942018303124a24bc28c89390bc624c433386bb0fab081c3ea88b882bb063c934818f00e2238c0f5889b256e056c0e2856502b9238e0ca840282bb0ddc08181cd000a008c012810708060c0c0fc83db0b7a146434381c30926336404d896b12ba24a44a1815d12d1226e038818f06ee040c3f2cddf037d1c0e04a81f88acb00a41778565031607e22b2c3ab03f2100c04a85cd0199063e038818f03d64aba120c1030b7a295a0f5c10306ee055c20185bd037d063e003807106ee063c0608031000a04240ab81bf0b3207d4906418f800e01c41bb81c5031e031c0f583290312335c0dd41eb80e2001c0f58157000907ae1bb82cb0375063e003807106ee072c0e281cd1a8e00c447381f511d2088466988ec82bb07644884071839601c40e381cd11c607ac0338065133e) (ReplayFast.packedGroup 6 0x22c7488e9b1bc215ae18a852989460a8c61b42a5875a0e941918657054a102c02f804f03aa073c2948863013e109403f808b1ce2194c13f92008a53017c02785290472022c74d83150c0a483a294c05f0a46022c6dd8e9b27420c5430288c30a51081602f804f040915961d683a50646017c02781d503a239b46c58e1d00f208e4102452999be1b921a2c313062a38d213ec1d503a2254402a8a9c83b70f8c6d9407f828201fc70886550cae0a940458e08800f001c2b5839883530ecc1d692d082ff073c0e8817f02d501fe03f866103b501fe33081410aca09f46d7807f1afe06a40eb834501524ea21a2c1410ba2172c6e584b10a5106a60a08dfd028201fc6bf81a90aca19842e881d10b96372c25882a728ee14a203fc1a90826050413e8daf0aca19842e881d5039e07442e580791b9612c42a182390a5237f415392a1162a1f1c03f8754835315940a086610ba2172c0e98dcb096214a429583c7041220843e483451afe01cc2a180071bfa355c15381a9002227921a2c14104fa4c6c6d7427d868a09ec13e452b83a2074c6258ab501b6287213ec52b02821594704808b0cfa148c13e434582820d142958dcb1bf600f49c3452b828219842b283451b9617442e584b10a52074402a852a8acb05042518dca868b05040ea81d11afe218c7018565068915ae10480728acb05046bf800703ce355a2a1c00b069514ae54082a31bfd14a60ea81d103a6250c48380db11e5122e6db8db101f636ea23ec0470ba21754a3e4435893a5072205c08b1cc10e660ea81d1000e01d21c8cd8b000e079c6ae427d839e07440b542079bba05d46c741418282017c0e781d1075a0e9413e832082830504069817f8a8215141524141809e148c0a0817f1cc2081c1a586230966376424e875108f9079e2e885d50792079a1a5c1d503a20d162118074840f050470e817f1cc2148c0e781d31b16022c9a6884b12b6120a0bfc14102fe362c0a08e1d0a7e39b418c8e1d009e148c6ec92390f42482a0bfc047028205fc72f85d10baa081c6ae834503cf0ff40f34345809e0f9411481d503a201d2103c14102fe397c06a804f039e074c0038113040e12cc1ef8b9685670eb41d2853f05650ad613d8e2282830ad40a083450916188a1a2c8c702810c965ae87ec856b05041d683a50567017c13d8320851b0ecc1d683b7074a396418b8e1a8283050449e8192850b126c56441938cb20a120a0c19302820f2415980d301160eb41d982b70b9617442558e91064a37820c9c14107920a3406982b4828305040c980d305190ad632982b38ba2170c0e781d32675064e1598141856a05046ee8def0326373424d944b1c1a218c6d54193839e074c069811102260afc25981cf03a2064c0e781d110961fd414b82ff02d1050615a81cf03a60504069811102260afc259849d08fe212c3fa829705fe017c291804f108d064e241852302d5050615a81411c4638b424f83ad074a0c84431805f03d6148c9fd41418b96174425582b5039e0eb41d281d30282064c06d80e1135a04fc1908a028327172c2e884ab075a0e9424e83450a46064a1a2c1d115861204027875082830eb41d982b70b961744255849d039e07445408b15028204fc91a42b58ba20ecc0e783ad0b96074c73882b5057e044406982851bc2195474884ab056e0c961518e2503a20eb41d281d306420c4c4ef8c3701ba29ea15ac077056a0c943f9834510c636ea1a2c3b3039e07441d683b7074a1d54027804102d6389a192c1cf03a20a5c17f816905190b8e03b8004856b17441d981d503a20eb42e581d31d22129c6f082b724da0a8c25187f31502250c4f2881f078e0f1402a83df0026364c4b38d6685671954152c285039e07441d683a527390a3632a82858b860c9213fc4c309923a5213ec0d302d509ee0e781d1075a0e9406b85432739090630192fa80a307540e8805084274a8425192c3078d082611c8413039e07441d683a508460824120840700be084c02f82ff076607540e783ad076e0e94045827b01ae359c6ca8e97007e1d546dd87dd013a094c117427b80be0eb41d28320848308241d683b7084608e420983b303aa073c1d282410116104404f827b04fa14fc6b38dbb1d2e365213ec04f0a46170c2e5854701aa09f46d882051b8d09f613e8e971aee35646ab94c71ab909f66c58d7f1b060c4ca2d427b8276035c3e087431d2e359a120c005076e0eb4211825103ca182c0ea81cf013e170c1db83a503f607e413286350de61a9c396422988264c42109c16b0641082621183b7075a4e9c128420783aa074c0194205a4aa069a0f5c045008636c20e2d43b1ad60f9473a41bd8a460bfc02f41938642017a0c7d30b0d710636410881d103e1fd443d85d9052a1b64338418b856a39f495a415d841a07ea0acc0f503fa0dec19441578f0e51c2083c79307a103fe28d931e81eb07ec13e81fc818f0a2406840c586320c5488b40c38a1a15a4195408f86ee04540de40718a9a016e409885d0a5d00d602d80c3011e00d40148702806b016c061810305de07340e48395073216cc038837705aa1a24062803500e2016c061810305de07340e48395073216cc1bb82d50d12031404780052672241c15f81f5120202842cc81bf2546058c0b281071206242c484822908f61e2c70340c5801e008c012801d0606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cec09b812b027604fc3cd92cd148e1d8430681c117be01f404b8935041309e405e420589ee072c39c82e9040a04ac3ce8799116e21942ba8bcb17de17740cd84c70c6d081639c86af096613dc2de85cd001e07ac02388b3113e16042be8af9040e2f7c04b80ce83d7072c00780d103d6081410385510aea082439c881324ba087406d8ba3002624aa10ec3bb01d603bc0c1813b037e291a104cbcf002624e2103cbcb002624d2102c205179a118c49742058026117c49b41eb9792004c49941e78362044a0eac3190c85074e2b88355252107460e88f35054e3bda0e8c2a1053e3c020e7c50d09d503f68a483152251001e00380fc8187001c06141c5800e0a020dec007151106a6003855e8327001c538417f800e2d5a0acc00702b105d6003870082a3001ca00414f800e2cea0a3c00727d50506003877e8243001c20e410d800e091a07dc0070485038e00382488123001c9dc4081800e4eba03fc00712f101d600387d080e7001c2eb406f800e4a7a034c0070655017e003832880a301a4739404f9a3e348436a8cc6809b044c1778138802b14fc2084007809e05042e1800704f6174400a84ed027601fc1d981d10b960e940e9808b08160ad46f084a9009a0b5413f8e9505862a444fb80dd192d0136003808b04f6000c1a58d930b9617442548de1081601441048413076607441d68653051a0adc74883f3270e128c0268a80809f05fc0034015800e01440e781d1002a05ac20383d907be01440e781d1000e05ac0278228802b001c13d80770815001e040800700a20eb41d2832107b2101c02f400780fe01cc00380510412108c037801500ea07bc0f68009053235846ee8207023a494c3c480e280eb0054028806f000e104c03a8d6128f6084473a407580a208242e881d50baa074c03a8009060d00560378e3f000e01cc03781210029020600386f500a100560288423010207fc6c78413047a02446b0920b26221dcc00a409182820ecc1d288ef05aa1ad2040cd8f27e24b743e3406f80e6001c0ea81d301220004410806f01020f7c07d4081a726014203ac009043901be003807300de194c2e8807f0eaa1fcc0a085c30766073c0e883a509e601d41f28d7509920b546ae82c326862c8c09f8a9080df01bc03f80070eaa1fcc090807507ca35d46b88d5b25fe3572037c00700e60204048806f021a048632d8192821b17542e883fd07661b249d5406f80fe000441681d5039e194c03a83e51aa235d40ba8dad00de109404f8d4c8103014421180011042104c6bd9387078e367c32b808081230144209800110424c643aa87f300a2104c924809113fe3a1a048c07f0cba398c32d8ea929ae3a92039c00700a2104c711807320ca38a2039c051000e104c0ea81d300e6086c36f803880e7001c1c18074800f0114003803f1b05001e02280510412011c003807328fe218c0f5407584520142037c07f24a61e8c0a7405180a201fc1d683a528ce01bc03a803b01220434190805f0a4605440ba807f1bb203946f0410d8cba0142048c05105660144a33807500de00ec1d983ad076e0e947138001109602446e6849d08fd024601d807f0e921dd425984c31c46051c1ed83dd1c560f7c2128257021a4c4402b809080eb01bc028946700fe0ecc1d683b7074a01d46d88863081e00fc75d8e230a4609f4713407580de00f402881d503a63aec206842500ea36ec4318e71000220b41e783df07ca0f8c6b38e8701f7086c01c407580fe0394102807f01ca01d42618e5e80eb103c291806f007a211a037c05100de519c6c1807f07660eb41db83a5008a01d46bc8863124e3aec6c784251a6e365203ad4671b060ecc1d683b7074a3834425840f0a4614fc6ca87c51af501be02881d503a201e420782390696150c1cc8ebb081a013c03a80fb00fe17442ea840500de071421f810d09d237ac74f8d6f180a3a2a07dc07d00a205041d983b7074a196437682d50c1e192413281fc80eb150c028840d084a0d2c75d839928ce01fc0a085d10b860ecc0e783a503a6079c0de812110c6094c23e947f038a13b432a81a90cb20b5403a89dd01f61a120dec07f0d4a122c6de414f8332053c0de8150868b131442342b5856a39c2152c3e51b65079e6da8d5b10c6079c71f415183320542146c2a30ca63a4213ec4c3108d01d603f81d503a2362c03a83910e9a397c102c8631b6d01462e883b3075a172c1d28323054a09f415b84b100a208140e881d3068a0a347168def02ea2a744c380df14f50a361a2828d0a523732146c1d1091237e40ba84a31539081602882a50ba2172c25883ad07660adc13e83a506460814146848d1b3d0a3610285d10b9612c402f804f03aa0744146420583aa07446e68d7b1bf201e411c8204851b01e42a182390eaa1f1c3ee828d1c5a069c75c428d8546128c950828d186d0146028817e891b15ac6d34489a5ba4e1213ec05102fe0a942e885cb09620eb41d982b71bb23994251852b1cda0e941918e1d0aca0c6413e4051854a0eb41d2832300be0ecc00180510b4a035c2468489056e16b47328e6d1b1638746ec84a3063209f465a45ad80fe073c0e983450b5a29946f78dcd1bf20a841028e371ba916b602f852300fe073c0e9834514ca0a8c14f8e2d1d72367c72792390c0a1e9435545a5875a0e9419185d10766172c253840b056e) (ReplayFast.packedGroup 6 0xd7c0d580ef0a1a2eaa22ac711069e0d4c015835506920ea419683ab019e115403e806914d6001403183fd08922e942ca858909b612ac38e84a90f6a497408f44558e2201a403e8047069e0d4c1aa8a6b06920cb4001807b08aa157c0c387a725ea12ac224c44907f912ae2b98ba10b2a1624575871d09130d7c0d6445589d21124705402b87521474015411f830a060c02a855f125600ae01581388157145428e855e80eb0d4c1a7807505ce2e9c1aa8a6b0ab615445d28407175901d61a98349069e2e841af835514d604fc1cf85bf0b9a02ac2ad8551174a2eb403a847108de11945d1892b175e2e9c2ee8085035a1ee496988510c3218845da86eb0e5d02ae227835306920d3c5d0835514d604fc39c81c907521be41f880ab25ea204428384fd0a162e8c5d589c108da06442558ba48157113c2e38ba106be04fc39c81c9035a02ac92e88130a0e13f45d18bab00e611d45d38085125502ae5d0835f027e06b40d5844f07e2125439c832d030a060c01d80830eaa270445086810a16047c24480ab116e24ac23b8475175e2e8c2ee86710d750fc65d0813f0e7207241968ba90a06204c2dc925d0eba060c041855e85cf0d4c1a4834f17420d7c1aa8a6b027e1ce40e4832d07560fc45d5845505ce1e9c92e92f510b606b403e80851256033c007850d1752140c35688131382114c0158ba28a1b0d4c1a4834f17420d54535813f0326030c5d6859309bf2ed4370852e88ab0d3c1a983f117560d5453585570b6614345d442e7869e0d4c1f88bab06922e841af835514d604fc39c81c907520cb40c184551752157c2818191010603ac173852b125511561a7835307e22eac39c83a90ad2064c28680c3175a164c5da84550a1627040c884df095111561a98349069e2e84370835f06aa29ac09f81c9065a0eac2b582470e4e2e94310830287e30d4c1a4834f17420d7c1aa8a6b027e1ce40e483a9075613f41f892f50b6e204422a84510b49170e3038ba48b6f0eac1d4834f06a60d545358349174204fc1af83f10f6e215c27e839f0aae15445d48bad0b6616f428c851513822e8c07783cb099e1a243458bb50dd61cb22d9c353069e0d545358551175a15242d9806887e313f439c81c9035a06ac03e808501d603bc49589c1019e00a4007802b16c22e8c2f1845307960fc441888670aae4ce45d4456b8392235c46e925d0f7621b40c281ad08ae011c03e856a8b670d4c1a4834f17420d7c1aa8a6b027e16242c68bab176a13f434585b324c223743dd81ab01d603cc0778b9f14ae27022d9c35306920d3c1aa8a6b0e7207241d586190c422ebc32886070bb62e942ad84511022187c97a80831381138e33f86c8895703ac1a98349069e2e841af81ab0f6a49743ae92f50b9a113c2e3835514d60724196855b030a0154495847708ea11ac5d78ba3174e1cec30688111756141c2848bb1138219fc26384e30955159609f814515d62eb42c781c085cf0cb43da925d030a011c3ae92f506a60d3c07084950abe0ea41d582e7027200ac5d185010b5a16e439d8baf08ee181c2b245ad86a60d3c22c845f0b4b2e94181c607175d0b9e2e6851f0a3a144c0688bb117462eac014873916c218341738ba710164fcc1348b9a81072e841af813f038e0ea419683ab035606b4075807d026a04c418181910b9a13dc28e8bb117562e8c39c80f3173e020c4958029019a2d8402382e70bc606143d587670f6249ec1ce860d0d7209a45d386890d162e6c9f78bb481071ce45d0835f027e071c196808308c22e6c409925d030a02ac40a82e703ea2d822b8c459102649740c2804700aa15ae066892a8acb157c0708ba50f6a49740c2804701a200ac1df8ba28abf157c4e080dd1751157e07080db138d150e07682db025114ae0e38457010a16143e1452989ce0f72028c5cd00c60144182861086e70dcc0e144f397f2329a276c46d00d113a62b38e0b08da01a426d8b34898f147c17e86c8891b1a4439240c98afa0322245c7370a9e15e436993e68913072c285886c88fb0f2c07884ce88c71a7c288859325050826231820885670b8415944338a9e1c1a20ec6ed0279102e1a1837100bd001e0f78375000d0fce3248634876f4b7c99643b388d6031a1d6cd4909c2258c220843d092622440bf43a599864d0a1ccc1b102210e5e1f18f2c87230fbc9e84383a1ea0fbc785434b971a154c5c341e9847a07a2195c1e125860f12047c08f03810ca6845917509464212183c49b23410bbe83d829f225d0ad615a829f054e469215ad0b705424252159c0df02550a3684e82a121890a06228843284ff1924307427b904e0a52124c57508f613e49e28864848f15dc2288070848713fc409421d819e081e103809701322ba2103caf3012a2e72102c26d172107ae27b85bd0b9a072c259820501b603745d68ba117522e8c5d78575028a145c39d85b910ca2ec43d892cd24f620bc17485dd030a066c02381eb025213241f8420589ee1734102821d001e090c5f782070e76033c0688047116616042be8af9012e2f7a121c00f09ee17340e585750486227c2dc80470f6203443d994811259090e39d8bc317e6051428b8be51b9e11ec6f180d702dd087627b81cb043a15d412185b90e760e5c5e18145026d090e3d892cd0f6604ac1708ba0843b13dc2de81cb17822eb45e58bef05c2)) (q (ReplayFast.packedGroup 6 0x20443d8927300e6186492f868b0d1a2eac5cf80c30a260fc42af8aeb030604ec1c34073816a0d541a9834f14d60724024809100222e8c0378bb10a0e116440892730e2201a41a48ba106c20eac32885db015a01cc92f40ad86a60d3c0088ba308b21c5c05640b586aa0d4c1a78a6b039201240488011174601bc5d8850708b22044939834917420d8439280738d1601ca059c4590392051437082470af215c45d385b900fa1ec43ae8489030a2bac02a8097125502c62bc92c6815b187c4e0851900e102ae2bf80739756030c038c3bf175101be024809106a60d3c0088ba306aa29ac0e483a900de01c43878607176a1b3418686c7174a13dc28b85111382157c34e845917562e7c2bf82db01e20692037c353069e01240378bb50be22d84048801117460d5453581c906922e8433980730d121afc34d8069175615b42b4856309f62e945d48bad08b21892039c353069e0d5453581c907524b6c36484c7175613dc28b89c10abe15fc00b82e502561e642d6886480df0e7c039806e81230d3c1a9839f0e6a1ce45da8bb100de01c4039c6bf0dd21cb2038c3a90e1e1a64363406f873e01a4386805d8d321cb2024c353069e00445d1835514d60d245d0832d075616ec2de8049174a01c402e8735176a01bc2c6840880e316f42dd8353069e0ea4280850709f62ea45d88bab0cfe138c26e84a680bb11642588573039215c42dc807d0eba1224575858f0b362eb45da86e100e101261a7835306922e841aa8a6b096215cc0088ba303920cb4209804912560174575835f00e6237c04880ab0b72117c18140ab869e0d4c39d8302812316f42b9835306920d3c5d083a90a02141c27d8ba917622eac27185890b261a245d68bb50dc21c92039c32d07561ec43ae81850912011c03e80cc80bb12c42b981c90b1e166c2cc8595175a2ed45d38bab0dc21cd41b084530c1a13ec43688070f62237418d8185091a00fc149805d0ee21faa024c34f06a60d245d0835514d612c42b98011174607241d48461009201cc4e0850901222bac2c7859b175a2ed4370873500b502462de85730b760d7c0488085174e01bc2c88bb517561cd407785c0812306b43dc92f50ec220441cd80bc80e70d541a9834f14d60d245d0801117460ea402484610ae607240488aeb010601cc05640918b7a15cc2c7859b0b2a100c5d68bb517562e7c370873506c213ec6c4848c80e711842de85730b7607240428083174e4bd40378591176a2eac39a84fb102101262de802b801e004c09c89c080230d541a9834f14d60d245d083a9065a1c44015892b002201a425880ab0306012400781390abe1c3c5374049865a0d3c1a9834917420d5453581c90e2200ac495801100d212c40558185009201545d280730ae602445da859b15d60d7c0d680ad83761ee2048c32d069e0d4c1a48ba106aa29ac0e48711005624ac0088069096202ac0c2804900aa2e9403985730e6a02b42c7858b01222bac5d38bab01620b9c22b87b925ea2ec4408876109f213fc1048ba913822ebc33f85ef061902b6196834f06a60d245d0835514d60724388802b1256004403484b1015606140248055174a01cc2b98bad0dc214bc1a9834f10c24b8405a407380d215cc056807315d6163c2cd8595175a2ed45d583610dc214bc4308833100e237418d848d250d01ce034857306be02145d3807300de162c5d58bb5175a1cd4370852f10c2216c419875d102223740d584bb0e4902ae5d08a6b00d212c42b987a724e64bd442d80ab01662bac1af808503562e9c039806f0b162eac5da8bad0dc21c94262852c816715cc2c7859b09be2eb2055c7a710b64bd493987b1174229ac2588573039212ac5d5848915d6163c2cd8599175a2ed45d3873506c21b8439284570a5a12dc2dc4011869e0d4c015892b06aa29ac1a48ba1065a0e7c2de84f70a36143c28e80ab17622eac4e082e9016601f40088e67025601543cd8ba503771d8405ac209060502ce01681830f561e64093878501d6070c575402d82761592008c34f06a614744e0851b17620ba439c850f17560d5453580ab09ee16f40e4834917420cb41d5839f00fa004402a80b3016a2e9401681830f6604ec09f8bad15d606fc07583bb0afa101c5d3402d8f561d9c92e8799073a204c3c2835d0afa2bac5cd809b174d004628e89c100222d8428d8bb105d2143c5d580ab09ee061c3d387ab0f5a1f9c3cc8761024e121c0788baf173e17cc0fa93d7173618641ae826b04b100ae1aa8353069e29ac0e4834917420cb41d5839f005627040dd85bd09ee146c28780ab17622eac39c82e9005a003c06880cf008e061c3d587670f621e643c28aeb012a025c5cd8ba7040a15f45d785b908a2170a016c2e90e7204dc733813b027e011c2b28aeb01a202540df802d173603ac5b0835d04d216c20ddc34f06a600ac4e0871106aa29ac1a4832d075601a40dd889501a201f4007802d16c20b9426d84550abd136e5d08a6b096204dc0c184ff0f4e2eac97a84aa896304fc0a28aeb0b1e2eb222ac7110e1e12c20ddc71100d20d3c1a9802b13820d54535832d008e1154007802d01822d8417285af175206ec95780d7095106ee1a9834f065a0d5453585af17520d245d0839f0aca06143d387ab25ea216c3cc84db15d616540dd8bab01d613fc09444db8ae60d4c1a4834f1742) (q (ReplayFast.packedGroup 6 0x118c9d9872d17622e7c34482dd033501c61a9834f00922ea4008846f00e501761cf832d07520d541a7835306922e84008804900de00ac2df844f14d6072403e805d174e160c2be8577176a2eac5d686eb08c64b643978bb1173e186416e835b00e22ebc237940e80e309e42ee925a80bb11942348ba5175e01546b28780805729ac0388ba90aae173402e8139138200ac39d8d53175e004c2398ba28057173422781c9116616e402a87b1174a060c236802d174601f4015936680bb29ac5d48557089e07240078075175e1cec43385b90ec21ec4104805d030501d603a8ba880df29ac5d4806f175e01d6239846f00e62e8a037c55f0752173409c800f026a03ac1cf832d174201c45d48557089e072439d806f00aa2e94236846517462e9c03a881125ea20f40418aeb020a2eac1e5849d099501d62be858517560414575406f84f21cec5d48557089e072403780bf0b721df492e8185027e00b45758105175615f421d8ba680e32ea42ab85cd0b3e1404281850509f22e8c5d889c1175611b4233847508e6118c5d28ba712562ebc5da83610c4201c408f813f015a2baa038c7a70f5a49cc969925f10a21a242ed86ca809300442e68353069e0ea40248baf08e62e8c03885070a122ec44e0867f0cc6138a038c39f065a0d3c1a9834917420d545358011089e01245d78477125611bc5d280550ab60ea42e68473174600ac0378469174e171c0e48a6d095219fc5d887390b7218342bb8bab090a2eb2037c7b125c2061405c805d80fa00b2024c01108360d4c31f861280230d3c1a9835514d60d245d083a9002215242ce85a90aae156c2a88ba9174a2eb402e8bb506c201bc5d885170cfe01a427186cd0b161a242ed8ba70c0e2ebc310925f0092236a037c35306920d3c02e8bb506aa29ac0088551175a155c5d481930ab62e942d5859d0a920cb41d5839f00ea2bac2c780690a2a14644e0830305d22e8c5d5868b17420d842ee819b0cca22b413c826d24e624ac5cd925f012a4b2a02ec353069e0d5453580110aa22eb42ad8ba50aae2ea40d485150a2e14645d18bb113820c0c174839f06a60d3c1aa8a6b0aa22eb42c686eb0e5e1cb434486190b5217740d2819a80934b4c320401180e20d4c1a780b3176a00445d1806f175e117c024835514d60d2419683ab073e0244288851f175627040f586eb00b902461a9834f016a2ea427b80b3176a02ac0088ba300de2ebc22f804901220d5453581c9073e2ec42ee80af10da16e440888b711321ec442d80a3175602f4397872d0c321a2432283930d7102f61aa8353069e29ac1a48ba10d9e1bac5d681451235028e1aa8353069e29ac1a48ba1065a0e7c28989c10abe1ecc05186eb175902be1a9834f01662ed4024839f02fa0d4c1a78011174601bc5d78bb10bba02d40598bb501560124048835514d60d245d0832d07560e7c05e8bab0a2627042af80a30dd62eb42bb80ae81471cb485d8689014622bc84a925d062e060a05ec353069e2e8c5d885dd06aa29ac0e4832d073e15d42be8581175a2e9c57586eb070a1cbc3198b9b04da4a643538b9e816b0d4c1a780b3176a00445d1806f175e117c024839f0186145c05a851917562ec437589c10bba1cbc39686190d12349c30f826d0afa2e6c3198ba681670d4c1a7806f175e01240088ba3016601a409285171762177405e4125809202cc03484f701560d4c1a78011174601bc5d7845f01220d54535834917420cb41d5839f024a2ec42ee870b032215fc5d585131382157c85d87190e36028c0d2cd230c8106460e483ab073e21b41f88679113224ac320886f0c3218845cd820704c9049627b81c90a22147c5d589c10abe15fc43285b911661e643d88047030604ec09f8aeb037e03ac092800f0026034449540ab86a60d3c0088ba300de2ebc22f804901220d54535834917420cb41d5839f0bb602ac38587110e5e01a45da85f70a2e13dc0e485110a3e2eac2af857f10da16e4459867911321ec4023892b0c8221bc0c180cd0c4204fc10340b3809202441a9834f00222e8c1aa8a6b06922e8419683ab0ada15a42b18ba517522eb428080b2817b0d4c1a78011174601bc5d7845f009215a40618069175614642bf868b0c3e2702055c353069e00440378baf00920244055856300d213dc30c85db06a60d3c5d1845f06aa29ac0e4839f0e161fe432086bf0a2222643968bab10da15fc5da40ab8156109430c85db00de0124048801106a60d3c1a48355065a0eac1cf8071016a02bc28f87f880e30d4c1a7801117460124034856d0ad201c45d240af975213dc5d08a6b175a05145d18baf08be07244e0855f03d61ecc5d587ad24ba1444969881317622144057857b0d5a24ac007821c816b0d4c1a78011174601bc5d7845f00920d545358349065a0eac1cf80c3016902ae0088049015502d65d5851903d62702055c39f0e160fcc02e87f880df004403780aa815b04140c840ab86a60d3c5d48ba30c0e01ce1df8ba480df0d4c1a78011174601cc5da8049015618b45d3845300de2ec4283809106aa29ac0e4839f0ad2030c0348bab0a3227042be870b10ca1cb442b86890d4e11f45cf40ab873e1c2c397407386a60d3c2e1804906a60d3c0088ba301560d4c1a7801117461164024871100d20d245d0836100de2ec4283809106aa29ac0e4832d0b72) (ReplayFast.packedGroup 6 0x235c46c925d0f32061c21a805913850aa6070846f069628341548c7c88df28946488cbd05c209e4078835b051e51643ca434b8aae038439a857f06962ee44f88c7305c20d842da925f251e02e44a588d708a62c7c92e8c89012e061c0238b2486971cd42ab80e103b219ec46b88d911ba49743cc8071030610d450d813b138a28049cb854704ce1ecc60742c7858e0efc55e898b151a037c15442c795662a2c54b82c71311004666c835506920cb40088485069611bc6298487877e3122242cc4d07630efc62142e58c320b941d88c5a85cb18641728a8f15822b1c4c78a9d058f0b640ec836701e20a3c46c8801058d0b9630c84850912036c24382e4891307245078a35143a280c22c87350afe156c1b0928e890f186406d84871a0a0aa4645448781b60b842ad8059030e1eac3cc843104f21e149e980eb03862c82242cbe11a0228bc6738c97198a156c02c82e101b60a3c73383ef21290d2e5438a7f14fa1cd42bf8455069511be2ab857f08aa497c46b88d924ba1e6423180dd086a061c02c8c2688c7278c227c3bf13c110d606e8278876327946258a811856318462081cb0ab60d9c17bc7350afe0bda1a5c55305ef116494742e597760aa45f442d7a98a0762154c1d9298a09e2137d085215e0a8484941d986ce1ca20a1c607027a103a05dc79904f102c61d583b10285005e00b86730d8d005e37c86af07620ea416b82fd05ee0bec17886510c0e182430c81ed0ce62b3436285c509ee144428b871301761b3c374865d0dda10d400b80b103b2312462983bf18c1076613781d9190e32441df8c9c84df2e2c5c983bf1701076613781d906960aa46658cb3077e32f2154c28f06b638ec8af82e50552128c09d80db03a62b1a1a5ca19144a0efc51a40b1839627f44f689bf141607641478e38802f113c05880170696118c3488e691d69118e0e589b913ea27e40ec847b1c810d2e19b857f069609bc33d846318e60efc63a44638e6a0d846cc8b5086971cd41a5872711ba237c6ed826708c611bc2a68553171d11be5c4854b1709118e39a886d00e211645c1939716c90d2e1b0836716d9005e2bf873508aa1c9c46e834b002e2dac5b4854d08b221b21a5c1cb13c60efc4f2401784de15fc22a872711be1cd46ed833113be005c1a5445586c20d9c611434b8afe1cd439388d911be1e646ed8129066203c461140b18e6a02c4137845518c631344f38c390af2153422c81cb06c20cc440a40b18e6a2dc45c3834b137a2e541b38459039602c222ac33704de076422a8c77193e27dc1b08579039602ba22ac73506ce11546668cb7140a15e42a684590396205222ac28f22be456c24d847f1cee19aa227c735089e32046218ce7142232b45be81cb01be09bc0ec82a8889f1cd42bf844f184a30cc5b389e106ce0cc413781cb24e9113e22a8b7516de2dec2278b7e88ab0cdc13781d908de115463f8463141d11be6418a1308c7072c33d44558afe11ec8bb8e410d2231c41b080ae886b10d45ed8bd3077e2fa221ac435176e2f1c5d18bc9177a113c5e544358e6a10d44e48be116c62f5c5f58bab0396005c2a984590af24be41594435886a2f545ec8bb9177e2e94227c47b0d220a3c8cf44358afe1cd422c83bf1776271c5f183670d22072c2a6928e88130db43924403869a1f6a200c50f0a221fe21fdc3e327590fd61f184348133033c04c828903f10e9e1d392b487e3127c1538e7887ab10ec20643bb8b32026c52843b38a82124a04cc46b0131001e0fd81f1000e07e21cdc25f28190e4e7728edb1dc2039476e438785862c6a1b9c6b109920b0c6b9435f8802033c1aec4710c250d4e08884d902710cce16a839f056d0c6e1f18b968607163c18185470136158420643038b1e4d8a176c03b01524a243a442e9832e12cc08c42e78c021762172c32f051e174c402831a852709bc19b839c84f30b6c078812684db0dc404042438396090a134c0db067210c43d48182848f146c36442378ea211fa10ec043046d08260b8816b068e4f9204cc099149d081e3589380840b015c11740bd8c26185c38780bc83d702741d980a483775034167837b022106b60d683e3265d06b678b9136806f00dc018847507f506a60b5837302dd069659683c68337135c1fa41938596017a0c8c82b103e0f3c0c2ce8d078504061f1810082fb476c1509172824b459415091ba823f10949154105a6320f0c080c3ef1e7503261d3866e818736b42648829114e511205fc7a9030d02f614582ed00bd02e6199813f01de040205ac1c31b7e0702059c453019102be39a832f0dc249d2056c55d06820612055c39f07560992051c37d0e5902463078d870c25020e1b7808080eb015406d8ec280e70d0444540718b0601be229886c80bb07242ae8c3f07a9012614585f327ad00b62f78e12805707242a8886c80230d4c1a78011005624ac238846b081900ae0248011069e0d4c1aa8a6b06922e841d4832d073e01bc01585a300ba2e8c236846708e62e945d38baf00aa1e042c1857d0aee09e43d68bb517562eb43b086eb08c6121c96c8bb100fa2e7c16e802d06b6229202ec39f065a0ea41aa834f06a60d245d08011009201bc0158a6b1752155c02e802d03061eac93d8071175e01d45d3846500e501d600885bf069e0d4c1d4839f0b0615f42bb8585176a2eac5d68aeb0dd6)))) (q (q (ReplayFast.packedGroup 6 0x15f4630862d18a9011e145860b0ca2020c05d8047146a28cc507898f145e287450187350daa15fc22c805c808f0a2c30582fd0ca21864067832f01ba340c6778d29158a346c22c873506c21a442bf80db1166326c05c804700aa07d45a6896f0c7a025c06640dd865e0b8438388c5119649cc3cc87fb01ba34745608ce70daa036c85d83ef0255037606e8ac706c21b542bf872681bb0cbc17080db086210b415584c5062e42ca067c2fd153a332c65a8cc5199232ac19c87350afe1c1c22c894d0485020e30586190176182c041898f091228ba041c60b05fa072c04180db218e42e484d80cf01ba34a466583170859037606d81cb01ba1b5418b8cef07de12a206eccb5198a0bdc65540cf89b60c2c0fa8ccb06d6300a041cac709be0d8454e408185f6020203aca35145e1a444fa406b89561984145860b0ca20bec00886550ca6195c05886cb268217142de806b00ca01d4040c08304da07f203ac49505160bf403a8081019e03745008a23069604ec0a2854714410376040849505fa033c070833905c202b465d80dd027605142a38d0881bb339409b83ef07ca0f6c85040cf819e02b406e83bf19e503760708339077e32c406e84a52166424c42983170f62060a06ec47b098a33d4134813b0a8d033e27d80e103921cdc1a585a70276151c1df841514220924509408188c6125417e80dd0102042423780cf085a30e409d81450a8e318a084cc53186a31441c2842d027e2c42067c46f00e610b4465813b109e151c252871d077e11ec1c28cf68103125417e808108de3142040c73501ba01cc21685a71196253409d884f0a8e129404083b1082a15fc1214081989e11ec6264075892a0bf414584a700ea4fb424287350afe020453f8a8514fa261453d8459066a498c1214081810202b455d83bf156102b606f82e10e8e0cec27488cb001e1fec10f81d7055902064c583bf131101d625380750d2202ec2424075951a0efc545406b85f612ac32986cb268202c432a860b00d610d4145835900be0d441ed85bd0e5a0204305865103fe18fc0fa863d084a106403a80e101ba27341b589ec80eb12141b0836b14e501ae00884ab0ca60bec9a080ad0caa1b2c2de85c50cae02c40358547097501ae041828b0c16194430c81ff0c7e0424a07840d084a18b421f806b021a038c10f890f02c21062035c08303fe0e7c1bb807502be2034035800480eb125417e81690832000c0b080cf1d6605b4242807524be235c4a682d701be1d1c4cc42d794fe0efc53e416d839205b20b0c49505fa003c01a816102db038406e84d913cd058624a82fd090a129c2bf826b24be23643cc84dd08b229fc06f898a821305841bb805f05aa0d44084816e82c305b4032c351101a50d4032806b0066087a056c2fb0956004414586530d964d0405886570caa182c32880ad017718b420640ad8b7a1714145860b092a194430c81ff0c7e0b5c2a3813b281e10342129397087e05841c0841905fa0e340e480bb015a03741864419a14e4e5485c40ad8aa6117402a841910761ec4056852501c211ba186c1c90aa623ec18688f4871b12340e681cb11c10e061458651099603320b0c35102c2056c1c0805e85af1864258800f0a060b5c280844f09fa0e32227c487089e15e43a388d324bd121e28384e9090d141e1df8a188a03140c16b85070a020efc67b4501889e1d1c46288cb24e61e6492f82a90a01141e28184fd1a6912ae17d86c70d3a12aa281c54b0aaa154c68445018afe28da227c44f039613fc2d0845924be310c6128c4511b211ec078945689ff1cd4135928f0af2318a27ec4f924be23643cc84fb03960aa41728459188d13ee1df8a1689f315e42bf8d2a871b0efc67f42d785ae314c51284e91a150b5e1c68c511a0e288c64782d705510e361c68c4f144213a615492fd0e8d0e362bc86d324be235c46c894d0f321c143a3838d189a278c61380f10251138e0e381cb1359137e55a8ac1158e0bdc55544dd93120aa453e44db89b60d6c1b08c9c89b7332c1b38c7489b3278c4f082f713d912a619c84a889972a9408644bb8c16103a258c21f154a038a255c60b086b10349cb81fc861b1cd42bf826b0d06116421a834b12c902ee05d830c886b116421a44a985c204da246c485091a129e55b83bf155912362bf826b24be235c4a6848d061a1d1c53f448d88b211744824485957a0efc559446f877e311a21acc4912821174135434b8cd20384216426b8afe0b9205dc3410176289450f89f113a623c44f1826b0cf502ee1a080dd085a060c33487ab189a02ec613430d98a2288c6838abb191e03c413442fd85fa0c342aa855715750c3617e8ab50aba340a17ec5530ab2156c56240758afe161c4d78b171686247c52c8b3f002601d2172c735251d0b1e387805e85671cd42c185b8855314141594187a5be067a0bbc73506d64aca0a1c73524e902c628f82fd0d9501669a281ec802f3bfc2518f588023005c32c80170d1205dc329865b0d361a6434e830d0c0e182405886510c32050c1cf832d07520d241aa87110d9a16f427b85170a360b940088059030e038406f8990830f02fc0c3828f195a0efc65b4187991a0efc64040bf99a2424a02cccd9058e038415483bf0aae061c5e98a19190e016405f8278830f155c2bf834b176e31c402c8361247e061a1a5c55703b2) (ReplayFast.packedGroup 6 0x1a2492f87230b0e15e436786d5135e28dc502803582ce196c2a3403385161944023851b0a3e145c28884f70b7a00b430c82fb0022198435e86550c2e195c02a8033006a01bc05789e7142228e43a38555118a233c93980b1272e101c4eb8083146d02c639a863d145209841318071038e07344d788f526c64da40e140af85161984037861709ee16f42e28619015e2fb46328cf3066e037c058863d1a2207d465080b90a96155c6958acb0a8e4ed40ad8ccf022e2d4c14780ed20bd02e61b384530b060b840e5873500e20acc94787fd259a0aac161812681630b8419b81cb0e6a13dc9cb8407183234ac27c836b04ce152c1ce88150f3a0fb415440af83961cd427b828b0aaa02b45d58c43067e021446288cf24e601c462b9397080e2fec631808386d615e4369872680df34c463380ad147500d600882fb005a0a2c32880470a22145c28f851b0d7a00cc2de865500aa0f6c32b866109ee1864357863f006a4e5c0fa826104c6017c1968073015e02c40378cff18de345406f857d017209e2037c1cb0e6e155404280ad0106233c62c857d00dd02c661880ad195102be02f832d0afe020405780b1185e013c64a80df05c2049c05cc795016b1e4403240b18e6a072c2aa8085015a233c0388c28815f32140568c2481031a441b382db01e2014440182c880e701cc04089ef142e01444698084810315fc04088c5010a27ec02888db107e019451540858aaa1c1a040c57f24e61e44028806513e501ce5218083145a1554383857d0796114c4628791085d014634881d8809f03ac07780f103862c9a01ac617082613dc2de861903fe18f40fe8407009e152c23d857500a201cc39b8433119e0204041808510da00d40808e84810b0f841f591b6810731240568a1881031cdc2ba86d31d3246fc8ec886d07ce17b4a0c931880e711ec2a58073188e31bc4f58735039602041de8e83015d02065ff8bb3044230f2039c05108f6152c039808105aa0dbc1bb80830396037c1708075094a03bc4278b5f1612099c0bb408180a211ec2a580eb00ea290c50b89db0e6a02141ca80b1077a0202058c47b0a96266407080af849242ac1f3909e810b152c075807513b6099c1b5873501060ef44cc81c901c21d8c1ce408393b602061108a0880eb037c17084a50246049a039c47b0a96272c5fb8bd10396037c170873504921294230885312764b343c2812715f603ac1bb809703850146196805f06de01440398337065e2f12039c05117660cc461e4051867e0cec19a8ba0809f013c028833f06762eb2028cbf1066e31a2027c2bf009e39fc60d8a3d1a6a2fc4634836b04ce072c17087350afe4acc0a187fb05560884368404f89ee1cdc2aa8707118a253493987e7009e31144f48bfd18d62eb40e5836b04ce15fc409825908c201f403a8944809f02b44ec8a3f06d615fc39386d5140e0aec1de813b0696264a019c28b0ca216f432a80550cae185c33084f70b8a186401981f50c7a101c029805d00a22f8c5188d1f18ba348460981cb0e6e0b842bf836b04ce376c0a188d1009e01cc1de8ac280bb01745f3833718bd017619f833b1751014602e81cb00a1017651a805d14650146330808117d234a46308c170e6e10cc170826711a2376c1ac836905aa01445a740818aea0a2c32886190e6a01745f38c5f182a0b841b58267073a02bc3ce8cc906de0ef416a8ac501d610c202ec5750516198432886190da610cc46292731b4a1c9c1ac836b05aa2c14028c0eb00a1014e68d8be118b634745178c111a2e0cfc0e582e106d6099c2bc86d302850146145837700be0cb4328863d0c2e198427b85bd010a087c0f98051080e111c0e0813b00a607340e588f280a7014c041857f010202c402e8a3119d2004c4b640b199de28cc009896e810b0ddc01a8447001e13dc2de8407016a0704592813b00a60204041cd291a4225c439b85750a9e10cc4a68cf108c2204a040c7350afe020c02e8be31462020460940838e6a2f9c5198c1501030b841b58267101d01762a786d3259e10ca029cc5f1882318462e894308c2122a019c28b0ca2015430b861927a607f49cb826100be0cb4029821f006601749b181c301a6045202ec3db022e01746208c551856277463083cb0d2243ea02ec3db00ba01d621180cc80bb138c00780830822151c09d805d141e01d44d688f30796021481e405d8afa0b8403581290f2a1e4497a805d00cb0f2c229842e80bb2cf4678836d035500ce0078d1b17c2316c68e8a2f192e1cdc0e582e106ce108c592803312d6000c1388115073a070c3ce85431691014e19693d307b618640f994350b92032c00181150822070c2a3813b00ca02041a380531a3628bc56080db0859014e271808300ba283c4c78075138e23cc1e580531f9502062718081146a28cc5078a2f00ea280c51386d507964742040c05d1a3634746628b49192e1b54076828f21e10176035808300ba2f1c63f8cf101022572041cbdd1a1e25a4649808184e219ea035c0ef01e22c82032cc4118b631544ee805d87960e0a02ac62f27da07f2023c2fb00a900b617d802d008e13dc02ac179071d00b617d802d0ca60c42023c28b0c16194417d80110956198403586750caa194c32b86cb26821714058806501020bf40238c5f189627946208c5b15021cdc1a0870703961164467886d0afe)) (q (ReplayFast.packedGroup 6 0xa8c1854331a57232ba197c4c9033e1e4c07c432d842217e43df93aa862318044448a9910f90c363fc83f30d5e23520bbc25702ed0c2e251818a81b7036c7f7430986860c8a09ac5cd02690bf619182f9a85e05c217bd13d23a2149c8de42f38c0a2fd2047c08f02250ace2cb82b283a7074c03c42e5886e10f40bf42e1862e0a520e6c43b03990b7e206840f087205b2026c04d02310b7628e811285b715842b3849285130a242388063003e034216bc2d706260c648cb42d7a24e0c5489f42d1857e4f32166c0b303920b34206407180e206f60a7840c80e3107c20d807103790b3621b816c859314dc20842b38d4e4fb20b6c53902d902ce20f80b2855b010c3ac42ab808601148044237893608da154c3d907ba139c2764293853e4dd2147c20b041a017a143c20b041a05d4158805e850708f401f87c90eb6396a140c30905e2091c1ed427991221454034427387c60eda138c49b0f3e3852136c591013d09ae24d84c5046d09a60c1875484b301544a44249898234e2121d26902dd0906260849f046d08b62608cf8844f01542ec422187ca32620c7c66f06b60b740c7421d893a4a5210cc4c51b4107a6288847100e104e617a813883cf008423a80d083b300fc3ab41d58e1618420e4cd490392103a0e6c44500d1072e022831318da34b431383a48393107c03441c7808a00fc7ce41c385f24ffa0dfd0af01ae41ea0d7d0d301a6035c88141ab90fa060e1168227040105e6929878928e105de021924082db14cc034416786ee4e220b1cf6f047a40720b0c2d30231057e2df844882b700fc0f4414581aa0eb205cc661017101d6282807482870b7c149413f85d60cca09bc04503a904ce1f78396825736442ef40cd86da0332040c2f3010100462f880108253161c20441278c060872091c0430481045e06981e6821300249be40f38ac61bc2078c59b06fd03be10c86c10bf103b6339860e81c350440fc40df807e3e1206ec043007e3d9206dc29f2041033e18991fa819b161c0d740bb88ee0d7205cc4a3017d02d624e889c8167106c03440af8aee02ba058c08323261ccc8ac40af8502153497340ada32a130c8cf408588e617e2041c083053e0a848524083a92e420a040c28324fd01ce143865080e315842c4806880df045c06c406b84e6117c32340679cd64862032c2d1059a017a02ec1332685015640f92330f79014e1f884991c5e4a82028c3e326e61e0c2ec404f8016173c002404787d21dda01ac46d0a360ff2019c09f16b60282016c02d20d21274881402d8936128c8314013a1c2435c151905c8023004417d828b0ca2186401680470b7a13dc28885170a3e146c01986c70d121a6400980550afe0f6c01a8053272e07d413082630cb201740e1804f09c601944fa8a27141e26b402883cb01e6236442b84ce80cb02040358c93164231fc1b68453079609ac87c86fb21f9013e02e81c300be0cb42bf806513ba013c92f88d711b2253442b808509361332032c06f0cd201ca02ec117022a034c0e0404f86da0d9c22a8b0b0576070c0b18114806b011c28d82fb0d8e004c02a86890a3e145c27b85bd006a15fc30c939703ea0984131804f06ce014404088d913d6200416c82c901d603cc0e189b4809f326c4fd8c2f192a321402782e101be0f2c09384cf107a1e5202ac2fb0d8e004c34c8689008e146c28f851709ee16f430c8055148633fc6378d29006a4e5c68a857d079601743ca8791107a02cc23e84cf00fa32a407580ef06ea070c5af405d81be09e4458405585f61b1c0098699008e146c28f85170a2213dc39b8055146a28644f685550cd21d1c4678053272e0f5c516857d0796114c73d886c80ab0bec363801300aa00d4023851b0a2e1a64678868909ee18649cb8d0f0afa07d464e847d10b220fc032405583961cdc17d86c70d32011c28d84f70c320a2c2aa806f1892014c9cb8c590afa114c05a881080a70bec36380358d3a07f2009c699008e147c28b851105160bec0098d1d1a62319c0378a3a80271a24023851b0a3e145c28884f70b7a171430c8055006a346c6328cf300260d9c34e8ca080272fb40e587350e2a1864145805d16a6004c0298c191a5613e49cb854b015a344202ec2e1066e037c0e587350b0e497c46c88df0f32376c093826701da30640fa8ca080a70b8406f81cb0e6a1c5430c828b002630649cb837b1a22160c229926105ca23642ab87991596049c0ad80eb037d004e1708bed066e072c12982670c7a0e743ce82a9001e004c4b9809706bd00d630c80470b8a16f427b85110a2e147c28d805503961cd438a86890516020c033825300e201745f08c5b00a6099c170880b24e6497c39185870d9e1b545a48035198901c614580470a22145c04181cb0d1213dc2de85c50c320bec2aa806f17560cfc13380710b42161c27f8b17015e1c144698722815f1b3c36a8035187101c6023851103961cd4344861924be237c6ed82db00e1019e0e587350c320a2c17d80670aaa01bc6218bfb272e315c2c180ad88a64a3a033c1cb0e6a186402e8be118b6339c60882e1272e34342c1845324c20b9446f85590aba376c6808ac104e225ac03382631649020e17d836700e201bc34e8c9680e31a74616406f8cd202b202ac735145e279c5088a390e8e155446288cf24e601541c4836b00e2275c9cb8a2880ab) (q (ReplayFast.packedGroup 6 0x435486584cd21a1036e32e804912c6036c09d814704f213840b68da3254a2cc40848151087a101428e80d5011d09e602090eb04f243c20a3c65d008201244b1814701aa0b320a3c13b0cba01244b180db028e0104166c3130c720dfc1df9110828f13840b68da3254a2cc40848151080a10f423540498cb60122038c9630a821cfc06b80711afa0b6c17284928093012416683db07be010c2488229081d012606d80eb0212258c32e83a3059a0f6c9f180490a2a195c24981470c26183c125813c859b134455182cc80d3258c06b806886cf18141b3414581aa051221bc3150c0a4872093c319024d09e631c848680e3134403840db92c6036a0bfc04309cd036e06d800302fe09e421b816d1ff510de32e903501d601a480583b3808a12aa13cc17f01b60ecc13c816d21d509e606d800304f205b40344279876605fc06d84370c0205b413c90ca886f19740b690f0876705fc06d8e33000619748d780eb079201a4231860506320764a2d888f1f7909e6020848682ff036c13c817f076605b480143b38cb609e40bf865d20a20a46161869320a505fe13c80db0cb605fc8c1829102da437a148c65d09c646120bfc0db04f205fc00183b302da0a44034c5410e7e05046a4843d00d10a468688041062e1d54148829f20cd0ece32e816d222105fe13c80db02fe000c32e80eb0cb647ac26f91510a821cfc32b814123ce10f425881a90eaa01b401d8fd882ff138c06d80030cba09e41d9865d01d605042128437087a11440bf915288a301043a6822b0ea50ece91188732422487c252427981b638cc13c83b302da3fe21d9c65b204a0b0c32e8693204d09e671980db04f20ecc300816d08a10ece32e816d200d09e671980db0cb6197413c90590c02196c27642798586136c3008cdd183e484c25982a1062e000c1ed83dd1b4610f432b82790766404a26dc65d0c060db47fa44cf862e37420b6c003028b13846d18b31254a10f40a2854108d605b2265c425111105fe2a0873f00d306a42b7817f00d21344249448f8c0a132a243c25709950c46243849281b7197406d83112032001406b9081222e3834410848f07b6195c1ef93ad22bd0c461e48311205e001406b909708c63834410848f07b6195c1ef93ad2355129e3028488874f091c2fc43119c6640d40a084250cb6195c819893f0621036e06d83a7094e231c7fc44a7874e036c25388c72005129e1d380db0cba001406a8881099e401a1d3c0db094e0e9c46390de874f129c06d865d08f2001406a93c921ca18040a0843d0cb6195c16690e321c2004c52684a3074e4372253c0db0cba11e426d8005094e4d84a47829f00820c5c3aa829089cf18141df44dd8c0a137226dc0db0cba0014253860108f20db482d8041077d129e06a80d721aa010432b84a681b7197426d80db204e00147f2848f07b6195c1ef87d92045036e26d84e7000a3fbc06d89771042123c1ed865707be4eb482744e78cb6197426d800509ce180406b84e909db0db47f944e98c020b0c1b69213062e3f8a273cff5053e123c1ed865707be25dc534905689bb08f43a782bf0dfd136e32e84db09ba133432d84e32305137632e84db09ba001432d80d709be4544271c31500861d4a26fc041062e1d541488753053e42fa26ec65d099a136e00280d709b6461420c912489b7035c26d91532182010414f835f0cb647aa26dc65b01ae11e420c94d522ae0a7c1af94d9092200ec4ac8a6689b3181475f44cf8c020db2266c31502ed132e18c91fa88d71474047445186da3f821d1d3cd042207e41ba83a305aa0bc40f18264865b0cf419640af88a202ba04cc46b0131057e2de815e828b051495244bb8116509a029c49f00a5033e02280ce89630a8446644aba71e40ba254c3191ba1012602480e0894f0e5488944a591920a7c8604499853e0a32246c23d00cd122e1d186b526464eea244c28310f9121e24a92d6890b51b43b4924488fb01dc84f40bf817e02e424e919c88f721ac8cd41ab92ee06aa033c2a100cd11de24e92308297065c0a544758cb23cda094d37f02510ba615f82e888e74e1c842446f994e01b4279446d87860f1c1ef84950a41118e893896322591186261938288bf1f2475e445d8caa1ada22cc65920651156301912c88a70f1c40f8948889f00fc7b3443187c610c2224d01b12c6408221fc65922c110d62ec92331056130443a443387ca0642218c3c506531954194442f9bce3af2216c3e5154e3a346d944198c0647ba204c64d08990fc685e8653217d0fb611e8fd087d702c414a43e7800212fa14ec64901220a721f0c00d00090d66161835887af4b7c63c43cb8586307a1dfc31506de1a4a1dec79707090ec635882030bd50eb616182a1183d0e7612d9300872f09ac89d439585420e3e3aa88cc871b0a0c5574389a74213521c2c2ef29b10e0e529930f02190e063aa8e3086ff095c8fd437ba3fa31e21b7d1ff23f50db614f94d886d710941ef830c86d30ce489d4367862a47ea1b0c4131d590d7e161928686bb21c4371435b862a29821acc29f183d0d4624e906e86970fdca4d8eac86833c549578f9a861f0a8417742b3861e0acc75b433f82224fa408a433b99820b4c08a81ff10fd0ce618a80430fd1055e0ab8840866f0f949c54335898248da07fc3f701fe078a00dc1ff00350cce1f282c08617) (ReplayFast.packedGroup 6 0x40740a68fe482ef45e481394b7211d05668ac916f099a406a0a1c77b0285053624e8147a88e0b9a0a1c01307ba45940458143255e07647d641438026459404580050286456418a9083093a00344ac85230f8a48d4422808310aa194c30e916c828745bc8bc85ff211d00e6096803881d70f94062c19105cd030e1f287448183058408a81c302b101362de85910b320132038c3e5093a4a6a009c0710cba004c06080130186022c8ad40c3802601c432c808b0c0645dc06182c3099203149b681cb2235031604586031b3a19548ba40c381162ae4a13407180260f7403880d7090e035c0618ab9222d030e32d80d501ae030c0628b45097600ac89140c3a1ca462c69e912480e3004c03880c1811645ca038c01307ba022c8ad917900e2050ca3183150116000c25d911b01d605dc80e8757007e3ebc06180c122e24dcc1da8413084a36a429a4143968a022c792915b0976446c27f936c81870304001821b1d5633b2038c08b22f2456c0459177062a00ac27694268057132403840138056197400983dd01863afc81040c3802600ac1ee865b23061d5c0228143223e3c9c02e83e5030e437a02ec42906e1004e015826d00260d4402e8f2321ae445c1f28045172e132426f405d8cba051c062805d0cb6180c5a2912280bb180c38b805d0a46103c2088413084a030c7838c1d2191017602e86e72192379c4614147a1ca3cac89283e5008a2e5c26484da802709b4301802b08de4abc00981d91f55004e0a680130cb6180c0a340138cae35f439f84250826030c82e90e10026128c0c683c6829b150432e90e522c63ed401f84db0eaa1fcc9a182c309920bfc0a694be88df00ac32e826d0c0611bc26e8f2321ae0f940c384df8cb6458226ec02b04da0c5430184dd09bd051e0a38fb289bf196c794908d0662195c8c3435b87ca0d6a26ec657262e137a237d0e51e560f9423784db8cb6462a237c4fb033d09b6237826d255e0f44606426d88de4abc015826d06e315040d882090e7d01860d8887709e60d1c030832306e20272237c46f005511fe2a0895888df180c2378c0d0086197427c8fe50662195c811446f8c0600146068045001a10a4789906f0662195c89044298a8211bc39f4143807e4abc7d8402b828645cc8ae802b08520f7426d847f0cb2460a23fc4c1109a11fc54a917b1096104c35a87f528ce0afc903911e89b7126c91e4429828600ac95781d91f61050e0158429028600ac3018c0d007e136c26192af28063df226dd2af09b912e635a82f1043617f222dd22b0136033a0a1c143005610a695789551f5d109e129861a87a3010c01f8f68875f06c40dd4143828600ac1a8d2af04db303402284e28377044408c812d003a09b42754143828600aa07bc2d3033a330407b80f5004606ec0d88264828700149578143181a010c01f8f69036203da0a1c603181a00fc7be80b51f6503de1698cc100460442067d4670a8a0822015c02b1e4e45cc06790df128e2b42057c0af0905033e0158f2722e6033c88f83e5008a03da067c02b1e4e050c21280ce84ab1d24a37876b09660cea067c3e518f236cc8fe8043007e40847d884f7019d050e0158f2722e60f9407b803f26f23ec207bc749172e1dac25984c10676460a067c3dd0dc5029ea3483c2805703dc015860302863c9488d83e5008a0e946d98749203a10943b5915b019e094c05081f9014e50120a1c3d107ca050c022874b28c6435a0a1d0c906a22b42015c0f709b60ebc792911b07ca456c0228db3084e10a421287550fe6482c8fc87a10e921dac5cb8e411c8a180c18980cf1a8a094c12a819d014202948bb80a7032e12e414a801908b605540158142875f0ebc1e8cab91e250ebe30183af09821d5c022912320de0cc43299120875f0f941e88b9710520114917835108fd03de1d7860301ee456c79290db210a13fc280d22b28ce109420993f689ff0f948bc83150c062524909876d057e4af49df40f789fe3bd407b8f0689ff0f9427f940b20b913fe1f292df168d13f60d893351a5d0ebe1d784da89f720ac4a444f99e563b7c2668f2289b7180c75f901d1dbe3f94238c3e528150ebe3018c0d007e11c427b81b126f210941d7915b1e4a45e463c83b5105245c4908930f28be0afc26d43d7a6a234ba1d7c42503620f5c77a849d075e12cc26081611e5113dea33854508dd11c67648471084a0f5a238c1b1014a22fc9af847107a913be2618b5489db011406d407b960201ea274c315242d138e01f8f9889c3537c43e44dfa0ba485c87044dd83b23e4226dd3531a5d1346215935a895700fc3aa44a588564aaa243cb45223d118e3029162857b127415e44519c1a12fa202c03d24a50f76302860323090ece2ec92330986217c61d43a5885601046d943a3893a1f821bfc3e328150dbe0e680b308190d6e0c885d885cb074414a40c98d1e03220adc25702b50b6e021835a859b0c544244291847a08d20dcc049117e0f7404f81b909dd09e692b829483170a7c90a40978546062a03cc09700f1028e75b80a307e505b601f84dc828f0c5401f80da80931dec02441458626036e1b7921280d30c546e84049828a012432e80690cb6036c8059015202e52747fb40db92c6012432e80db076640d206dc04912c6197432d946320a20a4480140718e2e0e92024c0490cba036c0a2896300e2))))) (q (q (q (ReplayFast.packedGroup 6 0x18148d74131800a01a40098131022e06ea098d1af235a092489640258c060e6c9878025022f108c08b4025800a00343719223110e48bc00ed3bb04a6086c00280390a460c0c24184b302260074012809f0bf610943144039881e104420f8038825b050c8b441078c0a479207cc4c9260e067a07bc10701f1009e1d385fa804700140348023004e03dc8b491c12322472c8518315053e0a543f5921f03c247dc11e8f3f255e3f2207bc02700460014009812d01ee194c09890ad02c2466a098c19503764abc4ac8523036e04c2096c013004e008c0ca812d00f2148c0e590ad1ca247741ac910083970c2431c8ce1273e0f8c212895283774bc40f4412d8046009c0968195a33646bc84b91a3093a1814567412d8026008c09690ad02c339441b6412d8026008c09692af26f22564212852325e2430430281ba825b06c45418027000a00340e583af0a7a14dc167836f05fa0654096837a81ef03dc0b041e9a18205b47c341b7853e25dc42584832882130c8864079839606dc2084027804e3aac6f2807903d1073e4bb929482633bfc8338ca5217901a622382630512503a013c023004e01a48dc91692322472c8518315053e0a543fa821c80d3009c011801303d24abc9bc842312b21094222852300d203cc8cd8e51039d03ce92790bf1eb631ec8874069a61e13f4167811680c31e5c1b690bc804f111c1318cfb06a1008e30c8177004601840348ceb12b2194c29180b1004e53648c640278c3233ac0134079a6f2108c4ac8653021a185c079841d031201e40b4406980464abc034860300c205849bc89590ca61094291837105160d1a034c61900d2394401192af00c2058475581310dc647f44ac853d0a6e4de4329836f084a12b435f83d3079e12cc1ef852080d3008c957806102c24de44ac8653084a148c1b8828a80c301840118177058e256429182c9231a46fc03491bc8593186467582c9232a4744853831514e90b26911922f0e821f1483042c7a55e05dc4ac85230c06018a0e7c36d098a1b8c8fe8c3b20d60cd477840638dc647f418484c51e5e467c87483e5033d018601192af02ee001403085230a7a13f415f806326f2109430181cf03b7076c8c6836d213d076e911922f03b61f1484841db86da484c18a90a8839f05dc30181cf085246640238f2e839f1b8c8fe81bb26b631e479b41bba44648bc37191fd06da120c2608c791e05018e16782cb00c2018c2038117821a185c309864f058e197a031c8bf00c61032011c1770c32076c67580230ca602c40dd811710fa148c3e481cb06a6077a0ddc61919d610442918117890e009e5bc92308047076c08b861919d621f43fa8023231a46fc8de949f21e5008e08b84f103d2076c1f0861919d6073c2548523246212545bc84a90a6e0734203843b000a238c0dd8651004e008c0768520839f18646758873241221f43e484f1082210341648523082648c45bc861902ee238c1a8825f039e017c0e186c308d9073e1d4870f05aa4f6436b81fa837707ec0fc825f01360b541d482fc822f07a40ed81770c3200140d881cb0a4614f429b83e101ee06ec16582cf05fa114c0e6812d032a045c25981cf2682112c05883710782120c7e244538362186400283e101ee06ec16782fd059607a40e5853d117e0b2400e819506f7045c0e793410896197a0f4c00503d211bc00641e9800a06c40e583e111c607a21a9c1ff013607e20edc1770c320d4c1f0846f06f6076c32984531ca2121a26ec0bf1071121e43e84cd0f2e0db48574453884a0dc414585230396103c0cb809b082607f415f8461005a114a0edc4250952148c24384dd23323ee401f81da89bb186472891f510aa1b8c8fe84dd1b5a0ed48eb44dda20a441c18a861c899b0a0c7dc44a9836e072a1bdc61906a60f8423781770822103429184130952194c2668e5106f6136e1b6826f29b113361b884810906130c01644a9881a104c30c846f095239441bd84c586da10a485882c320c512a62088523090f180c184c5d924660c22237c46f059211140e6853703910b2616484110a7a0dba237d3bb04be1ad410d83f9097217f435f82d488530db434990b286131ffc18441b7836e026c55043b989820ee21a9c1770c3200140d881cb0a4614f429b83e101ee0ebc15f82cb059e0bf41d581e906de04b40ca81170966073c9a0844b06e2120c7288353078f466405f8ace86f74dcc8cc4371a46625220f4c5372776086c01c88bf081a079c00e811703d217f201cc1cd27e60fe401c4353983e484c18a849886a349e4052409f813e0c0c2084347876a1b8c1bd8f46861317649199231093a120c261906a8513028414481f8851712049cf802c84db038c30941cb82e205ac1a38a77064506b60d68c791d423c62097c2cb025e04420cac195061205a20a5c4c5297e052c1a241778c3205da0c8c527095105de0c8865d02ed06460c881770ef6072c719901c8397252419494468323004c8b28603210612744a487e324610636719901881c30384145932a830f19548af416183620b4c0b08a8306a505de0098143009245640bb9463223105de0a181770026012406b92af12aa3eb20bbc013028601240bb8ab9223105de0a192a3001a11fc0a141598a4e11da0a6c1c309ae0b2c08a41438286004c0ac814d22b64204a5b9018829b004c0ac8177099a) (ReplayFast.packedGroup 6 0x6fc30183ac80a7195400e403981160032011c1ff19810036002806900a603cc006918d000a01a48cd8603129221f42668433255e3cba006c053001a00740028069237203cc301865500450036002806900a603cc00e800500d20034957946b0caa018c3018f4902fa060c216400d800a0074034800d0caa03f401c86031fa2476c9899142801b195400692af12b2108c3768617047201b477d8f490c060db2036c0b100da42b2058c29f06da060c902400d801a1ad415f80b106da39bc30183ec816342b47c1826f078101ee22f922080db10cc4a4405380f60014034801d00da02c48c8813b1f6e42444ac84230caa148c02991928277180c1418655097e464a058c65501622de40e7406d800a01a400e806d02a604ec9578b4512b24de432a8523084a02fc240884323fa31e40b0c6031e6504ee0a9807b000a01a400e813b0caa02fc94a87c90c06425c7de935d235504ee0a9806d027600820a9c06d00f600140348153255e3494301804525e210b477f415380d2007469286550c060c4c97890bd091a3e1a036c00500d200740a9816100da51ac22a406d803a0584957806d1e2a11c4838406da55e00142a2922b28ce13dc212841300da05ac0cb809b03fa0afc23093f71e110586002806901fa44b49408c0c82a701ec002806902c20074a35815282c3007403d816101fb196407e4161800a01a40a9c1530c064bc483c41538caa0ef207ec0cf08b606c493c407b800a01a4038c01302ee45a2010d2810ead00763bd801d02b20082015c9590846148c0a9402182c23944079801d004201c403d8045228644a407e81ab035a0a7c015905a80f705840b34071a3be452403890b28043058472880f3003a000c09d81910042059c01f8195231a466c7dc81b7037608e44ac842300f506ee0b0887d0f92424c9508653233906de8cf92230bb21c5c26488a710561a5c9729237057e50ac35a8f2e832b00740b080f31ca20644010816702760c540ca81ada43a0db432981be832b00ac0d694d280570c540ca802b29a206b614f81aa832b4c5c8de402181a600820c8c16101e6007409d91a106da53520b9c17722e5059e728875682cb05dc8c2415380060c6402281a702e6054a0b0c08b0039056613193d32906111c05281652762059a098c315004904b60348004822f471c9ee8f4481e7004c8b240cd8c0a43c200ec77b003902d615383c080e34684189829f04f5008688390e920c60c540c5401f898201c200ec00500d2007c00e8ceb025a00848c6865300471e5c8dd4021800a01a400e812d00460b5c002806919d60084848919702b2449a010c36d01b60114839401d803a008400f800500d2394400986530071018e1b6907528c642b201cc4db078d0086011801f003a001403480131bca0e74755805f1ca200e4098401d803a007c011800500d2004c01080b50c0a018c0ca40b5a35e4bc48604021803a007c011800500d2004c03e8603004225248fa87a5246647e442a8063016a01142938319284a069c6a5815302aa1b9413e80b9047603342ab927c816b44ac1bf907080c71d5c3cb94d9008a194c17740619e724abc7e140218c0621f40108de722650086301836d28c641fa00ec00500d2007c00e8de51d560e7402f8013004600843028653235e43048a991e9093200e424f83271fb500866f28eab073a017c00280690026194c01c83b300c200346a190ea803b180c00f8de51d560e7402f8023000a01a400986e3244621f4443922f0ca60ecc0108039001a0074016942505063e3a01cc95926f204343fb84450e22151a010c87d1bce44cc978907e803f008c0028069003e33ac0968021237e44d48de91b90e2e0c645578d4b0eb6148c0d3823d12b23f12010c00500d233ac01091cb2146056489c4021800a01a4675802105ee11dc8534021800a01a4675887324464824917802103220e8c8394021874642a200fc023000a01a400f8e5100422d148a14021800a01a400f8e51004600845a29146804300140348021003e394400980230dc617648fe803900c64abc4ac93790a4610946e883190359018e439920923ea47e40318319034e374411e852316823f3a031c4891f3d00e693b91d8803f001403480210046007c01c91eb0c0a018a01cc4c10072041c1fa94e2803f0084011801f0c06018e43e8de700c5027e11e81a680c745341bf907c803f180c2609223245e007c96a8958803f008c00284c1244648bc006801f09062274291840f0826385424e9373095d007e66e82bf03f607f400f82530996027a01cc0b52182092483c4025807e0a42010c023000a01a4012812d004200e48df9135237a46e418c888f1ba100e600280690072018c4ac85230591018e87b91cb239244e42938045068900e6987839b12b24de4211810d088a32fc30b4021800a01a40068025004600e49dd825f0d6a0e740104039a7761ad415f821b025a33ac01c852303b500960118025000a01a40098117255e03cc72889590a46018a079c01312b24de4291842501e64e7c031924f0c02445208bc39d001a4eec35a825f00430b541d484b904a20fe4010809f088a07340e480b30ac6185a012c02307364c3c00280690026009400280691ca2045c098d1f523f221f400684cd27760db41299075079a42ca012c39b261e00140348013004a04c408b81bb0287)) (q (ReplayFast.packedGroup 6 0x11470688210eaa1f7432c8221013f3efc04f91b282530f2409484c126b64cb421283df061a0e42094c2212361048e8d583e50249024e706884b008a3cd43ab8e150c0a130423a8f3880d701143a487751c1a20b43aa888d0fba10ac3018257074a049c09184a509a22aa43158093025201aa0aac3e9076104f61f2882d1042061463c4125a48e3262062c0c5235103ae0758e0d104103ae05f88ba81330744902406d803a01b404c8125201a195c76e90130542197480b860502863d9c9bc842312b2109407583b52022403c3248ead0c1e093c09e4125a55a404c32a90170c0a194c99983b72029026604c8657013201b400e80450caa379c9298755105a212c3d19211024a4e148244125808a194c0928335270a4162092c08b07260494777409980da00740aa8045102e1d547758aa708263aec04c4155902e379c77588210eca22ea04cd38520ad01b604c865700da026400e804324a61d5490881550542486490282250ead05560218f1d154e104c75d938522a901b604c8657271a0c4c3f993850cba01b204cc1550132059402186551f5245220bbc42b18f1026600e81550132010c922921f24a648449d08821105a0cd445d849d11920c3c329907c826318140984155803a0554020842c82ab4e343f983130bb20a54302829f02aa05ce32a8f0482ab1fcc0aa4165a49a45120aac1d11525026677980430701020e14f8ff4803b020c00e9159013245bc0bf901a803b020c00e8165010602644b183dd02aa05dc2244165810602644b18164825b0f441df4083825a020c04c91970c0a3afc8144083825a0264041903f062a18140c58fe8828704c411e87d68107020c32b814282b318142704147811646fa0a1c083028604b404c814721522564329909f0a46429c30282cc828f0a7c4ac852305b646fc3e280430ea102c6045847c810702640968143028e020c05884230e7e0da2058c12d0132051c19c81592375020e04c812d028e020c05882e082d7022c8dd4147a49a473a0a1c099025a010c2738fcd052642a2096c12d02860264024902b206a258c8178fe7093a01240a3902a8297129c7b54143825a02640a1804912c6466c8d08043271d050e04c812d12c6050c02180490eaa4e84a2582e708f5050ea5b909c825b01240a5812d0c0a054c0a5812d02864dec7c48ff112c63fbc18a8605244623044ac86530a4618747f9414392c605b47b9814312c63dcc18a860523ea484c6b482bf0ca607f40a08b1d1eed04b60a58099009204b4824415580860efa0a5c0991c66010c273804912c6477c9bd90c0825b4dec7fa404b87de1db440f801900964f72092c3170a4e50cc14b82e902a9048617f814a803b258c00e4099813204948ac8963031a457204cc099024a40a409086550276464a090c65d2319026632a8125025a012481589632336180c55791f50eb635a40918239047a3ee40909379084651ac21291292556489c31f90e90c2a066c04c81d2825b258c092812d20620964817415b89123daa096c12500861d544a48389235503fe10d80ff0d69049609681252036056c32a903a82b70a8432e816b206d049609681250caa056c32e916482b704ec8b541258caa056c09681250cba46ec40b946b2269049632e812526ea3f120adc65502b505ae4bb84be82cf08f43e387dd0fe64fc4117829703fe109a0adc12d02b34e845bc929482774e8425f412d825a04ec02489632086180c80e815386da3faa09dc12d027619544b190210c06089c811413b825a19544b1813b0c0624fca6c41438c063e241c68f7482773e24827412d825a04ec4b1804902e504ee09689630086012432a813b0caa49340248419228a180c024815b28d63f4a09dc39523b504b6096865512c6010c0bb829b230104b602183810caa010c3aa839512c6252485e40fd811640aa079c08b1e5d02e61f390ec816b4694228912a8123104c0484079811640da034c0210cb60032030c391079d00e60d881688043003432e800d00c200e4029806301ae12444ac802080c7180c0a1403980d200e4150879704d212c2030c0690072014c006804900c601e40309195235a46d48988601129210cc18c887d1e6e1d6c95780251f810186029804900c21814024805300c202e48c882d7094e02d46e840b990fa1d6c439921f0bb203cc15390710632009405c92af1efd03ce0f081df047a07fc0fc8253079a10cc1a040b98cc210cc0e84061a35e465c3018949155e0a0c219806081634844302922280f300e4034800d00c610dc150800d00a60124a6c8ceb0542536402982a10c06060c8a9831300ce10b411e8f5d255e3f6a034c039001a01e403480b0816b148c4ac8fb68163124432b89592366129c7df4069801a01e401c805301ae01a203cc03900a60034024806300f2195c89780712366464c8fa85d908660c648fc8f35004a4abc7df407980720034031805300d3195c03480718c0618148f4406d89320a52034cd250709018e02e854100f100e601c805382b204b201cc00d009201c2006c77b001900760bb915c801b00340ac803900a600348cd915b003a180c32a919d10fa1e343e49093016a3ee405c86fc80a700340ac8039001a03cc00e865900a6018c0228c0d102e476a031c01d00c647748f094d1228e02d4a358fd480c7018c14f94d903060e3a031d4d320b6) (q (ReplayFast.packedGroup 6 0xb0422c406da0160114606902e80c3009c00c806100da41241568fa880db022c957806d1ece129c80b406d811601140a292af062618147bc823d01060802030c061004e006400e806d201a0c4c033c655208a019c11c816312b21bb43fb406d81164abc0368f67047a19540359013201e0a8424d83e3065501b632a808b255e0114035831300da0a8424d8067243208f43f589571ee101b630c8dc31b823dd4825865902ce0f8c82a882b103e48cc1e283c309823a8424b80ae80c3009c00c806100da410c80690490c022d12036c08b255e22f443e875b168a3d9c098901680c7415c0b68f7480c3009c00c8061208640341898603243a1954822406181164abc32a803b0c06404482793131ee5009e00c802700c6018400e865700d6197402180011d7a03143ab4063804e018432e80631d7d009e013801900c20074036804327420244416882123320f8c749406d804e0064030801d008600040488ebd00da42543298655093a469c062889c81230004410821b0d6a4eec32483f703c60d2c1ba83df05e24c44086809080f74f1c9a791a4804f018400e80190086009c0318756804f1964000882d00f604a410d86b527761954245821701560714013407b800220b41f19429172e466c26091ac80db466425f91a480c30064030801d00861d543e387f311920a7c9d2806d0caa01ec9c290ba80f7086c32483f703c60f7c11480ec80db0ad4035c21b0d6a03fc34e81e280c3010c0358755181a1fcc3e38e3112c20182035c043003a00041c08c0d215a04ec11683f080c3195c85e403b8f2e34948094023808a113a00cc06d0032018400e8ee12662029c0a190348033007403680610032008c05c80d70cba15046be873f1e721094221841301664ddc798860508020c42011c0610032007403680b900c2035c00e83c91a8215040b08d7d0e7e113420985910621006600e806d013201ac00c806d00c20074280802302864682011c01d00c201b428083c906b610cc4418023018a1924077803b26f225642118425088602d4291810d273e294c066403b81260592011c13d0ede0f94101807b0d6617a411c81650c7e25d200cc01d00da0264035801d00da018408f850107ca04f41ad876f01e6059400c8605234100661f2803b01521c2400c8023019905963028fc2823f140432f40f3a6f2109426e40c58c0a46a2035cf2f018a194c79b806b00a217649118f311056229c04f40c59e5e04ec79a40c18c0a3ce204cc06d00c20074060835b003a0f9407986550866194c3e380c508260f0c40d91fd02ee0262062c3e507921034207853d089a119c2348613047201ec0ee81ff0bf603148d140f387ca140409e876f023e466c8d580f301160884652881b21d647f498a833a823f10ac3008839060e46ca079d19b23560ccc8d640a7823e31e44119209014d030600e8f2f01e60584799842b07661764784882b26b60f4c79b84b305a6067405580c0821712cc0854155a74208b2094d1a3234e13448cc412384ba0acc10a406d824601b4094801c828718141ad41298caa04a41ad8605085a020c0d541299dde0c54302887d0fea060476c412380da195c00e806d0246010c9d0865510fa18142168f4e8247195402193a10ca608b443e8605085a3d8a075c6051eb9027e260935b06d64cb2036c061003a01b42a0809f02522564150865d01d6048c4bb882081d73bbc0758ec08253197477590570246181495c4127a572048a04fc47f00860e5432e93a1013e2084091c3e50786104c39f40b987ca35f439f84250826336a036c061003a01b40918127017210dc82440b9817210dc7774127927e41144bb87652529048ea33841302460a849568ee507ca25dc41083c28247519c2098eeb154e00fca358f7480db493403640eb8c0a050a05cc3e505420a14110849b194a0ccca0f82031042207425a87f510f648640c792c880db010c036801d27421d5441688210fe602e445d80eb23c60c5414a818104dd03ae553841307ca022c19a849d081a1c24212906904aa430a05cc0430eaa1fcc7b0831505c9027e769816d1ec1024e01d842c80db493403094670826007402193a1154e3d2c11686591ebd018603680612016007478a8093013e195c894409f8086000441088bb093a41c2049d00b0086007400088210eaa44bc11091290cba4e14899406180da024c030801d0cae01148158001105a4cc499686532065024e049865700c1024e030806d0126027c329801d1c1a20b40228fa923420cd48da409f8caa018204cd19b066a46b2049c0450eae01ae30286551e710186036801d00d602647709031008a00049058755154e22148fc84131d7640d44a481a7205e08e40498ead00c10266035806d003a02641e48e0d271a20b43ee809f02ee1c84030937912b2108c2c580b50472093c0d3841d04fe46ba05ac6131d5a1022030c82d07924de42128060813f4e343ee87c71c1a2214416804502ee197404f80b5012708e411e8fbd01260d845534099808a02649c687dd047208f47658959084610bc29f8f311e723ab40938f32816b48140d392a10519024e7dd81550cb63f02035c04500da0074035903120564cc4092406b80da007403580eb1e5d01ae02287551c1a22a44168821012601ac091812902ca4de44ac8423084a148c554827d016a02e41c18eac82cb) (ReplayFast.packedGroup 6 0x26600b8963215246fc32b809900c2473c8cb830b238d03f602780eb8c06181404380c1807e047c0298fda810f10b400b40838016034c122824b01fa038a03bc20d261901be069839880b7002c937828700ed005e00b802e8053180c0834017802e258c027812b00b600a43028f4480c3258c027812b04220fdc0f193f50a36091c1fe869908720fca014c04f002e04ac02d80530c0a047c77780291ec2195c3298f4f1ec613049d0831b00c23d5a014c04f00b6005c095860500a63bbc33080290cb604ec7a74029809e016c00b812b0c0a014c7778ed7023e018c4b1865f00523d5c10880828053181406085db07c60ffc0148f2105760c4c9c6894f20ca36cc3ee80870409016e00b8963009e04ac32e81450caa016c79784751e6a3cb441b8f3080b7196400b8145009e04ac32a89630cba1b3c0378d5f1ac63d0c7668f411e763cf4358849b01d60694138827927be105c20a84b7097a0c4c02d40eb85463be2037c0170caa051432e804f025601bc7a38ed1024a3d4c260803f046d01be027812b0caa196432e805307c604d403780eb1e961c2c1b98f0d0293294c1479265032607ea09acf4d1daa3d7c974803f248d03ae32a804f00de3d2c7678ee50d6200fc1f193a12622221420981490bc901be1f1883709823b4c01f8b96802f04240758655021203ac32c80170ef6180c7998f3f0cba3d647ad8f49106e130477f8f5105a23aba00bc10901d619743018ee91e92005c9a44057984250b409a8ad4806f180c8ee4031867a083c00482b700ae0bd417593c3000a1724018803727e60254287922b00dd056e02b82b681d7180c07541458cb205120abc53102ab0b3c07141538092052e084800c828b084432a808383c64fd404141438c0a465a09ecb07081d04c60ec8f70825b4c9c99f4129811644a207ec07f01f9049e5bc9248824b19647aa4105800220840829311181646da03bc00b00ed047e0218300821b011401f8f7a821703cc8ea40ff83b23dba07ec1b305f103ee022803f1f3d03d630e8efe81e7128c9c581011e8e0cc48db40ef893e055c976409f813e1012076d03916323b8a066c08b1ca1032e32c913c814f0c4c05340c581165262061c08b0009024630280908047010c01140b587d2081a057c60509d102ae44b81bd029e107c15440a7808a298204fc78924490266024865b23a1024e772835b206d0246929920b062a391a041c3f7048e078a03bc0fb03dd01b639586e901c61842035c46504d901a61ae85e88073034c01c406780920b8a031c0cb00310176069805c80af17d400c402f80d20062010c021003100ae0248076801b003400c40299afa2cdc39f4027a46e3d1a012c9bb24750076301860522a5006600e8019004a3afc80c401d804a006400e865d08c5007600c80252032007426c9162803b009400c915b203200749d0884b087e130470a8186804b00640128029204e1814015802f203a009c68c812c805f0064302808b255e04b2015c0250032007401490270c0a3b7c0138127004a006401490271dbe181480e8fe5003200741f2849d16963fe40459295086a2d643b79025084a01b2014c025003200ac0148025003a0064009865500d6408c32c901f093621348124029804a0064014802b8cba4072014c019003a009401494670826195481186591b4213048124029803a009400c8edf07ca40241558de7024a20b481183350ca64092013c0190556139a012c4d9003a00640098027004a1cfc2098d7d084a195c015937722fe4fdc0334025804e196c00c802b0052009400c802b004e0074020938d06261fcc14b82bf03fa07ec35a81ff005e035419f811b018605fc795402f862601040bf90e50ea6462a014c0190056009400e801900560aec0138041271a383418987dd0fe6208414b82bf01ea07f40fd825300c6035419f81c3043e4abc014802f02fe45fc7da83e3263208bc02b894e80c70c4c0bf917f21ca462c1f1803a804f007400c802b004e018c329813b02fe4622036c10b0675019e0358f2a80c74e84116817f231500ee2648325268500ae32e801d003200ec0154061905a22ac04f403b807619548ba80612236519c209804308e5018632a801300824e343f98313052e0afc35a8f25154e104c324829d1d5a183c4ac824f083900ee32a865902aa04ec8c3402b803200aca3383290826010c924402b8086007400c86550eaa1fcc015911d210e45f2015c001104210c2013c17f22f100960bf912480330064013806100ce00ec81a86050bb247d43d291f9004a402c68c814a804b181418c80251ed600ac957403b80ce01840138657007624fc248897712b2103c4108063274601b201dc019004e0184033865700764abc041873f082618147bc90571fea08f4109408380ce009c30290171ef24c4c82b403b8cae020c68c803a81070db443e82831ec9019e32e8061804e006403380fd00c240d430292af02b50186013806701fa018400c9467255e3f9c2098f6b047a084c32a903080cf009c00c80670106412430281528107022c97892af00d9019e013806101063fac1b694670826019c112865504264112041d2f1255a19547f8406d9fea05b47b24061804e006400e8061205603f4805806d010640d429392af1ed60114302823d04fa09243a78ffb05a640ca041d02b0caa40c4035902d07c6)))) (q (q (ReplayFast.packedGroup 6 0x7409181e307ee4fd412380e30342017a00ec1fb0002006406580b7012607e412e80cd0006033c12581a103da4e6c9cb865f1afa0072067c01902920c8c06482f9247616ec2c78b32819b4f3c298805e819709840fc40c980020072034c00100d1030600092ba817352a41ec40b3841a50e40f640a9800247c2049c9630125029e00086e281471174a2340938cba01ce32c8073206e000481e845d0caa40a402693fd0716032460f40738cb2024c05180a707ca0f8c77680732099029e000845d2715028e22e809b80022272049c0010032411c04d904107c61b8c8fe819f1ffe028c00480928147000404d904107c621cc8fa886923f2028c0ff82070bd2013431f937308262afa051c001003202dc0f78f6f0472055c50a93708137000400c8211016e03fa043c49d010d025e01f800e811f0004439408d80021762043c0010e3d020e000805080e70cf400c407189920b0c07b406385861e3a030c2650c9e17e2026c001009a40ec02490450d6e2092026c019021200041ad8eea808300040764037808a003a014c00125c900760118756802f083c33b4015a056029c806400f8eae000600780170caa0124006865912c6013c00080150c063ef48d690eb233646ac01f826a8003003c024800d009e258c00b877b0caa19643018001008600fc7b940018c06258c024801d12c60a6c000948b217900763018015006e476c880924b06bd005e0078963009200340278029020e3942007c00f003a02ac00b8041009a0114216404d8c06005c027842d004600fc0298fa28083013c0e3801500824334065865d0caa0e5c89a40418c06005403083130082014c02690f6808300540208ffd0cba383432a90f3097e43e2030c603002a464487380530083013c030902900823eda030c313009b039432c87550fe64d0c32e91bc803b003c017804f0c0a00a4043801c80831d243ba8199002e02a4176808d084a088c1158e9710f2516a00ec015005e013c15d801705ae33ac66a8fcd227e014c031903f0e9202a40cc8775122e0bb404683650fbd003e007801d005e013c014c6030c0a030200ec01728d614043018043007e3db40298fc8801f00740438015001e335400088210eaa1fcc30280290cae194c038814723a20b0c0909342805333ac0298605207e006403091cf005204ec209873f00e1003e00b842d0cba519c2098655001a005c0078127020a0184067401d802a007432e94670caa104c32c808721ce46348c982192329007600b842d0285005600e8041009a103c00a8083027a158c00681490496185a026c015003a258c020940f081a110c00b808301aa0b7c269801914a6013c0e0802302320afc21682d7289e050a020c01d00a6108c209801d12c6005404180230082013403880d500024c44924882107be125401487f907ee196c17d86570d924b6c2de8493080e028a038c605237d013621180830046104c55380168083005400e841f0826020c00b8479008201349fb8425082249441f9404d8846008c4b1853b0c0a42a2020c01d0846020c0118413002e00545538963248e00a600b800f0c0a045a00ec0150106005c03988bd012e33ac026801d008200044108071082602cc9ee8897005101c600a809719d601247288083003a033400b8073117a010400084bf00e2003c026840f027a148c2e288910ac6211c259808f02724afc3434097802e00540418097081a109463c809b1059025e00b83e5002a020c05c4073802a020c00b8073009233ac1f280970173104c1e188210137180c3028de722a5025e00a801700e60124675840d084a302432b807109465392039c073084600543bd80eb19d501ce00a8083081e0f5409e85630c2e183c039800d01fa4f32026c43d0a51005632a80b9010600544b180530cba006432c804f028a026c2098017004610b4026903d207640a43b29039012e3fa2026c0430099026e30b86ed081d013600b800f024e041200ac04d002a2d6439e849b2919013600a8479001a02e4026800302c5013609a841b002a11e40068659009e02e40418017001e12b402680b30136135c3bd846b07b5026e00b800f009a1134088809b26520ffc0fe82cb021e040c36385208223005c007812f02261444289832d02220494167812a822704bc00b800f0226046428e84c7059e4eac092812b80b234cc0ea805e824b07d40f540158106005432e8124802b055421180150cba04ac01e800d017205940b1d3e103e607bc0a8820b1a66058a0b2c4230256109400b8003019e1dec21e897b01660bb426b819705ba0f6a067c0cf002d00560aa8423002e0054095803d0282033e30180ce82c718440b0c70b056d055620681358172103c2038ad28257180c7e841258c06450a05cc65d0172047e027800c817302e4055800503ca07ec07ec2cb02a902e6055824b0006055c05c81fb03fa0a3c12f80fd0c06022c015919a81fb020c00b86030046022c067c42d237102e6529828f03f5026618992388107020c04c80830156020c0068017009202e4675409981320062055c65d001902666e28020810702640698005009e01dc2a2922b0106033c6a481b1036a06cc07e844d0156038430892690dde05ba07ed26500fe017c38586110c5a1bda04cc04f0c06181406080fd0132041c4b1853b2151041e29d94e4813302648e580491ca1) (q (ReplayFast.packedGroup 6 0x51432a918d0ef60092023c3c9006a02aa020d1e11e9a007c8584035805a195402a804704220cf42a2922b28ce00d430581ef03da000ca1c93f908160402016c0410cb2034c2a28655005a1d7c00ec01d0021010632e800d0caa015432c9467008251ac2a2802d00b2090c036402d8cba519c209922b084a01dc05180a7012647f40168d6d1b5a475a03bc031231a439c848895f232901b637b817101e205241d4806d0c5a48aa02cc07700fd0156122820b00b1011e126800b016e50d413b80e903464f84105807f0caa0adc1cf81890842011c01c9391250a4f4a018c03128ce00ac020c049001a195402081450fe20152020c049001a01041d5824b0e1618444b193908083012400692b102a602e432a93e50a8a1dec4b1814f087a05bc01281a9029a082c03f40318caa519c020860b01560934125865d011200c400b40898826197406080358422022401a85f8808302ac32e8277020a196432a94670a8a48ac020810101a602c40b5808b057203ba080c20902de1664934861102021bdc316817a820b013c0554101863e1bdc1bc837d03f9030604980c116f204048db404185fe0c7418f828f008207b2074c0ab01d2002ca1a861727c20582064c4c90191040e9fa85f881ff464438b919481ef379402d40418532010414a40f38eb6008a000c001021503be00080f281db000490740eb80020d6a072c0011631038600083ca81bb000469240db80024c5a067c00101b50336000938a819700041da40c98002292a061c001294102d60009242815300046ce40a380024dca049c00125ad02060008c1e80f700049b84079800231b2039c00123e901a6000920280cf000411a4061800208ca02bc001046101460009212809b0004a0540418002486a011c00110f9007e0008330803b010c00740198936005600088248023004400c801f0029006600e86570099004600e804d0092195400880192091004602480110185006602480190046139c027805680470124815401180020064028800b0022412402b83bf205500460088051004601048298d3f1fe9010600c800b008200047f380dd077d0106000883500470064028800b003e008c81b8f6d1fd240a481f849d0082000400c9329279a094c15f8afe80a3007432a804c803f014400e804d00c2003c32980190016008c01f8ec11eee007c7b2406180320144005800f00af00fc7b74051801e00640308211009e0004028805680c3006405b808302a2015e01f8f708047007402680190012083c13b82af016e08e402b815703ee094c0548ca70045007600c8661003a083c00b93d5016e056a00ec0610cba004400e8ee91dde3b8418a8aaf0fea0a541518ed8803b000400e806100320f942ec882b079e10940278d7d0191018600c8109003a00440308001003a0f2403992230bb248bc453881f00ce10cc772406780324d3c64c83df139e0f949d582111db63bbc3578cc107723bb2030c00120863ba424d8336803b19840088019002a007402a80e1009e0184001814100ce184c308840727320d241aa816f0191019e00c824503ca07e499181fa80c3005403380010092089c815405580320844012c02503f5007600080190cb20044330801d009204242ec806100aa00043308ee50eca2c62030c04901464102023c20d051e038c0ea4025803207e41ba8265048a016200ec01904224f34994828106ea018200ac0010eae0064027803f1ed90046000896300223fa4049801d207e013427490288023000400e804d0022006400a821103fe0424023865b033a009476c8ee509de3b6a012c19d004a3fb4820900101de0a8c816402580020092023c0010022006400a821103fe0424023904d1dda00961f48024808f000400e8019002a084402681ff0212011c77389cf040d011e0008069003a013400a81ff016a0064a1a80150422011a034c001003a024c00c8015042201340ff810901024e6c31f80691dce0cc47f6406980020d742f34065800209ca023c0010261007600c80150ca6195c10889630212011c00e8ee71fda413400f9040808f40dc7f4849d0081007600080190212005410880110ca6195c0ff89cf003a3b94012c047084a3a9c034401d8002006400a82110212273c00e83b700022064802401d8002004400a80190292294c0fe93730496104c05e40118002006400a8211041a258c084826103ea0a3c071801d03e6000c01286570e1e185c30884130c9600442258495260a159c59a8041022a4dcc773904115a24002012c001003200541068261003a0844084896307fe05d40ff804d004a196c256813100ca40dc8148ee31fd2127c1518d8080cb0004439920907f64ba47f540258002038c02692230dc621cc43d88712412009403285e7040e1ac431f826d0c22104c37c866d02660a8c9b98fe8803b000400c8015041a0984071828f042207fc4b18109069e0ac4308804d0c7e0074371887310e2482401285e700cb40e47738caf1fd9009681e8ff307f6413200ec019002a08444b1865b003a01e404580832081007600c8a41002b0074329801500320074012824500ca07ea012c1ed28720ada00ac01d1982006432d80b712c6024c12593cf034207b40018299273650dc201834303f6192415f8015004a05a200ac023002a1d24929928723fa48bc814807b1ff5007606580930032) (ReplayFast.packedGroup 6 0x61068ea302ba0b2c1d0800104a62a82000c15d041a3a8c17581ed0472042400080130ef60032000c15d0596083475182eb03da08e41d483a1021200043bd800680030094191800115420eec04a81b9001a0b140514007801a03ac004807323f2001c03d8ec68027002c0098ed11dfa3d1c7aa807b093a4aa4977401380160f940098fcf1fae0af47c24037801a00d60479209012e002c096804b078900c61f2800c805700fc18a81590d260d9c03382d904ce0d8c11f927080531274026801507c60032008c01127990036005800d0052021c005804f012e3f12014c04f012e3e02013c49b1aa90026004802f0212013c014400980160024015800d004e01f41ce8003067a4f3402782bf1dee0844260849d25de210c8fe88a301f21a5435793ab065a007c1ef81e70a3a1454750896b171a28bc22b827509e900ae00580351e5d009e01a8f2c8013009c005800d0006013c0048f2f0016003400481d70056021c354402b80ca00a604b8ed4804f002c08f800b001a000c00480971da10086943875505321f7402b81ec803f0cf49d583fd042202149d5401381e601ea008c2bf0151002e02a800f0022002c024803f009e3eda008c01d0cae002c32e80490042017416b8013081e104420f81cd09a6009c28c80510051002e00f802f0042003c0218045007e000c008800b010600ac02e8fa0803f00dc01781090cae00c478a912f003e41c2009c0550cb6148c02e8013009e000c00480530cba016c994825300be03ac01e405f8092465c89380ff026d00f678a8ecb1e7200f4247405b80ba000c00480530cba016c0249197232a0b5c6e8919080b7023440f80eb1e6a3cc41fd8ef68027014c02d805d0cba012400982d700461fd41f54051857e014202dc0130cba0174024804f038e0b5c06740138cba0174001802b0cb6016c009800901d602340398023103e21543fa805f00c20c4c9de8f0501ea3c0a030cf1b07f63bca02fcf591ebe3c742678f6080b7075c0174059808a00fc7d3402b805e00849e682bf042203f401581ec804300bc027800f007e008202bc23900c1012e1f283e31da10086001804b005e0024010805701063b4202bc0eb00950086025802f001200849e682bf00ae01641f2865d1f1a0cbc32d8fde80b3197476b4057805e4ca49e682bf04a60c54a2f87ef23f2015c11c80b30cb64d5a025c0210092025c025865d1f9a0c5402480db0cb63f2a025c04f00a9010618980788077096c12f805e8043195c0108035007603ac787403b806a008432e80eb1e2202bc77840218cba008402490fd0006002c7ca803f09cd0086024803b21f2194c010403b809200ec32e90fc807701240ac82a320c100d60018009005d00c605391fd1afa1cfc2a0842508260f4c04984b3092a009a016c2cb059e017a000c00105f100a60008114804f0004249401b800205ba00bc20d0205001621d80d080070014000c08b000600a401780c30001001e1898068800300c40008017004e00a401a801b000e00ba00dc003005e054400d80d7041e00b478d914d023a132403182a30cae452a016c02f041e07fc00d80d7007600b49e0403b9e3e032432b8f1c806b196c00040078006001a018c00101ae00c401a865b20f900d60018001002e009c0178151006241dc014801b0192195c0df4031806a00a2015c299010100a6017800101ae003c0279280804f035c02480272122449c8ac80450cba0b5c0768239000605448c7801b04ee07bc79681ff0909009e32e802f01ae012400d82d70cb6036c024800301ae030c89e40178002075c02a4001801a000c0a8801b00620004013919923ae132401483df07ca3d1c00b85c90532046c0314029801a000c0a8919900360e1c01d82990626005c83b80711e8d009e006810900620004013801b00560034025802901962abc00784c9015a1094272803f1faa451c9aa805b0081012e00d8029019613242159046800300c40078043007e0114041800d021200ac001815120823f3c83b80f7000100c6015800d00620424013800302a24634557800f274200fc81b8fc501ee11f4077816a8063009c006800302a200ac8db918d003646f44a480e10eda0a640f8801703fe3ceca36847c804f00ac00680030036012c013918d237a0b0c34980c3237e00c489a40278096052c006800302a2006c046882b004e020c8eb4027899200a4013404b805600340018151009646340419198809700340158003009646e432c81470122010c029903680971964006804b01060162025c003001a024402181510106410402991d2805700ac4b1800d021201b400181512332466c2e780071f7207fc4a4804b001d01b60158f2e80b3000c0a891d8808f03ec007401b8036011c06980d5006e04a2023c01b01aa0034069808b008e01640848f1880b3011c01580eb0189011e00d80d5008e003202ac65b0041006e01b801b00aa035c32e90d480ab022c9b7802b2932000c06c910728ce104c01781510146433a00dc03701164dbc015949920b6000c02a84bb02a2433c1f18023019a1dbc25084a300b20564001829900ea005c0f8801b1e19016632b81ae80ab022c82d936f053e0562023c003018500d600180c3005d00b63b580a6804b00b40558211028a195491580350882009200ccfb700323efa018c02d0156011c01882110cba))) (q (ReplayFast.packedGroup 4 0x4fec8494015801643a405a90ec8027002c0098041017e005487490ed004e43c200ac17905e64272009c00b002602fc865817920e1004e108802080234ca412982bf05a600e400880130102002c05f80152251004e005803f008202fc04f801521250046005932904a6004c00880411f823efc7dc8f7f04820062008cfa51f3600447bd4013808a043494080a91f49001e0038039001e00fc0228ec6800f176c15f813f0d12025c003400580020014108932903da097c071400780163b147698ecb1d9e039c761400580262dcc0168007059e0014027801703421c3c32a82bb06ae4d9405e4017800e013c084801f002e002c0128f1901ba3cba012c0291e360374798401f8016007c00a80bf093a126c06e907a803f002c0234015819a005401840179dee037477940078026001402781090362001a009c01306ee00140f6800105aa07d4329820b0002042402780170142007c01284130016023404984ab0259009613680530ca1007e234806a802f02ec0634013800a013c0848007824a07b2002c04f00020424071824504be0ddc05280050139000610680b70ef6002c1068ea302ba0bac0f68001002e0bc49d583df0c12042418282cb23da0ea41d0800d09e2007c0af85150e621a1c32f8025064200cc37b84250a4636cc02c924f01f5) (q (ReplayFast.packedGroup 3 0xc9e68005006e1984006801107c6008c026875b002a00246a98ec31a9e00ac0b94015814e47f404b83351f150046006808d0022127406f87548027148c04c4011819a026c1f28f54800f0f5c0374005801a194c0848003279a013c01a40038002001400382b100764fe40014007800e001414c82bf009e042404b800b025a02047dd80e51d95001e005800505320afc027800102124ca41ce803b08160d3415880070022004c09680811f263efc7dc8f7f28e232943c684d50019004e0028001265200ec1588109009e0afc14c8253073a102c1a68007002204fc32c803f0026006c2918081001600fc05f801502f2) (ReplayFast.packedGroup 2 0x1781d7003a1dec005802f00064f340278001021200340028009001e3d1c8eb91991f9e42ac1f2803f00e2494c15290ff0f461094003841100264502007c00b001a029c8fe8011012e4b140078fd50966132407d8d2f1f2d004600580971d9d00260178109009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37262 : (runProg 6 (evenMask 217) (s37262,get4 s37262 0) p37262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h69 h74 h83 h85 h89 h101 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have good : Claims4 f s37262 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3575,Z7062,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1001,Z5003,Z1001,Z1001⟩,⟨(R Z1868 u98 98),Z5534,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2692 49),Z6257,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z303,Z3794,(R (R Z7204 u74 74) u89 89),Z303⟩,⟨(R u96 Z1236 96),Z5120,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5666,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z6598,Z2985,Z2985⟩⟩,⟨⟨Z542,Z4754,Z7379,Z542⟩,⟨(R u21 Z1471 21),Z5225,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2253 48),Z5796,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3180 u54 54),(R Z6761 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z693,Z4906,Z7561,Z693⟩,⟨Z1624,Z5381,Z1624,Z1624⟩,⟨(R u48 Z2408 48),Z6040,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,(R Z6908 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z180,Z3641,Z7091,Z180⟩,⟨(R u21 Z1044 21),Z5024,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1959 101),Z5586,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2795,Z6313,Z2795,Z2795⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3848,(R Z7259 u74 74),(R (R Z349 u67 67) u69 69)⟩,⟨Z1316,Z5144,Z1316,Z1316⟩,⟨(R u34 Z2154 34),Z5696,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3032,Z6660,Z3032,Z3032⟩⟩,⟨⟨Z573,Z4779,Z7408,Z573⟩,⟨(R (R Z1513 u85 85) u89 89),Z5251,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2292,Z5846,Z2292,Z2292⟩,⟨Z3232,Z6792,Z3232,Z3232⟩⟩,⟨⟨Z739,Z4923,(R Z7717 u89 89),Z739⟩,⟨(R u96 Z1644 96),Z5432,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),Z6092,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3445,Z6940,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3697,Z7152,(R u1 Z205 1)⟩,⟨(R Z1121 u54 54),Z5053,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u101 Z2016 101),Z5610,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z2861 u54 54),Z6373,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z380,Z3870,(R Z7289 u74 74),Z380⟩,⟨Z1373,Z5172,Z1373,Z1373⟩,⟨Z2203,Z5727,Z2203,Z2203⟩,⟨Z3093,Z6713,Z3093,Z3093⟩⟩,⟨⟨Z622,Z4828,Z7468,Z622⟩,⟨(R u32 Z1535 32),Z5272,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u101 Z2339 101),(R Z5887 u74 74),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6853,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z774,Z4953,Z7783,Z774⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5459,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2475 112),Z6157,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3489,(R Z6990 u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z284,Z3741,(R Z7179 u74 74),Z284⟩,⟨(R u83 Z1192 83),Z5071,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u48 Z2048 48),Z5637,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,(R Z6506 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z478,Z4733,Z7317,Z478⟩,⟨(R u32 Z1425 32),Z5201,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,Z5751,Z2230,Z2230⟩,⟨Z3121,(R Z6737 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z654,Z4863,(R Z7520 u89 89),Z654⟩,⟨(R u32 Z1576 32),Z5314,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),Z5994,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,Z6882,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4981,Z7830,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u34 Z1819 34),Z5488,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2647,(R Z6206 u74 74),Z2647,Z2647⟩,⟨Z3528,(R Z7037 u74 74),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3613,Z7068,(R u65 Z64 65)⟩,⟨Z1015,Z5010,Z1015,Z1015⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5539,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R u118 Z2775 118),Z6266,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z314,Z3821,(R Z7211 u74 74),Z314⟩,⟨(R u96 Z1244 96),Z5127,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2116,Z5672,Z2116,Z2116⟩,⟨Z2999,Z6632,Z2999,Z2999⟩⟩,⟨⟨Z550,Z4762,Z7385,Z550⟩,⟨Z1476,Z5233,Z1476,Z1476⟩,⟨(R u48 Z2260 48),Z5809,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u118 Z3189 118),(R Z6768 u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z705,Z4911,Z7565,Z705⟩,⟨(R u32 Z1630 32),Z5385,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2428 112),Z6048,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3417,(R Z6914 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z184,Z3647,(R Z7119 u89 89),Z184⟩,⟨(R u21 Z1056 21),Z5030,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1994,Z5590,Z1994,Z1994⟩,⟨(R Z2810 u51 51),Z6326,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z354,Z3856,(R Z7264 u74 74),Z354⟩,⟨Z1328,Z5148,Z1328,Z1328⟩,⟨(R (R Z2184 u74 74) u98 98),Z5707,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R u121 Z3041 121),Z6670,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z590,Z4792,(R Z7437 u89 89),Z590⟩,⟨(R (R Z1517 u85 85) u89 89),Z5258,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2316 u37 37),Z5852,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3236,Z6804,Z3236,Z3236⟩⟩,⟨⟨Z746,Z4928,(R Z7722 u89 89),Z746⟩,⟨(R u96 Z1648 96),Z5436,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2462 48),Z6100,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3452,Z6945,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z249,Z3704,Z7157,Z249⟩,⟨Z1138,Z5059,Z1138,Z1138⟩,⟨Z2021,Z5616,Z2021,Z2021⟩,⟨(R u118 Z2867 118),Z6385,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z392,Z3875,Z7293,Z392⟩,⟨(R Z1385 u19 19),Z5178,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2209,Z5736,Z2209,Z2209⟩,⟨Z3101,Z6717,Z3101,Z3101⟩⟩,⟨⟨Z633,Z4839,Z7473,Z633⟩,⟨(R u96 Z1549 96),Z5292,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,Z5954,Z2348,Z2348⟩,⟨Z3319,Z6865,Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4960,Z7792,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5467,Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z6168,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3496,Z7005,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z289,Z3760,(R Z7185 u74 74),Z289⟩,⟨(R u32 Z1206 32),Z5083,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),Z5645,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,(R Z6525 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4737,(R Z7346 u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z5208,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2235,Z5769,Z2235,Z2235⟩,⟨(R u121 Z3132 121),Z6744,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4876,Z7535,(R Z665 u69 69)⟩,⟨(R u32 Z1580 32),Z5343,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),Z6004,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩,⟨⟨Z926,Z4986,Z7850,Z926⟩,⟨Z1828,Z5493,Z1828,Z1828⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6212 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3540,(R Z7044 u74 74),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3617,Z7078,Z158⟩,⟨(R u83 Z1019 83),Z5015,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5566,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6282,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3827,(R (R Z7239 u74 74) u89 89),(R Z323 u3 3)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5132,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u121 Z2128 121),Z5679,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6642,Z3018,Z3018⟩⟩,⟨⟨(R Z559 u67 67),Z4769,Z7394,(R Z559 u67 67)⟩,⟨Z1482,Z5238,Z1482,Z1482⟩,⟨(R u112 Z2274 112),Z5826,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3204 118),Z6778,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R Z720 u74 74),Z4915,(R Z7701 u89 89),(R Z720 u74 74)⟩,⟨(R u32 Z1634 32),Z5400,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2432 112),Z6068,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3427,Z6918,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3656,(R Z7125 u89 89),(R Z188 u67 67)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z5037,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R Z1999 u37 37),Z5597,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2823,Z6342,Z2823,Z2823⟩⟩,⟨⟨Z360,Z3860,(R Z7276 u74 74),Z360⟩,⟨Z1351,Z5155,Z1351,Z1351⟩,⟨(R (R Z2188 u74 74) u98 98),Z5715,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3054,Z6697,Z3054,Z3054⟩⟩,⟨⟨(R Z612 u74 74),Z4806,(R Z7442 u89 89),(R Z612 u74 74)⟩,⟨(R u32 Z1521 32),Z5262,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2320 u37 37),Z5862,(R Z2320 u37 37),(R Z2320 u37 37)⟩,⟨Z3262,(R Z6833 u89 89),Z3262,Z3262⟩⟩,⟨⟨Z761,Z4932,(R Z7730 u89 89),Z761⟩,⟨(R u96 Z1652 96),Z5440,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),Z6110,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3458,Z6955,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z257,Z3713,Z7168,Z257⟩,⟨(R Z1142 u85 85),Z5063,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2032 48),Z5623,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2891,Z6392,Z2891,Z2891⟩⟩,⟨⟨Z405,Z3879,Z7303,Z405⟩,⟨(R u83 Z1404 83),Z5185,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2217,Z5742,Z2217,Z2217⟩,⟨Z3107,Z6725,Z3107,Z3107⟩⟩,⟨⟨(R Z640 u9 9),Z4852,Z7484,(R Z640 u9 9)⟩,⟨(R u96 Z1559 96),Z5298,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R Z5962 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3323,Z6870,Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4969,Z7796,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5471,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z6176 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3512,Z7018,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z293,Z3764,(R (R Z7191 u74 74) u89 89),Z293⟩,⟨(R u32 Z1215 32),Z5100,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z5653,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6574,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z4742,(R Z7352 u89 89),Z522⟩,⟨(R u96 Z1446 96),Z5213,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2239,Z5773,Z2239,Z2239⟩,⟨Z3141,(R Z6748 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R Z670 u69 69),Z4888,Z7546,(R Z670 u69 69)⟩,⟨(R u96 Z1600 96),Z5357,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),Z6018,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,Z6895,Z3372,Z3372⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4993,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1843,Z5501,Z1843,Z1843⟩,⟨Z2672,(R Z6224 u74 74),Z2672,Z2672⟩,⟨Z3559,(R Z7050 u74 74),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3632,(R Z7084 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R u83 Z1024 83),Z5020,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5575,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2787,Z6293,Z2787,Z2787⟩⟩,⟨⟨Z336,Z3831,(R (R Z7245 u74 74) u89 89),Z336⟩,⟨Z1307,Z5139,Z1307,Z1307⟩,⟨(R u34 Z2141 34),Z5690,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u121 Z3026 121),Z6649,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z564 u67 67),Z4774,Z7402,(R Z564 u67 67)⟩,⟨(R u21 Z1486 21),Z5242,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2281 112),Z5840,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3223,Z6786,Z3223,Z3223⟩⟩,⟨⟨Z735,Z4919,(R Z7712 u89 89),Z735⟩,⟨(R u32 Z1639 32),Z5417,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2436 112),Z6080,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3434,Z6932,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3675,Z7139,(R Z192 u67 67)⟩,⟨Z1095,Z5045,Z1095,Z1095⟩,⟨(R u101 Z2006 101),Z5602,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6357 u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z375,Z3864,(R Z7281 u74 74),Z375⟩,⟨(R (R Z1357 u74 74) u89 89),Z5160,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2197,Z5720,Z2197,Z2197⟩,⟨Z3077,Z6706,Z3077,Z3077⟩⟩,⟨⟨(R Z617 u74 74),Z4810,Z7457,(R Z617 u74 74)⟩,⟨(R u32 Z1531 32),Z5266,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 Z2332 101),Z5871,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6838 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z765,Z4940,Z7778,Z765⟩,⟨(R u96 Z1656 96),Z5445,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z6133,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3464,(R Z6985 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z267,Z3721,Z7172,Z267⟩,⟨(R Z1173 u19 19),Z5067,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u48 Z2041 48),Z5631,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 (R u113 Z2930 113) 121),Z6398,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3883,Z7311,(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1414 32),Z5194,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2225,Z5746,Z2225,Z2225⟩,⟨Z3114,(R Z6731 u74 74),Z3114,Z3114⟩⟩,⟨⟨Z647,Z4858,(R Z7513 u89 89),Z647⟩,⟨Z1572,Z5305,Z1572,Z1572⟩,⟨(R u48 Z2362 48),Z5970,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,Z6878,Z3327,Z3327⟩⟩,⟨⟨Z894,Z4974,Z7822,Z894⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5476,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6190 u74 74) u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3521,Z7032,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3771,(R Z7198 u74 74),(R Z297 u69 69)⟩,⟨(R u32 Z1221 32),Z5114,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z5658,Z2083,Z2083⟩,⟨(R u121 Z2978 121),Z6588,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4749,Z7367,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5217,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z5783,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R Z6755 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z678,Z4900,Z7551,Z678⟩,⟨(R u96 Z1605 96),Z5372,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),Z6030,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3386,Z6900,Z3386,Z3386⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4997,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1864,Z5511,Z1864,Z1864⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6230 u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3564,Z7054,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7064,(R u65 Z21 65)⟩,⟨Z1005,Z5005,Z1005,Z1005⟩,⟨Z1869,Z5535,Z1869,Z1869⟩,⟨(R u49 (R u21 Z2694 21) 49),Z6258,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨Z308,Z3799,(R Z7206 u74 74),Z308⟩,⟨(R u96 Z1238 96),Z5122,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5667,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2988,Z6600,Z2988,Z2988⟩⟩,⟨⟨Z544,Z4757,Z7380,Z544⟩,⟨Z1472,Z5226,Z1472,Z1472⟩,⟨(R u48 Z2254 48),Z5800,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R Z6762 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z694,Z4907,Z7562,Z694⟩,⟨(R u32 Z1627 32),Z5382,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2409 48),Z6042,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,(R Z6910 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z181,Z3642,Z7092,Z181⟩,⟨(R u21 Z1046 21),Z5027,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z5587,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨Z2796,Z6314,Z2796,Z2796⟩⟩,⟨⟨(R Z351 u67 67),Z3852,(R Z7261 u74 74),(R Z351 u67 67)⟩,⟨Z1317,Z5145,Z1317,Z1317⟩,⟨(R u34 Z2156 34),Z5697,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3035,Z6664,Z3035,Z3035⟩⟩,⟨⟨Z586,Z4782,Z7409,Z586⟩,⟨(R (R Z1514 u85 85) u89 89),Z5252,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2295,Z5847,Z2295,Z2295⟩,⟨Z3233,(R Z6795 u89 89),Z3233,Z3233⟩⟩,⟨⟨Z740,Z4924,(R Z7719 u89 89),Z740⟩,⟨(R u96 Z1645 96),Z5433,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2459 48),Z6094,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3446,Z6942,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3699,Z7154,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1133,Z5056,Z1133,Z1133⟩,⟨(R u101 Z2017 101),Z5611,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R Z2864 u54 54),Z6374,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z385,Z3872,(R Z7290 u74 74),Z385⟩,⟨Z1376,Z5173,Z1376,Z1376⟩,⟨Z2204,Z5731,Z2204,Z2204⟩,⟨Z3094,(R Z6714 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z627,Z4831,Z7470,Z627⟩,⟨(R u96 Z1546 96),Z5279,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,Z5895,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6854,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z775,Z4956,Z7784,Z775⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5460,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2476 112),Z6159,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3491,(R Z6991 u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z286,Z3756,(R Z7181 u74 74),Z286⟩,⟨(R u83 Z1193 83),Z5072,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u48 Z2050 48),Z5638,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,(R Z6510 u89 89),Z2958,Z2958⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4734,Z7318,(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5202,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,Z5752,Z2231,Z2231⟩,⟨Z3125,Z6739,Z3125,Z3125⟩⟩,⟨⟨Z656,Z4865,(R Z7521 u89 89),Z656⟩,⟨(R u32 Z1577 32),Z5321,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z5995,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,Z6883,Z3337,Z3337⟩⟩,⟨⟨Z920,Z4982,Z7831,Z920⟩,⟨(R u34 Z1821 34),Z5489,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2648,(R Z6207 u74 74),Z2648,Z2648⟩,⟨Z3531,(R Z7038 u74 74),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3614,(R Z7071 u89 89),(R u65 Z67 65)⟩,⟨(R u83 Z1016 83),Z5011,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5540,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u118 Z2776 118),Z6268,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z315,Z3823,(R Z7212 u74 74),Z315⟩,⟨(R u96 Z1245 96),Z5128,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u121 Z2121 121),Z5673,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3005,Z6638,Z3005,Z3005⟩⟩,⟨⟨Z551,Z4763,Z7387,Z551⟩,⟨Z1479,Z5235,Z1479,Z1479⟩,⟨(R u48 Z2261 48),Z5816,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u118 Z3193 118),Z6770,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z707,Z4912,Z7566,Z707⟩,⟨(R u32 Z1631 32),Z5389,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2429 112),(R Z6058 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3418,(R Z6915 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z185,Z3649,(R Z7121 u89 89),Z185⟩,⟨(R u21 Z1057 21),Z5034,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1996,Z5591,Z1996,Z1996⟩,⟨(R Z2813 u51 51),Z6334,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z356,Z3857,(R Z7272 u74 74),Z356⟩,⟨Z1330,Z5150,Z1330,Z1330⟩,⟨(R Z2185 u74 74),Z5710,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3044,Z6672,Z3044,Z3044⟩⟩,⟨⟨Z591,Z4800,(R Z7438 u89 89),Z591⟩,⟨(R (R Z1518 u85 85) u89 89),Z5259,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2317 u37 37),Z5855,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3252,Z6805,Z3252,Z3252⟩⟩,⟨⟨Z747,Z4929,(R Z7727 u89 89),Z747⟩,⟨(R u96 Z1649 96),Z5437,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2463 48),(R Z6102 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3454,(R Z6948 u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z251,Z3706,Z7160,Z251⟩,⟨(R u118 Z1139 118),Z5060,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2022,Z5618,Z2022,Z2022⟩,⟨(R u118 Z2869 118),Z6386,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z400,Z3876,(R Z7296 u89 89),Z400⟩,⟨(R u83 Z1394 83),Z5181,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2211,Z5737,Z2211,Z2211⟩,⟨Z3103,(R Z6720 u89 89),Z3103,Z3103⟩⟩,⟨⟨Z634,Z4840,Z7476,Z634⟩,⟨(R u96 Z1556 96),Z5293,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z5956,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,Z6866,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4964,Z7793,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5468,Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R Z6170 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3508,Z7007,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z290,Z3761,(R Z7186 u74 74),Z290⟩,⟨(R u32 Z1209 32),Z5089,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),Z5646,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6528 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z512,Z4738,(R Z7349 u89 89),Z512⟩,⟨(R u96 Z1440 96),Z5209,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,Z5770,Z2236,Z2236⟩,⟨Z3134,Z6745,Z3134,Z3134⟩⟩,⟨⟨(R Z666 u69 69),Z4883,Z7536,(R Z666 u69 69)⟩,⟨(R u32 Z1581 32),Z5347,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),Z6006,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3352,(R Z6890 u89 89),Z3352,Z3352⟩⟩,⟨⟨(R Z930 u81 81),Z4989,Z7851,(R Z930 u81 81)⟩,⟨(R u34 Z1830 34),Z5494,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6218 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3553,(R Z7046 u74 74),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3618,Z7079,Z159⟩,⟨(R u83 Z1021 83),Z5016,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1924,Z5567,Z1924,Z1924⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6284,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3828,(R (R Z7241 u74 74) u89 89),(R Z326 u3 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5133,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2131 u97 97),Z5680,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6644,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4770,Z7396,(R Z560 u67 67)⟩,⟨(R u21 Z1483 21),Z5239,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2275 112),Z5834,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,Z6779,Z3207,Z3207⟩⟩,⟨⟨Z721,Z4916,(R Z7702 u89 89),Z721⟩,⟨(R u32 Z1636 32),Z5402,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),Z6074,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3430,(R Z6921 u89 89),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3658,(R Z7126 u89 89),(R Z189 u67 67)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5040,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R Z2001 u37 37),Z5598,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2833,Z6344,Z2833,Z2833⟩⟩,⟨⟨Z365,Z3861,(R Z7277 u74 74),Z365⟩,⟨(R (R Z1354 u74 74) u89 89),Z5156,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2189,Z5716,Z2189,Z2189⟩,⟨Z3061,Z6700,Z3061,Z3061⟩⟩,⟨⟨(R Z613 u74 74),Z4807,(R Z7443 u89 89),(R Z613 u74 74)⟩,⟨(R u32 Z1522 32),Z5263,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u101 Z2326 101),Z5865,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3264,(R Z6835 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z762,Z4933,(R Z7731 u89 89),Z762⟩,⟨(R u96 Z1653 96),Z5441,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),Z6112,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3460,Z6957,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z261,Z3715,Z7169,Z261⟩,⟨Z1148,Z5064,Z1148,Z1148⟩,⟨(R u48 Z2035 48),Z5624,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 (R u113 Z2921 113) 121),Z6393,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨(R u65 Z443 65),Z3880,Z7304,(R u65 Z443 65)⟩,⟨(R u83 Z1406 83),Z5186,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2219,Z5743,Z2219,Z2219⟩,⟨Z3108,Z6728,Z3108,Z3108⟩⟩,⟨⟨(R Z643 u9 9),Z4853,Z7485,(R Z643 u9 9)⟩,⟨(R u96 Z1560 96),Z5301,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R Z5963 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3324,Z6871,Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4970,Z7819,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5472,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z6177 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3514,Z7019,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3765,(R Z7193 u74 74),(R Z294 u69 69)⟩,⟨(R u32 Z1216 32),Z5104,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),Z5654,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2973 121),Z6576,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z531,Z4744,Z7363,Z531⟩,⟨(R u96 Z1450 96),Z5214,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2240,Z5777,Z2240,Z2240⟩,⟨(R u121 Z3143 121),(R Z6749 u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z671,Z4892,Z7548,Z671⟩,⟨(R u96 Z1601 96),Z5362,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,Z6020,Z2401,Z2401⟩,⟨Z3375,Z6897,Z3375,Z3375⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4994,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1852,Z5503,Z1852,Z1852⟩,⟨Z2673,(R Z6226 u74 74),Z2673,Z2673⟩,⟨Z3560,(R Z7051 u74 74),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3633,Z7086,(R (R Z165 u2 2) u3 3)⟩,⟨(R u83 Z1025 83),Z5021,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R u118 (R u101 Z1953 101) 118),Z5579,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨Z2789,Z6294,Z2789,Z2789⟩⟩,⟨⟨Z346,Z3832,(R (R Z7246 u74 74) u89 89),Z346⟩,⟨Z1309,Z5140,Z1309,Z1309⟩,⟨(R u34 Z2144 34),Z5691,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u121 Z3028 121),Z6650,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z565,Z4775,Z7404,Z565⟩,⟨Z1489,Z5247,Z1489,Z1489⟩,⟨(R u112 Z2285 112),Z5841,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3225,Z6787,Z3225,Z3225⟩⟩,⟨⟨Z736,Z4920,(R Z7714 u89 89),Z736⟩,⟨(R u32 Z1640 32),Z5418,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2437 112),Z6085,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3436,(R Z6935 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3679,Z7142,(R u1 Z195 1)⟩,⟨(R u21 Z1100 21),Z5046,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z2007 101),Z5603,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2838 u115 115),(R Z6359 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z377,Z3866,(R Z7282 u74 74),Z377⟩,⟨(R (R Z1358 u74 74) u89 89),Z5163,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2199,Z5723,Z2199,Z2199⟩,⟨Z3078,Z6708,Z3078,Z3078⟩⟩,⟨⟨Z618,Z4811,Z7458,Z618⟩,⟨(R u32 Z1532 32),Z5267,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u101 Z2335 101),Z5872,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6849,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z771,Z4942,Z7779,Z771⟩,⟨(R u96 Z1657 96),Z5447,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z6142,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3465,(R Z6986 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3733,(R Z7173 u74 74),(R Z268 u2 2)⟩,⟨(R u83 Z1180 83),Z5068,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u48 Z2044 48),Z5632,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 (R u113 Z2933 113) 121),Z6400,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩⟩,⟨⟨Z471,Z3884,Z7313,Z471⟩,⟨(R u32 Z1419 32),Z5197,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,Z5748,Z2226,Z2226⟩,⟨Z3115,Z6732,Z3115,Z3115⟩⟩,⟨⟨Z648,Z4859,(R Z7515 u89 89),Z648⟩,⟨(R u32 Z1573 32),Z5306,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),Z5974,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,Z6879,Z3328,Z3328⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4977,Z7827,(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5480,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2628,(R (R Z6192 u74 74) u89 89),Z2628,Z2628⟩,⟨Z3522,Z7033,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3773,(R Z7199 u74 74),(R Z298 u69 69)⟩,⟨(R u96 Z1229 96),Z5116,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,Z5662,Z2084,Z2084⟩,⟨(R u121 Z2979 121),Z6589,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4750,Z7368,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5220,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),Z5785,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3164,(R Z6757 u74 74),Z3164,Z3164⟩⟩,⟨⟨Z679,Z4903,Z7553,Z679⟩,⟨(R u96 Z1606 96),Z5375,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R Z6034 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3392,(R Z6902 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5000,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1865 u98 98),Z5515,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2677 u114 114) u115 115),Z6234,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3566,(R Z7057 u89 89),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3591,Z7066,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R Z1010 u19 19),Z5006,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R Z1870 u98 98),Z5537,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6260,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z309,Z3800,(R Z7208 u74 74),Z309⟩,⟨(R u96 Z1241 96),Z5125,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,Z5670,Z2110,Z2110⟩,⟨Z2991,Z6629,Z2991,Z2991⟩⟩,⟨⟨Z545,Z4758,Z7381,Z545⟩,⟨(R u21 Z1474 21),Z5228,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2255 48),Z5801,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u54 54),(R Z6763 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z695,Z4908,Z7563,Z695⟩,⟨(R u32 Z1628 32),Z5383,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),Z6045,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,(R Z6911 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z182,Z3644,Z7093,Z182⟩,⟨(R u21 Z1051 21),Z5028,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1977,Z5588,Z1977,Z1977⟩,⟨Z2801,Z6322,Z2801,Z2801⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3854,(R Z7262 u74 74),(R (R Z352 u67 67) u69 69)⟩,⟨Z1324,Z5146,Z1324,Z1324⟩,⟨Z2159,Z5704,Z2159,Z2159⟩,⟨(R u121 Z3037 121),Z6666,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z587,Z4784,Z7410,Z587⟩,⟨(R Z1515 u89 89),Z5253,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2311,Z5849,Z2311,Z2311⟩,⟨Z3234,Z6799,Z3234,Z3234⟩⟩,⟨⟨Z742,Z4926,(R Z7720 u89 89),Z742⟩,⟨(R u96 Z1646 96),Z5434,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2460 48),Z6096,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3447,Z6943,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3701,Z7155,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u118 Z1134 118),Z5057,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u101 Z2018 101),Z5612,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2865,Z6375,Z2865,Z2865⟩⟩,⟨⟨Z386,Z3873,(R Z7291 u74 74),Z386⟩,⟨(R Z1381 u19 19),Z5176,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2205,Z5732,Z2205,Z2205⟩,⟨Z3099,Z6715,Z3099,Z3099⟩⟩,⟨⟨Z628,Z4833,Z7471,Z628⟩,⟨(R u96 Z1547 96),Z5280,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u101 Z2341 101),Z5943,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3317,Z6855,Z3317,Z3317⟩⟩,⟨⟨Z777,Z4957,Z7785,Z777⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5462,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2477 112),Z6160,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3493,Z7002,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z287,Z3758,(R Z7182 u74 74),Z287⟩,⟨(R Z1198 u85 85),Z5077,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2058 112),Z5641,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,(R Z6522 u89 89),Z2959,Z2959⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4735,Z7319,(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1430 32),Z5203,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,Z5759,Z2232,Z2232⟩,⟨(R Z3130 u57 57),Z6741,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z657,Z4866,Z7532,Z657⟩,⟨(R u32 Z1578 32),Z5331,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),Z5996,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,(R Z6884 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z921,Z4984,Z7839,Z921⟩,⟨(R u34 Z1822 34),Z5490,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6208 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3534,(R Z7039 u74 74),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3615,Z7075,(R (R Z87 u74 74) u98 98)⟩,⟨(R u83 Z1017 83),Z5012,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5541,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2780 118),Z6270,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z321 u3 3),Z3824,(R Z7213 u74 74),(R Z321 u3 3)⟩,⟨(R u96 Z1247 96),Z5129,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2122,Z5674,Z2122,Z2122⟩,⟨Z3006,Z6640,Z3006,Z3006⟩⟩,⟨⟨Z554,Z4765,Z7392,Z554⟩,⟨(R u21 Z1480 21),Z5236,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2269 112),Z5817,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3194,Z6772,Z3194,Z3194⟩⟩,⟨⟨(R Z718 u74 74),Z4913,(R Z7698 u89 89),(R Z718 u74 74)⟩,⟨(R u32 Z1632 32),Z5397,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2430 112),Z6065,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3420,(R Z6916 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z186,Z3651,(R Z7122 u89 89),Z186⟩,⟨(R u21 Z1062 21),Z5035,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1997,Z5592,Z1997,Z1997⟩,⟨Z2821,Z6338,Z2821,Z2821⟩⟩,⟨⟨Z357,Z3858,(R Z7274 u74 74),Z357⟩,⟨Z1333,Z5151,Z1333,Z1333⟩,⟨(R (R Z2186 u74 74) u98 98),Z5711,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z3050 u115 115),Z6692,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z600,Z4802,(R Z7440 u89 89),Z600⟩,⟨Z1519,Z5260,Z1519,Z1519⟩,⟨Z2318,Z5856,Z2318,Z2318⟩,⟨Z3260,(R Z6830 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z748,Z4930,(R Z7728 u89 89),Z748⟩,⟨(R u96 Z1650 96),Z5438,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2464 48),(R Z6104 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3455,Z6950,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z255,Z3708,Z7161,Z255⟩,⟨(R u118 Z1140 118),Z5061,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2028,Z5619,Z2028,Z2028⟩,⟨(R u118 Z2878 118),Z6389,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z403,Z3877,Z7298,Z403⟩,⟨(R u83 Z1395 83),Z5183,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2212,Z5738,Z2212,Z2212⟩,⟨Z3104,Z6722,Z3104,Z3104⟩⟩,⟨⟨Z638,Z4848,Z7477,Z638⟩,⟨(R u96 Z1557 96),Z5296,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),Z5958,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3321,Z6867,Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4966,Z7794,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5469,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2481 112),(R Z6174 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3509,Z7008,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z291,Z3762,(R Z7187 u74 74),Z291⟩,⟨(R u32 Z1210 32),Z5091,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),Z5649,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6530 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z4740,(R Z7350 u89 89),Z518⟩,⟨(R u96 Z1444 96),Z5211,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2237,Z5771,Z2237,Z2237⟩,⟨(R u121 Z3137 121),Z6746,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4884,Z7537,(R Z668 u69 69)⟩,⟨(R u32 Z1582 32),Z5352,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),Z6008,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3357,Z6892,Z3357,Z3357⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4990,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u34 Z1831 34),Z5497,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R Z2653 u51 51),(R Z6221 u74 74),(R Z2653 u51 51),(R Z2653 u51 51)⟩,⟨Z3555,(R Z7047 u74 74),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3619,Z7080,Z160⟩,⟨(R u83 Z1022 83),Z5017,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u34 Z1937 34),Z5570,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6288,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z334,Z3829,(R (R Z7242 u74 74) u89 89),Z334⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5137,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z5685,Z2136,Z2136⟩,⟨(R (R Z3023 u51 51) u57 57),Z6646,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4771,Z7397,(R Z562 u67 67)⟩,⟨(R u21 Z1484 21),Z5240,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2279 112),Z5837,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,(R Z6782 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R Z723 u74 74),Z4917,(R Z7703 u89 89),(R Z723 u74 74)⟩,⟨(R u32 Z1637 32),Z5403,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2434 112),Z6076,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3432,Z6923,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3660,(R Z7127 u89 89),(R Z190 u67 67)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5041,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z2002,Z5599,Z2002,Z2002⟩,⟨(R (R Z2834 u115 115) u117 117),Z6346,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z366,Z3862,(R Z7279 u74 74),Z366⟩,⟨(R Z1355 u89 89),Z5158,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2191,Z5718,Z2191,Z2191⟩,⟨Z3067,Z6701,Z3067,Z3067⟩⟩,⟨⟨(R Z614 u74 74),Z4808,Z7454,(R Z614 u74 74)⟩,⟨(R u32 Z1523 32),Z5264,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u101 Z2329 101),Z5868,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6836 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z763,Z4935,(R Z7732 u89 89),Z763⟩,⟨(R u96 Z1654 96),Z5442,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2468 48),Z6114,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3462,Z6958,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z262,Z3716,Z7170,Z262⟩,⟨(R u21 Z1163 21),Z5065,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2038 48),Z5625,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 (R u113 Z2924 113) 121),Z6396,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,Z7306,(R u65 Z447 65)⟩,⟨(R Z1409 u89 89),Z5189,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2223,Z5744,Z2223,Z2223⟩,⟨Z3109,Z6729,Z3109,Z3109⟩⟩,⟨⟨(R Z644 u9 9),Z4854,Z7487,(R Z644 u9 9)⟩,⟨(R u96 Z1561 96),Z5303,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R Z5964 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3325,Z6872,Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4972,Z7820,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z5474,Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R Z6178 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3515,Z7020,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3767,(R Z7195 u74 74),(R Z295 u69 69)⟩,⟨(R u32 Z1218 32),Z5105,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),Z5656,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u121 Z2975 121),Z6578,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4745,Z7364,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5215,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2241,Z5781,Z2241,Z2241⟩,⟨Z3147,(R Z6750 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z676,Z4896,Z7549,Z676⟩,⟨(R u96 Z1603 96),Z5363,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),Z6022,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,Z6898,Z3384,Z3384⟩⟩,⟨⟨(R u83 Z967 83),Z4995,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1853,Z5505,Z1853,Z1853⟩,⟨Z2674,(R Z6228 u74 74),Z2674,Z2674⟩,⟨Z3561,(R Z7052 u74 74),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨Z178,Z3637,Z7088,Z178⟩,⟨Z1031,Z5022,Z1031,Z1031⟩,⟨(R u101 Z1954 101),Z5580,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2790,(R Z6306 u89 89),Z2790,Z2790⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3842,(R (R Z7247 u74 74) u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨Z1314,Z5141,Z1314,Z1314⟩,⟨(R u34 Z2145 34),Z5692,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u121 Z3029 121),Z6652,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z567,Z4777,Z7405,Z567⟩,⟨Z1502,Z5248,Z1502,Z1502⟩,⟨(R u112 Z2286 112),Z5842,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3226,Z6790,Z3226,Z3226⟩⟩,⟨⟨Z737,Z4921,(R Z7715 u89 89),Z737⟩,⟨(R u32 Z1642 32),Z5423,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),Z6088,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3437,Z6937,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3680,Z7143,(R u1 Z199 1)⟩,⟨(R u21 Z1101 21),Z5049,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2014 101),Z5606,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6365,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z378,Z3868,(R Z7287 u74 74),Z378⟩,⟨(R Z1359 u74 74),Z5164,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2201,Z5724,Z2201,Z2201⟩,⟨Z3081,Z6710,Z3081,Z3081⟩⟩,⟨⟨Z620,Z4816,Z7459,Z620⟩,⟨(R u32 Z1533 32),Z5270,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u101 Z2336 101),Z5875,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6850,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z772,Z4946,Z7780,Z772⟩,⟨(R u96 Z1658 96),Z5454,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),Z6146,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3467,(R Z6988 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3735,(R Z7174 u74 74),(R Z270 u2 2)⟩,⟨(R u83 Z1181 83),Z5069,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u48 Z2045 48),Z5633,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 (R u113 Z2936 113) 121),(R Z6497 u89 89),(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩⟩,⟨⟨Z472,Z3885,Z7314,Z472⟩,⟨(R u32 Z1420 32),Z5198,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2227,Z5749,Z2227,Z2227⟩,⟨Z3119,Z6733,Z3119,Z3119⟩⟩,⟨⟨Z650,Z4861,(R Z7518 u89 89),Z650⟩,⟨(R u32 Z1574 32),Z5309,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),(R Z5986 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,Z6880,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4979,Z7828,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5481,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2645,(R Z6198 u74 74),Z2645,Z2645⟩,⟨Z3524,Z7035,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z300,Z3774,(R Z7200 u74 74),Z300⟩,⟨(R u96 Z1232 96),Z5117,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5663,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u121 Z2982 121),Z6592,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z539,Z4751,Z7369,Z539⟩,⟨(R u96 Z1458 96),Z5222,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z5787,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3165,(R Z6758 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z680,Z4904,Z7554,Z680⟩,⟨(R u96 Z1607 96),Z5376,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),(R Z6036 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3393,(R Z6903 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5001,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1866 u98 98),Z5516,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6238,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3569,Z7059,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3596,Z7067,(R u65 Z62 65)⟩,⟨(R Z1014 u19 19),Z5007,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u101 Z1899 101),Z5538,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u118 Z2774 118),Z6265,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z310,Z3820,(R Z7209 u74 74),Z310⟩,⟨(R u96 Z1242 96),Z5126,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2113,Z5671,Z2113,Z2113⟩,⟨(R Z2998 u114 114),Z6630,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z548,Z4761,Z7382,Z548⟩,⟨(R u21 Z1475 21),Z5230,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2259 48),Z5805,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3184 u54 54),Z6765,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z697,Z4910,Z7564,Z697⟩,⟨(R u32 Z1629 32),Z5384,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),Z6046,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3412,(R Z6913 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z183,Z3645,Z7094,Z183⟩,⟨(R u21 Z1052 21),Z5029,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z1983,Z5589,Z1983,Z1983⟩,⟨Z2807,Z6324,Z2807,Z2807⟩⟩,⟨⟨Z353,Z3855,(R Z7263 u74 74),Z353⟩,⟨Z1327,Z5147,Z1327,Z1327⟩,⟨(R Z2183 u98 98),Z5706,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u121 Z3038 121),Z6668,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z588,Z4789,(R Z7435 u89 89),Z588⟩,⟨(R Z1516 u85 85),Z5256,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2314,Z5851,Z2314,Z2314⟩,⟨Z3235,Z6802,Z3235,Z3235⟩⟩,⟨⟨Z745,Z4927,(R Z7721 u89 89),Z745⟩,⟨(R u96 Z1647 96),Z5435,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2461 48),Z6098,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3451,Z6944,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z247,Z3703,Z7156,Z247⟩,⟨(R u118 Z1137 118),Z5058,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u101 Z2019 101),Z5615,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R Z2866 u54 54),Z6380,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z391,Z3874,(R Z7292 u74 74),Z391⟩,⟨Z1383,Z5177,Z1383,Z1383⟩,⟨Z2206,Z5733,Z2206,Z2206⟩,⟨Z3100,Z6716,Z3100,Z3100⟩⟩,⟨⟨Z632,Z4838,Z7472,Z632⟩,⟨(R u96 Z1548 96),Z5287,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2344,Z5951,Z2344,Z2344⟩,⟨Z3318,Z6863,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4959,Z7786,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5466,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2478 112),Z6166,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3495,Z7003,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z288,Z3759,(R Z7184 u74 74),Z288⟩,⟨(R u32 Z1203 32),Z5078,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2061 112),Z5642,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2962,(R Z6524 u89 89),Z2962,Z2962⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4736,(R Z7344 u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z5206,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,Z5768,Z2233,Z2233⟩,⟨(R Z3131 u57 57),Z6742,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z660,Z4867,Z7533,Z660⟩,⟨(R u32 Z1579 32),Z5342,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),Z6002,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3341,Z6886,Z3341,Z3341⟩⟩,⟨⟨Z923,Z4985,Z7849,Z923⟩,⟨Z1824,Z5492,Z1824,Z1824⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6210 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3536,(R (R Z7042 u74 74) u89 89),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3616,Z7076,Z141⟩,⟨(R u83 Z1018 83),Z5014,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5554,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6272,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z322 u3 3),Z3826,(R Z7214 u74 74),(R Z322 u3 3)⟩,⟨Z1255,Z5131,Z1255,Z1255⟩,⟨(R u121 Z2125 121),Z5678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3009,Z6641,Z3009,Z3009⟩⟩,⟨⟨Z557,Z4768,Z7393,Z557⟩,⟨(R u21 Z1481 21),Z5237,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2273 112),Z5822,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3202 118),Z6776,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z719 u74 74),Z4914,(R Z7699 u89 89),(R Z719 u74 74)⟩,⟨(R u32 Z1633 32),Z5398,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2431 112),Z6066,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,Z6917,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z187,Z3654,(R Z7124 u89 89),Z187⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5036,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1998 u37 37),Z5596,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2822,Z6340,Z2822,Z2822⟩⟩,⟨⟨Z359,Z3859,(R Z7275 u74 74),Z359⟩,⟨Z1348,Z5152,Z1348,Z1348⟩,⟨(R (R Z2187 u74 74) u98 98),Z5712,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3052,Z6696,Z3052,Z3052⟩⟩,⟨⟨Z601,Z4803,(R Z7441 u89 89),Z601⟩,⟨(R u32 Z1520 32),Z5261,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2319 u37 37),Z5859,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3261,(R Z6832 u89 89),Z3261,Z3261⟩⟩,⟨⟨Z749,Z4931,(R Z7729 u89 89),Z749⟩,⟨(R u96 Z1651 96),Z5439,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),Z6106,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3456,Z6952,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z256,Z3710,Z7167,Z256⟩,⟨(R u118 Z1141 118),Z5062,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2030,Z5620,Z2030,Z2030⟩,⟨(R u118 Z2879 118),Z6390,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z404,Z3878,Z7301,Z404⟩,⟨(R u83 Z1403 83),Z5184,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2214,Z5741,Z2214,Z2214⟩,⟨Z3105,Z6724,Z3105,Z3105⟩⟩,⟨⟨(R Z639 u9 9),Z4849,Z7478,(R Z639 u9 9)⟩,⟨(R u96 Z1558 96),Z5297,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R Z5961 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3322,Z6868,Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4968,Z7795,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5470,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6175 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3510,Z7016,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z292,Z3763,(R Z7188 u74 74),Z292⟩,⟨(R u32 Z1212 32),Z5097,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),Z5652,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6532 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z4741,(R Z7351 u89 89),Z519⟩,⟨(R u96 Z1445 96),Z5212,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2238,Z5772,Z2238,Z2238⟩,⟨(R u121 Z3138 121),Z6747,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4887,Z7538,(R Z669 u69 69)⟩,⟨(R u96 Z1599 96),Z5353,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),Z6014,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3359,Z6894,Z3359,Z3359⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4992,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u34 Z1834 34),Z5499,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2671,(R Z6222 u74 74),Z2671,Z2671⟩,⟨Z3557,(R Z7049 u74 74),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3620,Z7081,Z161⟩,⟨(R u83 Z1023 83),Z5019,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u34 Z1942 34),Z5571,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6290,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z335,Z3830,(R (R Z7244 u74 74) u89 89),Z335⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5138,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u34 Z2138 34),Z5687,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6648,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4773,(R Z7400 u89 89),(R Z563 u67 67)⟩,⟨Z1485,Z5241,Z1485,Z1485⟩,⟨(R u112 Z2280 112),Z5838,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3222,Z6784,Z3222,Z3222⟩⟩,⟨⟨Z724,Z4918,(R Z7704 u89 89),Z724⟩,⟨(R u32 Z1638 32),Z5414,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2435 112),Z6077,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3433,Z6925,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3672,Z7138,(R Z191 u67 67)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5042,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u101 Z2004 101),Z5601,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6348,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z372,Z3863,(R Z7280 u74 74),Z372⟩,⟨(R (R Z1356 u74 74) u89 89),Z5159,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2192,Z5719,Z2192,Z2192⟩,⟨Z3075,Z6704,Z3075,Z3075⟩⟩,⟨⟨Z616,Z4809,Z7455,Z616⟩,⟨(R u32 Z1530 32),Z5265,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u101 Z2330 101),Z5870,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6837 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z764,Z4936,Z7776,Z764⟩,⟨(R u96 Z1655 96),Z5444,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),(R Z6126 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3463,(R Z6983 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z263,Z3719,Z7171,Z263⟩,⟨(R u21 Z1164 21),Z5066,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2039 48),Z5626,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 (R u113 Z2927 113) 121),Z6397,(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R Z7309 u89 89),(R u65 Z450 65)⟩,⟨Z1413,Z5192,Z1413,Z1413⟩,⟨Z2224,Z5745,Z2224,Z2224⟩,⟨Z3113,Z6730,Z3113,Z3113⟩⟩,⟨⟨Z645,Z4857,Z7488,Z645⟩,⟨Z1570,Z5304,Z1570,Z1570⟩,⟨(R u48 Z2361 48),Z5966,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3326,Z6873,Z3326,Z3326⟩⟩,⟨⟨Z883,Z4973,Z7821,Z883⟩,⟨(R (R Z1812 u97 97) u115 115),Z5475,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2487 112),(R Z6180 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3517,Z7025,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3769,(R Z7196 u74 74),(R Z296 u69 69)⟩,⟨(R u32 Z1219 32),Z5110,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),Z5657,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2976 121),Z6580,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4746,Z7366,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5216,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z5782,Z2242,Z2242⟩,⟨(R Z3155 u117 117),(R (R Z6753 u74 74) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z677,Z4897,Z7550,Z677⟩,⟨(R u96 Z1604 96),Z5368,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),Z6026,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,Z6899,Z3385,Z3385⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4996,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1854,Z5508,Z1854,Z1854⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6229 u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3563,Z7053,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨Z179,Z3639,Z7089,Z179⟩,⟨Z1041,Z5023,Z1041,Z1041⟩,⟨(R u118 (R u101 Z1958 101) 118),Z5583,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨Z2791,(R Z6308 u89 89),Z2791,Z2791⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3847,(R Z7258 u74 74),(R (R Z348 u67 67) u69 69)⟩,⟨Z1315,Z5143,Z1315,Z1315⟩,⟨Z2146,Z5693,Z2146,Z2146⟩,⟨Z3031,Z6658,Z3031,Z3031⟩⟩,⟨⟨Z568,Z4778,Z7407,Z568⟩,⟨Z1508,Z5249,Z1508,Z1508⟩,⟨(R u112 Z2287 112),Z5845,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3228,Z6791,Z3228,Z3228⟩⟩,⟨⟨Z738,Z4922,(R Z7716 u89 89),Z738⟩,⟨(R u96 Z1643 96),Z5431,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),Z6090,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3439,Z6939,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3684,Z7144,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1103 21),Z5050,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z2015 101),Z5607,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2840,Z6366,Z2840,Z2840⟩⟩,⟨⟨Z379,Z3869,(R Z7288 u74 74),Z379⟩,⟨Z1360,Z5167,Z1360,Z1360⟩,⟨Z2202,Z5726,Z2202,Z2202⟩,⟨Z3086,Z6712,Z3086,Z3086⟩⟩,⟨⟨Z621,Z4827,Z7460,Z621⟩,⟨(R u32 Z1534 32),Z5271,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2338 101),Z5879,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6852,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z773,Z4951,Z7781,Z773⟩,⟨(R u34 Z1723 34),Z5455,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2474 112),Z6148,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3488,(R Z6989 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3739,(R (R Z7177 u74 74) u89 89),(R Z272 u2 2)⟩,⟨(R u83 Z1191 83),Z5070,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2047 48),Z5636,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 (R Z2942 u89 89) 121),(R Z6498 u89 89),(R u121 (R Z2942 u89 89) 121),(R u121 (R Z2942 u89 89) 121)⟩⟩,⟨⟨Z475,Z3886,Z7316,Z475⟩,⟨(R u32 Z1424 32),Z5200,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2228,Z5750,Z2228,Z2228⟩,⟨Z3120,Z6734,Z3120,Z3120⟩⟩,⟨⟨Z651,Z4862,(R Z7519 u89 89),Z651⟩,⟨(R u32 Z1575 32),Z5312,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),Z5993,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,Z6881,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4980,Z7829,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z5483,Z1818,Z1818⟩,⟨Z2646,(R Z6205 u74 74),Z2646,Z2646⟩,⟨Z3525,Z7036,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z302,Z3793,(R Z7201 u74 74),Z302⟩,⟨(R u96 Z1235 96),Z5118,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5665,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z6596,Z2984,Z2984⟩⟩,⟨⟨Z541,Z4752,Z7377,Z541⟩,⟨Z1466,Z5224,Z1466,Z1466⟩,⟨(R u48 Z2249 48),Z5788,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3179 u54 54),(R Z6760 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z692,Z4905,Z7556,Z692⟩,⟨(R u96 Z1608 96),Z5377,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),Z6038,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R (R Z6906 u74 74) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z989,Z5002,Z989,Z989⟩,⟨(R Z1867 u98 98),Z5519,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2679 u115 115),(R Z6250 u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3572,Z7061,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37262 ok37262)
