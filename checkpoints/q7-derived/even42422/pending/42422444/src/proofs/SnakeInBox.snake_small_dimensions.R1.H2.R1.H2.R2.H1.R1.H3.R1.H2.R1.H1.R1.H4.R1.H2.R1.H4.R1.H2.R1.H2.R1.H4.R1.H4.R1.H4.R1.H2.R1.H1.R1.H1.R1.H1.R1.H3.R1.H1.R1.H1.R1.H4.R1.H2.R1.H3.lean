import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s31722 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 6346364587667236257808) (lf 1138823) (lf 1138823)) (node (lf 1062952877965025420) (lf 7379535397975390371892) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302214727) (lf 1108013059601661960) (lf 5302214727) (lf 5302214727)) (node (lf 1080994218401956012) (lf 909809593067388950) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 96217938911371) (lf 7526983234382605828120) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107989974287311014) (lf 725162012908371982) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106587207) (lf 1062926485121548300) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805189939383) (lf 9224254827052323602458) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 32437673631771) (lf 6641539521041959993372) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 909834887673495620) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 891790796242960398) (lf 138003542139083) (lf 138003542139083)) (node (lf 3416479) (lf 1098989367538040882) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843072142) (lf 7600815249972386922526) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259987013) (lf 909809593067159560) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827037) (lf 1125991174495322132) (lf 1827037) (lf 1827037)) (lf 3506545))) (node (node (node (lf 13355835527) (lf 8043483056850111528976) (lf 13355835527) (lf 13355835527)) (node (lf 3288719377) (lf 8043735281518988918842) (lf 3288719377) (lf 3288719377)) (node (lf 122059683872910) (lf 8707502790911056789516) (lf 122059683872910) (lf 122059683872910)) (node (lf 16175169768) (lf 7748524306153106620438) (lf 16175169768) (lf 16175169768))) (node (node (lf 82209907429036952849055752) (lf 7895963151853741735960) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 8657453076) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 7748542315054057996300) (lf 135804653068499) (lf 135804653068499)) (node (lf 1121531562716496056) (lf 9076843004048964386842) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8043618172539944263826) (lf 7895963154052764991516) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 499769) (lf 1126029660020228204) (lf 499769) (lf 499769)) (node (lf 9224371956933029609626) (lf 7748524301755060109326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522841) (lf 7748524331441874059332) (lf 3522841) (lf 3522841))) (node (node (lf 1368103) (lf 8043591150937750011934) (lf 1368103) (lf 1368103)) (node (lf 127556839325892) (lf 1107970178647539720) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577781959) (lf 1107993268392067092) (lf 16577781959) (lf 16577781959)) (lf 878287698908119056))) (node (node (node (lf 10403029131) (lf 7379481334988652527632) (lf 10403029131) (lf 10403029131)) (node (lf 31889461510195) (lf 9298239994716249522262) (lf 31889461510195) (lf 31889461510195)) (node (lf 133605092925651) (lf 6124994649384040972300) (lf 133605092925651) (lf 133605092925651)) (node (lf 68177774944340) (lf 9224317875248083648534) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 46732801187861) (lf 9150368770466037219352) (lf 46732801187861) (lf 46732801187861)) (node (lf 8254873627) (lf 747686059164614682) (lf 8254873627) (lf 8254873627)) (node (lf 5973401673) (lf 1062927584632930318) (lf 5973401673) (lf 5973401673)) (node (lf 138004481663163) (lf 7748515307749944885286) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 121506572230797) (lf 7527109337371195686940) (lf 121506572230797) (lf 121506572230797)) (node (lf 855787295642878112) (lf 78066667864072) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 16980353243) (lf 693636807732150292) (lf 16980353243) (lf 16980353243)) (node (lf 3391797) (lf 9076843027138708570180) (lf 3391797) (lf 3391797))) (node (node (lf 1035927981531660455) (lf 8855337962174994251806) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8634058124478226456770) (lf 127550328553480) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136905372803273) (lf 1098993765584617492) (lf 136905372803273) (lf 136905372803273)) (lf 878304192388087836))) (node (node (node (lf 774704907479523466) (lf 8855419019271705673744) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424767508531) (lf 107762944606216) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135043605) (lf 8707556834106585333772) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 9224119719063502241818) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7896026205551489900690) (lf 8855337958876459368472) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389107765) (lf 882796797234806822) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 7231817309306648477710) (lf 14564270233) (lf 14564270233)) (node (lf 1139548161054703836) (lf 891820483057057842) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664234464075638292494) (lf 9298077833243826683932) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 5235081287) (lf 91262015406088) (lf 5235081287) (lf 5235081287)) (node (lf 14967070927) (lf 909811792090447892) (lf 14967070927) (lf 14967070927)) (node (lf 3457359) (lf 9224471024023693590598) (lf 3457359) (lf 3457359))) (node (node (lf 1044936280432255142) (lf 8043618178033072422952) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 130305886871749) (lf 1062958370958917640) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 8559982887014198624278) (lf 62129722466349) (lf 62129722466349)) (lf 963877535123947578)))) (node (node (node (node (lf 1597579) (lf 8043465042451602014224) (lf 1597579) (lf 1597579)) (node (lf 385063) (lf 8043618185729653817398) (lf 385063) (lf 385063)) (node (lf 6375989319) (lf 1126029657402867720) (lf 6375989319) (lf 6375989319)) (node (lf 917582) (lf 1098960780235522070) (lf 917582) (lf 917582))) (node (node (lf 6420178585566483398790) (lf 8043492068447412797464) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1515577) (lf 747686058359308302) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 7305793435686459179020) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295513) (lf 8707755000186771390490) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 31887850700827) (lf 7526983236581629083676) (lf 31887850700827) (lf 31887850700827)) (node (lf 12819325111) (lf 1098986072023400516) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 1062927584633176078) (lf 138003676356819) (lf 138003676356819)) (node (lf 3514795) (lf 1098993765584617522) (lf 3514795) (lf 3514795))) (node (node (lf 270361) (lf 7527046288075924013086) (lf 270361) (lf 270361)) (node (lf 57730333745221) (lf 1098960780235292680) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810593) (lf 115454224252948) (lf 1810593) (lf 1810593)) (lf 3424633))) (node (node (node (lf 891803995751956615) (lf 7379409277394614468624) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 7583703057) (lf 7822347338732888768584) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 747674506507747340) (lf 7583965263) (lf 7583965263)) (node (lf 132506990739632) (lf 9076689879462610255894) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 96767761850510) (lf 6420241640352802766872) (lf 96767761850510) (lf 96767761850510)) (node (lf 16711622837) (lf 115454224113684) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 9002956940865608237068) (lf 135804116164759) (lf 135804116164759)) (node (lf 8322506810) (lf 9224434971037418749978) (lf 8322506810) (lf 8322506810))) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 1056817) (lf 675616911396012040) (lf 1056817) (lf 1056817)) (node (lf 6241869909) (lf 7748542316153569624078) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 9224263857341322543172) (lf 3473693) (lf 3473693))) (node (node (lf 3624206375) (lf 7379535385880762466334) (lf 3624206375) (lf 3624206375)) (node (lf 50033081294923) (lf 891803990382395400) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 1044943972181000212) (lf 1908841) (lf 1908841)) (lf 900827137522073616))) (node (node (node (lf 13624369291) (lf 7527109330774125920272) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 10805583892) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 7453160222693544607756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320629) (lf 9076861016248450646038) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47830836387863) (lf 7822230218754297856024) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466222637210) (lf 891797393312587802) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973385241) (lf 5682272792713718054926) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366109) (lf 9076680881059448520742) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853224602) (lf 8043618171436002656284) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1728707) (lf 78068681129992) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 891795194289242132) (lf 14832803997) (lf 14832803997)) (node (lf 3375425) (lf 9224480030123436720196) (lf 3375425) (lf 3375425))) (node (node (lf 1384489) (lf 9298086841542593069086) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 137447141163016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465800) (lf 1108013059601661972) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 878304192522305566))) (node (node (node (lf 918828892453732493) (lf 6862891440528599253016) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65424633258023) (lf 115459526115336) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307530437) (lf 7231871351402665394188) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986659382) (lf 945840589646479386) (lf 7986659382) (lf 7986659382))) (node (node (lf 13745439023113) (lf 7822347312344609701912) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 909818394999078950) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905995) (lf 8707556835206096961550) (lf 52232909905995) (lf 52232909905995)) (node (lf 16846348511) (lf 1062957271447273522) (lf 16846348511) (lf 16846348511))) (node (node (lf 87421577519247) (lf 8855392004271011168284) (lf 87421577519247) (lf 87421577519247)) (node (lf 127007486189767) (lf 111055640625160) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827031) (lf 1098962979258581012) (lf 1827031) (lf 1827031)) (node (lf 3359067) (lf 9076843030437243453514) (lf 3359067) (lf 3359067))) (node (node (lf 475182) (lf 8855337967672552390696) (lf 475182) (lf 475182)) (node (lf 130305886871693) (lf 945866977925742600) (lf 130305886871693) (lf 130305886871693)) (node (lf 61579966644268) (lf 9224065673668950442006) (lf 61579966644268) (lf 61579966644268)) (lf 963880284506996808)))) (node (node (node (node (lf 172041) (lf 6346382602065745772560) (lf 172041) (lf 172041)) (node (lf 97318524477583) (lf 7600959380553625829434) (lf 97318524477583) (lf 97318524477583)) (node (lf 100948774286038799349235726) (lf 639588114242846732) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 7453367393773962166294) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581174406) (lf 6420223625954293252120) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8120639543) (lf 909815644944941070) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038389123694614) (lf 8707745985290935238668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775554793) (lf 7748542322750639390746) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120407060603027) (lf 8043492070646436053020) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292335) (lf 1098987171535028294) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356763) (lf 7453367389375915655182) (lf 138003676356763) (lf 138003676356763)) (node (lf 3457297) (lf 1108013059601662002) (lf 3457297) (lf 3457297))) (node (node (lf 1319065) (lf 6862972508620426952734) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877768) (lf 84665750994952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990887) (lf 135247849472020) (lf 1990887) (lf 1990887)) (lf 3391869))) (node (node (node (lf 2751668233) (lf 6420223621556246741008) (lf 2751668233) (lf 2751668233)) (node (lf 16174686383) (lf 9298113886230101524552) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 909804095509004300) (lf 5436416017) (lf 5436416017)) (node (lf 16846348531) (lf 8707773012386257649686) (lf 16846348531) (lf 16846348531))) (node (node (lf 14161240211) (lf 6862972505321892069400) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 134151224066068) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 693632409685622798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599019) (lf 891803990382493734) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025421) (lf 8043564128240474112028) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 882782497342062600) (lf 1564849) (lf 1564849)) (node (lf 6241820749) (lf 8560235084195285319694) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 9002920942854914785348) (lf 3490079) (lf 3490079))) (node (node (lf 127005338443943) (lf 7896044219945569435678) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416455883) (lf 1062940778772611080) (lf 120410416455883) (lf 120410416455883)) (node (lf 65978214719560) (lf 945866977925742612) (lf 65978214719560) (lf 65978214719560)) (lf 1135014318145765392))) (node (node (node (lf 3020038157) (lf 7822320286348798918672) (lf 3020038157) (lf 3020038157)) (node (lf 11363464596172608782356) (lf 88520081375240) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1744981) (lf 9076473701182937939980) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 747682203894595610) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47282624069655) (lf 7379535382582227583000) (lf 47282624069655) (lf 47282624069655)) (node (lf 137451571470490) (lf 945844442769276954) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384981) (lf 7305586271203111387150) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 8560181054193896308774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 17044242358287) (lf 7600959364060951412764) (lf 17044242358287) (lf 17044242358287)) (node (lf 46184589230149) (lf 945833992576417800) (lf 46184589230149) (lf 46184589230149)) (node (lf 1826911) (lf 1062931982679457812) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 9076707920249398837318) (lf 3506497) (lf 3506497))) (node (node (lf 10920940896786848227336) (lf 9150566932148176764958) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 42336231399437) (lf 1044942872669356040) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621220008) (lf 1126029657402867732) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 900827139132686376))) (node (node (node (lf 43433863553039) (lf 8043483061248158040088) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 639588115115261964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 8560036924712169029644) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130775) (lf 1107970178647736346) (lf 16712130775) (lf 16712130775))) (node (node (lf 84628054252200188107210772) (lf 9150512885654113337368) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 111061479538738) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 747675606824828942) (lf 67626072694859) (lf 67626072694859)) (node (lf 16779231454) (lf 909835981346619442) (lf 16779231454) (lf 16779231454))) (node (node (lf 122608365592731) (lf 8855419025868775440412) (lf 122608365592731) (lf 122608365592731)) (node (lf 127008023109831) (lf 134148203380744) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826975) (lf 882796790993436692) (lf 1826975) (lf 1826975)) (node (lf 3408225) (lf 9076843034835289964626) (lf 3408225) (lf 3408225))) (node (node (lf 7315234829) (lf 7600878309163263246382) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629901) (lf 1107996566926999560) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 7453232285785140805654) (lf 139104127639725) (lf 139104127639725)) (lf 963882483530252364)))) (node (node (node (node (lf 565269) (lf 7526974222785304559632) (lf 565269) (lf 565269)) (node (lf 96768768655502) (lf 8043699252721969889338) (lf 96768768655502) (lf 96768768655502)) (node (lf 122609439662223) (lf 7305550241306580729868) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722695761) (lf 9002893895968383074326) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175854089) (lf 7379454317788934766616) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639529) (lf 88520752545812) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 7453376395475658784780) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 9076743924857162055706) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407194820755) (lf 6862945485923151052828) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564847) (lf 1099005863232700520) (lf 1564847) (lf 1564847)) (node (lf 138003407790235) (lf 9002893891570336563214) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408153) (lf 1126029657402867762) (lf 3408153) (lf 3408153))) (node (node (lf 12081004712) (lf 8855220868584682405918) (lf 12081004712) (lf 12081004712)) (node (lf 128107668906183) (lf 945840589646282760) (lf 128107668906183) (lf 128107668906183)) (node (lf 133056612319426) (lf 945863679390810132) (lf 133056612319426) (lf 133056612319426)) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 7527046280379342618640) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653521) (lf 8855392031758801862734) (lf 11879653521) (lf 11879653521)) (node (lf 5772050515) (lf 1098955282677137420) (lf 5772050515) (lf 5772050515)) (node (lf 68727597867093) (lf 8560235088593331830806) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 7822203197156533583896) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341787) (lf 945838390623084566) (lf 4228341787) (lf 4228341787)) (node (lf 9076798002144061472918) (lf 891790796242714638) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250203) (lf 1062940778772709414) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 6863008536317934354460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548449) (lf 1044912086343319560) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 9076842997451894620174) (lf 6241755165) (lf 6241755165)) (node (lf 3506473) (lf 9002956971651933814852) (lf 3506473) (lf 3506473))) (node (node (lf 100617059360903) (lf 9297996769550045495326) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410282221707) (lf 107756703334408) (lf 120410282221707) (lf 120410282221707)) (node (lf 132506789404873) (lf 1107996566926999572) (lf 132506789404873) (lf 132506789404873)) (lf 878304192119652376))) (node (node (node (lf 42334217707533) (lf 7896134284241535614992) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443220149) (lf 88521021014024) (lf 16443220149) (lf 16443220149)) (node (lf 51132995624981) (lf 7231817308207136849932) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004367540) (lf 8560036932408750424090) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 118208171532423) (lf 8043618169236979400728) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094124061) (lf 1098966830100152346) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 9076473702282449567758) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245789) (lf 8560235097389424853030) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 52228882915343) (lf 8855337961075482624028) (lf 52228882915343) (lf 52228882915343)) (node (lf 116561655931074) (lf 1107963581577674760) (lf 116561655931074) (lf 116561655931074)) (node (lf 6376054863) (lf 747682203089190932) (lf 6376054863) (lf 6376054863)) (node (lf 3457353) (lf 9224416980828165046342) (lf 3457353) (lf 3457353))) (node (node (lf 128104984289447) (lf 7379517376979811090472) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344237589254090412032012) (lf 1126007667169984520) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 137454793089226) (lf 693636809342795798) (lf 137454793089226) (lf 137454793089226)) (lf 1135014320695902262))) (node (node (node (lf 87420906365063) (lf 6641539518842936737816) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015642742935) (lf 693631310643806220) (lf 105015642742935) (lf 105015642742935)) (node (lf 990910679573217476) (lf 891789696731332620) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577880279) (lf 8560172040397571784730) (lf 16577880279) (lf 16577880279))) (node (node (lf 118757994471574) (lf 8855401009271242670104) (lf 118757994471574) (lf 118757994471574)) (node (lf 16980091037) (lf 127554154201138) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357895706) (lf 7748380186566983991310) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056893) (lf 1098987168514752562) (lf 1056893) (lf 1056893))) (node (node (lf 7010483411371519295630) (lf 6641584558137745408030) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8486430125394151096454) (lf 747680004065902600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1056861) (lf 1044926379994693652) (lf 1056861) (lf 1056861)) (lf 3514795)) (node (node (lf 130304007577741) (lf 7822320302841473335342) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097415308) (lf 1098993765584617480) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057627309) (lf 9076545764274534137878) (lf 132507057627309) (lf 132507057627309)) (lf 1135023667417153620))))) (node (node (node (node (node (lf 1204359) (lf 7379382255796850196496) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 8043618184630142189620) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1126027458379579400) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930401964) (lf 945838390623223830) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 113810124955787) (lf 7600770210677578252312) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974287310998) (lf 693632410155433998) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426915254355) (lf 1098955282677383180) (lf 65426915254355) (lf 65426915254355)) (node (lf 9150697582724241866934) (lf 7453376403172240179226) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50029859676187) (lf 6715326497336932417564) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 945863684692525124) (lf 4228309039) (lf 4228309039)) (node (lf 121510733373595) (lf 909805195020877838) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 1107996566926999602) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 7895963155152276619294) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 945838390622994440) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 107756703334420) (lf 1827033) (lf 1827033)) (lf 3539313))) (node (node (node (lf 11208417415) (lf 8855139796094808195088) (lf 11208417415) (lf 11208417415)) (node (lf 3288702993) (lf 8855419042361449857082) (lf 3288702993) (lf 3288702993)) (node (lf 122059683840142) (lf 9076437672385918910476) (lf 122059683840142) (lf 122059683840142)) (node (lf 132506990739632) (lf 8560181045397803286550) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 97316511015053) (lf 8043537104443686584344) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622839) (lf 107762944606228) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 8560199054298754662412) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121530463204868280) (lf 9224416956638909235226) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8043618172539944263818) (lf 8043537106642709839900) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 499761) (lf 1108019659557224564) (lf 499761) (lf 499761)) (node (lf 9224362949183415074970) (lf 8560181040999756775438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 8560181070686570725444) (lf 3375389) (lf 3375389))) (node (node (lf 29689901285415) (lf 6863008537417445982238) (lf 29689901285415) (lf 29689901285415)) (node (lf 127557845983430) (lf 1125984577425457160) (lf 127557845983430) (lf 127557845983430)) (node (lf 16577781927) (lf 1126007667169984532) (lf 16577781927) (lf 16577781927)) (lf 878288798419763216))) (node (node (node (lf 13624254603) (lf 7600842263873569800208) (lf 13624254603) (lf 13624254603)) (node (lf 3624304691) (lf 9298276037806919712880) (lf 3624304691) (lf 3624304691)) (node (lf 133605361361107) (lf 675616913275142156) (lf 133605361361107) (lf 133605361361107)) (node (lf 68177774944308) (lf 9003056025554968707094) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 5704687637) (lf 9297942723055982067736) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558541550665754) (lf 88521021210650) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 1098956382188765198) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 8560172046994641551398) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730843) (lf 7600896313666168111132) (lf 121508719730843) (lf 121508719730843)) (node (lf 1614019) (lf 675618010907656200) (lf 1614019) (lf 1614019)) (node (lf 14832853149) (lf 747680004065902612) (lf 14832853149) (lf 14832853149)) (node (lf 3424565) (lf 9224416979728653418564) (lf 3424565) (lf 3424565))) (node (node (lf 1035923583082487942) (lf 8043699237328807100446) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8043708269824413548682) (lf 129749620244488) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803241) (lf 1108000964973576212) (lf 136905372803241) (lf 136905372803241)) (lf 963877533110681628))) (node (node (node (lf 918820095555379338) (lf 9298239956233342550032) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 34638307680279) (lf 107760797122568) (lf 34638307680279) (lf 34638307680279)) (node (lf 102762089264516544363790356) (lf 9076491715581447454732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8054038614) (lf 882790193923768346) (lf 8054038614) (lf 8054038614))) (node (node (lf 7896026202252887867526) (lf 9150485864056349065240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 882796795087323174) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 7305604285601620901902) (lf 16711884953) (lf 16711884953)) (node (lf 1139548161054572732) (lf 909834881834975282) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 86441664369572614550798358) (lf 8043708243428550230044) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5771952199) (lf 3355607048) (lf 5771952199) (lf 5771952199)) (node (lf 1827035) (lf 945840589646282772) (lf 1827035) (lf 1827035)) (node (lf 3391829) (lf 9224480031222948347974) (lf 3391829) (lf 3391829))) (node (node (lf 3959808045) (lf 7600959370658021179432) (lf 3959808045) (lf 3959808045)) (node (lf 112713566560397) (lf 1098987168514752520) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 8707556839604143472662) (lf 68726792233005) (lf 68726792233005)) (lf 981891933633462330)))) (node (node (node (node (lf 1597587) (lf 9297843639466133225488) (lf 1597587) (lf 1597587)) (node (lf 516143) (lf 7896125297933001785398) (lf 516143) (lf 516143)) (node (lf 52232104501263) (lf 1108019656671526920) (lf 52232104501263) (lf 52232104501263)) (node (lf 917550) (lf 1107967979624480790) (lf 917550) (lf 917550))) (node (node (lf 7600770206283894702214) (lf 8855148807692109463576) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825655861) (lf 88520215904270) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 7453367388276404027404) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440295481) (lf 9002902905366661087258) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 49481915793435) (lf 7600770212876601507868) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819325103) (lf 1107993271278157892) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 1107963581577969678) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 1108000964973576242) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 8043555122140730982430) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 1107967979624251400) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777825) (lf 127550328553492) (lf 1777825) (lf 1777825)) (lf 3449251))) (node (node (node (lf 1677860873) (lf 8043492064049366286352) (lf 1677860873) (lf 1677860873)) (node (lf 11879702701) (lf 8855365006862502707272) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 76969169551372) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 9224263832052555104278) (lf 16577896691) (lf 16577896691))) (node (node (lf 96767761850508) (lf 7600833261072361553944) (lf 96767761850508) (lf 96767761850508)) (node (lf 12416524441) (lf 115459526115348) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 9076842996352382992396) (lf 135804653068487) (lf 135804653068487)) (node (lf 68177976049722) (lf 9224470999834437779482) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 15944730714125) (lf 8043555121041219354652) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788214909369626001440) (lf 693631310173929480) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 8560199055398266290190) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 7748542345840383574084) (lf 3490077) (lf 3490077))) (node (node (lf 3624255527) (lf 7527109338470707314718) (lf 3624255527) (lf 3624255527)) (node (lf 5235114059) (lf 909818389160312840) (lf 5235114059) (lf 5235114059)) (node (lf 66528037642313) (lf 1062958370958917652) (lf 66528037642313) (lf 66528037642313)) (lf 954870333050617872))) (node (node (node (lf 909811796654784651) (lf 7600896307069098344464) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 31339638579221) (lf 88521021857818) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929188018558074372242) (lf 7748308127873434304524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 9224434968838395494422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832447000599) (lf 7379517368183718068248) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705696443) (lf 891801247240732698) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901705) (lf 6124994650483552600078) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366077) (lf 9224254833649393369126) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939724) (lf 8855274910680699322396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 882783596853706760) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 909809593067159572) (lf 16980353229) (lf 16980353229)) (node (lf 3408193) (lf 8560199086184591867974) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241161) (lf 8043735266125826129950) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 891820483057057800) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465768) (lf 1126027458379579412) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 927848736225869854))) (node (node (node (lf 1171471) (lf 7379400274593406222360) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 127554154201096) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771155) (lf 7305658327697637818380) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130803) (lf 1044919782925025306) (lf 16712130803) (lf 16712130803))) (node (node (lf 48929945346069) (lf 7896134288639582126104) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107373) (lf 1098969579348983846) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 9002704740385986658318) (lf 52232909905947) (lf 52232909905947)) (node (lf 16846348479) (lf 1098986069003108402) (lf 16846348479) (lf 16846348479))) (node (node (lf 105014032031895) (lf 9298113862040845713436) (lf 105014032031895) (lf 105014032031895)) (node (lf 113812943986823) (lf 115454224007176) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967038111) (lf 1107970178647539732) (lf 14967038111) (lf 14967038111)) (node (lf 3391835) (lf 9076861044835752968266) (lf 3391835) (lf 3391835))) (node (node (lf 1417261) (lf 9150485872852442087464) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1044946171204288520) (lf 130306960629957) (lf 130306960629957)) (node (lf 68177036410924) (lf 747680004871340054) (lf 68177036410924) (lf 68177036410924)) (lf 1080973874818842696)))) (node (node (node (node (lf 565257) (lf 6715317483540607893520) (lf 565257) (lf 565257)) (node (lf 105015105872015) (lf 7822320309438543102010) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 6124958620587021942796) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194665) (lf 7748515298953851863062) (lf 7584194665) (lf 7584194665))) (node (node (lf 7600842271574514024582) (lf 6641584554839210524696) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825639449) (lf 1044923633766301710) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 9002893890470824935436) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 8560235090792355086362) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102814874558603) (lf 8855148809891132719132) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292319) (lf 945866983227408458) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 7748515294555805351950) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490065) (lf 1126027458379579442) (lf 3490065) (lf 3490065))) (node (node (lf 1319057) (lf 7379481342685233922078) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485861384) (lf 882790193923571720) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892547) (lf 137447141163028) (lf 1892547) (lf 1892547)) (lf 3416479))) (node (node (node (lf 4899151881) (lf 6862945479326081286160) (lf 4899151881) (lf 4899151881)) (node (lf 11879686313) (lf 8855401035659521736776) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 945832893064839180) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 9002920917566147346454) (lf 16577880275) (lf 16577880275))) (node (node (lf 115459056910483) (lf 7379481339386699038744) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094124083) (lf 135250735710228) (lf 4094124083) (lf 4094124083)) (node (lf 8191327264458147414166) (lf 747675606019375118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067229403) (lf 909818389160411174) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 51129237069837) (lf 6862999529118679597084) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 891789696731021320) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 8707809036785230168078) (lf 8389369941) (lf 8389369941)) (node (lf 3522847) (lf 9076707919149887209540) (lf 3522847) (lf 3522847))) (node (node (lf 100616656707719) (lf 8043618172535514284062) (lf 100616656707719) (lf 100616656707719)) (node (lf 129206509478091) (lf 1098969576328445960) (lf 129206509478091) (lf 129206509478091)) (node (lf 65978214719528) (lf 1044946171204288532) (lf 65978214719528) (lf 65978214719528)) (lf 878288798956634136))) (node (node (node (lf 5167521805) (lf 7896107262643771342864) (lf 5167521805) (lf 5167521805)) (node (lf 11363716799950764785684) (lf 88520215609352) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48933972369477) (lf 9224047653772882788364) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664330421) (lf 7231871359099246788634) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47282624118807) (lf 7527109335172172431384) (lf 47282624118807) (lf 47282624118807)) (node (lf 137451705688218) (lf 1044919782924886042) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384969) (lf 7453160223793056235534) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 8707755006783841157158) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 34636696870935) (lf 7822320292945868685340) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747322053) (lf 1044913185854963720) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 1098960780235292692) (lf 6376087639) (lf 6376087639)) (node (lf 3522881) (lf 8560235114981610897478) (lf 3522881) (lf 3522881))) (node (node (lf 11879653543) (lf 9298140884738121613342) (lf 11879653543) (lf 11879653543)) (node (lf 59929625469003) (lf 1062957271447273480) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846266603) (lf 1126034055449444372) (lf 16846266603) (lf 16846266603)) (lf 1135014319756378152))) (node (node (node (lf 43433863667727) (lf 6198817661073102192664) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 725157614727577612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 9076545758776975998988) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130743) (lf 1125984577425653786) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252200188107210760) (lf 7896161310237346398232) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 115454224252961) (lf 16980091061) (lf 16980091061)) (node (lf 50033349713947) (lf 7231871352502177021966) (lf 50033349713947) (lf 50033349713947)) (node (lf 137455464071358) (lf 945864778902454322) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 105014031999119) (lf 9150566931048665137180) (lf 105014031999119) (lf 105014031999119)) (node (lf 127007486173319) (lf 135247849226248) (lf 127007486173319) (lf 127007486173319)) (node (lf 778333) (lf 891803990382395412) (lf 778333) (lf 778333)) (node (lf 3440993) (lf 9003074072938827055186) (lf 3440993) (lf 3440993))) (node (node (lf 11068532865974057410572) (lf 7896044228741662457902) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1062970472097464516) (lf 1126010965704917000) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307900154029) (lf 7748380190965030502422) (lf 130307900154029) (lf 130307900154029)) (lf 1135019269370642508)))) (node (node (node (node (lf 1170973287853948936) (lf 7600761199080276983824) (lf 1170973287853948936) (lf 1170973287853948936)) (node (lf 104465417232526) (lf 8855355991966666555450) (lf 104465417232526) (lf 104465417232526)) (node (lf 122059683872966) (lf 7453124193896525578252) (lf 122059683872966) (lf 122059683872966)) (node (lf 62129722695729) (lf 9076680872263355498518) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361898505) (lf 7527028270378879615000) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639513) (lf 88521021014036) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 7748524300655548481548) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 9224317877447106904090) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120407194820747) (lf 7379454319987958022172) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564831) (lf 1126027460996972648) (lf 1564831) (lf 1564831)) (node (lf 9224371956933029675210) (lf 9076680867865308987406) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 1108019656671526962) (lf 3424537) (lf 3424537))) (node (node (lf 1409192) (lf 9297942726354516951070) (lf 1409192) (lf 1409192)) (node (lf 128107668906181) (lf 1044919782924828680) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 1044942872669356052) (lf 16577798375) (lf 16577798375)) (lf 3539325))) (node (node (node (lf 40134926016521) (lf 7822194185559232315408) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686377) (lf 9298239990318203011150) (lf 16174686377) (lf 16174686377)) (node (lf 6040485971) (lf 1107962482066096140) (lf 6040485971) (lf 6040485971)) (node (lf 68727597867061) (lf 8707809041183276679190) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3556974613) (lf 7895990173451506008088) (lf 3556974613) (lf 3556974613)) (node (lf 3959840795) (lf 1044923634303172630) (lf 3959840795) (lf 3959840795)) (node (lf 9076798001593970114710) (lf 909805195020632078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 1107976775717503014) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 7896026204447548293148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 1098955282677071880) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 9224416950041839468558) (lf 8389369885) (lf 8389369885)) (node (lf 3522857) (lf 9076743947946906239044) (lf 3522857) (lf 3522857))) (node (node (lf 127005875364007) (lf 7600959365160463040542) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243915) (lf 108856349179912) (lf 129206375243915) (lf 129206375243915)) (node (lf 132506789404841) (lf 1126010965704917012) (lf 132506789404841) (lf 132506789404841)) (lf 900827138058944536))) (node (node (node (lf 112711552835723) (lf 8043708236831480463376) (lf 112711552835723) (lf 112711552835723)) (node (lf 134153036562613) (lf 91262015512584) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135158341) (lf 7305604284502109274124) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513849524) (lf 8707610884998695272474) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782210711) (lf 7600959361861928157208) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107771) (lf 1107974029354909722) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 9224047654872394416142) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 9076743931454231822374) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 52231030431771) (lf 9298059818845317169180) (lf 52231030431771) (lf 52231030431771)) (node (lf 116561924366530) (lf 1125977980355592200) (lf 116561924366530) (lf 116561924366530)) (node (lf 6376054815) (lf 84665750994964) (lf 6376054815) (lf 6376054815)) (node (lf 3490121) (lf 9003074066341757288518) (lf 3490121) (lf 3490121))) (node (node (lf 128105521160359) (lf 7896026211044618059816) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947084) (lf 909835981346619400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 7231817313704694988822) (lf 1941613) (lf 1941613)) (lf 900827140340645946))) (node (node (node (lf 113809185431687) (lf 6715326495137909162008) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802505322663) (lf 725164211797442572) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269854716114) (lf 909804095509250060) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16577781975) (lf 8707745992987516633114) (lf 16577781975) (lf 16577781975))) (node (node (lf 972878685320454294) (lf 9298239960631389061144) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564735) (lf 891820483057057825) (lf 1564735) (lf 1564735)) (node (lf 121510733439179) (lf 9076545759876487626766) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056889) (lf 1126008766681628722) (lf 1056889) (lf 1056889))) (node (node (lf 8191075032088930599054) (lf 6715371534432717832222) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486466154191170060422) (lf 82466727706632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1056857) (lf 1062940778772611092) (lf 1056857) (lf 1056857)) (lf 3539297)) (node (node (lf 12684992653) (lf 8855337970971087274030) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 1108000964973576200) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 9224119716864478986262) (lf 139104127393965) (lf 139104127393965)) (lf 1135024766928781398))))) (node (node (node (node (node (lf 1597575) (lf 7600743184681767469072) (lf 1597575) (lf 1597575)) (node (lf 401455) (lf 8855392017465150701620) (lf 401455) (lf 401455)) (node (lf 6375989323) (lf 1099008059235991560) (lf 6375989323) (lf 6375989323)) (node (lf 1135039063399170220) (lf 1044917583901769750) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 113811198697611) (lf 7822131139562495524888) (lf 113811198697611) (lf 113811198697611)) (node (lf 1107986675685179542) (lf 725164211931660302) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65427317907539) (lf 1107962482066341900) (lf 65427317907539) (lf 65427317907539)) (node (lf 2039929) (lf 7748524308352129875994) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 6862900449926877265948) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 1044942876494856260) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139035) (lf 945833992576712718) (lf 138003542139035) (lf 138003542139035)) (node (lf 3457285) (lf 1126010965704917042) (lf 3457285) (lf 3457285))) (node (node (lf 270367) (lf 8043537107742221467678) (lf 270367) (lf 270367)) (node (lf 57730333745223) (lf 1044917583901540360) (lf 57730333745223) (lf 57730333745223)) (node (lf 1826977) (lf 108856349179924) (lf 1826977) (lf 1826977)) (lf 3375481))) (node (node (node (lf 13355901063) (lf 9297861653864642740240) (lf 13355901063) (lf 13355901063)) (node (lf 3288670225) (lf 9150566947541339553850) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 675616911396077580) (lf 5436465229) (lf 5436465229)) (node (lf 16175169712) (lf 8707754997987748134934) (lf 16175169712) (lf 16175169712))) (node (node (lf 87970662170764) (lf 8855193843688383250456) (lf 87970662170764) (lf 87970662170764)) (node (lf 12416622761) (lf 108862456250388) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 9002920912068589207564) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 9003074042152501477402) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 9297915703657241051164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 466993) (lf 639588113840177160) (lf 466993) (lf 466993)) (node (lf 9224371956382669815962) (lf 8707754993589701623822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 8707755023276515573828) (lf 3391773) (lf 3391773))) (node (node (lf 29689901285415) (lf 7600878300367170224158) (lf 29689901285415) (lf 29689901285415)) (node (lf 127557845983428) (lf 91262820859912) (lf 127557845983428) (lf 127557845983428)) (node (lf 15503777959) (lf 909835981346619412) (lf 15503777959) (lf 15503777959)) (lf 878294295977984016))) (node (node (node (lf 10403045515) (lf 7896026197850478526480) (lf 10403045515) (lf 10403045515)) (node (lf 3892740147) (lf 10805583880) (lf 3892740147) (lf 3892740147)) (node (lf 133605361377491) (lf 7231799293808627335180) (lf 133605361377491) (lf 133605361377491)) (node (lf 65978550091828) (lf 9076843001849941131286) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 1237015) (lf 7379508360984463310872) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 882790193923629082) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 1107963581577723918) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 8707745999584586399782) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730829) (lf 7822257242551085383708) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 693632409685573640) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 82466727706644) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 9224434994127162933316) (lf 3359031) (lf 3359031))) (node (node (lf 1035927981128999046) (lf 7896134291938117009438) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8634004080183119200394) (lf 134148203626504) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 1126015363751493652) (lf 132506789159081) (lf 132506789159081)) (lf 981891931620196380))) (node (node (node (lf 918828891648401546) (lf 5829873772398985314328) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65425170161715) (lf 108862456250376) (lf 65425170161715) (lf 65425170161715)) (node (lf 102762974726246480931749908) (lf 9224065668171392303116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8054038582) (lf 891797393312727066) (lf 8054038582) (lf 8054038582))) (node (node (lf 7896026205551489900678) (lf 9298059816646293913624) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107757) (lf 891803990382395425) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 7748326143371455447054) (lf 1794139) (lf 1794139)) (node (lf 1139548160517701820) (lf 945863679390810162) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86441664369572614550798350) (lf 8855364982673246896156) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5772001351) (lf 107756703088648) (lf 5772001351) (lf 5772001351)) (node (lf 14967070879) (lf 1044919782924828692) (lf 14967070879) (lf 14967070879)) (node (lf 3424597) (lf 9002956974950468698186) (lf 3424597) (lf 3424597))) (node (node (lf 376876) (lf 7822320299542938452008) (lf 376876) (lf 376876)) (node (lf 130306960629963) (lf 1107994367903711240) (lf 130306960629963) (lf 130306960629963)) (node (lf 68177238007884) (lf 9002704744784033169430) (lf 68177238007884) (lf 68177238007884)) (lf 1135014320964337722)))) (node (node (node (node (lf 106662426919046) (lf 5829873768000938803216) (lf 106662426919046) (lf 106662426919046)) (node (lf 385039) (lf 7896134305132256542774) (lf 385039) (lf 385039)) (node (lf 5302181903) (lf 1126034055449444360) (lf 5302181903) (lf 5302181903)) (node (lf 7516831790) (lf 1125982378402398230) (lf 7516831790) (lf 7516831790))) (node (node (lf 7600842263877932630150) (lf 9150296712871999160344) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655849) (lf 882794047180668942) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907479) (lf 7748515293456293724172) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445950812216) (lf 9076689881661633511450) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 49481915809819) (lf 7822131141761518780444) (lf 49481915809819) (lf 49481915809819)) (node (lf 12819325087) (lf 909835987185123398) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 1125977980355887118) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375377) (lf 1126015363751493682) (lf 3375377) (lf 3375377))) (node (node (lf 1319071) (lf 9297933719155262193694) (lf 1319071) (lf 1319071)) (node (lf 57730333745161) (lf 1125982378402168840) (lf 57730333745161) (lf 57730333745161)) (node (lf 122060556402848) (lf 129749620244500) (lf 122060556402848) (lf 122060556402848)) (lf 3506553))) (node (node (node (lf 2751602697) (lf 8855148803294062952464) (lf 2751602697) (lf 2751602697)) (node (lf 11879702697) (lf 7896161336625625464904) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 882782497342128140) (lf 5436448785) (lf 5436448785)) (node (lf 16846332147) (lf 7748542320551616135190) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403111059) (lf 6641611576436974796824) (lf 10403111059) (lf 10403111059)) (node (lf 16711622825) (lf 127554154201108) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 9224416948942327840780) (lf 122609976533143) (lf 122609976533143)) (node (lf 8255127610) (lf 9224480007033692536858) (lf 8255127610) (lf 8255127610))) (node (node (lf 33537051025429) (lf 9297933718055750565916) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564861) (lf 747674506507681800) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 9076707889463073259534) (lf 8389369947) (lf 8389369947)) (node (lf 3522845) (lf 8560199085085080240196) (lf 3522845) (lf 3522845))) (node (node (lf 100617059377319) (lf 7600896314765679738910) (lf 100617059377319) (lf 100617059377319)) (node (lf 6040420427) (lf 945847186716147720) (lf 6040420427) (lf 6040420427)) (node (lf 66528037642281) (lf 1107994367903711252) (lf 66528037642281) (lf 66528037642281)) (lf 963877532305375248))) (node (node (node (lf 1155085) (lf 8043618164838932889616) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 134151224172660) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206032956583854226) (lf 8559964867118130970636) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 9076897045045469675542) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447049751) (lf 7600878297068635340824) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 909815645750247450) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 675618012786769934) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419804) (lf 7453376409769309945894) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990895282853224588) (lf 9150422815860589019164) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 5704851525) (lf 891790796242665480) (lf 5704851525) (lf 5704851525)) (node (lf 14832738461) (lf 945838390622994452) (lf 14832738461) (lf 14832738461)) (node (lf 3440961) (lf 8707773038774536716358) (lf 3440961) (lf 3440961))) (node (node (lf 57728185999369) (lf 8043744273325080887326) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162635) (lf 909834881834975240) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080992019110232232) (lf 1099008059235991572) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 963877533244899358))) (node (node (node (lf 25840603766799) (lf 7600761203478323494936) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161687) (lf 134151224066056) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510330785989) (lf 7453232280287582666764) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775538359) (lf 1062934181702942746) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 48929945346057) (lf 8043708241229526974488) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107357) (lf 107756703334433) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 9076491716680959082510) (lf 52232909840411) (lf 52232909840411)) (node (lf 16846151871) (lf 1107993268392067122) (lf 16846151871) (lf 16846151871))) (node (node (lf 105014032031887) (lf 8043744272225569259548) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023060679) (lf 127550328307720) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827023) (lf 1125984577425457172) (lf 1827023) (lf 1827023)) (node (lf 3539291) (lf 9224471026222716846154) (lf 3539291) (lf 3539291))) (node (node (lf 7315267629) (lf 7527109346167288709164) (lf 7315267629) (lf 7315267629)) (node (lf 121509793800333) (lf 1062960569982205960) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 7231871356900223533078) (lf 132507057873101) (lf 132507057873101)) (lf 1135017070347386952)))) (node (node (node (node (lf 172045) (lf 6862891436130552741904) (lf 172045) (lf 172045)) (node (lf 855780697969049742) (lf 8043681238323460374586) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813078204559) (lf 639588116256112652) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194641) (lf 8560172038198548529174) (lf 7584194641) (lf 7584194641))) (node (node (lf 1187857) (lf 6715371531134182948888) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 1062938032275816462) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 9076680866765797359628) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554745) (lf 8707809043382299934746) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 120407060603019) (lf 9150296715071022415900) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564855) (lf 1044946175029739594) (lf 1564855) (lf 1564855)) (node (lf 120410684874907) (lf 8560172033800502018062) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522833) (lf 1099008059235991602) (lf 3522833) (lf 3522833))) (node (node (lf 12148121769) (lf 7600842271570151194654) (lf 12148121769) (lf 12148121769)) (node (lf 119310502125765) (lf 891797393312530440) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 891820483057057812) (lf 1990891) (lf 1990891)) (lf 3441021))) (node (node (node (lf 4899282953) (lf 6641602564839673528336) (lf 4899282953) (lf 4899282953)) (node (lf 11879686289) (lf 9298239987019668127816) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1044912086343385100) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 9076707893861119770646) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946361877) (lf 7527055291976643887128) (lf 1946361877) (lf 1946361877)) (node (lf 33539064487963) (lf 725164212468531222) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061571222) (lf 78068681179150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067163867) (lf 945847186716246054) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 85835946946058649289785356) (lf 7822230220953321111580) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548473) (lf 909804095508938760) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 9076743918260092289038) (lf 6241820701) (lf 6241820701)) (node (lf 3424553) (lf 9224281871739832057924) (lf 3424553) (lf 3424553))) (node (node (lf 127005875314855) (lf 8855274911780210950174) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813212455051) (lf 1107976775717404680) (lf 113813212455051) (lf 113813212455051)) (node (lf 61579698176040) (lf 1062960569982205972) (lf 61579698176040) (lf 61579698176040)) (lf 878294296514854936))) (node (node (node (lf 24740957921293) (lf 8855337954478412857360) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716799950966136852) (lf 10804690952) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 48933972369429) (lf 6125012663782550487052) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863572) (lf 7305658335394219212826) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 100615985488019) (lf 7600896311467144855576) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124085) (lf 1044923634571608090) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 7748308128972945932302) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 9224263840848648126502) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52228882915351) (lf 7896107269240841109532) (lf 52228882915351) (lf 52228882915351)) (node (lf 954875284611965122) (lf 1062927584632881160) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376087631) (lf 1107967979624251412) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 8707809067571555745862) (lf 3547567) (lf 3547567))) (node (node (lf 12416524455) (lf 7379481348182792060968) (lf 12416524455) (lf 12416524455)) (node (lf 59928551710733) (lf 1098986069003108360) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 1126035154961088532) (lf 15906726091) (lf 15906726091)) (lf 900827139535339566))) (node (node (node (lf 42884040622095) (lf 6346391613663047041048) (lf 42884040622095) (lf 42884040622095)) (node (lf 101717107859607) (lf 88520081440780) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 9224119711366920847372) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775440055) (lf 7305793443383040573466) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 84628054252200188107194376) (lf 8855392002071987912728) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 115457378631730) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 7305658328797149446158) (lf 67626072694811) (lf 67626072694811)) (node (lf 16779034814) (lf 1044943972181000242) (lf 16779034814) (lf 16779034814))) (node (node (lf 122606218043535) (lf 9298140883638609985564) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486466157489772093634) (lf 137447140917256) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 761945) (lf 909818389160312852) (lf 761945) (lf 761945)) (node (lf 3473761) (lf 9076861049233799479378) (lf 3473761) (lf 3473761))) (node (node (lf 11879686285) (lf 8043618181331607306286) (lf 11879686285) (lf 11879686285)) (node (lf 990904631520952460) (lf 1044950569250865160) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091597) (lf 8560036930209727168534) (lf 139104396091597) (lf 139104396091597)) (lf 963883583041880142)))) (node (node (node (node (lf 10134610055) (lf 7822122127965194256400) (lf 10134610055) (lf 10134610055)) (node (lf 855780697969049742) (lf 9298077849736501100602) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999912930287337614) (lf 7748272099076415275020) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279994892218925104) (lf 9224254824853300346902) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849072140) (lf 7600815246673852039192) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 84671052595220) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 8560181039900245147660) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521933528) (lf 8707908122574102265882) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6862900449933387776138) (lf 7600815248872875294748) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516157) (lf 1099008062255956076) (lf 516157) (lf 516157)) (node (lf 8191345281055680184474) (lf 9224254820455253835790) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3473689) (lf 1126034055449444402) (lf 3473689) (lf 3473689))) (node (node (lf 1474728) (lf 6862999530218191224862) (lf 1474728) (lf 1474728)) (node (lf 1044953874296258756) (lf 1062934181702746120) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257863) (lf 1062957271447273492) (lf 15638257863) (lf 15638257863)) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 8043555114444149587984) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686353) (lf 8855401042256591503444) (lf 16174686353) (lf 16174686353)) (node (lf 6040502355) (lf 1125976880844013580) (lf 6040502355) (lf 6040502355)) (node (lf 66528305913909) (lf 9002956946363166375958) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 8043564126041450856472) (lf 46732801155093) (lf 46732801155093)) (node (lf 8254873651) (lf 1062938032812687382) (lf 8254873651) (lf 8254873651)) (node (lf 1777753) (lf 945833992576466958) (lf 1777753) (lf 1777753)) (node (lf 16846119099) (lf 1125991174495420454) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 8043600157037493141532) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 1107962482066030600) (lf 1515681) (lf 1515681)) (node (lf 14832853205) (lf 9076861011850404134926) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 8707908145663846449220) (lf 3457325) (lf 3457325))) (node (node (lf 127005338427527) (lf 7822320294045380313118) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314800843) (lf 111055640870920) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835915977) (lf 1044950569250865172) (lf 136904835915977) (lf 136904835915977)) (lf 1135014318682636312))) (node (node (node (lf 112711552868493) (lf 9150512881256066826256) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 10804936712) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 7748326142271943819276) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982617780) (lf 9002758790178584969242) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 6715326495144419672198) (lf 7822320290746845429784) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074925) (lf 1125988427864424474) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 6125012664882062114830) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180221) (lf 8707908129171172032550) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 34636696838159) (lf 7822338307344378200092) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630279) (lf 82464848642056) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 882790193923571732) (lf 6375989279) (lf 6375989279)) (node (lf 3457357) (lf 9076861042636729712710) (lf 3457357) (lf 3457357))) (node (node (lf 15637815465) (lf 7379535391378320605224) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114897932) (lf 945864778902454280) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 7305604289999667413014) (lf 68727060930637) (lf 68727060930637)) (lf 918841538850160698))) (node (node (node (lf 113810124972175) (lf 6862900447727854010392) (lf 113810124972175) (lf 113810124972175)) (node (lf 135801968320663) (lf 1098966829160628236) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854716100) (lf 945832893065084940) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16577781943) (lf 9002893898167406329882) (lf 16577781943) (lf 16577781943))) (node (node (lf 118759605141657) (lf 6198817663272125448220) (lf 118759605141657) (lf 118759605141657)) (node (lf 4228341815) (lf 891820489163980868) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 9224119712466432475150) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056881) (lf 945866977925742642) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843104918) (lf 6862945487022662680606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466157489704943750) (lf 882787994900283400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1056849) (lf 1098969576328445972) (lf 1056849) (lf 1056849)) (lf 3457393)) (node (node (lf 15906349229) (lf 7896134300734210031662) (lf 15906349229) (lf 15906349229)) (node (lf 5436465227) (lf 1126015363751493640) (lf 5436465227) (lf 5436465227)) (node (lf 1135039063399416012) (lf 882787994900512790) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 5756068777307456864272))))) (node (node (node (node (node (lf 1204363) (lf 7895891089861657165840) (lf 1204363) (lf 1204363)) (node (lf 3154436111) (lf 9150539922645040398388) (lf 3154436111) (lf 3154436111)) (node (lf 5302214671) (lf 1108015258624950280) (lf 5302214671) (lf 5302214671)) (node (lf 7583948847) (lf 1062931982679687190) (lf 7583948847) (lf 7583948847))) (node (node (lf 113811198828687) (lf 7895918115857467949080) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974220062870) (lf 693632416597884942) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426781003847) (lf 1125976880844259340) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 8560181047596826542106) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738740763) (lf 7379409283991684235292) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 1062957275004371012) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 1044913185855258638) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 1044950569250865202) (lf 3482023) (lf 3482023))) (node (node (lf 270365) (lf 6862963501421172195358) (lf 270365) (lf 270365)) (node (lf 57729259986953) (lf 1062931982679457800) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 111055640870932) (lf 1810649) (lf 1810649)) (lf 3408249))) (node (node (node (lf 13356032135) (lf 6862900443329807499280) (lf 13356032135) (lf 13356032135)) (node (lf 7583703081) (lf 9298140900131284402234) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 693631310173995020) (lf 5436465225) (lf 5436465225)) (node (lf 16175136944) (lf 9002902903167637831702) (lf 16175136944) (lf 16175136944))) (node (node (lf 792721505079378060) (lf 9150341748868272947224) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12416622745) (lf 111061479538708) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 9076707888363561631756) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727731871803) (lf 9076861018447473901594) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8043618172539877081226) (lf 6862963500321660567580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1056825) (lf 76967156219912) (lf 1056825) (lf 1056825)) (node (lf 1810525) (lf 9224263827654508593166) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 9076689904751377694788) (lf 3440925) (lf 3440925))) (node (node (lf 3087335463) (lf 8043600158137004769310) (lf 3087335463) (lf 3087335463)) (node (lf 1663051) (lf 882796790993436680) (lf 1663051) (lf 1663051)) (node (lf 1108013067185733798) (lf 945864778902454292) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 878301992559493136))) (node (node (node (lf 13624270987) (lf 7379535378184181071888) (lf 13624270987) (lf 13624270987)) (node (lf 3892756531) (lf 88520082333708) (lf 3892756531) (lf 3892756531)) (node (lf 8929206034056162730178) (lf 7305586270103599759372) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68177573347380) (lf 9003074039953478221846) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 30238650343447) (lf 7600869289869380583448) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001528610971) (lf 882794047985975322) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 1125977980355641358) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084845) (lf 9002893904764476096550) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 846764701413228684) (lf 7896044218846057807900) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1663171) (lf 747675606019325960) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 882787994900283412) (lf 16980353237) (lf 16980353237)) (node (lf 3391803) (lf 9076897070334237114436) (lf 3391803) (lf 3391803))) (node (node (lf 1035927981531652230) (lf 8043708244528061857822) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058123378647646346) (lf 135247849472008) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835670185) (lf 1062977062656868372) (lf 136904835670185) (lf 136904835670185)) (lf 1135014318951071772))) (node (node (node (lf 918828892453707914) (lf 6420169582758764707864) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 30239992635415) (lf 111061479538696) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 747674507313201164) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 65978684325942) (lf 909811792090644506) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 7896026205551422750854) (lf 8043699234030272217112) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107741) (lf 891803994342080550) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278219) (lf 8559982882616152113166) (lf 51133398278219) (lf 51133398278219)) (node (lf 1139544861982818492) (lf 1044942872669356082) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 86441664369572614550765582) (lf 8043735265026314502172) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 118211393167559) (lf 108856348934152) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038159) (lf 1062934181702746132) (lf 14967038159) (lf 14967038159)) (node (lf 3539287) (lf 9076743951245441122378) (lf 3539287) (lf 3539287))) (node (node (lf 475180) (lf 7896107275837910876200) (lf 475180) (lf 475180)) (node (lf 121509793849485) (lf 1126008766681628680) (lf 121509793849485) (lf 121509793849485)) (node (lf 68177238007852) (lf 9076491721079005593622) (lf 68177238007852) (lf 68177238007852)) (lf 927851487487967304)))) (node (node (node (node (lf 106505) (lf 6198808649475800924176) (lf 106505) (lf 106505)) (node (lf 3154436111) (lf 9298276005921082507318) (lf 3154436111) (lf 3154436111)) (node (lf 6375989263) (lf 1126035154961088520) (lf 6375989263) (lf 6375989263)) (node (lf 639022) (lf 7305793441184017317910) (lf 639022) (lf 639022))) (node (node (lf 7600842271574581174410) (lf 9297870665461944008728) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825655833) (lf 891801246435426318) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 8560172032700990390284) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445145505848) (lf 9224263834251578359834) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102814874558611) (lf 7895918118056491204636) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564859) (lf 1044943976006484038) (lf 1564859) (lf 1564859)) (node (lf 122610245001371) (lf 7305793436785970806798) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440913) (lf 1062977062656868402) (lf 3440913) (lf 3440913))) (node (node (lf 1319069) (lf 6715398556030482104350) (lf 1319069) (lf 1319069)) (node (lf 99135164195684672269221896) (lf 747682203089190920) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925351) (lf 134148203626516) (lf 1925351) (lf 1925351)) (lf 3539321))) (node (node (node (lf 4899086345) (lf 9297870661063897497616) (lf 4899086345) (lf 4899086345)) (node (lf 11879702673) (lf 8855392028460266979400) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 891789696731086860) (lf 7583965257) (lf 7583965257)) (node (lf 16443662547) (lf 8560199059796312801302) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 6715398552731947221016) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 129753177489428) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 675618010907705358) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 882796790993535014) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237069845) (lf 6862972507520915324956) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 76969169485832) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 9224281842053018107918) (lf 6241869853) (lf 6241869853)) (node (lf 3359007) (lf 8707773037675025088580) (lf 3359007) (lf 3359007))) (node (node (lf 96218610196615) (lf 7822257243650597011486) (lf 96218610196615) (lf 96218610196615)) (node (lf 6040436811) (lf 1044926379994693640) (lf 6040436811) (lf 6040436811)) (node (lf 62129453998121) (lf 1126008766681628692) (lf 62129453998121) (lf 62129453998121)) (lf 981891930814890000))) (node (node (node (lf 1946296333) (lf 7600959357463881646096) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412501) (lf 137449759055994) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929206034056095482002) (lf 8707538819708075819020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028021) (lf 9224470997635414523926) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29688827412503) (lf 7896026202248525037592) (lf 29688827412503) (lf 29688827412503)) (node (lf 1126004373065261210) (lf 945840589646340122) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 7231799294908138962958) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 7748524314949199642662) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1302559) (lf 9297996768450533867548) (lf 1302559) (lf 1302559)) (node (lf 5704884293) (lf 909805195020582920) (lf 5704884293) (lf 5704884293)) (node (lf 16980353181) (lf 1044917583901540372) (lf 16980353181) (lf 16980353181)) (node (lf 3473729) (lf 9002920943954426413126) (lf 3473729) (lf 3473729))) (node (node (lf 10920724719606218145800) (lf 8855419026968287068190) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59928551710789) (lf 945863679390810120) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129196200) (lf 1108015258624950292) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 981891931754414110))) (node (node (node (lf 43432789811215) (lf 7822122132363240767512) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 137449758998536) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206611) (lf 7748380185467472363532) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130791) (lf 1098962979258777626) (lf 16712130791) (lf 16712130791))) (node (node (lf 84626873552489231146975240) (lf 8855364980474223640600) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685058221) (lf 108856349179937) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195803) (lf 9224065669270903930894) (lf 67626341195803) (lf 67626341195803)) (node (lf 16577716415) (lf 1126007667169984562) (lf 16577716415) (lf 16577716415))) (node (node (lf 122606218076303) (lf 8855401011470265925660) (lf 122606218076303) (lf 122606218076303)) (node (lf 118210990497927) (lf 129749619998728) (lf 118210990497927) (lf 118210990497927)) (node (lf 14966972575) (lf 91262820859924) (lf 14966972575) (lf 14966972575)) (node (lf 3375457) (lf 9003056058540317540434) (lf 3375457) (lf 3375457))) (node (node (lf 7315365933) (lf 8043618180232095678508) (lf 7315365933) (lf 7315365933)) (node (lf 130305886822541) (lf 1098989367538040840) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 7305658333195195957270) (lf 132507057873069) (lf 132507057873069)) (lf 954875284275494988)))) (node (node (node (node (lf 565261) (lf 7379400270195359711248) (lf 565261) (lf 565261)) (node (lf 104465417232550) (lf 9150485882748046737466) (lf 104465417232550) (lf 104465417232550)) (node (lf 122609439694991) (lf 7231763265011608305676) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194609) (lf 8707745990788493377558) (lf 7584194609) (lf 7584194609))) (node (node (lf 9346855575561) (lf 6862945483724127797272) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 1098966829294845966) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 9224254819355742208012) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456473) (lf 9002956948562189631514) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073885339) (lf 9297870667660967264284) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 1098989370558283850) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855771) (lf 8707745986390446866446) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375385) (lf 1108015258624950322) (lf 3375385) (lf 3375385))) (node (node (lf 12081004712) (lf 8043564129339985739806) (lf 12081004712) (lf 12081004712)) (node (lf 128106595147973) (lf 909811792090447880) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 909834881834975252) (lf 1925315) (lf 1925315)) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 6862963493724590800912) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686381) (lf 9298113888429124780108) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 1062926485121302540) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 9224281846451064619030) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 7600842268271616311320) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341811) (lf 909815645481811990) (lf 4228341811) (lf 4228341811)) (node (lf 9076770979996205891734) (lf 882783596853755918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067032763) (lf 1044926379994791974) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127537679366701088780) (lf 8043591149838238384156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548465) (lf 945832893064773640) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 9224317870850037137422) (lf 8389369933) (lf 8389369933)) (node (lf 3457321) (lf 8560235113882099269700) (lf 3457321) (lf 3457321))) (node (node (lf 127004935774343) (lf 9150422816960100646942) (lf 127004935774343) (lf 127004935774343)) (node (lf 129207314784459) (lf 1125991174495322120) (lf 129207314784459) (lf 129207314784459)) (node (lf 65977744687144) (lf 1098989367538040852) (lf 65977744687144) (lf 65977744687144)) (lf 878297595049787416))) (node (node (node (lf 42333143965709) (lf 8043699229632225706000) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443187381) (lf 88520752545800) (lf 16443187381) (lf 16443187381)) (node (lf 51132995625029) (lf 693631311784656908) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863540) (lf 7748380193164053757978) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118209782145171) (lf 7822257240352062128152) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 1062938033081122842) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 8559964868217642598414) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245805) (lf 9076707902657212792870) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 34636696870927) (lf 8043681221830785957916) (lf 34636696870927) (lf 34636696870927)) (node (lf 112163609419970) (lf 1098956382188716040) (lf 112163609419970) (lf 112163609419970)) (node (lf 6376087583) (lf 1125982378402168852) (lf 6376087583) (lf 6376087583)) (node (lf 3424585) (lf 9003056051943247773766) (lf 3424585) (lf 3424585))) (node (node (lf 15637749927) (lf 7379508369780556333096) (lf 15637749927) (lf 15637749927)) (node (lf 59928551661581) (lf 1107993268392067080) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250187) (lf 6125012669280108625942) (lf 16846250187) (lf 16846250187)) (lf 1135014320159031342))) (node (node (node (lf 42884040736783) (lf 6420178589958019465240) (lf 42884040736783) (lf 42884040736783)) (node (lf 135802102669479) (lf 76974471151628) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 882782497342373900) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775308983) (lf 7748515301152875118618) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 101165808427158) (lf 9298113859841822457880) (lf 101165808427158) (lf 101165808427158)) (node (lf 16980091053) (lf 127550328553505) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 7453232281387094294542) (lf 67626072629275) (lf 67626072629275)) (node (lf 16510599358) (lf 1062958370958917682) (lf 16510599358) (lf 16510599358))) (node (node (lf 122608365592727) (lf 9298239962830412316700) (lf 122608365592727) (lf 122608365592727)) (node (lf 7896134315035445444742) (lf 693636807732150280) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 761937) (lf 945847186716147732) (lf 761937) (lf 761937)) (node (lf 3490145) (lf 9076897078030818508882) (lf 3490145) (lf 3490145))) (node (node (lf 15906250925) (lf 7600959373956556062766) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472097464460) (lf 1062964968028782600) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091565) (lf 8707610882799672016918) (lf 139104396091565) (lf 139104396091565)) (lf 963886881576763476)))) (node (node (node (node (lf 11208351879) (lf 7895909104260166680592) (lf 11208351879) (lf 11208351879)) (node (lf 104465350049934) (lf 8043708259921224646714) (lf 104465350049934) (lf 104465350049934)) (node (lf 113813011087502) (lf 8559928838321111941132) (lf 113813011087502) (lf 113813011087502)) (node (lf 132507057856689) (lf 7453376400973216923670) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 82209907429036952849072136) (lf 7822176175558769311768) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 10804936724) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 8707754992490189996044) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521802424) (lf 9003056027753991962650) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8043492070650799079562) (lf 7822176177757792567324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516145) (lf 1108015261510713452) (lf 516145) (lf 516145)) (node (lf 9224371956933029675162) (lf 7453376396575170412558) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490073) (lf 7453376426261984362564) (lf 3490073) (lf 3490073))) (node (node (lf 1474732) (lf 7822230222052832739358) (lf 1474732) (lf 1474732)) (node (lf 118760746303684) (lf 1098962979258581000) (lf 118760746303684) (lf 118760746303684)) (node (lf 15638257831) (lf 1098986069003108372) (lf 15638257831) (lf 15638257831)) (lf 878285499884830736))) (node (node (node (lf 9597722763) (lf 9297933711458680799248) (lf 9597722763) (lf 9597722763)) (node (lf 32439284441139) (lf 9298239993616737894484) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 5682272791614206427148) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 9076743922658138800150) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704491029) (lf 8855220865286147522584) (lf 5704491029) (lf 5704491029)) (node (lf 67623924949019) (lf 1098966829831716886) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 1044913185855012878) (lf 5973401685) (lf 5973401685)) (node (lf 138005018534075) (lf 7305793449980110340134) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 103914386186381) (lf 7379535384781250838556) (lf 103914386186381) (lf 103914386186381)) (node (lf 1450145) (lf 1125976880843948040) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 9224480000436622770190) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 9003056050843736145988) (lf 3506477) (lf 3506477))) (node (node (lf 819750800968704134) (lf 8043681222930297585694) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120410416439435) (lf 115454224252936) (lf 120410416439435) (lf 120410416439435)) (node (lf 128108608430249) (lf 1062964968028782612) (lf 128108608430249) (lf 128108608430249)) (lf 878288799225069596))) (node (node (node (lf 112711552966797) (lf 8855391997673941401616) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796967) (lf 107756703195144) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158293) (lf 8559982881516640485388) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 9076545766473557393434) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 7896107267041817853976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 882796790993436705) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 693632411296284686) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527037) (lf 9076861025044543668262) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52228882882575) (lf 8043699236229295472668) (lf 52228882882575) (lf 52228882882575)) (node (lf 47284235075655) (lf 84664140333064) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967070935) (lf 891797393312530452) (lf 14967070935) (lf 14967070935)) (node (lf 3490125) (lf 9224434995226674561094) (lf 3490125) (lf 3490125))) (node (node (lf 15637881001) (lf 7600896320263237877800) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849541) (lf 1044943972181000200) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 7748326147769501958166) (lf 68727060930605) (lf 68727060930605)) (lf 927848738104918074))) (node (node (node (lf 113811198713999) (lf 7379409281792660979736) (lf 113811198713999) (lf 113811198713999)) (node (lf 855785096552431766) (lf 88520215658510) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1761367) (lf 1044912086343630860) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 9076680874462378754074) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 6346391615862070296604) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 891820487016497220) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 882783596854001678) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391749) (lf 1044946171204288562) (lf 3391749) (lf 3391749))) (node (node (lf 8191210140627843104910) (lf 7379454321087469649950) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 891795194289242120) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 1107976775717404692) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3482023)) (node (node (lf 15906218125) (lf 9298239972726016966702) (lf 15906218125) (lf 15906218125)) (node (lf 5436465223) (lf 1062977062656868360) (lf 5436465223) (lf 5436465223)) (node (lf 1135039063399415980) (lf 891795194289471510) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 6198790635077291409424))))))
set_option maxRecDepth 524288 in
private def p31722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1040304787915201c44554777857a091a3b2c70b0ef51d060d6827e8e07232c462823f11a1149e3818788826f04dc246c57f0e4a1e4c3b844378a5210da129cfd5026905e6062802f005600b404c818b00d6004407f815104a605e41978fcd1f9221cc152829f055a21e443d888d0df608fc08444638a4e150c2a48889110a10de2a9843684db0d4c032423f85fa08fa12ac6fb04aa1d04380874b0f0e0cac136868c82f3094c0a880ff005e00ac01680990136004c0078fdf02f22194439887f031e3fac196833108c605242a4854d0a9e2214440888f032a21d417285311fe2222c2e286290bb61232232c18f0a9a017c0a544639fd60cb40a8802b001e004c008809b01fe094c7ef817910ca063c43c81490a4e150c2a4854d0a9e22244428881111e3fcc37c863f02121a9c36887950f2e1c0c38387650eba119427983d8886f12fc21b857f08c61d8e3b887930ec51c2638487770afd3fce0a8825305aa04227f5c1510056003c009809b013200b407f82531fbe05e4432818f10e63fac17881490a9a153c0ca8881111e21d43afc2e50ebd3fc629885e109193fbe1b580289fd7003c009809b013200b401580ff02a2094c7ef817910e6219443c8feb1fdb0bd40cf4feb831e05241a0854d0a9e08cc440888f10ea0b843af4fe9897a134c26f84d9110e223444282950c7a14cc167475f8a6e178c246c1f307ba1cfc3bc875e84a30ec428e4179805603fc1298fdf018a01ac0c6817902f60c5c19685810ade0524476423f85aa0a2c11f832b091a09427f3c8af00e223327dac343001a3ea40f0802707453ea60eb8343072e3ed24bcc8ad00e2231a476c86700e221b239ec255065612363a087930e950b3e37d84670ec61c043b887870afe1234346425382a203fc062802b005a02640c5806b0022003c12986a50e7a0a2419783351f9a23b443982a5053e21e443d8579059e1d0a476c335065e0aac4bc82cf12f91cf612986a502a203fc062802b11da3f7c39e8fa89fcb137c350473d9fca067c174873c9fcb0bac39e4fa985820b4443e473d858221f2129cfa902a203fc062802f005600b40358011001e094c39e832f1f9a3f2443981d518513f2619e80c51f913f3e2e986028e7b00ac06288ed001e0044016802f04a63ea439e8fe51856054406282bb1f9d3f9619980f7818a03da39ec15100d61cf27f1c5c70d451cf60628fdf10e61cf40cf8c2b14ea30a40e9834105d20aec43e4fe18ba6180239ec0ff18560aec39e4fdf818a3f6a2bcc2df0af13f762eb83f29faf171c32a4fd38c6216627e4c2ab11cd23b607f806b031a05e407f8fc9020a23b24bcc2d905120a9c15582a112f225ec2bcc23f05fa15e41284fc58b3e1662550c2ef04660d0239ecfcd1f8a0bac55042539f52054407f80c5005e00ac016809900d60044009800f04a61cf419783351f9a0b243a18fd703aa065c15388728e7b04a404a806902a203fc062818b00d63f6c39e832d06623f4c16c81051fae23b4439887f03ae067c12d8fdd0576360a7eec63707de0d4c3148885111614d437e813d0e4e1cac38187090eca1e6423386d1098e223c327888c9fa703147ed815101fe3f247e7c87d061608347de473d9fb603fc7e68fcf05b23f5c43a887303ae074c7e9819f05e6223c29d813d0e521c1c39e81f30bb6177c314888a9fb7064407b4fcf9f9a3f3c19c80f710fa0ba40cf48ed866601ac0bd83170b0615942b78fb9117a01c44764fcd831a05e27e5c5d30b313f26199806b02f60c3418b85830ade3ee47e3c8d500e222c27e2c2c91f9a05e4550c87d01f626a2129cfa902a203fc062802f005600b4035801103f6094c197833d059205e43a18fd703aa21cc473c97f11a7138407c474392fa0aac43e425383ea07ec0a880ff018a00ac016806b04a606547e48fcb01ee21cc0bd830d0aca225c08288a284a700447e281f503f63ea4094815101fe03140158099031602540358013001e234c16c81051fa60bec19980f71fae3e2c031800911ce14e409e87250e4e1c04381874b0e860aec6c18aa106b60d5c19584d9063621e41458253052a21ec31b888d04f61a7a473c8811f8e239a7ecc40306c13f5e15d8d6e9fa70aec54f834091a707ec07f802b00d63f3c19980f71fa6234c187887c9fab1cac19587090ea1234e199817b061a15942b788d311b20ea446a4fd387963f4620383aa9f9f0b247e6817901ee21f27e6c18d032221f27e5c3411f9306340c888729f8f15940bd4fc58252054404a801100263f147e4804300c60f8c7e38d829f93361c7e3c2bb02193f160828fc09f870c241644fc183d6079a7dfc345004e00327dec99301f621da7ddc5a50b3103ee0c884e101f53ee60c880fa9f6f0d0c2cc4fb5805200327d9c00f002230aa1bac34506e93ec63c987249f5f0cac3be877f0e9d3eb637c86fd0bcd3eae10381e49f5300b47d3c207034d15e63a087430e021c0c3a58727065615e409e4fa587f60eba7d1c4a7004a039a7d0c37f06c13e7e24383649f3b116c21d4f9b868e0f8c1ad4f9988fe10f27cbc3970b913e5615d8f8e9f270aec1234f91841e06aa120c26704813e3e13482469f1b093c1224f8b87960eb27c4c03f1f093e1e20083ae9f0b00840064f83803a00327c0c03f00193dfe2cb85951efb129c2274f7b88020d927bcc20903d1) (ReplayFast.packedGroup 6 0xa9414f82ab055a094c0ea821484a7062c457825300da0c0c4328879026e2232129c87710ce22b4460815f82ba04de16f86fb04a5048e038806f10ed03ee4548179018a00bc015802d0136062c008800f024603ec44c897f12363ee40af84bd09ba138c4f289eb0a6a1bec09b40fb824622a40bc80c5005600b404a806b0022004c00780fb10e601b40378891113a235454e8c2d14ea06740cd88bf05de08ac090830b06812a7600880c501f621cc44e88d50082018c54e833306160c4409088950ac214fc066858d09a6228254ec7890456086a476c62d0b31235654d819d033608ac177870386320d02145c22b0401068e1a9839e824722a4017802b00d63f7c091887f00da22cc18c8fc6826b08540d6870282470a2c7ef88a90056025403580110026003c09a81230666235461681a3117e048418588ed0002000c08f41a3826a003c008809511520a2c09188d51fbe0314017802b04820c2c09081a3023a012461884e5118f101c1d741a38022004c0078c2d068622ac015802f018a22a41208203066600b400180b1185630cc0d18c2903ae06c446384d3072a30bc244840d11d526ee2728451087523560ca8788919b15842c64123826a0a2c7ef88a9018a00bc01580950022003c09181950f1229d412088cd045a0d02466c02b005e03144548fdf024609041018135001e004404a828b032a1e240098c2d005a0ba40908c2b034630a40d781b103ae233428b8c3d057a21f403788d4919b0d0c4558a751866231c2698395185e1224443806f11d5231e2c683a30abe0df2311c4d908f509063118700824704d4124828b1152025403580110026003c091833f04661e2461681d3117e30a409082b1048230aa091c1950f1230b453a834105d222fc090c123000e048245fc3430ac222ac7f5858d076213641ad457986a615141fa413585163f7c454802b0132062c04a806b0022004c0078135000e002c45f88c706660c2c18881231f7a01bc2bc85611542018c616835b115626ea463c8bf033e01ac54e457990da231c46a857911993ef6432887b10fa15e443c4a9d8466086a45fc00f0026004404a8fdf051604d40cf800b000e000c45480c5005e00ac03586230e0222fc1998fbd185a23b454e4fbd80d6025406288a905163f7c09a8007005600bc311870100c63ef404a8135000e01ac06288a905163f7c005819f005600bc3118701061e22fe11980110026003c45f8c2d14ea0d041758a9d824615844558a9d1fd522fe1198063117e3ef60918aa18ac229de1d88420917f0f2c008801305d60eac1a08aa307c62a9a311c07100de3ef209acfdf051622a40bc802b01320044009800f0c4625e4199806b154200040048041009229dc616813511da22fc09048ed861230ac457826704d630a44768c3a95430c3c08e4a9d9faa26ee26c858c8c473f7c14588a9005602640088013001e188c4bcc203033e1e1e0f581e48c4703140358787001201040248c2d033e29d46188233068207f417581210c4622fe2b08feb115714f429f835a8c4730dc455827f03ae30d431188be8f0f047c08e819f05d61e1a478cfcd0f2f15841d8841c8f0f1af4165428b9fbe22a40bc802f00560254008800f0f0e001c145887f00da22cc478822d033e0c643cb428b8f0e001c0bc80950022003c14588f19376309a476c5a3038d1c06441806d116d0a2e5508787000e3f7c0bc802b013202540088013001e067c0f58d5d184e2a7403183cb07c635847f38fb5026b0bec0c588ed12f20a2c16f813509be1c944788701052a1d2e3a5832a8f2f2a6c7fa8c268f0f3f7c454802f00562a843c3887f00da0c64459478782f20254008800f0f2e309c0ca806100d2010c1e58d610f0e3ed61fd83aa8f0f05e400880131aba003c61380950f2e065403483ef1ace01840218d6115420cc47ef88a9005e00ac01687870406356c0d18d5903ae189c6b288bf880e184c47741a384ce068a3c3c195018a0c3c3c3479795420cc41998fdf02f2031403580110026003c6ae8c270686067c0f581ff0f2e22fc1ad8f9b07da016c7f585831f6922fe7f388be9fef184c30648bf80d600440bc80131aba136406283311f6a003c6138043005601ac20f8d6706620e5c6b28629041a184c45f479782f200447ef8aa10662003c613819f002635741a180c5005601ac7fb835b1f360fb402d87971f693fde0078011013200ac7ef8aa102f2067c0f58a9d09b20a2c7f3c20303c90a2e19882fb031623b44bc82df026a1c94380874b06560a2c14a8fe711e2171c350827b03c13f1e116821a95433f7c4548179005e00ac04a8011001e3fdc7e383fb1536309c550806100d2010c1e583ab1ac13fae7f5858c915f21ec03688ae9f8f3fdc062806b15362a847e3834105d2086c3c34fc7845a074c6ac82071ff11e5e6b083430b06134c1ca89f71abe1e5c6b147878f0e3f1c0f18ff99f7a01bc45b4ff79536309c0cf82331feb07ec1a049f78892112c31a8520937706540304993937601c40378992937726ec03689f69fe70d0c1ac48a9863622a27f8cfcd084523c6478807111813fae1ca841c9fab0d1c1d8806306b630b27e6c34506d600327e4c3970845232e1d18369038e0782455c18b1fce3f1c47689790af30a2c2bc48a9831a031403585710301222e1338d7e8f2f122420188ea8f13)) (q (ReplayFast.packedGroup 6 0x182c2d68664915f14fc2c648ad8ca622a62a386e2914f0aa4327869e829b063c0a648a581c20a9c07e48a385ce1b4a44fc6310b363f2a44ec58107ed226e26988938ace1632447c01d011122360c2842500e61c0e2bf870302cd22060c382e300aa04f236ac29b099e15fc36a80f090ff010c1e142998532074243cc3e30086018a43ac0b10e751c4e3bc871290d708a4219809c90cf18ac2cd85988b7f16fc2cc47b7894e037a395c7790e551ed631585988f6716741d2479186a60fe2399c345015e18bc7be470b8e161cca3becfaf0c391d8e16081e68eb316940e1474d852a061c26780b701e11c1e0c4853b016e1c1a3a2c71d0e6f1dfc39b4437831210da3a1c0ad0e770104006471b8f161c6a397c74d06551c960c480f501421c8638d878b0e1d1c7e3ce87448e2b061c0818557091b123409d47118ef21c7a144c04705111c1e173813c82f318ec0bc470388c61dba380c57f0dab1c6c3c587728c7b1c1c38844638f3a1cba21bc0f505ca04f21dfc2bf048d0df623f843886d7165432a430380460032176c70b0e290b9639287930e310b76383877c859f1dfc3ac4289803e0032136c393069611f212ac1d10e161cea129c35308f90906024800c847f016c0064197845210cc30e417985c21b520afc7930f210576035821a82971c2c39041238c6a0b2a08bc045024d045613381aa8227129c04a410f804a025207dc0b101ef0114006409b8b861a8a04cc09905b60b5c4964099924e0b944a74095868a0df2016c02f005600b404c809b031601ac0088013115203ec0c78095051203dc0878873113201bc44e88d30226227c0ae84bd0b06161c26984df1142229c0668437112a228c14e88930c7a0b3c298889b07623fac1fa805f032d044e0c7854909b221ea087c06b021e0cec197821a821f0a7c07b806b024622bc380810f00da033445988671175043e07b81230e020a7c45782ad054a0cd414480c5031621fc43c888d0df608fc3a1810f110a131c31e825505ba21d408984d3110e10dc16788890a62045c12941138f66057c2318887086e2222087c1230e0201ac2a484d9021d03de0c780c505560a8408980f713b203344f384d701f1044e155818f018a239a07bc18f0605025607d88a9005e00ac016809b0316025403580110026044c07b8873113201b40378891113a05e417887b5031e0314120826d113e05742c1858709a622840668437112a228c1888111068208ac0a58115001a06e47f7414b831e04dc0a583bf07620192136c2f1031e152426c858d0ace2284066889506220d04115819a82f3224c44c824102f2227c0ae84bd0b06134c26f88a1114e10dc14a863d11460b3c2988a771135057644f87b508c605744518437114105e644c84d902f1090637d8241114d05760c7856706ce16340ae839e84831bf4452823110ed05e60c785490b1a159c45080cd112a0c447f683410456065a09ac04100c9044e07d88a9005e00ac04c818b00d6004407b811310fe01b4459886b026905260c78148826b08b40c7831906820c6411682ed05f2239437c81348227004c008809b005600bc45480fb01ee063c062811305e205e413685830b0e134c26f84d9048208b4381424180da03140c5806b04821edc45d88c11172033437d88af086e22f4088836a84db21ac03680c50316025403582410f6e219c45d80cd115e09b444088b888cf15fc3b184669103118c45e84370df21bec46188c10c9e3f8a0bcc17910d708b4178888082f3062c035824102f2160c2c384d309be1364443888d110a1bec21b886b11110dae1b58115077e04da435c1110f6621aa088c2f1031e04440a4486b90d604547f8486b85e2063c0a5813700863fc2136c2f1031e15240a4814d008209b41b5cfcd001a06cc014426d808202c423c819504d905e63d98867110e0dac44686fb031e05e2231c18f10d50dae0c785c71fc619441d2856d06b615342c641138026004404d802b005e22a407d80f702260dac2314881831e1c0a435c5431199118e036818f018a062c0358241115a118c25e85830b0e134c26f84d91176230445c86fb052a18f421b82cf117a14c445a83b11fd60fd402f819e88c701b40c5806b08c6230437d8867117621ac0c7887b8ada1632435c5430a9222f421b88b890cf159c1b3842288c701b43db85c702be1a8445d80cd0ce622ba089c0130022026c04c802b005e22a407d80f702260dae1168319031e3fb41a0411390f2063c062818b00d6090408984bd0b0e134c26f84d91fd2221c4468885111e1bec14a863d086e0be41678889029214c4088811511e22202089c7b3031e057c443811306d6223437d817886d7171c33986a082271ecc0af888710f221ec1b5888d0df608fc43e8463021f0bb40c78149021e044c7e683a31f520e7a1b5c5c707460dac4658233033d094e232888082f315b4231858c82bf063c2b383670b1a0e7c2a4815d8a9a0d6a07bc18f01ed04de4fb851c81f722a40bc802f005600b404c818b0022003c07d828904a6057c44c897f12360a9c157815d13ae04dc4f5415f85120a9415582ad118a21fc435815f11c5094e07d833b065e22a4015802d00d6094c433887300da086c44848d386761bec37e88a7114a21de2e0862690cf0cf4181c0c511a5094e07d833b065e0a244548179005602640358011001e) (ReplayFast.packedGroup 6 0x445bf50dda0c22f3c86dc38706c1436679b90d780262fd286ac0131759434e5df80111b111b2e36590d18a5a1d4a867ce93201a3c1a866cc6f0e8637ca865ce7500262e52864cd0f003232e2863c48706c543161e5835b08a20d0c21c8487091630643a18cd09187167446150c383ae070a860c2a503c142fe1d5843907f642f623f8376a03b13cc80e50bb83be095c0ce50b987aa0f3c6348f8119e542de1d585e10c1942d630990b3a0ee0dfc1bc90b187f61822857c3fb012a11fc33450ad86fe41da855cb4d002232e2854c021214f2d1c0088cb2a10310047ea4eb79d6e3962767cecf08023f546f980ad2101395e1588cf91d9e10047ea83af1d6a37cc27282bb1ff6395a852c635089a112c2499086a1471b0c18a88b8a1430bcc373509f85461a7a84ecbdf002236a284dc0af1a9d0a1e2018f7e850b0a1c19782849eff3dfc1b046418d8a190284cc26b048d425e1358f92a12b11c47f950938c6a0e64843907f089a127c237858ca123072c0d4508f88da0d6a846c46d2055422e137826919994226156869ea10f13f4284858ca10b0e5c1ab4eb785763ada841c47106b5420672b82bb1d6941fe31a844e84eb167c0ed8275038941f61248242a0f710041d5507983ca080c0e3825d0cd12b267438ac9111941de30985b4a0eb047c0c781410b1941ce309860aa0e316741cb8378925b24b47fd85110835230e1cb837907f6230c1d5506f841a0792274c4e9080a0eba832c59d20c9223630982cf071e07b40f781cd87a607321c7c20b0c150b3e30981e703ca179c2f482ff040a14dc16d81cd879a1d4c3b8868b059e16c42d981cd071d12160f284870906122c242820d19ea37bc1a1888c86bf0dfc1af506d88020d7a835c3ab0c0e17a2446c9d9111a3ac2834c20720cf09bc0d54e0f8e620caa451ce751a1e383c7fd88a3125941961cb837aa047408c81fd03f1fe5418e1d4843ca0c30f3c1d5505f9fe60d5c26885450b191d1e3a3874aa0bb13cc729505b8396069a82cc37f20af11447f95055870e0d8a829c4f320a30eb421d904f879611441ad504da07e0d6a823c1eb208e412e0e4819aa09309740e481c4a08f0f2c2f0835706fe16d27d2c3cb06b60d5c228837f1f4941163438644a087100c1d55041a0460d5a81fc451087140f614f8282a0773c8c74383cf206b13cc1d642c5858a40d281cc25703aa067281bc24f048540d61638340a0671abc2cc503187560ebc1e983cd09d21d4a817c54f05f20532816c1d3038540ae1f6835aa0530c4c0c05027967240960088c34a0470dfc1b150218492196280fc25d038d40763ce901b875e11fc1fd8094a0330bdc373501788be10e280ac37f07f60de2809c62d0db21b0a70ac9d91c29404602083430019403e1a188eca01b0aec803500b85d60802804c61b03da17a2446ce5515ce13cc15d83ad075e04340f483d3060e2232803c24503ce09240f5819ea00b35cc7dec01117513e9634386410bba16c24ecc04513b13dfe1d589f786fe230e1e583568187030c1214793868a1e4a460c3d50755228e2728fa48f3b13cc21e4793804a1d0a3c5c40306c91dfe16e87708ef710c446046d583121b5238ac52f0e291de61a489f68eeb01247de47738992230a3aac6f9114505e637d81788e830a7c3a0468f8df61a3a09dc187027504e60c38138827b061c09e468d8df61a32367c6f90d9d02860c580a0813b062c04e461d8dfa187207ac18901e903c60c480f081df062407740f3831203ca368c6f90da11b3637c86cc8da71be4369472d8eaa1cb23adc7790eb51cc63bc873080371dfc00d47618efe1d823aec77f0eb91d5e3c587568dff1e4c37f476b8f261daa3a3c7930e8d1da63ce87688aff1dec2bf47718eea15fa3b7c7730afd1d463b8857e8e9f1dbc2bf432b8ea20caa382c74f0655006e382801a8dff1bfc00d48bb86863e020b0c18502c1058e0c2816282cb06140b2409f8316027a0b3c18502cd10be21788ba90ff0d1c43f486b831621aa0cbc6fd032d044e012811291570d0c45541a389b2068a055c193015502960c980a48153064c054435786860d5a053c193014d051e0c78146878b0d1c1e24181831a06020bec18d02f90d6e1a1835a88970d24225444986921122223c349088d0d561a1835486f70d141bd4377868a0dda1bcc34506f111361a4844c889f0d2422743c1868e0f021e4c347079103f60c880fc81f3064407c43c3868e0f0a1e3c347078d1d960578f7e82f706340bd417f831a05fa088c5430221119617a84648e6b1e2c39a4753865615fc3b28752a00713cc1d747498e920caa800c32b0eaa1d4a7ffc16901153ff601080949ff702b40b48116925b0114496421f9da2184c769421984320cc410f4ff98c5e16627f8c48906c93fbe2068f9e9fdb18d42cc4fe98046039a7efc24904890d461c083509fab123c1b24fc78d0e199a7dec51507913ebe0e481a69f53139421e4f7d8d8e1aaa550c4f7075d2a7627a843c93cf00744f34a77840607a24f3c0ad02d2039a4ecc0ad1f0525fe12e8246925b00740b4809291e30b040f448e78b260d5a471c20d03d12356106878691a7040c4f748cd87960eaa465c4f7075923164c9884e9187061c05c829701e9230601c822300aa1c9245ec64b0b3122ee37e82270b5e187245cc5630ded22d62b484b09167))) (q (q (ReplayFast.packedGroup 6 0x67c0e482490486091413582650562078c85b8401039a0eb483984e51a463fec71141cd879e178457f8f2315f62f2c83b838d0399223607f912703ca079c446820320d60ac42c983cf125a10041d488a3150f122c21e492d8c12184c7918d151faa3852446d12703ca079c83c820320d60ac4243848b079e228a265c1a5039e16941c78389216e0fec04a83790907134c1d2438f8b4a0d1489381e520f2080c835847f0916070c1e7837b03920dfc83b8e151a290e2610181e3223906960e781a5071e0e241048483075a41cc2798e6a890708240f285e10c150e261c4840121ca13a4279879d075a120c1e78adf15c62234761438fa1d60e242008e5703d6067c80682491cb2091430981e30c150e26830905d075d06960d281cf21fa087e1048fae834b073c0d290eb09d2176c49681c9099610041fe8ed11d7e2b94573821f1cae41dc2d983cf0bca0e3c0f681ef07121a2c86883ac899713a47cf84ca925b449c1d3819b033a07ac12481e503ce090c101906b05620f3c679892d21c506960e78ce5039206941a2835d09d2449c2658e5703d607c40cf82490486091413581e3150e02b48718eb78032350a543c0ff001a01048398a869caf13a40f28fad20d60f3c1d48adf1d8633e621e84831119132e83083ab15be2b8c761861320ee16cc265888c99cb339410490fb03ca09240f5819899cb0d1489381cf033606740f5824903ca090c83583cf217202b48714af583ae430c0e2819d053a2bce188828295533f040cd4a798ada106a461cabb068112160b682130125101626b80fc839f073c202848503d6066c0e481d714f2230c55491049187414c4618aa915de395253cc48503d6066c0eb819f049207c41a180ad14f2434c121826904d6433253cc1eb0336075c0e4819f0492230c53c8aa91d622bbe2438f7a94f343ec122824303c609ac85b84011bdd12160f381e50406082483590c307960d6c1ab8451072e3b3c2428438880b073c8938343001a101453c81eb03e2066c0e481d715de2aa4637803f19f1069610481a495df414c5548acf98aa00fc66e4a7986860034202912703ce0794101820920d6430c1e5835706fe0e5c72b848520a641b472a4405a24e0104022840503d607c40cd81c903ae2aa4609440583ca080c104906b21860f5460941cf94f210140e74aa98412069a202c1eb033607240f781ed15522bd47838af30c26411c2d9838f0bca0eac1d6868b0d1214b420283fd0ea52aa60f5819b039207bc0f6834309d229c43099077208e16cc1c785e506fe0eac1d686fb0d161a24296835908020ff42288753217e2bba538cd8b00222f020e7ca7114f21a947d681e703ca0824105820520d60f2c1e9835706fe2b3c6728f070c2641dc7d285b10bce1a2c16d86d10f2a1e6c39a9001039e00445544ce587960d6c228905308760ea462e8e6a959f0f2c1ab837f06b611441e98fad015a2b3c7838af30c263e942d885e70d160b6c6724acf887210ec24583a918ba3812538ca79224e0d0c0068a7103e22ae45678cdf20a6341255cc041008a3052538c343001a29e40f2906b07aa29c455c8acf807e2b2662b905318f92ae60f2906b224e34141e5835b08a2449c829843b19ce0ea462e4a7183ca08240208a7094f3403453c8ab903d607c4895819f0492091412181e304d209ac85b83fb08022b2462f90cf1d6e2b546f08e870b4a025423f849b095a10e42c6845120552b261a1800d015a2a0a55cc34314f2003435281e703ca0acc15b820520d62b240568ab89593079483583cb06ae0dfc1ad845107a60814104820303ce0adc1598fad201a0d2c5648e93159e184c7d285b10bce1a2c672c6d102be1d2a564c2b7056613a421c843b090e120c1d48ac918ba3adc88a8ad30b4a3392894c48b087133960e3903104ba092c1214ab987960d5c1bf835b08a20f4c7d68ce52252184c83b8fa50b62179c0e4868b0da206743cd82492002090c1358ab8a25336f4862c01117e9339621c843b09160ea45418c5d8c261822541cd4f00222e1253cca8303ca082453c4a839506403489381f122562a1e60f804518bd29e6541900d06963eb40f2906b07960f541ad845114e2317462f8a7909d210e424382cf89060b3a538c1e520d60f547d69127069601145438c1d183e304c538835d0b4a44a2543c3d5008a431460e4a83a01a449c3528041007e33945418a8719ce13a4309912b03ce17a42f382b307960f4c1e68fa506b61b4422887990872120c384512b83d6067c839824903c60912894c4e9059e120c83c5127880e44961069123a16e0792890c2071f5d447e0f881e6a23b25fc0e34fdf9fbe067a88dc1eb033e09241e585e322330d6c2288646a22f145c058907ea22b359415d8d8aa22715bc0bf504b83d6412a888c199221f0cdc19d825aa21b08cc1004875869221d207dc34901f5442e0be8092a2130bbc1158340a20f06ac1348ee4a20b2eb40088d76a2072b441a051018d0e16da87fc62d0ca61b0a87ecba500263aba87dc269048543e63438642a1ef361400c8ee0834b09a40d250f5847618a27d7cfaf21e71e1c0cd50f18b12063c0c983f300c543be11b8624a1db09240ce50eb84d243a60d481c921cd408e2439022a1cf41f40ce50c38b3e430a872ce5300323562871ceaf04d637b2870d061075e13cc73a50df9a92) (ReplayFast.packedGroup 6 0x1ace17988ac8c970d141f085d506ae0d6c2cc85fd0c020e542a3864b03fa163437184130d660f028c2c047082a0f121acc34506ce45841ab854506b1120e2d28027225e120c04a51838b463f4a8c0c02304f2071a8bfc489087145f60eb819b03ea02a28bdc561084545e62cf81c4a2ef0fa40ff8064a2eb0714188829d221145ce37391718b021bda8b7c3a506f545a68b48407081a3bc28b6c31b0ae205fa8b5c6e50cb545a668084011a05459e0eb82a90339459626f84db06b1458e2af858d09a613441ac51619136159c1ac84d10b19457e1ad83c706ae13642b0853d0b1945761bc8095227b157c89e515b8ad60e12323c6c70c8d456627883aea2af13c421d51558a9a05328a9c549029945460cf82a5033544be013912ea29f0bcc896514d83360bbc0ce514b895e038a8a4c1d70335451e0138094a28b15b437a51438ada1bda1c7c5a5071d0b3e27082cea2830bdc1a0513f8a2641fa89ec4d3115d44ee1ef83950b1944e611982eb068144de27b86aca26b075c2cf85ce85cb168417248eb85960472443c193031a0644475880700de221a899c5ff0c020bcc2a586e2a26308c4313512f8b4a0de2896c58f0c4e17fa895c4d11125447628983c68ceb0bd40a4466da13e19b433a8fcaa22b19dc84f510789aa1a827f1c0af095218cc22542ad855a3f8a87dc53b02be3ec436982c102750a5614a863b0d19036e048808d0ad6036c189804502f922361f0888ca1ef0bdc2fd86e4a1e7138c15780fca1db134c27080e29f73138c7dc45b9a1da16642dc8626a1db17bc31242e5804a12bc04a40e585ca03c2070c0e100060392871c5130c6a0f1c003844ca1c30fbc1ab50dd8a7e151422650d980ce018c11a80a885a70af41608d5a85a30b4419682d2a1af0bc412d50d587f60f12868d06313a5433e081894ea19b0af4122504b8b6a412c2f450cb882a0f2285fc45f0875281e22f824f140d42e6360811c96af00445ab50b788fe405a50dc95f1386040450c498b8162145c08f45e18bc2286a4c3c8ff131604144c350b5887e1472857c06f075541e6100819e9f3304ec435863d0e51199e15882468b6f1a1c2db90490ccd1aae1d783fb1f3202522f1c1e70bc61aaa7ffc0451ffd41ae2578280a0c7289c0808974a0bb129c227503b8a4e1dba818c0270389407e01181c29fbf012428a83c69f5f26c44d180cb10f93eb6021800c943b010c1f183c48bc317842ef8a1c9f4b184c2008a2a9e43121c21c4ecf87ee0d5a760c02706f5395e13586669c2b0b9c246c0570919348e23d8ff299f30f2c83d4ce5857a07a207bc01f01ed31760e490ec95ff1a1c3314afb82a201da57bc38106c12bb614181c495cf03540be4ae5804203ea569c15f0ea12b16278843c957310041b04a5b84120792496c5d311d9228e2ea804307d20f12446c5d507891d1e15186a089d3062c3b8876f0c7a1c6c04f832501e904de2c3858309ba135c09b44c78a7a1482229c04700190ff617a8200871f009c0e3438d8432086c013822d03890e1618b817e859f0aac07e42b789b213441ba4291872a3fca105c6130bd1073e31a8517016211320d2c1a5039e08160eb90c3040643ca0f7c093011607b611780aa839f07b40e7821f21a9073e0f681cf1d82082488341ed834a13a415b9061003210041fe82050c161bf40f68faf1ae507b60f281ef03da07a41e783ad09ce41841fd859d012a11fc21c86690cc6004c22982fd05221d4c7d78a5a840b0adc1e783ad09ce4184200801909d20694104820b040a41ac30381ef0bca1be46b983fd07f61674857809508fe10e4331801308a60a4452d8752856f073c15b81e5216e10041678faf1d7d0b3e15b81e5216e0fec0d281cf0b3a025423f81e5216e0ff40f481ef03da13a483183ad09ce182c37e86690cc60bf41488439098e1d4c56f826915d90ade0e7820904c32e9c0088d70834b073c0d282b7059e098483990d884c34184200801304c22f72167c2b7039e069479b9073059e3c8420090dc859f080c2d281c3039242d215bc1cf034a0b3c15b907321ad0b3e79b8ec10587184c104860a856f082486a42618b4a42bc0e6c203203d06960e781a5039a098415b83ab075a100427990ca856f0adc1e784e908020ea481d8afb15fe33e215bcaef21c1098613082b70b4a0b0c85b83fb012a11fc3ce90731cf200646b242c38b4a080c0e3825d215e0e341d542b789d207947d6906b079e0adc1618401075240ec57d82cf08790b0e1d784f31cc50ade0f2906b079e169483c847f012a0fec1d78c5d09e639e2130c2b704c20b0c85b840120e640ea161c1eb03c63f7a130c2b703ca079c7d6820b040a41ac15982bb079e39e45628e75090e10048368669070a098481842b789d2169416181ed03de0e240f490b7056e0aec1fd83fd012a11fc21c843d0a52182c83986fd1cf22b4c334845304c21d4a161c5a503ca079c83c820320d60aec23f81c3079e0dec0e490ad1cf107360d281cf039a0b0c446838f0756100487b44cb803236121c7c3cf071a1004770438d8bc21822161c0ff0d4a16941c781ed03de0e340f490b707f6025423f90730c161bf4334866305fa0a441618af70e8d0e361c781f10b4a0d14893865f0406070c0e381d5157200340568265862a0a0a0e6c1a509d2449c0e784cb111a07ac0f681ef0336)) (q (ReplayFast.packedGroup 6 0x3c20aac22902a9056e11484cf05360b9c379815582b605640aa832b0e261c448fd46f385ce14ec2198229099e0a6c3a9857f02ae054c176886b02561b5214cc6cf04e2064446c8299051e1e3a367c271067e1bf4338c62514450a6613889730d9e0a640c888d9031e25240c9884d031a26cc902858b067a060c195874b0e5e1c440af87350de6278401b8773144219c435185a903a11bce13889730d9e0a640c9884d240a47d43798433144525ce0c689b3060a1e3e17f8a088d9f063c1388949031a26cc19c858905be0b9c50186cf20c51bce0c888d9031e25240c9884d031a26cc2c5818306561d2c388815f0d9228541568671144214d426480b90ea6055407846c98e221c4c26687488ce318dc32690630a761b4214cc193109a089411489e123ea288a138c18d111209c408082990986133c4e689d1056b161419986710ded0a660c682710202064c41582d91112060c15a8985006e089459089cf0dfa10cc36482fd134e0bfc4e885ad0de60284387873505311bce14b8225006e04ac07a871d0e6e0a62364c297044a00dc19586c90e261bca15ac18d04e2040444482b5051e0a6c4d382ff13a11b3e32786e685ff161419986730ded0ad61388101031a0ad417f82fd132e269c0d68653867e0ccc10b42b584e204040c9818d10560cfc15a82290c4a273a15ac27102021b3c0c9818d10560b6444492050b16060c800872f06561e6c38d87130e9226fc15a89a10ca6274415686370c9e47dc36889d28ca709c4080818d056a268444481931056060c36782d90e5e1c6c19587130e9226fc3c789cf20021e6c19c858912e61b9c329897513950ad60c1827102021b3c16c872f0e36222405b82b501e925d605c802b01e925ce13882d9020248140c6818f23ee274c3aa86d10c76177c4d08195130d1e3e19f85c50c511d2601c84310e7b03d4379c12b01411b3e0c686fd0df6273c8fa89d0856b09c40c681011112064c015882a84e322240c9818d0306063c19c858912222084180827112ea1b9c31b82b50c9e193449b896705aa0a4c05e84c914921b2449191f512e208a439e46c9806e08948d780f4856b162419c818f04e225d4373818d12220c04444833f12e61b2431489710d9e0b5c16a82b5125624dc0ca89230b5a2be2367c18f0326208411484cf05361bec31b858503060ccc800878f240d1b260c7858906721b9437387c50d1f161419986b110ce1bda138c18d031e244418081931042222416d827112e61b242d48b1b099e0a6c37c858503060ccc800878f0d1d1b2614d84cf0de61be40c78193104216140c1833f066618a44b8822920020cac3c787130e221b24347c7490d1d1b263cd818f067e18a44b886c5240a06342c485ab12ae1b2436786d30d0e18e429b8b1f12ce286c31883531fba1b0a364c18f067e18a44b8878f0326208421984cf05361be40c6891103061b242bf815902aa21ac00a80f08d93133c2c283330d92481e8c987498cbe1bda379c58506661d243794b21867e18923a4c6f9031e064c41081830cbe1d242d4868f0f1e400458dc223045224ac87789708e93197c9028b210df2063c0c9882103060cfc3148b1b12e208a42d685df2002248c495878f052a065449b42718b0a0ccc37b82db0df206340c789110602064c410888903060cfc32f8673127a031c147862512e208a415d87490e3e09c2902c5850666480e35286f4a403064c0c68827045226d28ffc18d031e26dc081894ca19f06340c790cea3fb06340c7819110d2040c43e51fb90d604ac07851f992e604044e851f7820214ec4e94889831a063c0c88889020221c281dc6fb0536133c81d868ea3eb0cfc2e186289c1f031c1478e0f02cd433e86789b8a3e72b3453d83d515ad47c61f18a1d078e461445f8356a3df121c80b506d9fe60dfc83651eda31a16328f5c319043a47a62d186f6a02714fc80951e78a8619d28f2c38106c5478e15391e189ba03f28efc20d0c19477602f9154a3b70aa432886a2846b08d405551d988e611d42c651d787c20f1a8eac5d30c5a1b5c36151d38a7e0fda8e8c5710de5473e29f91628eeb0d1c05887750a2a47362ca844ea3970f8c1e147b38b0602543d98376a25718d486e863520fe44ac22651c988d23fca8e3c88d0ac20f1a8e2c59b1f6d470e2ce83970b9947060eb85cc9f433e841ab51bf8326063c031506b867a06341998191004a037483580dea37b064c0c6833f0666023c045801f042d46ee06e80e1004a12c2441c18d0322220c06589c4a37306340c88023015a09f406e51b783260634010841501151ede0c68191015e1eda8dac6910cad46ce36385eaa3630d8c56551af8e361cba8d6c2e70da146ae2c585850b46169425c51a9806e29428d3c38b070229928d2c2a10389468e152829d038942d60ff819e812314f42af90b4811f023c00080909ff701140b48ffb015a04742a1814c8c93172c154864904b5468614e819ca33f0d141a3841a8e430a6c26780f309771c8404f44b78976160c25b519d8aba0c6c3e6519b89a612c28ccc06d060e059a8cbc343068e152c36b83f2a32b0a7c11681ad03c1464e14d868ca32315c40c0518f89ea10ea473c3e311cd463626c84d106f5462e2c08420a31307f40fb83409feb07d47fa5187862a15a433f86f6915b10641ac858d072a0dea06dc0db0129) (ReplayFast.packedGroup 6 0x55456b815d0326013c0f581f114f613ac030404f82aa06340c7812102ba2b5c2c4804f0bba2b341fb804d14b20eb48578a4b0aae17ac2f4852d0306063c0c8843310d61c3431e84630ee205840b280ed063a0c047cc88688bbf2b1c0098a588bbb06340c7812102aa177454281e5008e064c0c682030112007c1048ac08bbb0574293c06d03c9013e0aa818d031e04840ae8339067e149c53d8201009e24a2293d1bf09d700fc0218a85215e2b3214ac6910b9109c634885ca83c713c41d6415d82aa06340c7812104e20c7c0ae81e3068e162419c86e715ae184c3478ad483c7057418f8271031a063c09081550d5e1ac42c483390dce184456b85850326063c19986f70c262b542cd86910b920a540f181eb03e229ec476919700d10a565668ad7079e3edc56341e3959a3f442938a85007e46f4878839714f1057614a84eb05b20c7c138818d031e04840aa8ad70b0a0ccc37b86310d86175c566815d03c617747e88a850a4e00fc7da91bc8a4f063419c8589067e0fdc100898883c716140c9818d06720cfc4e9882f131a14bc100804d1f3201ac20384211391057616c8193031a0cfc19985df03c607c44e9882f133614bc0ae8f9889db0cf419c825a89d70a540c689b30a5e064c41387c9063e09c40c7812102aa2b5c2c2858906661bdc3098ad505c2175c3588acd13720b9c2ee89ab07560fdc203804d1f310b8631883390b120b8218fc58506661bd217ec08f150909c63048155031a063c090833f0c4a0fec0c9818d105a0bf44cc808f04e10bf6101860a852b06340c7833f052a18944894295831a063c48889050242055456b85850b120ccc14a89170d4e17742ef8add121223fc37b86310d86175c56683f700b60eac1fd8407237a2a1214cc02101110a560c6818f0242055456b861315aa1efc19c85890c9a1b92138c071150905560c6818f02aa09c408381051642244c3df819110ca161419982990b1e0a5437b867b10ce19f4070890f1206032c55e861315750a6618f8295831e05541388107031a041414a89010b120ce4373891705b614b414c8193101a2c84489843304521bf40c88865240a16140c183330dee1bd427586310d861d443b885d702be18f436985dd0bbe24244c383f7009a0654050803711f90a56138818d02aa041c082818f0b120ce4373891705b614b414c8193101a2c84489843304521bf40c888650b0a060c19982930dee197c275876f0ea6149c17e829512060bfc48a44eb831e06340c884eb10c90c7e14c818f02aa09c40838193031a04144068b21122610cc37e819110ca48140c18637063e245c29682db0da21e6438484eb8986133c48782b512290c7e0aa8271020e04140c7818d0b120ce4372862d0f7e1ac42cc429982aa09c4083818f031a04143df85850666154c27684eb0aaa243c18f890a84e3064c0c6833f04e2209c14c84330c4a26d214cc15523fa0a648ff84cf053618a40c6818f04e224142978193104e060c19f863f0afe1894900802b0c9f052c176873c8c7f05540c682710aa613b42758555136226b40c687c90b0a0ccc18fc6f70dea19ec33c831f0bae166218fc5850836129458942e190ce1b9c36142998c520634138815505c218fc14c8553063d18a60c682710f92481419c8589067e1bf437c8a4f136a26e4314864d8d1e1b9a31fc18d04e205548fe84c3063f0ad44d842e1831a064c413833f086610c44da89a90b8218a214cc155031a063c13889050a5e064c41391fd03060cfc38487510afe1e6439c8fb105da052c14c89b50c5247d42e0897d1352089414b8748853305540c6818f04e224142978193104e47f4902858b067a0ce42c4861104520a6431b86e70d461a7c86785a90b361d542ee85df1356261c17089af063e267414987070e9201343c889a8863f06340c98827063e01340508037032a25f218fc58907f206541a985cc85c306340c988270c7e26740ca897d006e0a5c0e84299831a064c413818f120a0ce42c491ad13721b9c326864f135e2674149897484e3063c0aa8103067e09c4312894a84e30554081818f0d9624bc1388193102a155c8fe85850672162419986f70dea0c7c32f91ff099e0b84296894f0dce1ac431b8299232619ec33e8785128e24e423180cd23311b2e13881550aae040c8fe8585031e0ce42c4833f06661bdc37a865f063e47fc26782e10a5a253c37386b10c6e0a648c9867b23d619f43c2894700d624e423180cd02cd0b860aa91fd099e0a6c0c9818f0206205421982290dfa09c42ab81830672162481d87530e1216b43c689190d1a18dc37390cf01320b84338c19512650c7e2c283330dee064c0c78103102a10cc11486fd0aae47f419e818d03060ce42c4833f03220bfc15a893901c2251c063828f157a130c30988c30d221b9c55f86cb219d0a660c787c1067216242968529129e251445e86e684e3064c0c78155020620548fe831f02ae054c182893916420bfc4a591ff086600ac390415584e20cfc338819104e2236414c8a25099e0a6c367818f1292064c426818d1366060c19c8589045210cc0ad90630dca1b9c0aa812f05be0b8c0968131140627bc3928037032a27820aac7e3032223640c9884d031a26cc0ab8153060e0c1439089f514121a3c01b919513c104be0aa843304521d4c195812f02661c4c388886b02a2)))) (q (q (q (ReplayFast.packedGroup 6 0x162c19e81830d4625cc04d85c113c2285414b86c9065504f631b8193109a04c44f7822305c6288c02a819111b2162c19e818f143201a409e82b3013646a44f0413d83262134216813113de015411186370b16162431c8a2108fa0d2c3af41318c6e064c426858b067a04f41708131044a08a44f08a2301360acc31d8195140504c609e82e10a76064c426818d1366006c2ed858505c6288c2fc8a19085a015c190863d0eba02741ed806b00de04c2190c193109a006c09e82e105c6288c2fc8a1900ae064446c833d06721ca438382e784b6280a171c6f9025a064c426819111b206344d980970036176c2c5833d0306056c15986a312e616a40cb878320020b7e14782ff02c504f60968193109a064446c801b0bee17ec5118a1900ae14e416f8729027a13b405b8a0285bf064c42684330036176c2c2863d0eba21ac1ed806b080e04c61d38421143d04b604b801b06420c8c171813105be04b417389ef1406289c2fb8a230bd6064c42684330322236400d85db0b16028439287130992133c3c08a21056618742d491da8bd7064c4268191005623622efc22908661df22eec18f032620844a480970036088c114892b0bee118a2dbc4330efe065a293c01b09d7475418f4463831a063c4b88101139d0f4e19f86910c4d0ace04b82b314490f361128037052e1c1439b81d085c3025c0c6818f21a10ace0c6818f23f1058e04b818d031e28244d181031271058602183c6812f06340c781210036025c53d85df0326063c1f781ff00d1025e0c6818f0242025c159831f02c2162402683f50686059431a8631003647542c8833306720cf419f910315b6162c34f816315b2348c2c483f506fe0b8401391b085c30dfc1e64163958616241fa8ad9067a0ce423f848b090e2ad4565802320ca0dec56a85791536096c3438a0682c306340c7812105662b3400d831f23aa162c2c4816105c218d40b1847b06b50f362db8ad5072e46c218ec4872081058e0c6818f0242058a0b0cad90b1616241a18349158e11dc1e881610fdd0b862c283330dee0c7c00d85d302aa025a159c097031a063c090801b063e47542e9834705660f1c000800705c2055417ec58506661bda170c58b0b0a0cf40c9818d031e0ce419f8333032218d43188ac322062b6c17080dd156a12d4135848b141624ec02b884485c30ccc19c833d067e440c56c818d03220a0c06f847f202e2a6a159c18d031e048400d83e102c5059600d85d30d86161419991e902bb174c81941558b46166204bc155031a063c0908ac100360c7c2e9833f0666057400b8ac723ae011c5428215040e2b54560833d03260cfc52c81e10396025c418415d82aa06340c7812100360c7c0ae8163802e2b1a0b0c461153505762e9858523ae0f8402383c11f920d5a0aac18d031e04845668155075606340c78121159a064c19f833307f6085c20382fc82ab06340c78121159a2b041e583d1158e05540ae8357072e1004565415d87960d5c1bf839706c22b2a0aac15503d6296a0aac01b063e0f2c2e9833f0c4e180209dc633094a113a075c193031a03aa076c33f0666086a075c009000a022a027c5d500860fa41e3401b809e063c00d81eb02c2064c0c6812102aa01840218acd119a01a2027c18d031e04840aa8161003607ac0c98061007e2a1402184071599006e0b0804d009e05740c6818f0242055456b8a4b0326060c0c88165079646fc0218acd079a0f4c00d88211012213416c830101d604ec42d87231f621574231875102c603b452c401b82aa06340c7812102c205941e591bf00862b341d48ad7079e0f4c1e6804d009e05745258193032203ac40d88050036212a075c16502c20f2c8df8043007e1614210401b8602155c16c813b0e2a1c8c394846302c603b4075801a82cb05840278155031a063c090819302ca212442b91bf1032010c2758acc82cb0c7c0b282b3009e064c3d7818d031e04840aa8ad70b0a0ccc2eb8b2110c21bdc30982e115a90ace0b2818d031e04840aa83ad159905960f3815d0aae1a940b0804d009e05540c7819303220c040b287fd0a5e0b6418e813a82cb05742ab86a502c201340278155031a063c0908165056614bc16c813b09f21da439142b38602155c352833d0326063c19982b309f21db43858163018a0324063881f102619fc14142b395ae14b42f5416586720cfc0278155031a063c090833d0326162419983a707e613ac15981650a5a14a42738825103a440c23886e685670acc561416589d605742ab815d0602013c0aa818d031e048456b8a4b0b0a064c0c1833f06660594231862510463f4430a86171c1e1d3c40986f7098619fc40f416582aa05940ae44eb82ba0c042ab8161009a055429782d902761c8c23181659fa2059218ec72308c61da40b28fd109f105860278155031a063c0908ad703260ce42c4833f14f608040f8816107ee47cc41c4161831a063c0908155009e0cfc19c820115ae29ec0f88193106e20f40b086a510220b64297815d0aae0644400833d074e175c27c876d0e5a04e405b80b9106a20ec87f825a82c3064c19c85890dca2b74353883e809f05540c6818f024205740278161159a0c7404b8a58863b0f2c19983c70786175c8a240978086011c53d8097150905861e58193031e0e9c8f9806903d6018c01f85271509013e0c6818f0242) (ReplayFast.packedGroup 6 0x1b4037892f128607cc0b1894a83e7166c2c2833f0666170410e842314ae12bc76041678326063c40a8919006e08940c689050aae0cf42c586a30b52060c2c4870f0e260bb43ab87810c3a252c2e0893f148a13341c9857f069614a423e894482cb0cf42c580690a4e1a8c2d48097032606340c78191020e203443288fd052e089401b81651226170448381670e7207420b3c18f0326063440684310322219426685850e261d6c04f839100d60d742068423121505960c68191031e025c034810710ca064c4068037044a0a5c00d85db02c7065c12a8782813b025c0348157067a162c29386a30b52006c2ed809d055a05940c9818f23fa20544a58163127d059619e858b00d2149c35185a9012e006c2ed8193031a063c0c88107101a2194489890702c708a42198197099a00e43c087130eb6028400b839282af06340c791ff020e2452097c58b067a149c34f409d8b160cf40c7812f013a2532097c069012e162c19e818d031e041c48a809d8a4e026a034c0970b160cf40c9818f00d22524410809d044a08a44918463025e0acc04d85c307a61a82097c069013a025c0c78949032620841148463025e0894491822112620c940c68911032221c419984cf02ae03cc06280c70e8224f20abc069013a1774170818f03262084111892b0036025c4a4822908c617e44af85370646176c38c815f240a1b4a09ec15102b21c04079412f831e064c410822512460644438833f0072056c4ab409d831a063c0348911032620843e2801b013a04bc035806d1262161419f833323d6057437a412fa40a063c034819110e2064c410802b013a04bc0c780691292063448883010326208400d858b067a060c04f871302ae058c159869f027a229c8ea8937149e0b541954163831e064c0348821025e0634488819110e20cf41998721018a031c141893c82af063c0c98069104204bc04f8713031a24440c8887102ae0acc39080c7019224f433f896c82af02740c780691292063448883010f8a006c0c1813d02c60cac16b892b0be219ac0ab4163831e01a43e2801b149e174c35781578cde166209ec191031e01a4438828f05fe24f204ec18f031a01a4488819310421f142c28333013a258c09e806d1262450c32986f50c62059209ec069031e02744b182e1027a14cc4b3818d012e14dc50d857312920b6c37c812f12220c040c88871032620840c18e0f127a0bfc159829b0e0a0cac31e8731013e059c01c80c912ae25b41b381a2813b063c03482e1027a14cc4b3818d012e14dc50d857312920b6c37c812f12220c040c88871032620840c1806f1c1e24f417f82b305361c1431e8761013e027401c804d12ae15e40d183a706ba104209ec2e1240a063c034894905b61be40c6891106020644438801b0bb6060c369879b20020a3c14d813d127904be0c78069129206344888301032221c40c98821012e006c2ed8183067e15f42bb842d0866286c23185f90bea0b8404c92050da61e6c80082970536248c159812d8b86189a034c097025a055c03482b9025d01a60c9818d012e04b4080882b0036063c37e86f908c6274c2fa85f7138601a402b8a4682af064c0c68097025a0404415801b0b0a063c19982230452261c23185ef0bee1bd437b81318c621b0a097c18d012e04b40808889025e130c26789cd056a0aca097c18d012e04b40808889025e0a3c14d813d134d04be0c9818d012e04b4080882b05b2222400d85db0b16060c0c7874b06561b244df8131025e055c3a991f70a7214d450d89cb0bea0d4c23183a50b52177a0abc097025a04040c68157137d056e2e2862682af01ac0c68097025a04043e7801b0b0a0ccc20789c70842108c2ea83690dea1bdc318813382ba1b0a097c183025a0b643a5813120021e6c382863d0326063404b81011056006c2ed8585031e0ccc097809d0ae6015402b8987143617ec17092030da504c60c9818d012e04b4080882b05b2006c2ed818f085a10cc50d84630bea17e4170898700aa43ea096c01b09d604b2097c7050ea618f4099809c825b064446c81310566133c37d81f3025a064c426818d13661f8c04b801b03060ce42c482e71446056c1148433025e289c0ab8153060e0c14371872113ea058c2e986af006e00e44f08a150b7e4652173c7e30036161419f83330c4e1bd444f86f685c718c47e5413183e604c40968193109a064446c801b0bb6162c19e818312e6149c52686a30b52177c511809b13c200dc53641f383222364147829b02c604f617f82b28263064446c87e30036162c19c85890c6e04f451386e302620a3c14d81630cda0aca098c3390c6e064446c833d026202dc17341318326213409889ef044604b40c888d9030607cc2bd8575099e2204159872b12e60caa0f9c01b0672162431b813d144e1b8c2e98193109a04c44f780550446064446c87e3012e162c0c6818f0ef628540f985770a7214d43928a1b144200dc1a989e1074a11dc31a85be83e7064c426819111b204c44f7877b142a01541118637025a06344d980970b16060c44084370e4e1cac01b871b13c203c4156815305661bec195413d85c60acc31c8a210322236414d813d0326213409889ef00aa088c31b812d012e006c2ed858b0b1211f41a981f3142a1b2439f42e38c6e064c426813113de088c1718a230df204b40c888d9012e)) (q (ReplayFast.packedGroup 6 0x71a2a0c5810b0611f2297cccd0576332217ac06305ea0192295c44b0a56113a296c317030108be11780a88a5714f423e452789260e640ae452594a6004453f452386321bd2277c11d0a4113ae1c18b5289930af415d8cee89870b047bc4477804a0e6424d837a88c714f42a283c6886f02bc657441186ca103e1fd8fa907910f9e289827322560f221eec4af004a0dea1edc47f04ba1a1434143d387ce16321e6c51f00350e4e15f8244865744f41e4432583160f32191c5910c910c8611885b8863f010483a4305808647c206dc02101b50c061a191ce814b45f405242ff8686458a176c34322c10bae8af83c485cf1bec36a42e185d6014216fc29f23410b761f091c6852b166c14a42718b3609c216bc5d523ad0ae62ac919c856b0e6c8e442b3815e4172156c043239509d6021917684e7175c88e426d83e2079212ac5d721c508a629d87548137008c04d422385ea47720f9c4db23b5065e01287b68307011c8db41798b4a451a0b3c56d233d059618d91d082c70c6c8c8415d8b4a3b020abc4df055905561a1916482a7135488a413d855e3ee2099c54b21ed04c60118274825f139423f844e820b0bdc2a386e482070d147dd40f38a4a160429140a1891e0d8a04dc5a304fa071a04cc5410dc5025e153825a80db07fc0cd406981e609cc38f871680ab158c37a40518d820b2a00dc5850666006c02886f50dee174c0984051831a063c04b806900a2041c082801b240a01542a9890f00da1efc0ae831e80db1614199867b0ded015604b8051057206340c7809700aa01a402881050322041c432829b099e064c40687bf0df6006c2ed858b0b0a060c19980990136261c16b806d0a5a14ac2948917121224342fa89130bbe16a42d589070dea1bdc1a9815d0b420e72036c79b0bb606340c1818f0afe1b4c03689168137063c0c9818d101a060c04d857f085a10cc48485f91225026e0c6818f0141026602a809700d20144082818d0322063c08388650536064c40686fb0036060c04d898701320286296852b122e17ec4844099812e063c0c6806900a2041c0c180550df604140c9880d0322219414d809b130e133c00d85db0132245c036877105ba17dc4898229025e1d4c47e82d5032a240204dc2d70446400204cc055012e01a40288105031a06440c7810710ca0a6c2678193101a1bec00d85db03060b6c36990010f3208a411187091226261c21685f9121101b60c78193031a20342168433121217d44894051803613ac02a809700d247f414d84cf0df6006c0c98183031e026c2ab8103102a01b44a5822908660144493809902aa14b429590cf0bf6250204cc18f00d2025c04d81030326205401591fc80a301a404b809b020647f409e801b012e01a404c809b0206063c29589410a5225140c9881500da252c219822900aa47f414d84cf0bb604cc0a880f30e3a18f402880a0827b063c0c9802b102904ce0c9818f102a10cc114858b0b12027c3898781032e16ac23e8353127d02660c9818f00d2025c04d8103102a01b44a584330452155c02a91fd0536133c37d81830afe0bb4015813d013d01b60c78069012e026c081855700aa47f426786fb0036176c2c281830666058c099891900da15fc3b8870905da1d743cc8157124e054c4a092030131055e0b1818f0bb617dc86781790ce1054e0c9818f102a162c111805901420f7401c834b127e17141d2409982c6176c0c785f90bea026436990ce80db01a404b809b0206063c099891903262054218893f0b8a01b2099c01b012e01a402a91fd0536133c37d85850666480c081818f032620540c191fd0aae058c0ab842d128217d486785f9013200dc11285db02661b4c0a987950e3603ca0b1c18f0a5a14ac86785f51281055e01b822502ab04f42bf82ed013d04ce0c9818f102a176c0c18577085a25042fc85f50132433c800879b0da5026e0c6809b12fa064c413805500d2025c00d8585066604cc2168433135626d437b86f50bda17d40984133a3fa06340c98827006e08940c789050a5e1f2414d84cf0df6176c2c2818306721624199864f0f361e0c2bf84ef0eaa433c37186af025e26d40368fcb0b361bda097c5ad032d027601c84310c9e15fa04dc069031a063c482852f0f92064c4138055012e47f426786fb0036176c0c1809b013a16a409785b7136904be2c283330b761bdc17186f4813b06343e48585067a0cfc19986f70dea174c318815503c1026e0c687c900d2006c2c283330aa626c437b86f50cf219ec2e9813280db0cfc313405580d2025c00d85db0b160cf40c9818d032201b40818105104e21f44db80550a4e0ab4351809b135216a44da9201032e1e0416f86c880ab01a404b806d02060634082801b12fa13ac04b806900da04140c8818d020621f40c98827006e08944db87c90036176c2c5833d031e1a7c351859b013a04bc050805500ae261c4d585f30cd61662097c18d0326209c19e858b0d4602742d4819110fa00dc11285890e1e1c4c38d87570f021dcc30e89af136a17044d484cd04d902762198431136a17044d4406d80d2025c00d85db0b160cf40c9818f02ae149c09786a3013a05948fe881500da058c21984311296170449f41638326063c40a8919006e08940b3809e80db064c0c78815123200dc1128297031a241419e858b0d4616a42ed806b02a2) (ReplayFast.packedGroup 6 0x2dd42ea8b690b42215e00184f110ad216e0d38b6e8e6f168439b4857a0362b121e6c00b05c50b36199858906720b341e647958b42000c0568794909b44cc0cf47bf84d61efa425c2c10d5921266e280b11ad921166e180af1aa920fe65780ad196120f60568d6c87130de41958094834f00641c485a5034e1d7e10f8d6e834f403400c81a6858735ac0568d54834f1d7c1c485a50b4216742c8858f0586069c41f883d101235ba41ec3890b4a168441e483f8fc635fc245912908a2116c41f41a78006001c32686cb0c7608243098ff7034e0fec8c283c907961394825843d06fe42f2161c75f071216942d08591086a000c161883d091644a421e845108b620fc6c381a509e2364a41fc7e304d6395c6be82430d0a408241ec21f1afd0b0e1c485a50b3a1b2c161863a9077151441bc54921b10e2610f8837071120e62eb83c8906f006440f8019106d03b607690c2906f000c41b881521860ccc19f8183043520de40686530006004c30987c9039241dc1bf837907f610548ef8b40906b0064326482f802620065ae80ad16bd0e2610f85db0006001c1a58019105e207c40081d7103e203400983cf00062db4105838920e520be00c801316d120b6309904a903b000c40e41a7834e06ac0e48269033607ac7d58cd9015a33b2415ce0d015a39ca413c5d71fa50cae0c1841506564612412c14121b11d7e00c875f0f09208e0088bac90431a440cf81058cb2041432b481b8cb2195c36c84788ebf1d7c00c881b0b4a16746bc871f0fc6362a40fc01316c120760eb8815038a06740cd914d06660cf412d90ef04e20a0a40dc019015e206c0098b5c903700640098b6300260064001881b14aa20543f18b60903700643af8b6c903306748a6825a902b430c0eb819d22ea066a323c24f0c8d1f168d191088e6f1a0c39b80948ebf00643af878580262daa3afc0190f0a1d7c2d280b100061f146ad87c90c2607242da838b16bd1f163e2880d80262d8a3e2c5a50e811d7e0588815015e1d7c3e2900d1a891f162d0900d10311d7e057800b0f5e203400186130ebe206c3908d450f8a355240dc0030c261d7c057800b0f5e203440d81c92165206e0ce8249072620666b78d91101308248334785803220242d280af0006184c3af8785033a07140e191a315e51e162d281c920ee0dfc1c583790f0a2da2409c4f7057e05440864809815e02c40018809079e204c40ac6f31ab61f8c38b481387560eb41fd84e509ee203431a8613209617941bf86c506f20ddc2c785a1093e1b0c408c30f0ded20366c98d810fc6355a404cd4b1b0e1f8c6ba4801833a066c8a681c50386468c1158201062243c47fa47ef83921a142d947e384ce43a23e7c65b0caa1e6615491068a03175c28047958f2a026c3cc82e50ade0e123e4c19d0e9207123e2c2bf1f1d1efe6f382671cbd1ede13587768f5f175c7f6475f894a1d7a3cdc79b015a02bc742479b9bba02c4710479985ca1e54043809a8f2b09f425783dd038a0b3c070479185d2096a3abc4070ead1e3e0098b668f0b0fec830478386f6055c341477f8576238a3bed01520ed1dee2c6908708de111a3b7c4a501291db620c858c8ed312ac20c80948ec314641e3475fa1620252396c003000e1cb23abc20f1fed1d561e787548beb10d40d245018bea1434280858c8eab10e423f8fb501291d3e15d8f788beb0f242fa83c68e971a1c2458e568e5b461420a81830e591d2612e907c8e83000c39fc2bb0e7d1cc61e4873107891cfe324838903d11cf610481aa8e731a0c39bc31522891cd60c081208e630ec4897913d02f11cbe24c837a8e5b45741e4472b9c1202bc78447299c0a02bc78347279c0202b4733464f81fe193a380c701016202bc6ec47259b1202bc6a247238162356a085c01117a902fe05f810a8e43350c0578d768e3f426c6de46cb8d96350a383c707015e379238ec0ff01651c6e244879c8e2f35dc0588d588e2b35940588dbc8e1f1c3c05880af1bc11c3e74980ad1c711c366df80af1aa11c1638280b1015e378a379c70d0de602bc6a0470d81fe02c4379470b9ac202b46a547079c7a02b474b47059c7602b474a47019c0602b473446f39a9a02b46b146e798fa02bc62146d58576447a369c6d3002e00546a346d3988a006461246d1802a3672367c6cf002e00546d146cf992e006461e46cb815a3562364c14b0f351b0661280ad184d1ac622f917e8d5f0af47c64575849e15d208ac20702291a9e154825a8cf336fc0088bf68ceb004c00c8b6a8ce3184c8ef466f8a320f22336c3cb21aa0d821b2c40d06c919ae74082bb1ddd194e0098b6c8c9f0314059464d9a8a02b46ad46498576079a31fcd53015a35a231ecd67015a354231dcd4f015a359231cc27d038918a62c0841a82fb0c5c0be461d89120d8a30bc06100ca15340a443f187e2163230ac561098d184665d8011169d182e23f81788c130dfc23f815c8bef129c1bd45f588260f4a2f9c2a90d4517c60c7819300c113ae1c084ea8bdf0cdc17882ef0bd702a403045df89a211f22eec3c50ac2147a2e2c01919750446088806683b30cc419d81d915d916ee18483408b73104c24f87b28b6f071c81e81c28b5b19d40324579861215e22d5c6871cad15f61648fc30af30c2c1c7457784d6090a2bac2bb048915ce1e7907a8aaf224c1e445538616))) (q (q (ReplayFast.packedGroup 6 0x63444189a49433064c0c7800700c528562008407151d282e50385850b1218d4504c51d1395281e2c285890a42274a501c011154d20be164882e93eb003c53a43738b0a0dcc21149ef8026294a4f0c5850666460c37b48c58326063446249d380360ce419982ca93a3469c5358383161d273e009801914a923164c988c5108201cc41448c58326063446249cd9fa22a02277c585031a063c19c85890666272c35f8635059613ba35fc585031a063c2c4851d0a361afc08e49cb8b1616140c683390666006c18f82c893930b2400d49c780061aaa4e1c025229526fe11981e082af05540ab83970be606724dcc39703c126de2a2847a936b06740cf81d3228112d62b384b49367055435049b1934e071c18b8340935f01f404a49ad833a44e40cf49ab881a183a4d3c1c5045a071a4d1c239015526860ca865a933b0c4c071817a8ed70bcc3714241868e090227cc7510ed613e21fec23307f9266e2a4847a829b0bc40a6499985e2454a237c46f12ad16ee14e85ba932f007c2d1898d842240b24c4c27d004607124c2c53d0ac616324bed1ed084525d62d185a5096d25ce01180dc927b118c49e49718a7e0ec4290451f9156147a4b6c2a701b9259e25b84b509a60de24b1c337029108f611e80a692bf18bc00189330895255e317844c8463007c0d78271063208c410d494f862208c41a0494d83ae06724a5c4df0d392526316865b0caa137c15486a0928f18042fe894585ee22a24a1c62f08e2112a4a0c5910b1e0f1c226844f0a8a24f62688556927714f4268855f0b1924ce4998ff2927321ec1e44937a27a0f7c44d83c892670d6c89e844c926304742b28124925f0f8c1ab492d857a2e8a494c0170026006459349238a9a0fe23bdc6350ef522b601088ac8a07012428141d98b3e07623d7c3470f5d0cae023832a87cf175c1f3430186020d6a481c5a312051da6010876885bb175416e476180921d82337c0490cdd11de2ce847687bb16841ee409d83160272229c3470042114a48cc45d16c1245e2d2873e922b0d147c44913803230a2488d07d033d209e1a38826921f18b42e9810291b308cc17b82009187134c1cf478f868e167c440470b800a23621c4c047082a00841c445738e9e33f2144c34705110d3e20a8ffc869b18ac8da42c3803215cc3c7834d069e230c3858aef058515ce2b9878f069a0d3c46180190e1618ec326c40115ed15ce005864d0e3a230c1a7834d0f1e19342e980190e1615cc31e48358dae3f3a1a6c34d11860d3c41a475f8bae002c001875e9113388c0568e868ebf243c430466d9c5202b4746434d80320d3c461866d069a1b2a336c8c3069e222447f864d002e1b04088863d0cda43ac161434d869e230c005864d0bae460c1618889069a23fa336c5d70016001c38e863b070219b21a7c019069e0064488800b0c9a1d7c2eb9183201a0d346c8475f803240343af434fa01a0d3c6c34111800e0442488d00d1112132a487c8d903ae167c0988339033a23b412d490b8dae17fa336c66d1059230e461878e8ec3175c3b0466f8bae19ba38ec59b1fa51936406864d1216006438e490d9d1e02b4715490b9186242a40aca6f1029242e44488fd0c9b20344448019121219344618d8492130af4803434d890e0d8c1a68438920f075c8bc4905833a067c0ea8ff4920709ec10981c6819f06140c480ce92030dfc30e45cf8b9e08ec31248ff9abe02b46a44815902a300a47ec0191b5d2036806880c91b3167c40a48cd8c561a4432a48618b3e2182461c48908720d3430e478f803222243c748a789123dea449c4012005222621a88888223013c1f481ff022242d2444c63f101920fe11c80a88a071754281480d803220323c2c62b0d221cda31fc0190c7e1e1241ec2bd1f1d1f2618d86f68e5b002c496471d907a355a31fc0190c7e1f242d2872d0fc6216c6bf463f803218fa329c81123a918fe3e486530e5a1c7441f81a70b4a224c2c8858f000e10541e484e5201a02b4161863d04d21ddc1218f9d087618fc6b6471d8f921cb438e883f8b4a224c80682c310ce20fa38ec1a70e5a1f242d28889112616442c78653000e10541e484e50e3a0b0c134877704863e7421d8d570c7f092431f8451113f1b5c32d4893a01a1b2a444cdf71c923e5431e420f82a2083c4c7486784d23e423e4c8670fc6006443387c910b7122c334c26b0cd11f2643386530e5a03141a580031afe21843e481d30906105405480170026216c13a8b3c9103175c47648678032219a435cabd015a2b5a433c01310cd194e32987e310d5207e07480d08ca70064329881e90d70064435487d9c8a02b4750486b8e5a194c3a0886b069f13cc81a834f087521ae16190eb0d95219e80688008e834034385465380321cb43a088670b4a0314430865290cf1d042d2872d10ce21ac6dc90990e961edc54382b11b6e36ec27291d490d7004c435874b16e521ae005801310ae2dc44968b7490cf004c42d486180062bd23a0c0190e8120be28e801a8e8316943a0882e8e5b00643c285a10026216c00588610b3218ac433872d10d5219e2d08013001621842cc863110ce2dd443e83fb22b22da243ec00306fa0252435c013002e001c59381ff216a4544434c5ef04b5219e2d08013001621842cc862b08b62dc2281c4130b1a0f9428183c690c3004c2d0885b079a) (ReplayFast.packedGroup 6 0x2d41ae84791086163c4f0436d859a02d41ae858b0b0a06340c8836d06fa181e41791ba86fb02d41ae858b0b0a0cf419f83330d7e0e741be8023003a27440f08627084608744628a8914a62a4c0e589e913aa181c4f1437d831a0644166836d01ba037c340837c8d7f166c347c2cd06fb209c277436d816a0d741b6837d08f2166c17e44798b16161419e818d06660644258828101c10df63c789a486db162c05a862d06ba161419e818d03220db425886a101c21d2440d436d86ba06442c5839d13a2162423c833d031e0cfc17e86bb0b460b0c0f08aa3160a298457081cb1236226405c89e4816b162c2c486bb016a0df400580ad05860b3450d836d0b420f7425787d50e5a0dfc23c8b070d7e0724347907716091a3e34788cc8d7f1684001858b067e45bc312827086db286c35d837d015a02d419e818d0666064435f828101c211fc432884306da40fa432c2c30d7e2c2c5638f9515c11afe166862d0d7e040a417c58b0b0a0cf40c68333032212c4140802301bd0df650d80b50d7606340c88345004a41ac06f85a5110e11fc1be88650596243c4388881105e2c02438c0b520d600940c6819101ba221c12e82cb121e00641658ab3155e21c40d28aa690e309047c98a9a90db06340c7886c90cb16940c6818f10864044432886d9f52047a432c5a510861624165804906b6243c1fb437d804a1aec228837c90871f54166437d831a06441be80de816b1aec2c5833d0672162423d825b016a2a945588025108621944e78aa290cb29541a2835b001a067c02d89f490870cf419f82c315463fcc0ce818306fe07240f08aad110e44045594183872e3fca05ac0b50306093c58887930afb005453e4183815a1aec0c6819103062c4401280dd08bb09741214183815a06340c780b7000204741588244816f06340c890b701bd02d619c833d04b616242c5847b0d76063c0c880b715b2093c22f8935016a232205bc5890b1611ec35d818d06720ccc0c88843049e2c440c180b70182221408082c911ad060e12785890b1611ec0c78191030602ec437418386720cf412d85890b1611ec2c28193031a063c19f819108ba02f458487fd10ca0d6c7f9819d137215f4438851d0762060c436806f152d15f60c8818f031a219419c81070afa47f2421c339067a096c2c4858b08f61fac22f801114d91fae0c6818f126a267c08082448d771aec55542cb859a06340c783390666274c165804902391f5680786bf8bae13ba166c58505991aee0088a6885fb209c4d24299831a064406e80010be2004452240eb87aa07c48d940578d760a6417e85a30b0a064c0c78339067e0ccc20d80eb04361afc0008003000a015c0eb8a4d138a280c50f8fcb0402189403185cb238219dc0d1844a80af0cfc19985850d76106c075821b0b160e8c02b88c513a20d5c1e58fd114ce292458640578b161aec1d18585083603ac0c9818f1522294c5498a8f141a28541c381ff0756213c4a8805714e51afe19f83330b0a1aec20d80eb04360a6486187d50d7e1bd23eac33f0c4e162c1d1834313a21f9c3ea86070fd51afe14c82fd0b461aec2c2841b01d60cfc199821b2186271435f809b06723f2c006820114320f2c4e68a0d144e064c7e8820d14ce00b44214a0d867e189c2c583a30b0a106c5488a5315262a5454783871f491afe19f8339000e00242cc8fcb04021ae44e540eb85320bf42d18193031a0ce419f801f011603ac022803f140e0b8c10046bb85320bf42d1833906661afc1a289c505961aec2cc46bf80360a6417e8a0d094a05e41fd84e5075e1afa506c34505fa271414c85a309de0ce419f89d31f96080402084e50d7e064c0c78f8b00c52716319863113a5221e013818d03221e5425780de883b161420e818d144e221c50680c7138927364e68ab693a328944e88afc9493292458a4a4d83ae167c0e04a4b94ae004454c4a498b1616141ae8387083a0e8c4624a4794ba004454f4a45802a2942512c9d1160a0e1c5304299853207ac8378a24944f103450a8b0c944b064c0c6858508360cfc1998217011e149250dcaa500222992501ca0711d6274a4d2c0af134920be5858b070bea2c0a35fca0314cd13be2c283390b120ccc41742998666161414c85a10ded0a6650d81eb053213bc51288ea89df13bc19c833f04020a6450d834503d61afc512c04514b62a2235fca250b0a06340c78589023e146c35f8fca89df0a6450d8345008223ac4e98a25001a13bc50f4a25867e0ccc10b8193031a000c51249d38b0a162428d89d291d706340c78339066602c44c588ea8533286c19f8333042e0d142c28193031a0ce42c482c90036148428e86351f960804513803f0531289e5448a8b0e9e2a12512c0890a4928864e78aa30022298250dc58506661bd42c2806b08420bf4172833d066609fc2d0834506720cfc3188a1b094a28845048a239f960802504c0070b0a16240208a0894431614035842105fa16841a2863105ca0cf4199827f1436129450f83790326063c19c833f0b32174c10090f100c626e41e58fd115d22adc578826721cd287e2cc8003000216140c6818f0672162419f85d30402272c85c851c943718c42d083450b160cf41ba80950d06000450d86a311da1aec35c801a94370d1419c833f1f960e5c8788200934b161419c8589066602b4417488382a2)) (q (ReplayFast.packedGroup 6 0x6c849436d8036417a1b4c01b21490d0600d9086858b006c162433f803622ba19ec01b11350ce600d88a48667006c45f4303803621ea17ec01b1fd50b9e00d858c85c3006c1a042c98036104c2c6854705910b761f08001000622347e68356859b0f841ad42c98bfa180c0e8c2370c4d03c614680cb006e03c43a281d08537017411a4299833606741ab8ff30bf217342e8859b09b61944154869e8503011c16e4251808a05bc0f7421d82d2279c10bc0df042b0a8407e41938ba6460a0c8c36906ad063e2529116831b175c89f8513000e0f22091c635088d02de2008aa081230f842ea85fc80af12940bc401b842e28840c7819310f2015c2f8803f0a4a085c510818f032621e402b85f1007e1e242c2833f0666087400d82150842063200dc2170326063c510887900ae1e242f88001000e00fc091821d0122066c0c8801b0b0a108412881b523561694513841d110602dc5654251842e28840c7819310f2015c2f88001007e1e240038123043a024400d8333067e086c0e3833d050502465108193031e21e45058a0701220d0c2c2833d06720cfc1998421043606342d19183038e272c12d86b508e2250c33b8654831b06440c68ae91582101c0a8820d1329087610b8a21031e064c43c8057033607247d341239442063c0c9821710f2015c3c48122842f085c007801514a9085e53a801114a10276266809c832f175430141918036292a048c18f032621e404841238326063c43c84ee81db18c434140b780362ad42478ada816b101c801409180ae067a028c9d5106200e4448401b948e02d40cb8a1b144202d40578091032e162c19e818d066606441d180510a4a02dc00d843f01c2037c00080230502110c2c583a3238a0d4c0c9818f00c60ce419e847104b6161419f88eb01da131c2ea907881db0dfc2898a2706c1006e05a80af031a0ce4199819100360ac416488eb000225fc06e40b7816a02bc09180b5015e3f8c2c5819701220e8c02883490b0a0cf40c6818f0b120cfc1998191016e0a041ad80e101ba1e5c222800111d603b429080570bd60fdc2e985bf033503b60c6819101ba00040c9818f06720cfc43c888d04020a644fa8a54816f162c05a819701220e8c01180ed00a302d405783490b0a0cf40c683390b120ccc0c8801d01be037425482810b3e22ec05b8123088a03040288ffb042e011c1ad85211f960fda028c33906660142091c3390666006c091844c816f063405a8191015e007406f833306920ce421f89d91391024605a80af012206440c6800101be037412e8ff3087e199a048c18d06720ccc0c880b7043a094407089c901223fca128c21d016e085c05a80af0692161419e8193067216241998281095218cc227852104a20a6c02b86168537162476742518ba6094210ec0b5015e06340c8821d095218cc070829b089d0b2e1f08356853718cc1a48357076e094633e8598843b02dc10b80b5067a063419c833303220a0407089c9087e3fca10bc0b5015e0d2418140c18b3e3eda05bc8eb016b1aec05b801d00460014001800101820db405a835d067a06340c7833f0666085c08e811f09da06740cf81e105c21c7416542178b16162419f83330d1e166c1b9821d074611ec7f989d1118a27bc54640b7842e03041b680b506ba03142c5833d0672162419f80b7015a0b0c23d825b0d1e166c313829b08be093c3f58a05158e2b54309835b04a221aa14dc5890b1611ec3038aa284a30f8427740b78536085c05b825106da162c2c4847b14aa064c19c89cf001e2a8c53a834306b608fc30b429b842e02dc0c9818f14aa273c0078aa314ea21e45044251831a064406e825d01be11fc436804900ae244210bc251015a0b2c05a835d0b160a6c1d18251059a02d41b680c123720d7410b429b859a02d41b680c104a246e432f835d042e0a6a166c36d06860b3458442178b36209c58b86310b0a064c0c6833f06663f2c58e841b042e449c0478a9685372bac062858b067a063c19c833f03221a8c58c8a6d03c20e1c0e5891b113227ac267829b0d1a1e34388874d04b6275a166c0191561094605a836d01820b34173825106ba162c2c2818d067e0ccc0c884ef068e175c17e80df003a1c742118a97043a0e8c5368b19070e231217ec4ef01820b3433d882685cf162c2c482c308f62ac4584835b07960b9c83d8b1685cf064c0c788790af909460c6819104fa168c17e897281830db405a835d0b1616140c68589032212c4070825d105e02b423d80c107f61aec161825116462c24243835f1fe509462c4858b08f61614123903705622a8c00d825106b5030605a835d08f203040c8818d0b16161425880e1105e02b4166875f016a0d740c8818d0b16161425880e1105e1624056825d0a3a199a060c0b506ba06440c6858b0b0a12c4070882f015a0db40628339067a096c2c4858b08f61a7c1ae8193031a063c1998191059219fc1ce89d106fa26a45098a11127e211c50b88d114021574215853501820b9a1bec37d05860aec563467f8b12162c23d835d0c0f0e8c7f9437d85762b421b6c0b506ba162c2c2818d03220db4056860706da02b40c6818f06fa000408e811f0d7a0db405682ca86fb0db40c68191015a037433f80de86db06440c6868101c20df41b6867b10851a061be836d0cfa210a333c66700350df61b68343059a) (q (ReplayFast.packedGroup 6 0x225e1ce835a906b0e5c4c545938dae20d40bec1d10bf90236045817d011914e6003870a8a6f10c43a845318a6214dc299853512c114de298895d0a7628da298c5310a6e14e44b54553800a164c18485529067002c004893089c72f441618bf4855f138c15786a08073277444b80391065116e6c48d8f08b6360a4e6c4d3094223342a582e686d71ad41b549cb88023dfa4a5c94b23921a724e4c92f0c463e6a44fc62d113d255e2388956938b0a0427649a7934e071c8d1830a933f0ba401385a50af2269c4cf49b9808e0f9a4dac44f089a26c624f89ad88da0b9a4d4c3df08260e742d0872f05cd269603191e700c9267e8d182e0933b165432c49958b2219623f5c5a10fd5262e1bd88d106f112d61bd84b506f114b62b780870a59261630e837f20ae45fa4c1c01d117525fe07190f30d0525f62c8897b838a06740e181b90335240e00f89028ceb084c8c0464d880644921c0c2bd03cd0d462d181d504ee070203cc01900262d8c00c801300f224245ba40798032004c03c82c30cea02c44be431f88f20b8406cc1d3033501e618f801900260d2c494897b16c6036403c8b6d2292075c2cf820503d607ec0ce802704b62d9c324829d22ce2d7c89a80ed222e0dfc5b990c70ce901e600c801301b22dc41a589290b5219345b3838106c20fec03c867508b63e741a884e507960ea443f8b6880f3006400980d9069624a403c900d16bd193618f897b069624a4009801902f205742d280271f9a45bc021804109b22da45af8369203a19d206cc31f0032004c1a5892912f619345b980d916da40345af9117008219d44068fbf16cd20361c090c681b325ec0098019040a009c0118b6716ba123c06c464d8c5a0c7c4bd80130032168c4138b690c9a3f2c5b7906107f610040bc8b668c9b25ec00c8013068a16145b3864d16d90c7e009801912f60d2c494831f004e0d142d2880d12fe19d2406c01900260d2c49482c3001a01044068b5e92ff21d423ecb5f0e7e2d8a18fc019002611fc5b380d98032004c4bd91e516da452410281eb003e41bc5a040798c6a02c488b81cf10ea010428b84d10a82036423e831f21ba15240318079023d25f65af900d16c525ee00c8013043e2d82494c92912f62d940078c2c92f700540088b3092bf0cb412d494f8cea2f3c0088d989283005c49fcb250022304249ece3f1c5a069471d493b9d323a540d28e9090cb219404a4939808e432a49bc5a1094a113c49ac44b012a158429e918d05cd137627084dd0b0e24ce7f983f48b770b84222914f033d13be02184ee891b0ba42dd442d885a1232482c6f9084a3852378c6f10ac615a422448eb89be1a7a46bc59d0c4a172a468c56706d923261cb859d094a18cc1bd83750006060c398844e918b16147e2441d80860f9a14fc309033e067414f841c917f12b4209837690db18cc226844b09f61254173422f809214543018241045e0d4c1b78448845f0f7c7f9846905ce127c2098374837701fc11741b9837206ec43648af8b4a40c211cc27704f611e2053c239014d22b61349090914b44bc1ac815c9143175c3168102870b09f404d838501cd226e876916e91333a0c0218c5a911f268c447430da30209e418b8972823f047c186812481b3000488b81cf092e036423e85491315225618180949123144c2264139855a0f8c1fd8fa081cb351415d80b90a6a039409c412d847604b2446c4d306ce0e8a26ac4d502ba108a445c32d066e086a115c28b04560cb410d47978ac21082274c797105e350a193c4e9064e0ca425dc4bb01e9061e0c3853b15a608a20adc23b02b5221e1cd8ff2910b1a6c17347b3873e10643d948818aca05fa215c11d0242012428d406f830a10ac0378880910703f417382a10ace039a440c55d0e050c36186818090e7151417340c790e6031c45080cd1129031e06380c913b521ce4c18873019625ea43dc6330942113a43cc40501cd0c2e174830b05c121c601385a5038640c40ce819b10db0c44340486b911a0b5c19982ca90cb3e6c2e882ac908f0f8c175464b88e2192a421c603094e009420a84130892118c2c5483189be0b9a417c26b1115206e8938df68fd712ac04a47d597720e045dd47c5870e0e2c770479784ce09a46aa478d85760af47564789933a05fa3bdc77b190e0aec632477b85820af462b476d854e3f6a3afc5610f651d360bc87458ac20b9a398c5610a7a1c7623482e68e23001c00080950b22112a10ac0df01ce137410a45f7803a05a406f421d803a08722a7c0250bed0be62a782f9029118562258615089d1c2e317847100351afe1a486351f9512c626884b08d773a6c15e8e688bc317844f6468f8bae0e2200dc01b08951a3617482e08037006c499468180361f1233fc01b136919f600d894e8cf7006c49e4667803624e22abc01b0aad192e00d895e8c07006c4a045f1803626122e8c01b127516ee00d85ba8b7f006c4d6458d803624da2c5c01b12f9162600d89b08b0b006c385457d803624121f8c01b07e1140e00d85028a8f006c398452580361dea280c01b0ed913be00d850087cf006c1f343d380360f4a276c01b23b10c1600d8304899f006c456447980363fd2222c01b23110c0600d830086b3006c1ac443f8036192a20ec01b22710bfe00d82fe85db006c176439d803644ea175c01b05d50df600d910886e7) (ReplayFast.packedGroup 6 0xb047be44bf80222e6a25ec3950e5d12ee15591a48933126478684f71df9126627984f51e0911966c5801518fd1186121825d08b7071c0e2820303921df47fb44579b8202c46b444338e0e02b40588e3c88630f8c3b0442f80222f2a1eac1f107a910b60088b4a825b099c09644298b9e1722212c20d041233ca205c4fb05cd01563488683062a01521fac6570cb6136c3a343ef8316077c0ee82e087d3000400380e2876313642f8439186262b9a1c2c08322250d361148353034600843d9433984fa3fa2194c53d231a1d32193c1d720610c96249823112ad0c6e0118384851f02bc4214069851e01a215cc5a52039031e31b80c6813f0ae404f43078162257216dc4df09a90b663e287d4843b02b410e42b9818a1efa0bec17d033d094e26c8252845f02c411742af8f2a18e214dc025117d0a5e31a8890851b02b42fb423d8016166211bc01f131908c629f87448453136443942278ae21f22112c5a10ed108862cd81c5046207020fcc5690d05062e12c86df0699062605680de830f43841f781ff00da42d40ad8fe102f90616898875882fb066c1ad83570d66056c30241678006057e2ce8834828f166c14a86910b9d04b61358ec881e3000c00381ee81cb167c40e40cd8a7e15841d8851b016225c2064c49905cd031e22d845f08c23b9205cce0904d2393204fcdd704d2379a04ec26f1e3501c66c28011177501be1a0907e80a31444173400580a204b431686d70caa001411b887680a304b400285f906aa00ee0ff8928806f15a44084005825a1b5c2e985fd0076001401b88cd0a0a18b432a869b05ce14342cc85bd03fe3fcc066403b8dae174c2fe862d0caa00dc34d8005119a141444f82a9025a0b9c2cc85bd0d1a07e449986d702bd00e62b186c2806f1b5c2e985fd113e04b431686550552176c31b86a501ca1a8415787991292160c25e837d02ce3fcc0a383e9031a19bc232829b006e06540c286530f921bdc35e808f062a0384063803b00720144106852e80772ddc594812b16b900de23280370076062401e809f00de03c405c8559084e02740388862817325940648a3a80e306242ac809d12ee27fc29a80b900e20c9a078c96f148203263b986c9045101be42f8969147e28f451c84310df201ba04fc03d0b5e2e6c8068bc0807705f4218803b10de23d447b88f311d21bf4037c559030d00ee218818b007623ec47c80f111dd00ee01d8431044a062c37e85af085e30045fa8bd10f02115c389875b0e12027c1c8840b1f3d00de232803702fa237447288df11c2236c0c58220806f0624232823d0f9200dc5178851145a28a451889f9137a1bf429d806e806f14d405c803710aa28cc51a8a2b13f6270437c806f860e032403740378dfa00dc420884f105210a4183807310a606242ac80c90e0500de1138297006e264c21984ba847b205c4ac895112aa256c4a98221886603c62ac80f0830b247448d880f123e24844928559084e062c04e417d900e1ff4402880313d6202a0b3c6d701ca252444f862d0caa0aa435085d30bfa059c36183b1028f04b47f981ff028d059e31686d70caa227c15480e50d42160c408415f812224a2072c6d7113e04b4177862d0caa0aa407286eb05c103c625f809c81cb07dc096409d8df214cc04e4005825a18b436b834706920c6c00280e501e1051e2c383f481e3174c36185630a3a14fc0be40e58c5a1b5c44f8655025a0aa41878444819b14fc1fa409d8ea2057c3664005913e04b4177862d0dae195415486ed046e0b8417d85c10b8617e434d88cd0b52002418d8349000a002c1a285d30bb618dc352806d028e221436190a30ac6059c1be88b50f92024c19c823d027a061415c809d0f721f943ef87db0f821f7426686f9084a061a04ec09d0f621eac3d3879f0f461e943d487a105b6131414680cd0172039204ec531013a1be4194857b0ff21f4c3ec87c70f7a02e4078409d83160c940af86cd0fda1f5c3e987d90f8e1fcc3de84c104420a3416c809d08590c96192853705b61fb215cc2b90ab61f2a192c5370fa20c943dd45378316130429b41858a621f343f887fb0fee1fd43d687e90fc21f0c0c2855d020213144824885825a1bb436b889f05de18b432a82a9046e0c3c17046ed8c5a1b5c44f8655055204b41a183470ba617f44d0844500da0fd418790128a0b160429f86528637227c096819506350df618c837c863718b436b8655113e0aa409682ef0ba614142fe800b001211140369155061e0c6c08e45058ba61b5c3168237058a0b8436186ed0a0a221431349ef84b20b824f6c53f0abe0b9a346d1d50dda1a3221bcccf003210da4f5c559084e1be40c3412d8c5a1b5c32a85d30bfe04b40cd49e98b4212941ba49e5936a258628582e68c730f74257859d004a09f404d863901ce171c18b896093c709ec13b82e08edf00842d0876e93c3175c28983c093bb0f8416584d906b5234600188d106f520c625284130b420b9c41884db06f6000c43643d587aa082a4edc20d19c9179630985e493af18cc22749d59d6e37b24e9c4ed06b5221e26d888693a30aac7ed49cf870e02823acc0270eb1262e14182e1046e09c2287c50f055925ae011820492c30b9425785a101da45124aec51500923f7c1e1859508261134227811f09a2152417341838b3a0e5c2e484db030524c636b86d907ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8c0a490d88537175c49c850d093610548c2802105360e741bb416187c628740b0833306ad213e1bf91008a6314c447383e3143a0ccc0b045318086239c2988f9a8b1b16343d5475ba1ba1d6a426cc9d002a36a2421c0af13051c0e05787028607462c1814461804e1182420c489158920d615e8777039a07a2418c027068120ae24a8b9c905335b440ec0111745205e5c880111ab5204600f88ba8ea31d44118480f974200446b5480b8c6a1f1a305d1590c162b12042c34504fa0212403c0c90e6d1fce25487f28f0b00446ac4055894a18cc02a80030f09201620091588fbb13b432a44958802448a1b5c7dd0c661254349836a8f7b1294319813b0896158c2634341894a135404a83410f7a423c1814803870e2ae202ac4a500aa04ea3bec1e3209e455a0c1d1c31f2e060c84442318efa08c23fec3431f951fee2438ac486f300841bc837a8f8f009425382b3015e24d218dc0dd22b6038a172c445109902161c780270f2a0b9425787c7001a02142b7831a8967168c34181f90a46026c1b6c4b306d91fe64f182e106320e3a305c3fb0c151fde0e48759115e080c12e88b28feb114479044aba3661b1c1e5911887df1684001837b09560db2138c48720a9062e0c583ef05c2187c13843218b4618cc1a4859903ae0814190819d229a192c12d47f38b4618cc1a480af1fc6275c2cc85630d72131a19fc7ab2106158c19f47f1918644d23eec4710c0d08c632587ab2106135411880948efb129424f849308e21df417343798fba0de23f6c02704091fae5cb80111ac11b7e31986de8fd3121c7e3446f89fa11ba333ccf921050fe61fc83f708d2175c33347e5894e02bc224438b870e0e2c64447e18d220e8a3efc0111aa91f7624985008fb70aec49647d99106037a3ebc83d1c6d1f5627884f71cd11e263c480de8cf718cc226867b13ad046e189811b11011f463e887d3857a0aec75447d19e320b047364797841627dc83b454188421e5c2a04565815e129c08986fd0b2215944d6844a8f9b129c0578025042d0a8607e80f905421f023e5cfe102f91f262398f9a8f8f12bc07345078c6621b4283844c8f8b02c48e68fde8133175404882d7013218023e1c5d5128d1e961ab835b040a13641d1409985ee02623ccc3150f4a4512397c7990e5d0f0e05784a3003a05d410a4307809214547ef83c30eca0c1a3e0c0af1f451efe021886a8e8f16042c1847a8c2b11b420582e7078e1d1c003844e86eb11b44d8806f13ca18541ba479988d20e541aa472f8f7e1e64209872e8f7f1e7c2c7859506b611a423687b105ce113c209800301291d163a29184842f085c07347b381621ecc1a9839512c211223dec6330b4204ec223835311a11eee057801d04291a861a081228553164417986a1066a0aa48b542f38b22265417986548f7300747ff47b38a7e151422447b188d2102a3a2c58f069d04ce09987450dc91eb63d682bb05823bea3d6ce65057a3a3a179c2f30dc90bbe88782ef04011eae238862f088d150622784490c5e15023d4c5a10c6620c439c47a7910e1da23c8c19f22a21e423d2c8270ded1e8e26889ac8f433f5c3e7479f893e124c28189b106b51e6620583c086df010c0c8800d06de24ba119c23320151e0619e892e83db011c20582e707860f4c86e80b103d9180e0588602860f1054183477d8c5e1f3c2a5908286574234173429b8bae00840238939082a0cac2af8519143a0a6c0f640c9895603223b9cf750c263dc23b4c59d072e10a23adc42313c11d461cb90948b1b14e4841858d212907b604680ab03da0cc4885450387be0b9a1f2c04907ca1754024850307890f962ea83e513da155a2e8c59d0d7d0d9e2ea82cd07c217441e0836705951d1e2af856707811d16179819e8e5f423c173449ba30a14fc49c429b804a105414d849b06ed03c61ca802505ce1404256817501e2037a24dc49b05cd1c9e822905922011c4e23880048e1330a40088b2c8e0f0fac84747038c6a0b9c1a084a3089d1bf615984a70b22043a37cc40d06c11bb62d2844b0652113a1ccc59d07320dea36fc5a302761294194844a8c07012428a86028603174418046cd80223682216c42d196d1b2603c8b7d0022351a35ec1151cc51ace62c80151ab91a6e0088dbc8d1b005c62b466b802e30fa205c507081519961f282e68ca719ac16082bd1cc518e60078c1c8c132d2c0078c168bfb01e45eb45f780222fea2f8cd6b003239fa2f7c9870202234a2e7cb49040e2e922e4c10f095a0b9a1ccc39905cd170e00382e10bde15f22e0c1d303aa0b822dec1d303aa27bc2be45af808e0f844ee82d706b622ac4e2847a8547054c15188eb06f516a688086091f8d165e31686db0cad15ee7f989b706ad15c624c882b1cd213c4393455d833607ac1c0455b890e1e2a2acc46309b20b9a194c027065114ee02480b107cd034e24480d2861717ec46c42a5854a0c2a259c4d309650c862c781db0d32172c2cb859522920d4419091348a6f0d1c7d64535959e01140208c12877b1a1c33243058dba17fa0c8c003000e0f8c7cd830510fe06448c68415082620dc173430580060c142c783bd10c914ce0038f9b125e14c650e846309b214be20b82e6892b11ac24a84468a3b000c25e800706f21fac1ce82e711560f0a282c2c111c5136e2eb900e89ab0e54249837a8983) (ReplayFast.packedGroup 6 0x1dfc3de4375815e1e4c1ba46df8a161f8c36446cd8d9a2f5a0e5c3a703960c0c45983a703960c0c2d086330f8e1b2446989210dbe1ef41df8aa104ce0fec02b850a8f7b01e45c980111ab91b7e2d086330f8e1b2405886df0a1b0454285c07904c10c0e25285a10a161ef400184bd06060252285c5a1094a18cc3e380b1113e04ec22580010a1611a444041cb83960e9c15088b303960e9c150850d039524fe03c88f5974e003c63445cf857607a20e5c1cb0b9e23ce5a18011195d173e4ae81cb11ea246c0c388f30fc6342c2e78b48923724fc00a800f168123d64ae81cb074e25840c3908d11e60aa447a85a5004e21c445284d510ea07241bf82e7093e05e41fd89051236258e5a480111969246e550891b1a7d23d64ae8961030e23cc0e58285168e33f467d8cf1002209ac1df88f492c325740e5896111ce258c60a80151969258e452837f10e207242d287ed04622392473c8e716b125865a3800f182525760e588b292a733fc0098b488fbf250430445fd96f600446a241cba24217f40e583a70d92061c47982a912a61f7c5c5495392a221c445281c906fe2a0c8808b890022354a4a8cb790022350a2fec1cb09df13bc0088015165113be5ae800f184911965bc800f1881072e2fe846512a2254c0c388f309de2f1c78881cb1f4d254e2fe895312b1256e03c8bb892b33bb44aac013178d254e834846492a317f44a3cfb3165e00545b144658bfa0e9c2328921030e23cc1548a71126624dc43888a5127307241bf9101178a00446c74937974a24d60088d6e92672f1c0088d90925b00446c5492180f22ee40088d8288cb01e449089250fda21c445281c906fe119449685a5046244045e2800f190524b64738bc6924b2e940078c6692432ee448fc00f18ed23de4098b3f002a2dd2409c00f002230f22fec7e30bfa204c47b818711e6242c2d288710462072448d8c0f0022375248dc91b0022300c3988c0c9237372c3988dd292172edc0088d8091ef23842d287ed10e2229411881c906fe23944738c0e91c32edc0078c74902717f4470818711e623dc0138871114a21d40e4837f1026241647d8011173a41dc5cd48fb9ace41dc6b248f7850a23dc47ccbb5002235fa47bc26b077e23d40088b8f10ea192c81b8bb291eb3564846818710ea192c6bc8d7b0dc2252c6be86c70d0e283a479c15f0c961e9a470c8e10b4a1fb443888a5046207241bf88e511d3239c59e801516e5239e00780111875239647288e7002a2ce48808b3a91cf2db48808b7091cb003c0088c390e6230d2470c7b711bf2ed40078c7291bb2e3c0078c5491b71c2400a88d9801e2d822fec5fd11a701e446148c797b222b60078c968fb33b2400c8d7e8bfb1f642fe8011002636823ecc26b077e22b44948079174e1f645c948ad801e00440098c2d1ae235743ecc02710e91cc613585a88d3f333466c8cd7115a2d0a154c62f210611c417e869f02660a443e7844711560aa22e7cd0704de42422a0c19d137e067a286c3a7118e139428685910565143605785408543009405784a705421644227873100350a8601280af094e044c15084d5231615bc3ec43fd833a0ff40cf44ef84de03140d0906709de42442e742fd8d3e08c2150c1130a9e009405784a709aa0bf43c482a10a1a03f23d3c7a7030523362c3858309260e62464cc070022373a461cbd90022368a40dc81b199519062288640917f07c483748bb89c21e2245ac0270b4a071c0e1825d039216a2398c73108d2159410b4821a2de160c2104799894e02bc88b83748cc31984321461588d2185222dc02708b51e0e2d087828bdf18ac41040558b3601521a0c5a1068104a609485ee8adb15b43cc451d87c21f0a04cc3e101310da62d0851c864b0c944a1428f851e1bf215cc0270571076e0ed869c8537059c1b44149853605221fcc3e307f120c62d28830916701e4216454b88d226c2099c54b02650d3626c834c85b7160c16d475f8abe1d7a44fc633126d1f1628a87c4832f0f840cb436f868a0dba448c3df06b50ca62d2832890ff0d247fc44bd8b4212f2193c5d31215094e2a28252854b167c193422f845e0c1a116c22d05491da62d189888b27174c2c944ff816213fa34fc64b10fd060e2ce81830ed2189419d869e8a83129c2a0810e910f35e40088bae909713dc42548858022372a441cbd10f6700446cd44ff93ca13fc4da42fd804a129c26a87b30f9a15bc17e41db8d3e427c0ed88ae91030b9c05884ff0892152408f42fda11e0bf243fd06520e2127c21040c38916030c21c48778c6a0acc27e885090df27644b3486d9b4e18fc6cc48659de602bc6ff4863802a3262237c04508dd1b0e1a189d888df0d147c243738b3a11bc1b98378806f00dc361485f890e122470d485597a617d45eb48538022361a428c4690e050dd631a80250566129c284844b0f1208548f0832f11010da62ce8635072e0da423483748ccb38d44648e1089df38148348f10879318c42d087fc867b18d428985d7000e09cc1e483f907be111c19e8ff286e3159c1b88422831b06344f0849709461992199c333125d05261f1804302920cdc05482f48293010c0a484ee8f4716844134411890e10422b4c1f104151436197817e893743644b180a887f315141f085130936001c1fc449ba27e02362b487a280bb017404641498b0e)) (q (ReplayFast.packedGroup 6 0x52c09684a7227e04ec0e5414b831e05442fe8025015e129c2ce84770a9e16e420587890fca478c167819c8277063c0778057015e009444f812d094e44fc29b815102760afc123825d0f8209140a78249021a139415986fd02961d943f28591070a0ed48c6832d0662067c1648200827733f47ca8d3e825b063c0a885fd004a02bc25385a50275015e077805702ca04b466e8cdf0fc63322096c12d031e1e8c02b80ef201a072e67884c31a1904b609680ef02ca337c096805701de059466e809f0e7904b6077818f025a1cbc1f1891a82b3082c69e412d81de015c0968d0b19e2422c39e412d81de015c09682bf02b233647c78cca82b30afc84c87e319f504b6077805706ea15ca02bc0ef031e13040e5812d00ae056466f8ced19de1edc6644159831e03bc096900d12a504b63cf839d0e5d03be09680ef031e0f7c397879f073a17f411781591ce239448348dd882b304b40c780ef07be1e7c39783e3073a17f4117809f1f222372096c0ef031e1e7c39783e3073a04b40ac84c31249056615f88e2825b063c077879f0e5e0f8c28688f6822b003c5bd40ef86ea0454077812d0b4218cc3e3820e825b03bc096811506ea063c0ac8151040e44847284207831e0544103886713b63ab2103c9db1cc105660b28de71bd2376441e8dd682a31454024814b8eca0a3a077c12d022a0dd407f82d102a208a42d086330f8e03bc6f584c31c1903be2d086330f8e03fc252916d0cbe086421a835d05760a8410381ab13e6264412e825f0032004c0ac868309221d9c0a580ef027a22c2150c5051bf508a61ba812d0efe0a8410388f10efe0dd41148151004a063c0578537002e321a150c5051d7908a61ba812d022a08a46f58e0d040e23c2114c2bb04523de46fc422990ce27520a8c0ff025a0dd4212865303d104b608a8375031e16940138151041e129c057812c841f05946f489db1bb104b62c581130a9e1f140964151822a054405786c882a303fc01385a5022a063c29b86d3094e04ee089854f025b08141d28413117504561ba80c502ca045402b812d04521af4729412d818a059408a85a1094a18cc8b6818f06ea015c0a8812d041e04ec22584fb0f520adc2054285865e1bd2107c0c502ca1684252863322da0b440c783450006069c39b80950b3204f42ea87d10ada3eba096c21905a21094329899080af18cc2528027040a015c0ae873705b60e9208ac20f025a04544aa80191101045676481151dd904b6062820f02ca0dd403c812c8453004c8728115172105960c78515060e02c402481650eea113c209862f023e088c8a890d7033d05960c7804901620c1c28a8493093e0f941e9811f0a9a155c2ca844d13320ff2096c0c5050a0594096420f818a072c1ba807909f9072e013818f01620124114412d8432109432f820f025a219c729418f839618440e5880b05420aa470082a910160a841a581cb0792199471a85a10606063c1188d4b0fd615d471943c98552202c15081cb07921f5c6f885a50fda21c445282311c5e07241bf91011c650f26154880b0542072c1e488671be10f260e582a910160a8414d8e2f0c6a0d142d28871114a3f2c0e4837f20ee38c217ecbf3002236ea154c80b07920c0c0e5860320d2072c40582a91d6616943f68871114a0bf477f81c906fe440478042a987920aa40e5826b048e0af437642a98396202c18182a905fa061c2d28c6d002a35d21e4c1cb07921a7a417c01117790f26405882f0fc6072c1e48eb310623c0a1e4c1cb0c6a21d41a283c91f96169476b4875839621d476b900d031e1faa43ac29b039621c4452883103920dfc7b490771ed520be834882f0396202c32f829b10363aca417c26b1043090c12488d5033d202e0e5879980f21d5e5e680111b2d1c7600b8ca68ddb3db481b8dba8d3f214c5de45079dc6004c5de43df8f3e1cbc1f1850d07be1ea41b489e906a6141a301cbf1002236e22fec72f0f3e02bc2c5859105661ec4225458b804a02bc04a854f076a3f321cec15d02f2104c1ce450d867a44fa1d9ca77116908a63018515060e08a42ca85470826047c2a6858b05ce124c2244229860e14543768103089a127c1d98229225d142647585ca89fb194c47144c18bae18d4081426f89ee13020e5c26f0b42072c31a834509fa24841a080030b321ae409d44fd839609bc25286350a1a0d04001813b0896142427e871c8a1b072c13785a110160e9c36488b30a1a12942d080270fda208402b426f84de251c13781cb0f321a7c2fe46df80222dea34fc3a703961b7c14d826f1036061c34f801117862f045d287571691206e2d28871114a24cc538823112711a7e65a8d9120d235ba137c1cb0f3209bc27781cb0dbe1e64137882f074e0a6c0c3881b22421a7a417c3a7053618d42d2802710e222943fe887503920dfc806890484df072c36f83a7053609bc474882f1236239400a81150e1123963f188d991b230a2417c5a510e2229411881c906fe2392137c6df039625744b0818704de2594008882e92cb2d1c3a78b4484df09bc00887e3224e2ec24b0c6350162073c28b84691369257636f85a5004e135484682e7093e2252417ccb3198a3e54658426f905e09ba440c1151afd09be3bf8f911ab1083e7768e631d5e09bc107412d825a05444c746df83960dd649488b312420dd436f802710ea) (ReplayFast.packedGroup 6 0x175c2a3841311a2156444b42af9a420b0c68740ff855e03fa1e9c25f01f61fca1e4c02500e10ef615a832a876b2f0c0088d8c8147028c30b43b380222f72002c5d30c5a001436b803909d90e665f480111b61074620088c0832f065c0e880908713053c447438580222f921bdcdaf00222f9a1bcc01117f90dde71c8803170509fe1a3827e86eb12242078ff086e714242e64367891e207a1afc01f09090d3612c865a83df011c20b81ee846302bc118422f815e08ba1a0c9b90bae14cc19e432987c2164a192c62306b506160c2823b0c4d0c1e11284ed05210ace13e82b285230a44815822505cd0c0e2a1851a85b70d9c16b832905990b261e8907a856f02c428a867a84bf0d24057825e8567168c011833901c612ec2c442a98b06159c2b7821685430e6c2cd869708510a6e2c385830a350a3e31586930fb90a3627a82bf0d590a162cf86be84ff17543da4269868e097e0238f8284ab11fc1af42318952275a117c5a30c66008c13e84a912fd08a6206820d15f5087610e836081f7007c07d421d805e01d210cc3e10baa18d430a8254841f1b1c2f34209816214544ab420788be191a0efc901125d076e20b850e831f10343384183881a477a0b7c0070b5e21aa0b4c3e1210501be234806e826f01041f6882482271e5413e89c281ff16843ca83dd095e09f444d40e5911e1d62043c45f010d022e1a285a105c5021e127904480ab011401287b9012a022c0b78966804b015405784a7004a00840438415069e1d141bb8591069a112a043c18f02261fac02a80af004a00841a280ff026e044c283802500420154057889f0226021c0728169068a3e0449f81830e3a3cca0c1c26903063e3a089c21f022504de09b800d00aa129c01280830aca11a4388413780aa02bc253802500420d1406f87cd0f7604dc3f241a7801e1dea089c079074e0394012802100aa02bc25383450226250c572800d03b6069c8068e611ab21abc72e41db80aa129c01280210b4a05e426a80830f99044e1d380e5004a008402a80af113e129c0438ecb1d923abc0b48ec703b63b0c2ce847702260fec10e8aa11ca5076e1de825d13ce394c15f913682d3039402a80af094e0094010862f0e66112c3af84c702d20852043c055094e0094010817903b611dc86180870f99076e02a80af094e009401085a502f205748b784190b0e4634270828d0ef103960128055015e129c31a844b10ee00840ed405789be077c1034055804a008402b85a1094a0dec3b786330412039439c805503bf1a642e3881881cb015c2528025004208941048399119a227c00386330ba21a84292854910e603940ef819d041e0bbc0cd420f833a018c03380a303f61a9c46b41df8f06077c375827e8413009401080570b4212941bd876f044a18cc104873909be081c118916e841318cc2d08345004a00842cc84a5068245bc8c686b9088d081e14286a283db00446d941db868a3e0449441cb80222ed20c1c2bf0dd904b65d580111ae903be6bd80111761015e077818300ae072c4ac40ef830603bc02b81cb1bfa004c5bd40ef9012015c0128021025a0e5c0b3906520e203bc2a5832506a9076615e82bb1bd1072e2ce875101df009401088cd0b3a0e5c832854b06aa03bc1bc41a79ca23acc4258ebc80af060c02b89370412069c702905b16f5069e02b8183126e20244994183804a008407d818321d61f8c3a78de68307009401080fb00ae060c8068dd68307015c47c909702a31e145c7414b843e37aa096c12d00ae43f2096c025004203ec09680570296379c3a78df88297015c87589d4825b015c012802101f604b43ec874f0be104b6404812c827708ec896412da12e439202bc13b025a015a077c3eb0305015e07780250042015c07d881681df03bc2d2813b046200940108057029603ec6f08de71bd2379415e83b28297009401080fb01de169409d8231004a008402b88710392203c2d288351d461cc4755413b831e015c3de40ef80ae169401280210c6a04ec077815109aa1ff411884ff1bca37646f08d410296378a0a8c0ef00ae05440c7cae50049054631a85a5004a00841a28ddb1f96378c0d38f810cd503be02b813b0c6a1694012802101de13543fe84ff02a221c44528e6b1cda05960e490ac82a316941188871114a07241bf88fb02a23a8483b8ea682a309ac0a890371d3d054683b87311d4903be02b80ef02a104ee012802103b2149c2e8813b00490546012802101f618d42d2802500420d147318fcb1cda069c7c0868c81df015c0778025004203ec2f840ef81de1ef209dc1d710c2235c1b981da81df445c23f866880af03bc09d805702a238044258e0c82a300940108916827703bc02b85a5004a008431a813b05361ff4118873f1c1638147038e09116a116c0d688708297093c230413b81de015c36440ef8b4a0094010841507120d3c2ca8493093e07b202bc5a5004a008402b80ef0ea204b409d8917126504ee84b8871114a07241bf813b22023c4c4258efe82773c744258f00825b1694012802109aa1d440ed839706f21c1c21440ef80ae0094010829b122e206a02bc0ef00f2009401085a500ad03be84b892080af1cfc7764025831e03bc02b84a7015e00940a8913f113e04b40a5813b19ce33b46778cdd19be09a41de8ceb0e66139415e86ac8277063c0778057015e))) (q (q (ReplayFast.packedGroup 6 0xe8420f84eb0fce10042e24425872e0b2c3d343c792c6023448483c687f3204c5ad430386060dc21e3cb5b0022331a1e2c61718350c0e0d180b10789068e10f90a70c5e023401283c5000e000c10288b308e2420c7f983a30b0e0554290830303450e0e1c183871a290f1638588b286e32d5c66142d7859a0f841e242738436187c2e5423d8a2a0124058870b05ae109427f406f815e18d400d846d00dd02360468025215505860088b4c811b02344e588b2811b1844012808d0f2a4322046c79502c208f420e8609011a1e740b0823d083a44fc23f91e5002e307a11ec795015e10da0b0c08d02c2144c139823d000e20e41fd8fd4847b1e5420e87de82c31e542eb86350b4621fc11e816084e70dc41fd827286e31e5468d85131072010c4a04273811a1e5468d879d15ee34e2046c21f0c6a02340038cb3092e144c13987af10720dc422383f9078d125e10f8cf719660f1c10f8025139633d21e3c01919e5058631a80250a260a5c89f887b0eb6177a046c21f004a33d431a8497078e175c0b0808c892f087c679802519ea18d400b8c13083a0f1a221c19d033e07f42e0406f815e1c0c24b806e880b0aac07e43c18782110c3b7433787360cda153c0dd01ce101415387328d7b013c494431b8dba096a18bc21b06360cbc18b88788a8f008c2a345418a821af412d81e122990aae15382ab03391ea614e896c8f3f09242bb479d8b3e1eba3cac525011916f681c85bd0a610d561f0846906a91e1600a8c6a8f0305cc447477985be09e4222406f8c6a01bc2254775a07211140cd819f04b217023b7c47b136e22ac1e04767a03242840cf4765975e003c63847618ec2061c596801516c11d860c3875f802223623a8c0111af11d3e2928464878f127c67b43c5878e45ec1e245dd8bba0f1a297c5a1068a1ed2218cc6f001e2eb20a4c43102910ec60088bd8855b3e6c49787c908ea14bc1d882ac8e8b00445df406580860f8c41f80648a1f010c1f18f9b125e064423a8fcd09da143c2494693861e4752235c62b0d2611ac32a47439a0e082c68446959776003c63c43bd802a2ce219fc3bd067d0416315819f020a15021dec4a10779077685d84790a62067c0ee89ee8277174c36b86bf00da07fc09d85fe820b1a54082473d801e2db239cc00f186d1cce15581988e5f2cbc4018c7e8e3b00445e1434f804a0d3a388c2a1072e15ea383cf9b08d2135429787b105591bd61a486f48dfb1af486046f5815e1bb600e8f808dc7352c0088b808817102c48a46bd8676443c2a046b9833e06742a0833522191a9e31f8c36821b13cc086454d83921e5a093c54d024d1a8e3518b648be700442f944b1a3c603f426e835a84eb466c2588ff2809f0444027827500da245441f46a397aa2f2c8f78bd68d330f840cb835b128a05f2346c6871ec119ee1a385d50b31188e5b385f3801e30ba192c32506ad0dbe0aa85f2869f010c7cd836f09220f8c4978623069e20da335c16d011119a65ed8665802236922fec5fd0c8f2cd40088c308c7f00540078b6e8c2f005465d4233833e08cc0ce43fd87fa0bc42f346159156146a2fec015001e2da22f8c747113a0d6a2f3d15322aa0d6a2f1c44502f916e62dc85cd802a17322dcc5b9187103ae5ba80eb16dd174600a80111665158e2b1887a8b9b003c5b845c7802a16e60088b3a8b5f204c59f45ad802236d224dc49b17990e2e1c58b308b1b345468c90f91a3513de16084f70bc6232a2c5c079085e3652051c03f08f2028c17045739a7e411469d456d993600546d34565985e0064644455990c636922abccb9224e36aa2a7c24921991536008800f186512e638984b8811b0cf4046829689ff1354024851509fe0bbc0a687910249152e236801a8a9313c485f4547815a09020a3c397028d150e2ec87b48a670fac23a835a897318b4238870b21063fcc057833d113a474c1fb89310f56161c32a87e10971089e113812083df318462789d9184105d60ba81ee834704cc0d186548a43160c26985210f550c0e2ea83e105d5049e59b801516d502e6093811d0dde0c0a03dc451231d013e02781110a6e228c03d8274813b02e4133809c8a6311e40cd45278c26149a027c8a322f6013a293c5e70b661b1434286568a4b010c28c451d97c2003c64f45198bae211a286cb9b001e317a19bc1970c4e0cdc3714225844a008425e82e68a131df46814507983e003c5a944ff833e06741fe8233024913f615e911e89f7121c3ce44e182aa1a8a26fc19d033609240f584aa890b008c24240558042015222dc5a508b512d601284b4851f160c14740c384d6030a199c53306650d7e022835e856f012415b44d588da2242205c0250c7d0b3616683e10a3a42143138197066e22a2179c169069218bc238858d0b32224420582f309be42521c9c24f0725130e2ea83e10c2a0d6a260cb510977004465e44af8baa040a1c5c38b191d12a64018d30894f3dc45fd88031ecd129624484871c690236046850c825f100c3c5812f075d127e7bd812f1f0d126e1c38f2c8927126c2d690d88923163c2984485813609f418d447788e23e6a226c86d05863652212c3e30a2a1f148468781055902461a285d507c20b3404888bd0f8510660118742882f0f843b0440f8a321d84024892302490f960e4884e8667001c50e83e306660f1a1efc5a5000e) (ReplayFast.packedGroup 6 0x1c2c7f980af0162134c09183a3025a273446582568267420c02e86a5041211dc0b481290c5e11c43258025212a134c28184a10246087c09987a1033607ac46e8649128d04a602e86a508e21eac1ad8337128602c484a805d0d4a11c41ad87ab0a7e14843258025043e048c096847106b60f2c3d584e50759028e71783871701017638580a308e2192c0128ff300ba048e10283a280bb11c47f980b1024601742c385208247028c02e862f08e2192c0b484d505e63fcc84183b7088e134c17384a1026608143e740a3843e242c02ec21f0696017404690830796028c0e4810191aa066a051c05d011a028c3898471039e14e4317864b004a107c09481e1025a1fac102870b1fe6252425c9039015e0be42de89b307460cc432c858309a617ac0bd8123032a1adc14b840d123a260408089de852f3d2c83b8f4c83c301747e8808c8253028c0128129025a199c802412988e2192c0128343230608141b540a388e20a5c23b833c80bb1c4c23881cf0a7218bc325802506820d543858ff306fe0784051805d040a084c1d185830836024c1c881bf039204a45389077076904a61a083550e16210c84183cb08e23fcc1bf864b03c2017410280250c5e073c051832f13660e8c269812309ca14e410985830836024c1c881bf039204a432c82490e260a842bb833f20ee0eb4717433f8e26199c71842a1854241dc1d68f6a85430eb47b44129804a0eb4334405d88e23fcc1a08025025a01741cd86a108fe41b480241078252261c49381071255095e7288dd7013e356440f8b8e80bb0d0423883551fe6420c012862f039e078405188430a72192c02e40a39fe607741d180a3129107862388ff32106210c1a08713039e14e4317864b004a0e040f083a300ba11ac051c1550db6196412b80a283c30a8419f405d86620cbc1d181e10b06066c20d805c8703240c2de4355804a12e21a5c37f21290cde1db82f28653087c758411f8b0214f408f42198b0e160c28d811e8133086404c40519156014216bc287214d0aa601281a5224e42a2140d127214d051e6be8011176502662ea83e102d200940a3804705ae130c00080070c6627741ad83c107f6108c154800f17522ed47ea8b78808f05a426a804705020264173833706a9051e38487070f7d04760a3871081e71a442cd83150d0500261a4800b00120d1c079851b02820472181c57d065a0cbc19887f885570e9425a415da20e3f940ae4131855604c40c58328826304c418142ab80f204c41b88025055606140488d13004a0aac0c2813106e2243c0488d1d0696182c688434b809e0e02048c871004e16944878025068a22940c387750a6602441ca82cf065a15e417385e7060205c4025800d069602ca180c3010e990e062d280250556061421f87de869705dc256827901c10aae0c581d700da21c41a5427f82620dc4487819683170d74098837120720aac2d1827f0316065c1c08b511a62200c6944381855604c41b883810b4609fc0c3903907f2062e0eb818b04f608821c0c13106e20aac2d1827f00f234744028d1085570aac0c388b285570aac27587df07c20c7447442ab878a09ce0938aef11d104c6139808d02622d6c5a482bd048a093c5a041f78046039c071816b055612c4221413183ee04c413988b3011a18dc0c3869907420e1c0078ab9183504c6139808d0c6e075c036813109520c840ce819b049207ac27f8507086e0e0466d4507801e305221bc577086d13fe5a48b430aee2d62254c1d700da1f7a098c1d70b3e008c117813084e707dc1ae819704e6061c254820512d6000443583c509fe34346828841199913fe8a481eb06ba065c27f83811a6d13fe4b588a70efa336a254c637030e1a641fcc3c507f212a45a843f98efa0fe2139c1f70fbe013c0ff914900f22d2c68888031a2904c680f8131120e222c33e837283ef09cc0fb804f0fbd07de31b827306520b940eb81f688431dac0ca860483ef07dc45742e5804e169424184210ace160c8b7427384e60ca20b8c1710241055e43881d303aa22940ad8157004e169417284450b2a1f2c10d83eb100e16da182c00710e207544528395004e1694167830d088a1f2c1f585c905520b9a139c273004e081431b8699004a0c1468685091a090c160c3830489d718e45a84305804e169441a83f884e718dc2e98345230609cc0c28079060a080c3c386370bfe067c36282490b1a190c0c385070d0e239a182c6370ba60d148c18273071e09741828187216a41f44a943058a0e22d447342a383aa174c2e08445060907de3ac8311043607dc8884273804e16940eb82a521860a8c1888272892f0e1c2da442d89d60e0c5a543e5914a0f9443843a1801e307a0cbc19706530ca46878187069730640078b4c86530d2c4594197874201e41948d131a6a065c0eb896b033a34143cf8cd4832f10b41b88d310d0e125c69483e1032e19041ad449790062d42216c5d30eea18b436b8693118a065c27285931f1634a2194c329085a346a21bc00f184510b60c388e68653121c19481d7085a08140ce896b0002092443584370aee3dec66944379ef6340a194c4870652345482a8b4a8653061c21b83710eea164c1948693079613941d683c4886f121c3fa835b07c22bfc8368d2a8743174c8c185a3104e16141a183a1083e10dc5a58d11070610043f344378686)) (q (ReplayFast.packedGroup 6 0x45405881671aae15d46f44167851a04543648133008e10d419986c706960af40b3434b857e1aa2199ce4b1c0e1c1438683931c8d0a3608a86c9008e0ccc1a0834b1c9638ec1aa833f051a313c00a863c86ab1b240c8835486970d04199811506960e4400182050d92388c0c88b85001e31321c8c6c902ca38ac19f84fd188d0e167108e3902cb22940b2887086b30cec19a820122a10d2e364834106ba0cfc079834b18a2408c625434b809a13ba199c0f30d92011c7038e0b0296380c00182051c0a408c6ff88a50fee42b208ac1150d92001c02385d705d60f2c199834107be0d2c7128e230ad2311a1a5c6c9008e04542eb833306960d56627800f170d0d2e36480070bae0bac1e583330f2a0d2c62585691c710d2e36480070bae0bac1e5833301e60d2c2088e448697082c41681f1070e2ca21a0c21f12a10456364821f000608143a740f38d92011c07986c9016204cc3ca8435022a076480681678de63e3421941158dbe1c92079c21f0d92002c07985d723061d3a079c21f0d9203cc2d184911bd637ec6fb84fd188103ce10f86c9022a03cc1a5835502ce37ac1a08c4286ab087c3648dfb0682314a1a5c21f0d9237dc627834180ae0cfa0b3c21f0d92059c02b833f189a2ca43098c4700060e1c2da90490eed0cfe00183e30f49059e3648c411bea24bc1bf833e81e7087c364800302ce08146f78df31bd637ec62082bd06663e6c1f1859508a2463c82086cb08fe3e340798146822b087c08a83411bf613f46fb43418682045202bc003000e22941b489a906b2104c1ad82eb09da165402b87368683000c41a800f1719011e0b78795000e05bc023886a867f433462e9076866f380c0128dfe864f408c6bf4323a20209c41bf88a51bb90c1e0c384ee85ff3f9c0e342c9870a36b2148c1f10ec5094e00a8c5483ef17dc6e141dd83d63f9a079c0f303b903e62448a9c80c7087c285403182be1d440c3815f0c420d1439d80410f2613940128613002236040d28d7f097a0fbc11280f906fe0fb40a09077105a04840318031075201f44774053804a0d140fb8ba702be1df48298baf176e2e3c0298bb1034a2ed42d084bd20a20f5489384e5200e2cb429a90a705621cec183829116c20fbc0a382531336405c090806308fe26ba0fbc345058607dc39d840b171e02d485341f7965a0f44164859d175e0f545d881f707590b261648bb10d5607de27884f3176e07dc5c742c992321d52150c8e9128e15dc2774299930a2dea14bc40d21b50a161ae82d90df233fa113cc831e020b247754189843e0624113427f9d6a0b0c75742519c263cec79c82571e6d06260c48037125108d60e99110831307fc03690b5229245440e9818904b60cb431382a2831301b40e981ff22920622113c0370a1507de01b81f7002a0a5a0fbc037012b244c6344021804200941a2825110de02520e7c6cd039e042c6cf41cf810e1d2c6a3418b803e067410d832f04b506263138326806f047c02981cf08d2445c28b863500ba00941a185d303260a140c38037205e089c3c885fb07460d5a029c053023f087c3b04055899e0152060c5d10c45016605681f680a70d0c0c98187018218b411a8053040a45240eb896b10c200040fe819d053201641ad85f9064501661a98999023e0c92029c1870182014c20b8343032618b402c818900460cdc0298235050e062a0c4c0530686064c0c38417046a062c060862d0b2201644be81d503a60b1413f83cb07d6189c151832d032e179c090805105fe13740c4800f20860a8213fc05306ba1e9211ac0c10b22061c00f8237040a25f400f8627015604641514059830e0d0c02c81030262276411a827f17f62f1c605834b171509fe5778126846b2fbc5de8be906962e02081c0a7050e408c5f440a7850e2fc202cc2052292007c0f5906f0315014e0c383430326105c0818059040a45244b58027003e08d45ee8b3317ca2f6c25b8b7f083e2d347e8848b080e014c42c4059820603040c383430326105c19f8341015a2764011827f12fa00340ea80a713660c145998be517b62f7c20f84070d0e0eac837805910b90c160c283048683061c1a0835506962fec5b5836b84d640da1aacbbf178e2d8c22f9128869723a43a5848b202e2db21a0cb7f170a0f945c5433f820603042c8862d030e2f8c01388a510e206141ca833e820703042c881870206009c4528871072a056c19fc1d503a6014415182c5065a065c2f38120867b32148808c7e866f003c150cca51946329c63d8c490e9632820cbc32d0626162208cc045042619aa081c1870be503061a185d30206046407b81970182101c106860e81830d0c08c80f70686064c2e980c105420b1c0028103082e065c837820d03d6067c0cd8249039226ac7a88f4f0e4e3d2a08cc3430326174c15082c7000a0cc4197832d0ffa040c0c3841704b6179c0cf819d044e02ac0f581b10a22046420d808f20de065a17cc58305e70e8c2bd42a18686064c3ba87fd0ba60304221910f0b7645440c383350bce0a841588fc0854322e41134297802e35c212bc48f0b5503ee3ca817b201a272c3f5911701f611fc1b2808c8413459c2e541e18c6a02bc2a5870282f71e541e489cb0d3d05a600f802520f60f2c3d2412989ee1c72091c02513963ac202ed083079604cc094847f00ba11c43258025043e) (ReplayFast.packedGroup 6 0xfdc08782ed04b211cc33f865c85db000c102807d060e41cc001873f1de9043e2c188270a4503b608c807d013e011c001820505ea0bb42de857d06de035c03083550b4609f403f8583093a03b4291407f815e0bca030c57d0006001c2d288a510e21a041ca85c105e2019c03083ed00fe172206bc0470afa16f404f800701360d542d28871071e17040ca80d705e2043c03383ed099d0d5603e809f0006081419f830720a63d447a58ef11b4a021c7a7430780fa011c0018205015a23fc7438e650cda021c74542ed8006001c19782790cea084c0b985a50922024c20d862905da160c07e80e085eb000c10280ad05ea06440b28ce7057234aa17ac0ad067e338c8298d1e82330464035809f008e000c00382f50b4a2294438839503aa074c16782fd8b8609e40cb80e1095a0b9c41d902a85eb046403e809f008e02b419f82f517b6414c5ca42f5a24e01f4332411980fa027c02382f5039204641bf88a50be622fc59942f5815a066c43881eb0be62e543248bba823301f40018205023241dc4264119808e000c10280ad20ee14342d2809f0006081408c83df057e003c15c8ca2857f0ae45f541198006081408c800f0a0a205208cc505195903ce5e1800f190101f603e809f06ba046419f826e80fb011c057809f02320d7419f80f305ea0afc03e812685eb027c1ae8119067e251a175cea904163a8a079c09f06ba046419f826f008e02bc04f811902de03cc1ae833f10262f2415d8c09223e2cfa08cc0f3008e02b408c88291212011c05680f3015e04643f5809f0ae2414438041198232011c05782eb0e8a1c92175c119013e0bac8298bbc85d7011c05780ad01e604642b8809f002241446c34119808e027c0798909015e04641bc8dc48233414c17e40f38232027c003804701e602b43f5851904df011c056826f10020054595426f8022003c3604119a01a0462079c119008e02bc07980ad04de40345cc42c58006061c0d28bf684df200c02380af00060814862871e81e7011c0018205015a224c07984bf0c7503ce07988930802046402380ad0006200c40085f5010e2e741d78b9f03fb1dd4272869281e703cc449804700060814056887d10062e8208cc09f008e02bc056811903fa2e448298bbe83fb04645de8119013e011c0578003040a001c0b7851917822f0c0fe81f1165d07f604f800703b3175c17583cb04150466079811903b2004404f90231b21076604f8047015e001c3928efd0a320054373411980060814401892c81e7011c0578003040a168c413811901e63c1c77e8803177d03ce07981190b46209c0ec8893177907662d188270232214c2799051013d046680680f3808e026c10185a30016064c4138047015a1fac4158495002218f204fc921008e02b480687bc80fb13d435640478d92011c03e843500ba027c0798e010e021cac137817b1c1903ce023807d0162087c02e8025086a40343f58dd708661bcc3cd8f8d050e07640b4808c813f01f421a83071c0e4034382407d843e0c1c023800300fa027c49e807d060e011c00180f31c6204b471a82051c5e059470f848720aa2e02079c30701e6414c1bb863c8043059c43885a500060ff44d180210242046429685b681e7027c03e8003034a37e400182051c8a059471488031715027e023809f058a011c0fe89091c6d01f6023807d01e637c46f9877d1bf503ce07982f50b46000c02388351c6d0d2e1248333920615f217ac0f303fa0b164848e4083fb1df40a5cb8d0022355a079c047013f3804701877d1c1901f61838047000601f47008e0702960814702816516f6200c6ff407d92a20c1c0238003040a027c03e8e3102ca38ba03ec631013e0c1c4388301000608141ae81fd00fa1e0c23f82c50006081407942c5800635440e68e4681e7059472190171a9d01f6059825d10e2074c0ea83010ff21bac183835d02ce011c00382c5066608940a18121230e05e41fd807d0696059446080f307da0bd21a5cd51206e391a199c5c307fa17c439a430190e2074c0ea8333060219cc1c783190435073681b825d202e11fc3c1409f860e168c1aa809f00060814318834b039a272c71141cd8b46414c0e68e2711fe117c1279017206e0f6c32241cd860e000c401880117122e1c24a81cd206d027e1838003040a011c70f8e311c5e028c719809f20ee412481b43558006081402383551c3e028c6a586f919a600541c08c4886ab000c102830715060d546a8837780222e1a1aad12707aa0d544018cd10702311a1aacb4307022ca21a5c37703f90cce4388631120608942e086d908ea0d32180c7f9051b09642cb41fd870a38ea0bec56f0ad605e20b3c8a5072a22ac180405590e20754012800301660154099c003040a21c40c281d503a6045429982250121045600184bd0016064c08a83eb044a0b9c3778156822b002c0c9817d03fa1fe202ac5a5006e015408c83eb0bc503ce0018c4702be313204fc0470e82361a04ec03700ba02ca023c04702960454079828d013a011c058809f0266087c6fd409f9a82027c81b4133857e0efc7c684e8813b011c3648115051a10d409980f3028e1cac727809d077e10ca023c6c9051a10d409980470e564034219404781e60a3408a86c90266011c0018205129610d419984d50dc2059c7068e0b1c0a137c36386870c2643d45214167851a)))) (q (q (q (ReplayFast.packedGroup 6 0x8cc246899e81af169402380c500161ed405980d70602015c2ec40ad83ee02b44a740af8b4a000c102872d053603342ea81850c0102b6001820510e202b40ea89b3008e031400180b301ae22941bf88710392081405780111b7a41dc6df40d7914a0e540b385330eea0b9c0c3832d0af2179c0b840af808e21c42d290d304d6074c00582430eee09245fe819f07be18b41468be9058a288a056c871039222941bf8003040a02b47838f0b22023c22056c0ad10e207240578003040a1a6a056c871039202bc056900d0022115a056c871039222941bf9101015a370a057c003040a011c5df8bf517f61cc45fc40ad808e17dc0088bbf06d62fe204fc047018a087c0998003040a01f40088bdd17ea05945fb407d8016000c411809f015a02bc2d180e1033e035c10181c704ba09ec11c807d0886150a070c5a3015a000c3a481c70406035e0088ce517f902fe0ca81c50372070a057c047018a208c04f80af017e067414e8264817f011c06281d504c902be02380c506ba12dc0018205017e274405740bf808e03141ae84b7033a1db4057c4a704d6123c46780e91ef62fa2056c047018a049c06b80af13a202b42d18975036a17dc24788cf01d20382056c127015a16f4072827b017d039600180ad2072049c2de8197001618b42cc80d7008e031405982c7040a26cc2fb82430492067c32b86b50242088c1ab80a186fe0282070c2c517d102be09380ad0b7a000c0ce80af038a0c440e140af8492011c2d180ae81af011c09380ad0b7a09741358003040a02fc2d184a6817f000c18c81c6815b049c02380c5016600dc001820506ba02b405f85a30c621bac2be836f01ae40dc12e806081af3dbc7b2880317f102fe0018205008e02fc196825b033a072406b826b091e40dc40f8bf881af3dc45fd8773092d02fe023857d049202be008824304d62fea056c003008e0cbc0ea857d0492468c14e85a3037e080c121826b1eea12547b3409f90460d7419f8126810b3e6c0ed84ec80fb40dc03e407f9f1a051a03ecbf9001e32a203dcb2f0e0e2ef2030c1f906da1a0a023c21f008e02bc03d8061175a0044390407b843e01ec03e806101da06440969053043e018402380ad02a101f610f80610586011c057827f015a4034729407b80f6087c1618061008e02b4057800700fa01fc7298d5902de396c0428e61013e3e6c1f186af1cba11d41568492813f0af40308047015a087c88f8c54810b018402380ad043e01fc1618e531ab2001c28c825280ff403403ec21f00c2011c05680af04fe39440b78eb900fa3af48c784511f360a44633407d843e018402380af04fe35bc0038519002a319a03dc061043e01ec0968061008e02b410f8e51015e414c13f407b80f6087c030812d008e02b4161807d1396394a03ec21f0586018415d84f320a635c405f843a80f7087c03d8061058601f476690531d7d01ee030807d043e35cc3c282c3043e3afc00385191f3601ec76a407d80c2011c056821f1ca90186023809f00fa01fc0308085015e15b406b8047015e027c0b7807d00c201fc042826f20a6156206bc047013e01f403f80610a3a021605780ad030e0cfc7448f5520a63d32030c07f013e011c05680850b4a229443882cf01ae038433a806102e903860578003040a061443881d3039222941bf80ad010a041c078816f0122038410d82a3071e097408780d501ca16a45cf905317dd043e056800f0ef6091c084c33d190503862d2887103aa22941678395000609e40cb80e108fe12b417383eb2099041e43881d303aa229416783950006169400382fc81e302b408386a700222e74078850507be3022083cce9201a3422078cbed05722e7206bc0d7008e02bc00182050b4a03c439f8f0681e303c406b8047015a021405781071eee3c2c2ba8844820f011c05780f1013e21c40e488a506fe01fc8808f731b82061c2e340f1808e02bc0018205030a02b4042809f10e207540ae88a5059e01fc07880910cf103c643881d5114a169408440d7808e02bc04f887103922294167837f015a021403f8003040a1c3c74c8e95220210cc0c281870a6603c4048407f813e000c102807f01ae041c0b2870e820f035c00185a50e7e041a084c6750b8216f412c80f10cfe043a083c09f01ae01fc001820502ca1ca206bc07f00fa1e6c806886480c3169404f80470cea018406b40ed836209ba072cbf105722e8206ac2bf173501fe2ed807d013e011c0018205015a001c08c80ed07fa0d6403f832d066208040cd80d501ca16940b38579032e05946738c1f03e2041a06ac2130f0101fe02380ed023201f404f8003040a02b4003807f01aa03940ec8ef5111236a464e82bb025604241c48aa883b3011c056807d023203b404f807f01aa001c1158c5b1cca0f5427e81f10fd60764486422b81da06c6806894681cb306467186d51a0103560018205015a001c1c7825d01aa03940b28ce71f26341a03fc0470bb603b404f80ad01b201fc04288a510e20b3c0bad17101e1043e23a865c81b3086c11580d880ff080c02385db01da0d6404f8003040a0844170914d0362043c176807f04b218ac33f834d08ea1e941fb817509d90bb6176807d0006081404f85db01da0d644d9914d039209640cf859703d61e5c44488f11eb1043e8a681b10406176c0768359013e000c2c381550f4a) (ReplayFast.packedGroup 6 0x2145e88beb00f63002042c07d00c200f40398019058602147a08f690322003c655408580e6006416187b300fa01cc0f6807b807a01ec02bc3df00ad01f61d3807b007a1694038806100e60064161800300fa2f4460080d50efa12f460186eb16da17040568143077a01ec03fc03d0b4a01c40ea800708f20fb4033407d80c201cc03e80111b9101f600c807305861ecc01e801900f6003c03e85a500e2074c0ea80730006001c3be84bd0022372c37580ad0ff211e41f6814500cd01f6039902480f7087c039888680c3087c039888700c201cc03d807d110a018403d807d00e607b401e80470032122c03982c307be228479f90171b3501f601e807300320b0c5e88c0307be2faa03dc03d00c201cc00c8003074e01ec60180d50bea06245ff407b80c200440238073003210d406280031b9617d403e8dc680c300843db8046807b00f403080732139018603f80210032011c030874b00f600f421a8085013a3d6c0b781891e9e414c745409d810a01fc023802100c209ac32f807b043e00f403980c50c5a02747699039136602c4228907d0cb10216010804700c209ac03d824304920382030c06100ff00f4042837a80c301ec01e8061013e01fc05e80ed9b5600445f040bd843e00f400581930312395204fc03d003210d47ae816f03123d448298e8c80c300f4164802100f60384124824304ba184c3188061043e00f48024061803201ec21a85a300e21fbc030407b807a006401082c3086a01ea042c03d00320b0c042809f017a3c9400c82c3007a10d4010804710b643344ed8f2704920abc074c903088502f601e80190586027c21a80850042011c42d8f27219a276c27e8249055e0ccc644409f810a02f404f80210a9e038204fc019007a1df404f803d001e2f8205ec019086a05bc0c3803d0ab21df400c4085843e00f400c82c3086a3afc0428147017a3b4c0b7877d025903860cf819d03d61532042c019086a011c062803d043e0b0c75f80b300420af43be812d02de3b4c88f89db18d6021485340d38042426402340bd843e00f400c8021040e35ca04fcf4d067e327a03ec189016501ee217844c807b027c03d807d0079027e03e8019008e122403982c3013e02f40708f3f0d62366a05ec01905862f5421c845f16c9027e0108019008e3fc4244843d0aaa10e4294861d098a109c31b82c301d2034c82a8a5f14c62f5c233826b013e02f406840e98032011c30e80e9070e034a074c019008e3fc4244843d0aaa10e4294861d098a109c31b82c314be298c233801506ca0396598838116950386023801909124152069c019086a01cc271807300320b0c3d9407f803210d4327804680f70064161807d00f6011c2448007087a03e47f884e509e63b2c1fd8839025901ee00c807b00fe04b40238019091201cc01082c3000e2b7c5718ec31ae245fc7f8837508aa11641ff84090baa1dc42bf843d09f23b143ae90cd0eee13f41ec824d0496098c804900080ff011c453801880e7000c039815f043e01fc8028019008e087c03f80d3114e04b2069c21f00fe236c039801903be011a064c9c7003101ce03f821f00320b0c130403d8042011c13381ab0352080c02380190912008413382c30006001c1b18ff101a603441fd814f00e600f40498b4a816300648948046804300840588bc1002200846c580b1808e006403f80031242057c4c2832880ff000c10240218042248203ec047130a0062010c01900f6008201bc87103a6075400c8435008e031406b81148043087c01b80211d6204b40c88924804300dc00c8435008e0314001807d0b4a21c40b381d500fe02cc058882f07be064402b80e107fa0084090817d032e0602058c00705b620ba03fc00702ca363416d8d8680fb00dc778833f0d2900de03e80371776004403e8d85006f006402380c50efa414c03f80111b2605946c6808b006e02746c883e51cdd01fe5e48b91006e05945e1407d843e24da03dc985008d006610f807b201a032403e807b01620064008807f0d5e2e7a03fc0b100ba1ef2038c00312f5006603e807100fe0324058881d0162004400c80fb17250326064807d016201c403f80e51ad62d7c00182050e2a01ec0748849001e309c4ed90cd069632c2072c07f000601f4038820501921c5403d80470162123c12b91e501ca115a074c0b10b461ebc5af88030fd5039602e8d5c8193403403d407f80f601fc806871680ff01ec03e801101920aec00c8ba700ba01fa064c0b1171d01ee03e807b016239446b78019002a3abc6338123025a1e543838ebd0a0a429a03dc003040a01f4058807b128e0044490908d0e46362c02e817b1b1e0b446c98187058236343b381e709ee137c0f590471b0e43d41f185e080f701f40588b9116c6251c00a892100ba05ec5e28bc9030e0b040948bc303ce2ef403d84df03d60192038c02500e2032401280b1201a357a064d00d016200940088b9480fb01f4064821f1045032603e821f1aed027e2bb804680fb253c04f8003040a06840648f071ea601f480687148193032404f8da7013e0eca030c047018a0182064c0c90022049c072894f013e0cfc55c8db08193253c0d080c881cb253c0d0838701932efc03e8b6a813f253c04f90d2815b032444a409f800602b443881d5040a035c0e98047018a027c08a8dbd02ca36fa070c87103a6)) (q (ReplayFast.packedGroup 6 0x123414f41ab8182049c8bf84ee835309cc06040bf8caa19742c880be832f334466a902319b1064602e892882eb03047f788e882e30dc40b781711a6a32f46828d331a6234dc343824f206e1b1c330866282e305c422f85490ae6093c6864171998e33043be88050c16078c1e78d0e82df34b46958d031976021c6944167868600320aece01177a3bfc78189cf1de105665f5845b17d905460078c9918360a5c651414da2d20ebc3ea84991ce5051602f81d70b3e43bc1b9405fa1de017a07bc4890f15000e00180f68287000c10c413380061ea2097c0030e7504ae00182a68253000c18b40b9800602e2092c0030dd904660018562822f000c20741158006127a088c003025d043e00184848217000c134410780060aca07fc003102103ee001878881f3000c10b40f180060ce2074c0031371039e00186f081c7000c20e40e180060c3206fc00308550376001821481af000c11f401b8006006a06ac00312e5034e0018240819f000c7c040cd80062452064c00308a502f600182888167000c1f340b1800614aa057c003227d02b60019010813f000c08b409d8006038a044c00308950216001844880fb000c227407b8006037a039c00301b901c600180e6801b000c00640618006049202fc1d50b3e082202bc1591a71015663583d71da5014e0078bae808f23742798430807b000c29b4031865e065a010c02701fd006610f812c8017000c23740079f360f8c23185dc8007001c10f850b003210d402380c50166087c003800b025a00843be803d0006014c02b806100aa35ec89383d520a2401c8538c29056200c202ac03d0032087c00380210006002c096801100a5002e02b803d0016001c039819106b201542a04057843e001c00c843502de04b40c3803d001616841e6877d11c1002e005821f000e23e202ac03d00060da44d480378826274a005c0210032216c0234007807a16940388003008e031401b80550b6e0cb40058057000e0b6c0c8910d00f6067a005c0370016180c02380c5003210d402b803d0006169401b80550b6e0cb41c783090626059c05981210bce097401080b108a20d6c02f89108017011c00c802100fa030c01e8057114a0e540018047018a169401b80550b6e0cb41c783090626059c00c8435016604842f3814105ce154403e808500c200843a5818704ba373483e8003008e031401e85a5006e01542db832d003201c40ea807302ba002c03f84512251021603080470032122c01e8057114a0dfc00180c50b4a00dc02a85b705f60e3c12e8071039200848288e5701a6090c2da84e70df61a2434582d50c361864067875280fb00f42d28019086a000c02b8047018a00dc02a85b7065a0e3c184831302ce02cc09085e7030e018403e801102ca373a03ec03d00ae00dc0308165180d015e0108073006e00f403e8055071e097400585a500e207540ae8003008e03142db832d0556161c8c68313000e02244d1805720fa01fe85a899d0cba23b4372407b871e097403d407d807a01541c7825d004241f401e8055008e03142d28003006e01cc15582e500e207548c685870b6e0cb40ae80570cba228437290b51251015e01b801900c200841618047018a073a02ac055007a01cc00c80570b4a25e4038820303aa008416182e51116096c45081e9057a230a02ac019086a00f40398057008e03142d28003006e0aac24181bb0b0e02cc02a8979017e10541f98135125101ee12482430041015e4bc8047049200842bb803d00c2059402a80371191015602380c5007a01cc00c843500aa169400180370556120c29691310b0e01c44bc822d03aa02cc0c4805721ae1084066812080af006421a8047018a02cc01e807300aa169400180370556120c296858700e225e411680bf04b202bc2e081210426053408882e480ab015c01e85a500e2011c06281871346015202bc88b007a25e42d2807103aa01cc0c2809104b500de01e8057006e0e3a02bc057007a169403881d313c6096403f4037807a16940388061035a116c03e80570c5600dc01e85a500320b0c0058d9d032612bc03d407f833e015c3158037007a169403881d300e6000c4f182f7069a195c8c6867722dd01f602b803d0b4a01c40e9806100fa09644f1845b0022015c3158037003200f42d282c300162f4c0c984af17b2215c5e6407d80c2015c3158019007a169403881c9033e07ac2938037058641bc0088b4b01d22f4a02bc03700320b0c02b810b007a01f43d1803700ae0064010824f058643341d8407d806e00f400c807d0c62015c2d280710042000c0e680190586042a03ec057006e006401e85a5058601f403f80c91e6101fe85f801880fb008400c82c300fa3cc43578f3480fb006416184f1076101ee6cb88571b45015e02b8037003200f42d2806100420b0c0078c2d1212368c0458d9d060609242304057806e00641618b64806f00f4030803700fa015c0b28b6e80af00f40308165003210d401e80d700ae00dc03e807b0c621694038802100060734602407d803210d401e85a500e2075402b803700f61bac00184bd015a074c3fc8047018a02cc0a1807f010a004439c407b80f601f42d68085807a0594030407d807a01840b280190efa00446e8407b803200f4030807b02ca1df4604407b807a01840b28bec80af015c01e406180e60064161806100fa) (ReplayFast.packedGroup 6 0x16602780b7033e09240cd81c900ba0d240738003018a08bc02c900d219a3aac75687271d45016602780b7033e09240cd81c901fe01741a480e7003a02f400181a101ea04640f88f0f00b21c9c78a41198e5e31ea07ac01d01e903ae02e801d03d60bbc0ce81c901d603d60f387d10ef61e5c0e88efe81d700740f382bb057a1f4c3cb8ea281cf02dc06ac635003611b40bd88510051034688f86d081771b4464840b7809e0d240678928814f003c648404f843e142c00e80b7009e087c05386371d72048c09681cf0e0e137c37e86b8816f013c10f8079214e1034106801d0c1a0d84837837f1d7219340f88613025a3b0c4978c70809f087c02790a7015308344d540a7843e051c02e850a812b1b1c15e86a880e740343f54059803a3c5c75c822f1c0d00be05e893e803b00bc02c807300f200a400e8349125242d420c82490ca60912039c059043e007404a4059924200be08f802f045e00a402c402f805e01660c38946805f007402e811f030e00a4011896b02ce1a64039804b005e016405280d502d6110c887821b038e06fc0ea85ba814b135c202402f84ba09e483e8442803b007408f801d0692064c052802f02f50296037801c81430094017815c803b01e42e9863500c6231400e813b125100762e9863500c623141a48193004a00740178dfd1dda3b8477389cf1771025e73f8eed1e8e15d46d0401d80c6008c2e98635118a0d240c98189004a003404b80e9007e00740e480a1014a39fc8068eec814b009405282271dce0b6488040a5a01a1aca04bc34900c6174c31a8599118a025c0ff90b5046a454418d912c814339d48068ee0812f00941a48063004600340c4804b015e06342518422803b00740cd914d033a1de40df81f7010204ca039c029003a01740b380a1033606748a68779012e06fc0408072814300a405080e708da11a41e182e68143074c0ea801d0c6a1afc00d91e1036a16ec0b98072809f00a410f8349024a013c48489d9039e1c240e88208809f00b402780250b4e087c35f80959212242a027c21f00520f4c11884e504be3e1c096402d8052013c15a81e1005a087c485809513b6429a04cc40d041a087204ac02d043e242c014834904be27640968095016e2e3a04ac21f00520d24092875e809f018c016c96b005300a404a802f005a075c8a48205229a07d411c8a4d0442062a016c02f012a00b40198079110500b6016802f069200a404c8095019e01e401988b3006b103486d867117a500ce3198119003611a4195402d815200a41a48099012a033c0988187005e168c3198fcb00f200cc016804f006a3cd4201820d00e900d604a854f216900ce4ed8bd8805f01e404c8095009a02a4017848f04d607e41b180d100660a4c05d84cd0dfe1c6407a402f805201e41a48099012a033c0178bd716b203b4053402f80520d2404c8095019e0044050837f070e00cc01780351b92075c0529135027a1ffa050c02900f20d2404c8095019e36840768db91fb2331204ac099014202540c880a911d216e4135825701d640dc61a4115a04e03ae00a873c812b045401480991252017404a86330036046423480eb0bfa02f4281835706fe054400a800f0c7e13f45ba415182a21be459241518022204c4ed8c1081d703ac48485ae81d7005400780eb0b99045649487950bfa272c04c40a1812a00a410a8928812b00a41a480a10b460b8c04a832103c61b3a04ac029013202841a485a30c66054417180950456005408a8b688457242459f4151813200a405080950b46003c0088c3506920b8c3198119004a0d2482a847f00fa02242638003026204440a840a1805202a405088e90433075c3cf819c814302644748219014224a41658357079641ec32340a18152028404c42198432003c00b80a901322f4412b819117a9086600780150152026402e85cd04ae2db20fcc5770151026601280c1013200a41a480cf042203b6021823d07c613542494099813200a41a480cf078e07e4108818701d902162698084842f009489389091ebd085602e8321029503b6012912701d90846012858a83f3009433441f78422084c170414b828a452204cc0250181025631985a30cf500a610f80290152052c04a85d503ee026400b88f483ef0e9c0fb81cf1216429c29d81f883ef0af484c8c73056e085204ac029029607dc04a823d041213f410ad00d18a908268068e5a812b07dc15e8095002e447c76241f7874e073c48590a70f2a14ec0fb801703f31dfc62a41f78efe394a014c14b004a00f401487070a15052e0a581db804a05a610f90048297087c096814b0152045484086331769052e00c89cb0022004c10f8d70815302a40b486e281c700446a540a980f202a40fb8025005200f427740a98152038c3ca814a81c7387407186d281531b2415e81db03ee08f455481d309de010c1f18139015226920fbc0bd03ee087c5bc8ded001e1c1c62041f7843e3ada0edc341004a05a470f81db188e038c05e8e2b13b633420edc025001e2dfa0e7c12d01d2242a067c01f019d05a603c81db02d2087c5bc8ded121240344858dd70022073a0b4c1690d91078e0eb855c82d3076c0b481df850e0f1a0edc02521bd07660a780dc839f14ec09682d70d86350a0e6c025065107167778eeb041e3ba20e1c0251a0106ee3518bce8373092412289468363))) (q (q (ReplayFast.packedGroup 6 0x2a400981bb04a2431c0368382809f005c1a380491252033c05480130376094442f806d07060d8a017c087009e168c01d821f01120d1c02f8049005e02a40099007057a3d0c01a8d1c80bf00ec806805e810f013c2d1803b0112175c04380170b4600ec02f873f0002009c0098375129d022600b8f2b1e5a365c7988f2f08be093c8bf84610025021e37480bd01a619bc013842280bf39e43f58e7b0c2602f4670820d030609b40098c59004e00f2027c5a31c2e384470c804f104e3872027c01700be384a01dc01703ae167c01d804f02961da470b8e131c2237f470c88271c3a017e1038d46809f017c027878f0f31017e01d896b1bf9013e0f188d2807700ec7719149017a013a01dc2190b3e00ec0f18bcd17ae209c5ec403b8076075c0ce914d0022078c02f832f04b6365c3c78da280bf45240eb914d00be0c7a01dc1d7033a09248a69149051611745264009801200ea036c01310be0d9201dc6bd0f310026031803b002e002473b900d1dc900ee031806d00764522036c063001201b415c87bc80db01b400489210026403473c8e7f090e41545c9406d8012248403680130f7a13cc15d843d0e36043423f86c9029e03c2036c0090116182c15c8e8080cf357473c8e7f010e39f2004c0091251018681c89ee801306241d380610b7a019c098800302da0d7c2a9809f0ac20022033c041015201b40ff806b01120f2c03340a9868a009c0064089a086004a033c83f0269018600b81ff22a2010485a81890112096c00182e905e20184033883305360fc2050c3430baa1ed434c40859366055481c869c80f721c445282cf03aa009c2d2808501c226cc2e08259033e19fc05f84ed02fa12b403d409590e207540e980270b4a15e40d889a70b7d00c601385a502fa00c40c0409385ba005c08e87a6811f310409c89bb1f35004e00980c0811301b485a81d510d1004e2c580130cd205a407f81870aae00445f091271699004e0448bbb0022004a044c013043e3ef405e801302c2162c0098011018214944ed8be68027361410f8b67002602f46b94013801e30bc65c80131b2a14944ed8dae805f033c0174045843e2e945dd8089177a0234047801f178e13ec5c8804502ce20345dc408f843e2e9400f82051781023600b8bbe8113087c05e8ba4810b0f743b482cf022501f61a181930dd6222c2e0821b01b20cec29840779a8e00846d0401d802e01040308141027e0c94111801d033d01be29783970d220d5c14a85ed085101760eb8769044209dc13d894d04b2262c8a44059856201560c48116805b22743d240298016429a012c12f125100768a8825a8037007c48340178036087c00b8029005a00745d2821512b5006e009821f0036005c014802d004a3abc4839149003e013e0f5906f19fd009600b801d042a0092019c21f11b5006e10f801b002e00a40168ba5004b00a400b802d043e24d200dc017003a0094019801b0c660c8402a91350fe2013c26c808880ab18cc0a986970161013e1cf91348067005c014802d00ba2482014c03303b6005c4839149003e008c0f5802920de070a019c01703b60094027822f00520c84019404f83b6005c00e801b00ba084200dc1d70b3e051411a8199053a006a01fc08f012600fc4d1401b8c4a0dca00bc01d004a006c0278017043e3b4a00bc01d003600940278ef7002e00a41a4900d1d1208f40018f4d1a4a01bc10b404f804a006c00b8349009e0734014821f201a395411e89d9050204b2027c0250036005c02e804f1dea3d5c014809500de3d62027c613009e00a4037805d004a00a4117805503d6066c0cf81c9049216cc866868d1ec50156012834920de079c15e87ad0006349a027c61300ba009477c817b1df61b1c10790470bc9005e00d8025002e00ce77080250995005e00d801d004a013c1a48033019e005c02c8f24802f006c02783490066033c02a80251e46005c64e4055804a0d2406785650c2600940f883d509fa17a41eb8f2901d23c7a027c0330052006c00e8025043e3b447698ebf0c261bd4635805503e217a2019c01b0066023410f8029003a009410685cf009e3b4c72a91270a7604b2027c08d003a00941a48023009e3c94744812f00b3005c64f404f841a00941a4912704da013c64c812f0fd5013e012853b113202ca019c01b006600944ed90c88067009447e8f288037007403c8059003618bc31a80b7009e016400d85910c6a01f4014802302ce25f40ea883500ee3fcc1ad803306fe0f2c1b0907b081a34ba03bc0290c6a18bc22091e100ee0fa41b88cc704ba40da03ec059003618d431981df0142251a019c0251fe60d6c1dc80850745006e00d80d500b2006c046840d00f204441b2847f06c202bc24d401b809e016403c801b045e00a403e8033128d01f61178029003a33fc774818f1dcd006e027805900f200741a4801b00ba02a467f81a31a2e347401484fd004604bc60b401b80b201e406e801b08023e1c83d84e5079601f412a835681bb007405bc0a919fe0dc468b80951a39006e0278059003a006c23480a106b2251c07e88e9022a00a4011816700ee02dc1b8847f15fd02860278059069202840118419007a1fac8068d030a0a3c12050c0ed014102de06e807d02360fa203bc20d081a0d9403b847f03b1016602780b701fe0d2407380bd000603ac02c8029128d) (ReplayFast.packedGroup 6 0x3e4c5bb8b5f1732030c5d0403d834e091a01bcfb3008900be1a18025019e251c4528035004a007c4388343019e0b7c141831315e600fc1ca85010a6609740174035802e009400f82050686000c05e8037006a004c2d28871039200f4024900d16ee37946ef8de706463782024c0131c02376480e8336807b2294012801f040a169443881ad046e0d0c06780ab01b622340b38083072a03e201ac025003e08141a18003017a033c12e835d007a011401a800f002e2b2201ec25d048e0d0c0128003003e081401b80cf017a01ac12e82bb0fd61174124819f007a1de4024800f002e2e7c5cc8ba10fd22e6a024c0170ef607bc0d28c62807b2ddc0078c3e806f0b7c062826480632614093402f804e21c40e985a500b5009601e802504ba2082012c03d005e21c40e488a506fe009c102825d004a01ec13e8371206e32fc8808cc4804b00f40178027068600c40978025201a00445a24031805e0154018813101520ff40288049009601741ce803702f1017601780550b4a009c43881ad007a07540e9825d00ba09ec315867700c219fc32b405d8262016e2db832d00b308044884049802e02a404a8049024218542af856102f10146452839501520254450804b00a2048202ac02f004e0814098803d10e20724452837f04ba0dc481b8055197e41dc3534055804e0d0c0978024807b258c02c802f007a016c43881c9114a0dfc013820500ba003c02a8c8080bb016401780a9007a016c0258871114a056c0e4837f004e08140c483050122055c13d800f0211016601780a9007a016c0258871114a056c0e4837f004e081459788bf17860624182809102ae09ec02c405b802e009c1a1812f00b62ef45df80b51721016e4298017080e00446c490031ab501665e08bc522022f1a01ec871039222941bf8027040a02a42d2804302b610fc01e906f01e607c402ad07718fd00f62d28871114a056c21f8027040a34240b28d068077005c6828985199900d600b8f011dfe3bf43f48f02805f005c0178013006a008c13e894712c600f4081828710a500d60178013002e00d40088d89130a351201ac299011900be009802f006a00ec14380170b7a09ec02a801100b2081401e8db31b7209c46d8405984ba06cc87340558b7a09e412e828721ce005c0d9803d17d2013e4c28b80807700bc01a85bd04f209ec12e80170026065c4c28d3516a20d9c65e403584ba439c01a8013002e0d5c1bf8127063a1874474827d09dd00d600b802f20721d240cf80350262111413d8175024d00d600b81b50366097401781d70e92067c0f58035005a074c100830b002600ec31683f5069a09f422881aa8077005c0d9816704ba067c0f58247057a012c0e98201065a075c11183cb03621854090818104fa005c093811511d2204c7f7820b16a900d61e584db01a6091c15d82bd05d500be12e907d04ba06740cf829f03ae06cc0b3824705760af43d2822300b600d47f982cf0746161c2c184d3005d00d600b81b302ce016c11181d50e8e26dc2a291e109a200be017877901f601241fb402f8366059c02d83cb03d6075c0ea81d3068640a4017820107ee0cb406983bb0506460c175402f802e0f84025818901bd009601385a5196a1cfc6584021865a03840528106801301e401a8063001200bc0108d9d0076351c01288a7002500961a28027057200946ae403b802e0314011803b002601dc30581a51b4500ee00b8023007636840d287fb1b4500ee04d820309290086031800900760044011802f00aa004c3058021009d015601780550136080c24a8bd280ab008c017885517ae1fec5ec403b8022018c004802f0076009c00f801316fa03dc5a5403b80c6002401d8055005e2f4c02c8bd1202e2f5489383d501c9016602e901717a901560178b7d0912004c1a282b9172604bc00a8b308077018c004802f0076217c009860b009f21545ec403b80c60024017885500763bbc7a480c31c3900ee0318009158a00ba01ac017129d00be027802f00761d5c02f803500b2005c79b8347007a033c013802300da345201ac01700be0d1c02a803d019e009c0118013006a10b4689861d199d015602a8087057a022400985a500cd022600b835d01a2022202ac8a1002e004c02a8089991a32541c590c680ab003c5e981f1223e192415880551725021e64b8f4503e241bc05e8d1c80bf168c413805f004e00f44638067804e20d202fc0130b46209c1a3805f00b23d0c06789db1a29017e01a805f17a6345c06780a680bf168c315861300be41541c3847f0b621a14341831504ba16f43bb88ac80bf2d2c5ec80cf09fa2cc2027c03b1dce3b8c5dc804f002602f4142404f804e00f448f402f805e00ec7718ee91dd6013c6fe8ee700be1694013803d0c2631dc0f8906f038a1a3c67f405f802e3b9400980c722fd013e00b8ee71dca008c01e8c7704da080c04d8eed116a004c2439055177100be01d802f009e008c01e80bb002e008c01e854700be09b436a82031cee026c033405f992631642ba8c2c80b33cf464784fd0daa447c7a180591cf1013e017802300763cb47988f2f0c26013c2d280210e7e3ccc3f588b50f26080c1368c8a809f005c7968f2b00262f3424d8497218e07243b48f32805f005c01d802f009e3cac7968f331e621d2c708404f807600bc02780971252005c1a380cf0086)) (q (ReplayFast.packedGroup 6 0x136c2d18006801b001c00b800d001e0004012862b09650036007800d229200540cf4007800e003400180bd033601940cf82490541000e00f80030036061c013401f8006061c2fe401b802e003c012800d2292067c000862b003600542594007801a066c000819f04b2170481c803501c2168c0114003802e003c006819b0686007c01180070006107c01b81af004200ac260800f050e004a015c017001e008c00684b70002004c0cd819f04b2170417d9039006a00940d0802d0806156c10689fd13e222dc03a8489090200ac034402d801e008c00988a70059008600b800d033600dc0d7800f0686007c01180070006107c25b801300421844252802f041a27f201bc01f0046001c05685fd004f005c00781a88047005c007800d033600040cf82590b8240e401a8025004604ac04e817704e9001e00780130686001c0678036800f003c0098027000e0a1c3f582291701009e0078013001a066c0e49149004e00e41b0837f070e0d5c1e5803b20f634aa01dc20d03d20aec3f5864d1d3900e60078013005f10342008610804f004c538838720ee00ba00fc0010686168c3da85d9003700340cd8001033e096437585c0802b05540f98606801f0004006819f04b200941c7819b06321702006c00d002600940ee838e801b2354006800f0036168c0f5801f002a2d0200fc01706ba0d0c0018045003e19245cc401f86ba01141a18003017a01cc00b83430006007c000877d20a62e8c5d081a508022e740fe83ae801b005c007800d0686235459b8b25017a000c01e8b34801f005c00d85a3001a049c007801111d23fbc5778c11017a30c200dc025001a006c0f582ff004613ba00dc985002e049c006c1eb000200941a180ff030e0034124819510e2006c1bf83571fe624bc06b8651226a009c7f381c0804f005c000802320720dfc7f991e106ae0f2c00980250b4625d40de8027014641bc66a802d95de3362013c41f0026009c106840d13e222dc06589fc804f1d0c2bb8056803707ac8378027003600340ca887101fe000481c8013004a00b41be81c0805b168c863861d19b1009e006819503ea03fc01283430046106409481be803700340ca824901fe07ac8378017004a341466a85771a6a168c0e0807d219a34da006c01701fe07ac00d802720de13041ab837f0686003401180a9002641bc07f861d11e5009e0f5802d004d00be0088cc11ace1dfc6c6402d804a3f9c1c7402780020104021801b06ae0dfc81c819d006a03fc0f5801320de001c013861d218e0044657810f1989009e00b84ba8037006c1a183cb06a60f8c06b88a50046004c01380ff20f61842013c013129a009c821804f005a0e1c0f6402d8c3a038a013c0132086008600b8398803700044a6819d03f60d0c1ad8ff32056035c01381b70746055403f4007802e2d445a790531689000600b80010152004c1a1800d0046006c01080ff10d206740cf857d03ae07ac00385250dd607941068371032e05bc84088a71a69001e00b801b01fe0004054802110d206740eb802f033e07ac1a1800d0046001c0168137064a0f8c111814305cd00b600b80130a3e04e401c81e7050e00ea003c017003600841a18001001a138401280a9004603fc017836d005a1a0c2ca8163033e15f40f5830f0096079c01f8011002e001c024814d1779012e00b80ff026e272405c40498fb6079a000c02d003603fc0128001038e008410181e503d6067c445825a807f0b4c6c9900d1ad900ee264803a807301cc0ae4035859e47847f9402d802e006c01283430b4a167c2d1802f04ea00d40ce819f036e035c0978357059e027401640358036008407f8869003600844af80170036010400085a30b4a03fc2cf802f04ea00940bf8071005900be00b82f8805b005c2d185a50026006c248802d0132040a016c0170b461694009801b0922167c0c380ff007605c40cb900d130a24ea010c017030e03fc012832f066a07548a881eb004229340e083510b1e164424881e503ce0ac4016820d02e100b68b980390ded00860ee9150803700941a18021003e02f4001801b005a00bc00988af071e0614109803505461dec0dc8442806b005c452837f004a22bc0e485a5006a00440ac8b37007b414c5954035807e30aa016c02d005e004a016c0210686000c00f85a5001e005423e4021802e0094010802f00260e3c10182a50b4a00b409385b9128e04543a5803d11d200540f482bd006a2cfa01ec38f004e169441a8b73006a2dd2016c00f002e00bc0098011004a0a941c780270b4a30cc6158c35187220d4016881311d200d6375838c805f005c0188021802e00942778127004625ac0b381150b7200b447485a30ed2026c01082030b8207940f5812b0102222a016d02307ca004a012c343004a033c01785a3006a00b4001801f04ba00f4008900d001e309a01fc73f11f500f6806847d206e2e7a01bc017006213ba01ac343004a033c4a3402d804a00bc4818343019e265c16f80bd003e18ac03087750cfe0a3c32d8475044a00b4173402f86860094067801f040a00d4017807b006e09748738017006a009400f8205005e01ec00982790686021400182df04ba074c2e08061051a19fc32e824708a20aec3c68f210d7500be0128343019e00d400182df04ba0a0c1968331061200bc01b803f007a001402c403f802e) (q (ReplayFast.packedGroup 4 0x42c0478df2800b0024000810b043e119400b80310011000e00180130012000410f8005019200340a38425002205243b2821f0002429c83781eb033e066c12481c90e4e237a008c001084a087c0a380c912160b3410f8001214e41bc0f5819f0336019412481c9001e3b743938ede801f087c00086c703e2446c2f28c70801b087c00980010192002e28788da800b0024001821f00020064005893700260034000821f20a61df448590070562001400a801b0022003a00dc21f00021df448582a9039500566bf82a91af5003e5c781891761003600b8001043e4412005c0170012000400c80030026087c0a3800d06ae0d6c842837f072a114400d800f002a414c72c805300161c2409b847a802b087c0008147210a0d5c1bf835b08a2006c00c8015003a066c0f5905320de00a472f401d843e00040a3835706fe0d6c2288015210a006c0e4801d032a430411d87cb20ee3b7a00ec21f00023aec82990070876397c15884e50312007435c401b802e087c0008edb1db200568228c5d2201003e000821f12160d6c228915700310036004800300260f2c00b821f000200641d6800d214e002c0668046801b00047e88018800f005c10f80011aed000e00b80090002087c882821f0002000c8118bb48007087c0008011064d00060018001001a) (ReplayFast.packedGroup 3 0x48005043e0024000800b00260334853818700060064893800680170024000800313960062002c0010065000e005800500061684004815f00de024a005c0090002087c00280c900160034004834f0009003610f80090002001400187a31216168405086b90492087c0048001028e001c00784aa800f087c004800101dd0016002821f0012000446d4005802e087c0048001000a429c0018187008614941f18f9b10760c9400381010012065403240078bde0412002c017002600140068009125e0dfc10f80010c3a208c003400d802e002410f8001009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31722 : (runProg 6 (evenMask 217) (s31722,get4 s31722 0) p31722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h82 h85 h89 h104 h114 h119 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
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
  have good : Claims4 f s31722 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4736,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u85 85),Z5598,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u55 Z1989 55),(R Z6872 u68 68),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R Z2783 u114 114),(R Z7345 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z340,Z4928,Z340,Z340⟩,⟨(R Z1408 u89 89),Z6106,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2191,(R Z6987 u89 89),Z2191,Z2191⟩,⟨Z3045,Z7452,Z3045,Z3045⟩⟩,⟨⟨Z621,Z5060,Z621,Z621⟩,⟨(R u32 Z1575 32),Z6538,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,(R Z7119 u89 89),Z2329,Z2329⟩,⟨Z3331,(R Z7709 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z775,Z5200,Z775,Z775⟩,⟨Z1821,(R Z6771 u68 68),Z1821,Z1821⟩,⟨(R u112 Z2472 112),(R Z7226 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1209 32),Z5733,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2027 u104 104) u119 119),Z6896,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R (R (R Z2887 u104 104) u119 119) u128 128),Z7363,(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R (R Z2887 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z379,Z4946,Z379,Z379⟩,⟨(R u96 Z1445 96),(R (R Z6191 u74 74) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,Z7009,Z2227,Z2227⟩,⟨(R Z3103 u128 128),Z7477,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z667,Z5082,Z667,Z667⟩,⟨(R u32 Z1632 32),Z6686,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2345,Z7138,Z2345,Z2345⟩,⟨Z3439,Z7734,Z3439,Z3439⟩⟩,⟨⟨Z936,Z5242,Z936,Z936⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6791 u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2615 113),(R Z7255 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4816,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5858,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2112,Z6919,Z2112,Z2112⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7382,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z478,Z4976,Z478,Z478⟩,⟨(R u21 Z1486 21),Z6298,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2247 48),(R Z7048 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3151,Z7590,Z3151,Z3151⟩⟩,⟨⟨Z706,Z5139,Z706,Z706⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6731 u68 68) u74 74),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2377 112),(R Z7173 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3564,Z7757,Z3564,Z3564⟩⟩,⟨⟨(R Z984 u81 81),Z5273,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1918,(R (R Z6833 u68 68) u89 89),Z1918,Z1918⟩,⟨Z2671,(R Z7275 u74 74),Z2671,Z2671⟩,Z4148⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4894,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1364,(R Z5990 u68 68),Z1364,Z1364⟩,⟨Z2156,Z6941,Z2156,Z2156⟩,⟨Z3009,Z7422,Z3009,Z3009⟩⟩,⟨⟨Z561,Z5017,Z561,Z561⟩,⟨(R u32 Z1532 32),Z6410,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z7072,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3205 u128 128),(R Z7688 u89 89),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z746,Z5163,Z746,Z746⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z6751 u68 68) u74 74),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2429 112),(R Z7194 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3684,Z7795,Z3684,Z3684⟩⟩,⟨⟨(R Z1040 u68 68),Z5368,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1956,(R Z6851 u68 68),Z1956,Z1956⟩,⟨Z2750,Z7301,Z2750,Z2750⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4746,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5658,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u55 Z1994 55),(R Z6877 u68 68),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R (R (R u55 (R (R Z2808 u51 51) u53 53) 55) u63 63) u183 183),(R Z7350 u89 89),(R (R (R u55 (R (R Z2808 u51 51) u53 53) 55) u63 63) u183 183),(R (R (R u55 (R (R Z2808 u51 51) u53 53) 55) u63 63) u183 183)⟩⟩,⟨⟨Z347,Z4932,Z347,Z347⟩,⟨Z1413,Z6118,Z1413,Z1413⟩,⟨Z2204,Z6992,Z2204,Z2204⟩,⟨Z3060,Z7456,Z3060,Z3060⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5064,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1599 96),Z6558,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,(R Z7123 u89 89),Z2333,Z2333⟩,⟨Z3337,(R Z7715 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5213,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1832,(R Z6776 u68 68),Z1832,Z1832⟩,⟨(R u112 Z2480 112),(R (R Z7241 u74 74) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3860⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4774,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u32 Z1221 32),Z5761,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),(R Z6904 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2892 u104 104) u128 128),Z7368,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z4952,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R u96 Z1452 96),(R Z6205 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,Z7019,Z2231,Z2231⟩,⟨(R (R (R (R Z3127 u53 53) u57 57) u63 63) u189 189),Z7482,(R (R (R (R Z3127 u53 53) u57 57) u63 63) u189 189),(R (R (R (R Z3127 u53 53) u57 57) u63 63) u189 189)⟩⟩,⟨⟨Z671,Z5093,Z671,Z671⟩,⟨(R u32 Z1640 32),(R Z6715 u68 68),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2349 48),Z7145,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3455,Z7740,Z3455,Z3455⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5258,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1873,(R Z6809 u68 68),Z1873,Z1873⟩,⟨Z2628,(R Z7259 u74 74),Z2628,Z2628⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4850,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1307,(R Z5887 u74 74),Z1307,Z1307⟩,⟨Z2131,Z6924,Z2131,Z2131⟩,⟨Z2976,Z7390,Z2976,Z2976⟩⟩,⟨⟨Z519,Z4984,Z519,Z519⟩,⟨(R (R Z1513 u85 85) u89 89),Z6313,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),Z7053,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3175,Z7595,Z3175,Z3175⟩⟩,⟨⟨(R Z720 u74 74),Z5143,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6737 u68 68) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),(R Z7179 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3614,Z7768,Z3614,Z3614⟩⟩,⟨⟨Z989,Z5290,Z989,Z989⟩,⟨Z1923,(R (R Z6838 u68 68) u89 89),Z1923,Z1923⟩,⟨(R Z2675 u114 114),(R Z7281 u74 74),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z4212⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4910,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1375,(R Z6002 u68 68),Z1375,Z1375⟩,⟨Z2164,Z6961,Z2164,Z2164⟩,⟨(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),(R Z7437 u89 89),(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨Z567,Z5029,Z567,Z567⟩,⟨(R u96 Z1546 96),Z6418,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2306,Z7077,Z2306,Z2306⟩,⟨(R u127 Z3249 127),(R Z7692 u89 89),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z761,Z5174,Z761,Z761⟩,⟨Z1797,(R (R Z6756 u68 68) u74 74),Z1797,Z1797⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7199 u74 74),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3733,Z7806,Z3733,Z3733⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5378,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1960,(R Z6856 u68 68),Z1960,Z1960⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7306,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4753,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1180,Z5709,Z1180,Z1180⟩,⟨Z1999,(R Z6884 u74 74),Z1999,Z1999⟩,⟨Z2840,Z7354,Z2840,Z2840⟩⟩,⟨⟨Z351,Z4938,Z351,Z351⟩,⟨(R u32 Z1420 32),Z6138,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2215,Z6996,Z2215,Z2215⟩,⟨Z3080,Z7461,Z3080,Z3080⟩⟩,⟨⟨Z651,Z5068,Z651,Z651⟩,⟨(R u96 Z1603 96),Z6590,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2337,Z7129,Z2337,Z2337⟩,⟨Z3395,(R Z7721 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5224,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1843,(R (R Z6782 u68 68) u89 89),Z1843,Z1843⟩,⟨(R u113 Z2512 113),(R (R Z7246 u74 74) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u2 Z155 2),Z4785,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u96 Z1236 96),Z5772,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),(R Z6909 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2930 113),Z7372,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4968,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1466,(R Z6222 u74 74),Z1466,Z1466⟩,⟨Z2236,(R Z7038 u74 74),Z2236,Z2236⟩,⟨(R u127 Z3133 127),(R Z7579 u89 89),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z679,Z5110,Z679,Z679⟩,⟨(R u96 Z1645 96),(R Z6721 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2359 48),Z7152,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3465,Z7745,Z3465,Z3465⟩⟩,⟨⟨Z969,Z5262,Z969,Z969⟩,⟨Z1899,(R Z6813 u68 68),Z1899,Z1899⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7265 u74 74),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4044⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4861,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R Z1328 u18 18),(R Z5954 u68 68),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2136,Z6930,Z2136,Z2136⟩,⟨Z2988,(R Z7412 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5002,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6322,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z7059,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,Z7599,Z3181,Z3181⟩⟩,⟨⟨Z735,Z5149,Z735,Z735⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6741 u68 68),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2401,(R Z7183 u74 74),Z2401,Z2401⟩,⟨Z3618,Z7774,Z3618,Z3618⟩⟩,⟨⟨(R Z1015 u18 18),Z5304,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1931,(R Z6842 u68 68),Z1931,Z1931⟩,⟨(R Z2680 u114 114),(R Z7286 u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4276⟩⟩,⟨⟨⟨Z310,Z4916,Z310,Z310⟩,⟨Z1383,Z6029,Z1383,Z1383⟩,⟨Z2170,Z6965,Z2170,Z2170⟩,⟨(R u127 Z3031 127),(R Z7442 u89 89),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z588,Z5033,Z588,Z588⟩,⟨(R u96 Z1557 96),(R Z6502 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,(R Z7096 u89 89),Z2312,Z2312⟩,⟨(R (R u127 (R Z3258 u119 119) 127) u128 128),(R Z7697 u89 89),(R (R u127 (R Z3258 u119 119) 127) u128 128),(R (R u127 (R Z3258 u119 119) 127) u128 128)⟩⟩,⟨⟨Z766,Z5183,Z766,Z766⟩,⟨Z1808,(R (R Z6761 u68 68) u74 74),Z1808,Z1808⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7217 u74 74),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3759,Z7821,Z3759,Z3759⟩⟩,⟨⟨(R u21 Z1105 21),Z5524,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1970,(R Z6861 u68 68),Z1970,Z1970⟩,⟨Z2769,Z7324,Z2769,Z2769⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4759,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5720,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2021,Z6892,Z2021,Z2021⟩,⟨Z2852,Z7359,Z2852,Z2852⟩⟩,⟨⟨Z359,Z4942,Z359,Z359⟩,⟨(R u32 Z1431 32),(R Z6170 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,Z7001,Z2223,Z2223⟩,⟨Z3087,Z7472,Z3087,Z3087⟩⟩,⟨⟨Z657,Z5077,Z657,Z657⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6662,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2341,Z7134,Z2341,Z2341⟩,⟨Z3433,(R Z7726 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5231,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1852,(R Z6786 u68 68),Z1852,Z1852⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z7250 u74 74),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z3878⟩⟩,⟨⟨⟨Z159,Z4804,Z159,Z159⟩,⟨(R u96 Z1244 96),Z5819,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6914 u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2958,Z7377,Z2958,Z2958⟩⟩,⟨⟨Z472,Z4972,Z472,Z472⟩,⟨(R u21 Z1480 21),Z6265,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2240,(R Z7044 u74 74),Z2240,Z2240⟩,⟨(R u127 Z3145 127),(R Z7583 u89 89),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z694,Z5127,Z694,Z694⟩,⟨(R u96 Z1650 96),(R Z6725 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2363 48),Z7161,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3514,Z7751,Z3514,Z3514⟩⟩,⟨⟨Z979,Z5266,Z979,Z979⟩,⟨Z1906,(R (R Z6829 u68 68) u89 89),Z1906,Z1906⟩,⟨Z2660,(R Z7270 u74 74),Z2660,Z2660⟩,Z4080⟩⟩,⟨⟨⟨Z263,Z4877,Z263,Z263⟩,⟨(R u82 Z1351 82),(R Z5970 u68 68),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2143,Z6936,Z2143,Z2143⟩,⟨(R Z2996 u114 114),Z7417,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z556,Z5007,Z556,Z556⟩,⟨(R u32 Z1522 32),Z6338,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),Z7066,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3190,Z7612,Z3190,Z3190⟩⟩,⟨⟨Z739,Z5153,Z739,Z739⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6746 u68 68),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2406 48),(R Z7189 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3656,Z7786,Z3656,Z3656⟩⟩,⟨⟨Z1022,Z5353,Z1022,Z1022⟩,⟨Z1946,(R Z6847 u68 68),Z1946,Z1946⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7296 u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z4508⟩⟩,⟨⟨⟨Z331,Z4924,Z331,Z331⟩,⟨Z1403,Z6041,Z1403,Z1403⟩,⟨(R Z2184 u74 74),(R Z6983 u89 89),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u127 Z3037 127),Z7447,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5043,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1561 96),(R Z6510 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2319,Z7100,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7702 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z771,Z5195,Z771,Z771⟩,⟨Z1814,(R Z6766 u68 68),Z1814,Z1814⟩,⟨(R u48 Z2463 48),(R Z7221 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3763⟩,⟨⟨Z1137,Z5544,Z1137,Z1137⟩,⟨(R Z1976 u104 104),(R Z6866 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2776,Z7330,Z2776,Z2776⟩,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z5603,Z1148,Z1148⟩,⟨Z1990,(R Z6873 u68 68),Z1990,Z1990⟩,⟨(R Z2785 u114 114),(R Z7346 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z341,Z4929,Z341,Z341⟩,⟨(R Z1409 u89 89),Z6109,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2192,(R Z6989 u89 89),Z2192,Z2192⟩,⟨Z3049,Z7453,Z3049,Z3049⟩⟩,⟨⟨Z622,Z5061,Z622,Z622⟩,⟨(R u32 Z1577 32),Z6542,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2330,(R Z7120 u89 89),Z2330,Z2330⟩,⟨Z3333,(R Z7710 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z777,Z5202,Z777,Z777⟩,⟨Z1822,(R Z6772 u68 68),Z1822,Z1822⟩,⟨(R u112 Z2473 112),(R (R Z7238 u74 74) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1215 32),Z5743,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2028 u104 104) u119 119),Z6899,(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨(R (R Z2888 u119 119) u128 128),Z7364,(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩⟩,⟨⟨Z382,Z4947,Z382,Z382⟩,⟨(R u96 Z1446 96),(R Z6194 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,Z7010,Z2228,Z2228⟩,⟨(R Z3104 u128 128),Z7478,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z668,Z5083,Z668,Z668⟩,⟨(R u32 Z1633 32),Z6702,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2346,Z7139,Z2346,Z2346⟩,⟨Z3451,Z7735,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5247,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z6792 u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2616 113),(R Z7256 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4818,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5869,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2115,(R Z6921 u89 89),Z2115,Z2115⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7385,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u2 Z479 2),Z4977,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1489,(R Z6306 u89 89),Z1489,Z1489⟩,⟨(R u48 Z2249 48),(R Z7050 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3156,Z7591,Z3156,Z3156⟩⟩,⟨⟨Z707,Z5140,Z707,Z707⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6732 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2378 112),(R Z7175 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3566,Z7758,Z3566,Z3566⟩⟩,⟨⟨(R Z985 u81 81),Z5280,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1919,(R (R Z6834 u68 68) u89 89),Z1919,Z1919⟩,⟨Z2672,(R Z7276 u74 74),Z2672,Z2672⟩,Z4168⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4899,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1372,(R Z5991 u68 68),Z1372,Z1372⟩,⟨Z2158,Z6944,Z2158,Z2158⟩,⟨(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),(R Z7434 u89 89),(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨Z562,Z5018,Z562,Z562⟩,⟨(R u32 Z1533 32),Z6411,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),Z7073,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3207 u128 128),(R Z7689 u89 89),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z747,Z5167,Z747,Z747⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R Z6753 u68 68) u74 74) u89 89),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7195 u74 74),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3708,Z7796,Z3708,Z3708⟩⟩,⟨⟨(R u21 Z1044 21),Z5374,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1957,(R Z6853 u68 68),Z1957,Z1957⟩,⟨Z2754,Z7302,Z2754,Z2754⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4749,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5674,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z1995,(R Z6881 u68 68),Z1995,Z1995⟩,⟨(R (R (R u55 (R (R Z2809 u51 51) u53 53) 55) u63 63) u183 183),(R Z7351 u89 89),(R (R (R u55 (R (R Z2809 u51 51) u53 53) 55) u63 63) u183 183),(R (R (R u55 (R (R Z2809 u51 51) u53 53) 55) u63 63) u183 183)⟩⟩,⟨⟨Z348,Z4933,Z348,Z348⟩,⟨(R u32 Z1414 32),(R Z6126 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2205,Z6993,Z2205,Z2205⟩,⟨Z3061,Z7458,Z3061,Z3061⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5065,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1600 96),Z6562,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,(R Z7126 u89 89),Z2334,Z2334⟩,⟨Z3339,(R Z7716 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5217,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1834,(R Z6777 u68 68),Z1834,Z1834⟩,⟨(R u112 Z2483 112),(R (R Z7242 u74 74) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3861⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4779,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u96 Z1229 96),Z5764,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2921 113),Z7369,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z4958,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R u96 Z1456 96),(R Z6206 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,Z7025,Z2232,Z2232⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7487,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z676,Z5097,Z676,Z676⟩,⟨(R u32 Z1642 32),(R Z6716 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),Z7146,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3456,Z7741,Z3456,Z3456⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5259,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6810 u68 68),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2645,(R Z7260 u74 74),Z2645,Z2645⟩,Z4024⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4851,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1310,Z5895,Z1310,Z1310⟩,⟨Z2133,Z6925,Z2133,Z2133⟩,⟨Z2978,Z7391,Z2978,Z2978⟩⟩,⟨⟨Z522,Z4992,Z522,Z522⟩,⟨(R (R Z1514 u85 85) u89 89),Z6314,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z7055,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3176,Z7596,Z3176,Z3176⟩⟩,⟨⟨Z721,Z5144,Z721,Z721⟩,⟨Z1712,(R Z6738 u68 68),Z1712,Z1712⟩,⟨(R u112 Z2388 112),(R Z7180 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3615,Z7770,Z3615,Z3615⟩⟩,⟨⟨Z999,Z5293,Z999,Z999⟩,⟨Z1924,(R Z6839 u68 68),Z1924,Z1924⟩,⟨(R Z2676 u114 114),(R Z7282 u74 74),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z4224⟩⟩,⟨⟨⟨Z300,Z4911,Z300,Z300⟩,⟨Z1376,(R Z6006 u68 68),Z1376,Z1376⟩,⟨Z2165,Z6962,Z2165,Z2165⟩,⟨(R u127 Z3026 127),(R Z7438 u89 89),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z569,Z5030,Z569,Z569⟩,⟨(R u96 Z1547 96),Z6438,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2308,Z7079,Z2308,Z2308⟩,⟨(R u127 Z3250 127),(R Z7694 u89 89),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z762,Z5176,Z762,Z762⟩,⟨Z1798,(R (R Z6757 u68 68) u74 74),Z1798,Z1798⟩,⟨(R u112 Z2434 112),(R Z7200 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3735,Z7810,Z3735,Z3735⟩⟩,⟨⟨Z1095,Z5379,Z1095,Z1095⟩,⟨Z1967,(R Z6857 u68 68),Z1967,Z1967⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7321 u89 89),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4756,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1191,Z5710,Z1191,Z1191⟩,⟨Z2014,Z6888,Z2014,Z2014⟩,⟨(R u55 Z2841 55),Z7355,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z352,Z4939,Z352,Z352⟩,⟨(R u32 Z1425 32),Z6146,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,Z6998,Z2217,Z2217⟩,⟨Z3081,Z7468,Z3081,Z3081⟩⟩,⟨⟨Z652,Z5069,Z652,Z652⟩,⟨(R u96 Z1604 96),Z6602,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,Z7130,Z2338,Z2338⟩,⟨Z3397,(R Z7722 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5225,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1844,(R Z6783 u68 68),Z1844,Z1844⟩,⟨(R u113 Z2513 113),(R (R Z7247 u74 74) u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u2 Z156 2),Z4788,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u96 Z1238 96),Z5775,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R Z6910 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2933 113),Z7374,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4969,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u21 Z1471 21),(R Z6226 u74 74),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2237,(R Z7040 u74 74),Z2237,Z2237⟩,⟨Z3137,(R Z7580 u89 89),Z3137,Z3137⟩⟩,⟨⟨Z680,Z5116,Z680,Z680⟩,⟨(R u96 Z1646 96),(R Z6722 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),Z7153,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3467,Z7746,Z3467,Z3467⟩⟩,⟨⟨Z970,Z5263,Z970,Z970⟩,⟨Z1900,(R Z6815 u68 68),Z1900,Z1900⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7266 u74 74),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4056⟩⟩,⟨⟨⟨(R u2 Z260 2),Z4862,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R Z1332 u18 18),(R Z5958 u68 68),(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨Z2138,Z6931,Z2138,Z2138⟩,⟨Z2991,Z7413,Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5003,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6325,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z7060,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,Z7600,Z3182,Z3182⟩⟩,⟨⟨Z736,Z5150,Z736,Z736⟩,⟨Z1749,(R Z6742 u68 68),Z1749,Z1749⟩,⟨(R u48 Z2402 48),(R Z7185 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3619,Z7776,Z3619,Z3619⟩⟩,⟨⟨(R u82 Z1016 82),Z5305,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1932,(R Z6843 u68 68),Z1932,Z1932⟩,⟨(R u113 Z2712 113),(R Z7291 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4308⟩⟩,⟨⟨⟨Z320,Z4921,Z320,Z320⟩,⟨Z1385,Z6030,Z1385,Z1385⟩,⟨Z2176,Z6969,Z2176,Z2176⟩,⟨(R u127 Z3032 127),(R Z7443 u89 89),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z590,Z5036,Z590,Z590⟩,⟨(R u96 Z1558 96),(R Z6505 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2313,Z7097,Z2313,Z2313⟩,⟨(R (R u127 Z3260 127) u128 128),(R Z7698 u89 89),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨Z767,Z5184,Z767,Z767⟩,⟨Z1810,(R (R Z6762 u68 68) u74 74),Z1810,Z1810⟩,⟨(R u48 Z2456 48),(R Z7218 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3760,Z7824,Z3760,Z3760⟩⟩,⟨⟨(R Z1121 u18 18),Z5536,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R Z1971 u104 104),(R Z6862 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2770,Z7325,Z2770,Z2770⟩,Z4616⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),Z4760,(R (R u2 Z61 2) u18 18),(R (R u2 Z61 2) u18 18)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5721,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2024 u104 104) u119 119),Z6893,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z2853,Z7360,Z2853,Z2853⟩⟩,⟨⟨Z360,Z4943,Z360,Z360⟩,⟨(R u32 Z1432 32),(R Z6174 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2224,Z7002,Z2224,Z2224⟩,⟨Z3092,Z7473,Z3092,Z3092⟩⟩,⟨⟨Z659,Z5078,Z659,Z659⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6670,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨Z2342,Z7135,Z2342,Z2342⟩,⟨Z3434,(R Z7730 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5233,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1858,(R Z6787 u68 68),Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R Z7251 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3879⟩⟩,⟨⟨⟨Z160,Z4806,Z160,Z160⟩,⟨(R u96 Z1245 96),Z5833,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6915 u74 74),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2959,Z7378,Z2959,Z2959⟩⟩,⟨⟨(R u2 Z473 2),Z4973,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u21 Z1483 21),Z6270,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2241,(R Z7045 u74 74),Z2241,Z2241⟩,⟨(R u127 Z3146 127),(R Z7586 u89 89),(R u127 Z3146 127),(R u127 Z3146 127)⟩⟩,⟨⟨Z695,Z5132,Z695,Z695⟩,⟨(R u96 Z1652 96),(R Z6728 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),Z7162,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3515,Z7752,Z3515,Z3515⟩⟩,⟨⟨Z980,Z5269,Z980,Z980⟩,⟨Z1907,(R (R Z6830 u68 68) u89 89),Z1907,Z1907⟩,⟨Z2661,(R Z7271 u74 74),Z2661,Z2661⟩,Z4084⟩⟩,⟨⟨⟨Z283,Z4878,Z283,Z283⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5977 u68 68),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2144,Z6937,Z2144,Z2144⟩,⟨(R Z2997 u114 114),Z7418,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z557,Z5013,Z557,Z557⟩,⟨(R u32 Z1523 32),Z6342,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z7067,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,Z7616,Z3191,Z3191⟩⟩,⟨⟨Z740,Z5155,Z740,Z740⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6747 u68 68),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2408 48),(R (R Z7191 u74 74) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3658,Z7788,Z3658,Z3658⟩⟩,⟨⟨Z1024,Z5357,Z1024,Z1024⟩,⟨Z1948,(R Z6848 u68 68),Z1948,Z1948⟩,⟨Z2734,Z7297,Z2734,Z2734⟩,Z4516⟩⟩,⟨⟨⟨Z333,Z4925,Z333,Z333⟩,⟨Z1404,Z6042,Z1404,Z1404⟩,⟨(R Z2185 u74 74),(R Z6984 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u127 Z3042 127),Z7448,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z616 u68 68),Z5052,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1572,Z6533,Z1572,Z1572⟩,⟨Z2326,Z7105,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7704 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z772,Z5196,Z772,Z772⟩,⟨Z1815,(R (R Z6768 u68 68) u89 89),Z1815,Z1815⟩,⟨(R u48 Z2466 48),(R Z7222 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3764⟩,⟨⟨(R u82 Z1138 82),Z5547,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1977,(R Z6867 u68 68),Z1977,Z1977⟩,⟨Z2780,Z7331,Z2780,Z2780⟩,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4743,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z5634,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 Z1991 55),(R Z6875 u68 68),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R Z2786 u114 114),(R Z7347 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z342,Z4930,Z342,Z342⟩,⟨(R Z1410 u89 89),Z6110,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2201,(R Z6990 u89 89),Z2201,Z2201⟩,⟨Z3052,Z7454,Z3052,Z3052⟩⟩,⟨⟨Z628,Z5062,Z628,Z628⟩,⟨(R u32 Z1578 32),Z6546,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2331,(R Z7121 u89 89),Z2331,Z2331⟩,⟨Z3334,(R Z7711 u89 89),Z3334,Z3334⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5203,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1826,(R Z6773 u68 68),Z1826,Z1826⟩,⟨(R u112 Z2476 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4766,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1218 32),Z5744,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),(R Z6901 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),Z7365,(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4948,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u96 Z1450 96),(R Z6198 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z7013,Z2229,Z2229⟩,⟨Z3105,Z7480,Z3105,Z3105⟩⟩,⟨⟨Z669,Z5086,Z669,Z669⟩,⟨(R u32 Z1636 32),(R Z6713 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2347,Z7140,Z2347,Z2347⟩,⟨Z3452,Z7736,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5250,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z6807 u68 68) u89 89),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2617 113),(R Z7257 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4843,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z5875 u68 68),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2121,Z6922,Z2121,Z2121⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7386,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z512,Z4981,Z512,Z512⟩,⟨Z1502,Z6309,Z1502,Z1502⟩,⟨(R u48 Z2253 48),(R Z7051 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3158,Z7592,Z3158,Z3158⟩⟩,⟨⟨Z717,Z5141,Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6733 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2385 112),(R (R Z7177 u74 74) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3572,Z7762,Z3572,Z3572⟩⟩,⟨⟨(R Z986 u81 81),Z5286,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1920,(R (R Z6836 u68 68) u89 89),Z1920,Z1920⟩,⟨Z2673,(R Z7277 u74 74),Z2673,Z2673⟩,Z4172⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4904,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1373,(R Z5994 u68 68),Z1373,Z1373⟩,⟨Z2161,Z6945,Z2161,Z2161⟩,⟨(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),(R Z7435 u89 89),(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨Z563,Z5019,Z563,Z563⟩,⟨(R u32 Z1534 32),Z6413,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z7075,Z2295,Z2295⟩,⟨(R Z3208 u128 128),(R Z7690 u89 89),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z748,Z5168,Z748,Z748⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z6754 u68 68) u74 74),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2431 112),(R Z7196 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3710,Z7800,Z3710,Z3710⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5375,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1958,(R Z6854 u68 68),Z1958,Z1958⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7304,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4751,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5681,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u55 Z1996 55),(R Z6882 u68 68),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R Z7352 u89 89),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z349,Z4934,Z349,Z349⟩,⟨(R u32 Z1418 32),Z6130,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2208,Z6994,Z2208,Z2208⟩,⟨Z3075,Z7459,Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5066,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1601 96),Z6570,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,(R Z7127 u89 89),Z2335,Z2335⟩,⟨Z3392,(R Z7717 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5220,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1838,(R Z6778 u68 68),Z1838,Z1838⟩,⟨(R (R u112 (R Z2487 u104 104) 112) u128 128),(R (R Z7243 u74 74) u89 89),(R (R u112 (R Z2487 u104 104) 112) u128 128),(R (R u112 (R Z2487 u104 104) 112) u128 128)⟩,Z3863⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4780,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u96 Z1232 96),Z5768,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),(R Z6907 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2924 113),Z7370,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4966,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1457 96),(R Z6210 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2233,Z7026,Z2233,Z2233⟩,⟨(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),Z7488,(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189)⟩⟩,⟨⟨Z677,Z5100,Z677,Z677⟩,⟨(R u96 Z1643 96),(R Z6718 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),Z7150,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3458,Z7742,Z3458,Z3458⟩⟩,⟨⟨Z967,Z5260,Z967,Z967⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6811 u68 68),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2646,(R Z7263 u74 74),Z2646,Z2646⟩,Z4028⟩⟩,⟨⟨⟨Z247,Z4854,Z247,Z247⟩,⟨Z1313,Z5943,Z1313,Z1313⟩,⟨Z2134,Z6926,Z2134,Z2134⟩,⟨Z2984,Z7395,Z2984,Z2984⟩⟩,⟨⟨Z531,Z4994,Z531,Z531⟩,⟨(R Z1515 u89 89),Z6318,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2260 48),(R Z7057 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3179,Z7597,Z3179,Z3179⟩⟩,⟨⟨(R Z723 u74 74),Z5145,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u2 Z1727 2),(R Z6739 u68 68),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2389 112),(R Z7181 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3616,Z7771,Z3616,Z3616⟩⟩,⟨⟨Z1009,Z5298,Z1009,Z1009⟩,⟨Z1927,(R Z6840 u68 68),Z1927,Z1927⟩,⟨(R Z2677 u114 114),(R Z7284 u74 74),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z4232⟩⟩,⟨⟨⟨Z308,Z4913,Z308,Z308⟩,⟨Z1379,(R Z6018 u68 68),Z1379,Z1379⟩,⟨Z2167,Z6963,Z2167,Z2167⟩,⟨Z3029,(R Z7439 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z574,Z5031,Z574,Z574⟩,⟨(R u96 Z1548 96),(R Z6493 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2310,Z7080,Z2310,Z2310⟩,⟨(R u127 Z3253 127),(R Z7695 u89 89),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z764,Z5178,Z764,Z764⟩,⟨Z1799,(R (R Z6758 u68 68) u74 74),Z1799,Z1799⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7201 u74 74),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3741,Z7816,Z3741,Z3741⟩⟩,⟨⟨(R u21 Z1099 21),Z5455,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1968,(R Z6858 u68 68),Z1968,Z1968⟩,⟨Z2763,Z7322,Z2763,Z2763⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4757,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R Z1195 u85 85),Z5712,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2016,(R Z6890 u89 89),Z2016,Z2016⟩,⟨(R u55 Z2843 55),Z7356,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z353,Z4940,Z353,Z353⟩,⟨(R u32 Z1426 32),Z6150,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,Z6999,Z2218,Z2218⟩,⟨Z3082,Z7469,Z3082,Z3082⟩⟩,⟨⟨Z653,Z5070,Z653,Z653⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6606,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2339,Z7131,Z2339,Z2339⟩,⟨Z3399,(R Z7724 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u82 Z920 82),Z5227,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1846,(R Z6784 u68 68),Z1846,Z1846⟩,⟨(R u113 Z2515 113),(R Z7248 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u2 Z157 2),Z4800,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u96 Z1241 96),Z5784,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,(R Z6911 u74 74),Z2083,Z2083⟩,⟨(R u113 Z2936 113),Z7375,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u2 Z470 2),Z4970,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1472,Z6234,Z1472,Z1472⟩,⟨Z2238,(R (R Z7042 u74 74) u89 89),Z2238,Z2238⟩,⟨Z3139,(R Z7581 u89 89),Z3139,Z3139⟩⟩,⟨⟨Z692,Z5120,Z692,Z692⟩,⟨(R u96 Z1648 96),(R Z6723 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),Z7156,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3510,Z7747,Z3510,Z3510⟩⟩,⟨⟨Z971,Z5264,Z971,Z971⟩,⟨Z1901,(R Z6816 u68 68),Z1901,Z1901⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7267 u74 74),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4060⟩⟩,⟨⟨⟨Z261,Z4864,Z261,Z261⟩,⟨(R Z1333 u18 18),(R (R Z5962 u68 68) u74 74),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2140,Z6933,Z2140,Z2140⟩,⟨(R Z2993 u114 114),Z7414,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z550,Z5004,Z550,Z550⟩,⟨(R u32 Z1520 32),Z6326,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z7061,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,Z7604,Z3184,Z3184⟩⟩,⟨⟨Z737,Z5151,Z737,Z737⟩,⟨(R Z1759 u114 114),(R Z6743 u68 68),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2403 48),(R Z7186 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3620,Z7777,Z3620,Z3620⟩⟩,⟨⟨(R u82 Z1017 82),Z5330,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1934,(R Z6845 u68 68),Z1934,Z1934⟩,⟨(R u113 Z2713 113),(R Z7292 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4384⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4922,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1394,(R Z6034 u74 74),Z1394,Z1394⟩,⟨Z2179,Z6970,Z2179,Z2179⟩,⟨Z3034,Z7444,Z3034,Z3034⟩⟩,⟨⟨Z591,Z5038,Z591,Z591⟩,⟨(R u96 Z1559 96),(R Z6507 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,Z7098,Z2314,Z2314⟩,⟨(R (R u127 (R Z3261 u119 119) 127) u128 128),(R Z7699 u89 89),(R (R u127 (R Z3261 u119 119) 127) u128 128),(R (R u127 (R Z3261 u119 119) 127) u128 128)⟩⟩,⟨⟨Z768,Z5185,Z768,Z768⟩,⟨Z1812,(R (R Z6763 u68 68) u74 74),Z1812,Z1812⟩,⟨(R u48 Z2461 48),(R Z7219 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3761,Z7825,Z3761,Z3761⟩⟩,⟨⟨(R u82 Z1133 82),Z5537,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z1972 u104 104),(R Z6863 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2774,Z7326,Z2774,Z2774⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u119 119),Z5723,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2025 u104 104),Z6894,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2866,Z7361,Z2866,Z2866⟩⟩,⟨⟨Z377,Z4944,Z377,Z377⟩,⟨(R u96 Z1440 96),(R Z6175 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2225,Z7003,Z2225,Z2225⟩,⟨(R Z3099 u128 128),Z7474,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z665,Z5080,Z665,Z665⟩,⟨(R u32 Z1627 32),Z6678,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2343,Z7136,Z2343,Z2343⟩,⟨Z3436,(R Z7731 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5236,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1865 u104 104),(R Z6788 u68 68),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2604 113),(R Z7252 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3881⟩⟩,⟨⟨⟨Z161,Z4808,Z161,Z161⟩,⟨(R u96 Z1247 96),Z5839,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6916 u74 74),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2962,Z7380,Z2962,Z2962⟩⟩,⟨⟨Z475,Z4974,Z475,Z475⟩,⟨(R u21 Z1484 21),Z6274,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2242,(R Z7046 u74 74),Z2242,Z2242⟩,⟨(R u127 Z3147 127),(R Z7587 u89 89),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z697,Z5133,Z697,Z697⟩,⟨(R u96 Z1653 96),(R Z6729 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2375 112),Z7165,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3531,Z7754,Z3531,Z3531⟩⟩,⟨⟨Z981,Z5270,Z981,Z981⟩,⟨Z1911,(R (R Z6831 u68 68) u89 89),Z1911,Z1911⟩,⟨Z2662,(R Z7272 u74 74),Z2662,Z2662⟩,Z4116⟩⟩,⟨⟨⟨Z289,Z4880,Z289,Z289⟩,⟨Z1360,(R (R Z5986 u68 68) u89 89),Z1360,Z1360⟩,⟨Z2145,Z6939,Z2145,Z2145⟩,⟨(R Z2998 u114 114),Z7420,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z559,Z5014,Z559,Z559⟩,⟨(R u32 Z1530 32),Z6346,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z7069,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3193,Z7618,Z3193,Z3193⟩⟩,⟨⟨Z741,Z5158,Z741,Z741⟩,⟨Z1765,(R (R Z6748 u68 68) u74 74),Z1765,Z1765⟩,⟨(R u48 Z2410 48),(R Z7192 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3675,Z7789,Z3675,Z3675⟩⟩,⟨⟨(R u82 Z1028 82),Z5363,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1950,(R Z6849 u68 68),Z1950,Z1950⟩,⟨Z2748,Z7298,Z2748,Z2748⟩,Z4520⟩⟩,⟨⟨⟨Z335,Z4926,Z335,Z335⟩,⟨Z1406,Z6090,Z1406,Z1406⟩,⟨(R Z2188 u74 74),(R Z6985 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u127 Z3043 127),Z7450,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5057,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1573 32),Z6534,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,Z7106,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7705 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z773,Z5197,Z773,Z773⟩,⟨Z1817,(R Z6769 u68 68),Z1817,Z1817⟩,⟨(R u48 Z2468 48),(R Z7224 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3829⟩,⟨⟨(R u82 Z1139 82),Z5560,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u55 Z1980 55),(R Z6868 u68 68),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R Z2781 u114 114),(R Z7343 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1160 21),Z5635,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u55 Z1993 55),(R Z6876 u68 68),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2797 55),(R Z7348 u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z346,Z4931,Z346,Z346⟩,⟨(R Z1412 u89 89),Z6111,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2203,(R Z6991 u89 89),Z2203,Z2203⟩,⟨Z3054,Z7455,Z3054,Z3054⟩⟩,⟨⟨Z634,Z5063,Z634,Z634⟩,⟨(R u32 Z1580 32),Z6550,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,(R Z7122 u89 89),Z2332,Z2332⟩,⟨Z3335,(R Z7712 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5211,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1828,(R Z6774 u68 68),Z1828,Z1828⟩,⟨(R u112 Z2477 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1219 32),Z5745,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),(R Z6902 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z2891 u104 104) u119 119) u128 128),Z7367,(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R Z403 u104 104),Z4949,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u96 Z1451 96),(R Z6202 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2230,Z7014,Z2230,Z2230⟩,⟨Z3115,Z7481,Z3115,Z3115⟩⟩,⟨⟨Z670,Z5091,Z670,Z670⟩,⟨(R u32 Z1638 32),(R (R Z6714 u68 68) u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2348,Z7144,Z2348,Z2348⟩,⟨Z3454,Z7739,Z3454,Z3454⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5253,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1871,(R Z6808 u68 68),Z1871,Z1871⟩,⟨(R Z2626 u119 119),(R Z7258 u74 74),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4849,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5879,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2130,Z6923,Z2130,Z2130⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7389,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z518,Z4983,Z518,Z518⟩,⟨Z1508,Z6310,Z1508,Z1508⟩,⟨(R u48 Z2254 48),(R Z7052 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3163,Z7594,Z3163,Z3163⟩⟩,⟨⟨(R Z718 u74 74),Z5142,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6735 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),(R Z7178 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3591,Z7766,Z3591,Z3591⟩⟩,⟨⟨(R Z988 u81 81),Z5287,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1922,(R (R Z6837 u68 68) u89 89),Z1922,Z1922⟩,⟨Z2674,(R Z7278 u74 74),Z2674,Z2674⟩,Z4184⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4907,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1374,(R Z5998 u68 68),Z1374,Z1374⟩,⟨Z2162,(R Z6960 u89 89),Z2162,Z2162⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7436 u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z564,Z5024,Z564,Z564⟩,⟨(R u32 Z1535 32),Z6415,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2300,Z7076,Z2300,Z2300⟩,⟨(R Z3210 u128 128),(R Z7691 u89 89),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z749,Z5173,Z749,Z749⟩,⟨Z1796,(R (R Z6755 u68 68) u74 74),Z1796,Z1796⟩,⟨(R u112 Z2432 112),(R Z7197 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3724,Z7801,Z3724,Z3724⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5376,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1959,(R Z6855 u68 68),Z1959,Z1959⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7305,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4752,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u55 Z1167 55),Z5705,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1997 55),(R Z6883 u68 68),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R (R u55 (R (R Z2813 u51 51) u53 53) 55) u63 63) u183 183),Z7353,(R (R (R u55 (R (R Z2813 u51 51) u53 53) 55) u63 63) u183 183),(R (R (R u55 (R (R Z2813 u51 51) u53 53) 55) u63 63) u183 183)⟩⟩,⟨⟨Z350,Z4935,Z350,Z350⟩,⟨(R u32 Z1419 32),Z6134,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,Z6995,Z2209,Z2209⟩,⟨Z3077,Z7460,Z3077,Z3077⟩⟩,⟨⟨Z650,Z5067,Z650,Z650⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6578,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2336,Z7128,Z2336,Z2336⟩,⟨Z3394,(R Z7718 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5223,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1840,(R Z6780 u68 68),Z1840,Z1840⟩,⟨(R u113 Z2511 113),(R (R Z7245 u74 74) u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4782,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u96 Z1235 96),Z5770,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),(R Z6908 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2927 113),Z7371,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4967,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1458 96),(R Z6214 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2235,(R Z7037 u74 74),Z2235,Z2235⟩,⟨(R u127 Z3132 127),(R Z7578 u89 89),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨Z678,Z5104,Z678,Z678⟩,⟨(R u96 Z1644 96),(R (R Z6720 u68 68) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),Z7151,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3460,Z7743,Z3460,Z3460⟩⟩,⟨⟨Z968,Z5261,Z968,Z968⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6812 u68 68),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2647,(R Z7264 u74 74),Z2647,Z2647⟩,Z4032⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4860,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1317,Z5951,Z1317,Z1317⟩,⟨Z2135,Z6927,Z2135,Z2135⟩,⟨Z2985,Z7396,Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4996,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R Z1516 u85 85),Z6321,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2261 48),Z7058,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3180,Z7598,Z3180,Z3180⟩⟩,⟨⟨Z724,Z5146,Z724,Z724⟩,⟨(R u2 Z1730 2),(R Z6740 u68 68),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2390 112),(R Z7182 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3617,Z7773,Z3617,Z3617⟩⟩,⟨⟨(R Z1010 u18 18),Z5303,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1930,(R Z6841 u68 68),Z1930,Z1930⟩,⟨(R Z2678 u114 114),(R Z7285 u74 74),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z4236⟩⟩,⟨⟨⟨Z309,Z4914,Z309,Z309⟩,⟨Z1380,(R Z6026 u68 68),Z1380,Z1380⟩,⟨Z2168,Z6964,Z2168,Z2168⟩,⟨(R u127 Z3030 127),(R Z7441 u89 89),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z586,Z5032,Z586,Z586⟩,⟨(R u96 Z1556 96),(R Z6497 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2311,Z7081,Z2311,Z2311⟩,⟨(R u127 Z3256 127),(R Z7696 u89 89),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z765,Z5179,Z765,Z765⟩,⟨Z1800,(R (R Z6759 u68 68) u74 74),Z1800,Z1800⟩,⟨(R u112 Z2436 112),(R (R Z7216 u74 74) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3758,Z7820,Z3758,Z3758⟩⟩,⟨⟨(R u21 Z1104 21),Z5459,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1969,(R Z6860 u68 68),Z1969,Z1969⟩,⟨Z2764,Z7323,Z2764,Z2764⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4758,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5714,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2018,Z6891,Z2018,Z2018⟩,⟨(R u55 Z2844 55),Z7357,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z354,Z4941,Z354,Z354⟩,⟨(R u32 Z1430 32),Z6158,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,Z7000,Z2219,Z2219⟩,⟨Z3086,Z7471,Z3086,Z3086⟩⟩,⟨⟨Z654,Z5071,Z654,Z654⟩,⟨(R u96 Z1606 96),Z6618,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2340,Z7132,Z2340,Z2340⟩,⟨Z3432,(R Z7725 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5230,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1847,(R Z6785 u68 68),Z1847,Z1847⟩,⟨(R u113 Z2516 113),(R Z7249 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3877⟩⟩,⟨⟨⟨Z158,Z4802,Z158,Z158⟩,⟨(R u96 Z1242 96),Z5800,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,(R Z6912 u74 74),Z2084,Z2084⟩,⟨Z2946,Z7376,Z2946,Z2946⟩⟩,⟨⟨Z471,Z4971,Z471,Z471⟩,⟨(R u21 Z1477 21),Z6262,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2239,(R Z7043 u74 74),Z2239,Z2239⟩,⟨Z3141,(R Z7582 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z693,Z5122,Z693,Z693⟩,⟨(R u96 Z1649 96),(R Z6724 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),Z7157,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3512,Z7748,Z3512,Z3512⟩⟩,⟨⟨Z972,Z5265,Z972,Z972⟩,⟨Z1905,(R Z6817 u68 68),Z1905,Z1905⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7269 u74 74),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4068⟩⟩,⟨⟨⟨Z262,Z4871,Z262,Z262⟩,⟨(R u82 Z1348 82),(R Z5966 u68 68),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2141,(R Z6935 u89 89),Z2141,Z2141⟩,⟨(R Z2994 u114 114),Z7416,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z554,Z5005,Z554,Z554⟩,⟨(R u32 Z1521 32),Z6330,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),Z7062,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3189,Z7610,Z3189,Z3189⟩⟩,⟨⟨Z738,Z5152,Z738,Z738⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6745 u68 68),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2405 48),(R Z7187 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3654,Z7784,Z3654,Z3654⟩⟩,⟨⟨(R u82 Z1019 82),Z5342,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1943,(R Z6846 u68 68),Z1943,Z1943⟩,⟨(R u113 Z2724 113),Z7294,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4416⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4923,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1395,(R Z6035 u74 74),Z1395,Z1395⟩,⟨Z2183,(R Z6982 u89 89),Z2183,Z2183⟩,⟨Z3035,Z7446,Z3035,Z3035⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5040,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1560 96),(R Z6509 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,Z7099,Z2315,Z2315⟩,⟨(R (R u127 (R Z3262 u119 119) 127) u128 128),(R Z7700 u89 89),(R (R u127 (R Z3262 u119 119) 127) u128 128),(R (R u127 (R Z3262 u119 119) 127) u128 128)⟩⟩,⟨⟨Z769,Z5188,Z769,Z769⟩,⟨Z1813,(R Z6764 u68 68),Z1813,Z1813⟩,⟨(R u48 Z2462 48),(R Z7220 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3762,Z7830,Z3762,Z3762⟩⟩,⟨⟨(R u82 Z1134 82),Z5543,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z1974 u104 104),(R Z6864 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2775,Z7327,Z2775,Z2775⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5727,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2026 u104 104) u119 119),Z6895,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨Z2879,Z7362,Z2879,Z2879⟩⟩,⟨⟨Z378,Z4945,Z378,Z378⟩,⟨(R u96 Z1444 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z7004,Z2226,Z2226⟩,⟨(R Z3101 u128 128),Z7476,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z666,Z5081,Z666,Z666⟩,⟨(R u32 Z1629 32),Z6682,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2344,Z7137,Z2344,Z2344⟩,⟨Z3437,Z7733,Z3437,Z3437⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5240,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6790 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2605 113),(R Z7254 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1255,Z5848,Z1255,Z1255⟩,⟨Z2110,Z6917,Z2110,Z2110⟩,⟨Z2965,Z7381,Z2965,Z2965⟩⟩,⟨⟨(R u2 Z477 2),Z4975,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨Z1485,Z6282,Z1485,Z1485⟩,⟨(R u48 Z2243 48),(R Z7047 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3150,Z7588,Z3150,Z3150⟩⟩,⟨⟨Z705,Z5138,Z705,Z705⟩,⟨(R u96 Z1655 96),(R Z6730 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z7172,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3533,Z7756,Z3533,Z3533⟩⟩,⟨⟨(R Z983 u81 81),Z5272,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1912,(R (R Z6832 u68 68) u89 89),Z1912,Z1912⟩,⟨Z2664,(R Z7273 u74 74),Z2664,Z2664⟩,Z4124⟩⟩,⟨⟨⟨Z293,Z4885,Z293,Z293⟩,⟨Z1362,(R Z5989 u68 68),Z1362,Z1362⟩,⟨Z2146,Z6940,Z2146,Z2146⟩,⟨Z2999,Z7421,Z2999,Z2999⟩⟩,⟨⟨Z560,Z5015,Z560,Z560⟩,⟨(R u32 Z1531 32),Z6409,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),(R Z7071 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3202,Z7625,Z3202,Z3202⟩⟩,⟨⟨Z742,Z5160,Z742,Z742⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R Z6749 u68 68) u74 74),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2428 112),(R Z7193 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3677,Z7790,Z3677,Z3677⟩⟩,⟨⟨(R u82 Z1030 82),Z5365,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1955,(R Z6850 u68 68),Z1955,Z1955⟩,⟨Z2749,Z7300,Z2749,Z2749⟩,Z4524⟩⟩,⟨⟨⟨Z336,Z4927,Z336,Z336⟩,⟨(R Z1407 u89 89),(R Z6102 u74 74),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2189,(R Z6986 u89 89),Z2189,Z2189⟩,⟨(R u127 Z3044 127),Z7451,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z618,Z5058,Z618,Z618⟩,⟨(R u32 Z1574 32),Z6535,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,(R Z7118 u89 89),Z2328,Z2328⟩,⟨Z3330,(R Z7706 u89 89),Z3330,Z3330⟩⟩,⟨⟨Z774,Z5198,Z774,Z774⟩,⟨Z1818,(R Z6770 u68 68),Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R Z7225 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3830⟩,⟨⟨(R u82 Z1140 82),Z5582,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u55 Z1983 55),(R Z6869 u68 68),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R Z2782 u114 114),(R Z7344 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z4735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31722 ok31722)
