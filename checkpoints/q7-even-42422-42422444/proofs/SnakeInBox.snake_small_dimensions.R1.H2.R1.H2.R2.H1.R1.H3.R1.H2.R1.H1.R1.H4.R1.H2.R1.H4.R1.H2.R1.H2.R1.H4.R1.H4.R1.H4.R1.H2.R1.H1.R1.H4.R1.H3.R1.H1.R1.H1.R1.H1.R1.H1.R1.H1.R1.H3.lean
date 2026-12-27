import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32697 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3424633) (lf 2113540) (lf 2113540)) (node (lf 26941055082509) (lf 1117024659922944112) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 666609714020384780) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648386740299874350) (lf 8781397866791225835556) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 15944596496389) (lf 900809546141335580) (lf 15944596496389) (lf 15944596496389)) (node (lf 11363464596172608782356) (lf 8855220867485170778140) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027448521) (lf 675618017618608142) (lf 14027448521) (lf 14027448521)) (node (lf 8389615675) (lf 909818392381833254) (lf 8389615675) (lf 8389615675))) (node (node (lf 50031738740763) (lf 783720904101576748) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 891797393312587802) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 8707556838504631844884) (lf 14564270233) (lf 14564270233)) (node (lf 3326231) (lf 891820483862380612) (lf 3326231) (lf 3326231))) (node (node (lf 1351843) (lf 900827140340645946) (lf 1351843) (lf 1351843)) (node (lf 116561655931074) (lf 6124994647185017716744) (lf 116561655931074) (lf 116561655931074)) (node (lf 778273) (lf 891795194289471510) (lf 778273) (lf 778273)) (lf 3227975))) (node (node (node (lf 1188989885655097348) (lf 3408255) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 26941189349415) (lf 7895909108658213191704) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 7231862344203410636812) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279995991998988336) (lf 882795692421578788) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117110136348821) (lf 878294296917508126) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639143) (lf 9297933719155262193694) (lf 12416639143) (lf 12416639143)) (node (lf 51132995625029) (lf 7305658328797149446158) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093889002893577404478) (lf 909834881834975274) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 981886983952621714) (lf 1080958479508570156) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341815) (lf 909818392851595302) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253801626) (lf 81367216242708) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473695) (lf 108859839103046) (lf 3473695) (lf 3473695))) (node (node (lf 161631296618535) (lf 954873083104755784) (lf 161631296618535) (lf 161631296618535)) (node (lf 40136939708425) (lf 8560027915313891016712) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1071939182874443798) (lf 1908841) (lf 1908841)) (lf 3359055))) (node (node (node (lf 13758734477) (lf 878300893584719896) (lf 13758734477) (lf 13758734477)) (node (lf 1071961176731410598) (lf 9297870665461944008728) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100949364644900102929465358) (lf 1071933684510441484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980582581) (lf 8781695104366632828964) (lf 16980582581) (lf 16980582581))) (node (node (lf 100615985504407) (lf 954870333990141982) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639529) (lf 8043735271623384268840) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470535) (lf 909805195020877838) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 8187953194) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730829) (lf 981891932828155950) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325175) (lf 108859839004705) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 882786896328556564) (lf 14832853205) (lf 14832853205)) (lf 3457321)) (node (node (lf 57727112224777) (lf 1080976071694614604) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 74774978314248) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 891797393312661530) (lf 16040960235) (lf 16040960235)) (lf 3318163))) (node (node (node (lf 14026924173) (lf 1135014318682636312) (lf 14026924173) (lf 14026924173)) (node (lf 1450157) (lf 8855274908481676066840) (lf 1450157) (lf 1450157)) (node (lf 131405532684431) (lf 8707773006888699510796) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 1062940778772709414) (lf 2039929) (lf 2039929))) (node (node (lf 84122774184073) (lf 837761900606865448) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 693632410155433998) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901719) (lf 909805198242299918) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 1071965570347876402) (lf 3326217) (lf 3326217))) (node (node (lf 105014032031895) (lf 963877534721294388) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515697) (lf 639585916695986184) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 7453178242589612261398) (lf 6376054863) (lf 6376054863)) (lf 3350935)) (node (node (lf 128105521160329) (lf 981901280086278228) (lf 128105521160329) (lf 128105521160329)) (node (lf 181425459003467) (lf 8707773004689676255240) (lf 181425459003467) (lf 181425459003467)) (node (lf 139104396091597) (lf 8707745992987516633114) (lf 139104396091597) (lf 139104396091597)) (lf 3342701)))) (node (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 1135043458626453624) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 8707529812508821061644) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191861423) (lf 90165456748580) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46731190509573) (lf 954852741669879836) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416622741) (lf 6862945487022662680606) (lf 12416622741) (lf 12416622741)) (node (lf 16174948557) (lf 7453178238191565750286) (lf 16174948557) (lf 16174948557)) (node (lf 69827243499579) (lf 91267653058598) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 87421711769747) (lf 878304193461829676) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389107741) (lf 90168610930724) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905995) (lf 7231862348601457147924) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490073) (lf 8707773037675025088580) (lf 3490073) (lf 3490073))) (node (node (lf 24741763391493) (lf 954870335869190202) (lf 24741763391493) (lf 24741763391493)) (node (lf 179225630408775) (lf 8559964864919107715080) (lf 179225630408775) (lf 179225630408775)) (node (lf 106390194915959185433296928) (lf 82471559774230) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490121))) (node (node (node (lf 13490135177) (lf 3539327) (lf 13490135177) (lf 13490135177)) (node (lf 61026049810471) (lf 9297861658262689251352) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117504253868195217548) (lf 8707601870102859120652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107185) (lf 8560181053094384680996) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954862087519248530) (lf 878297595452440606) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819292311) (lf 7822203200455068467230) (lf 12819292311) (lf 12819292311)) (node (lf 12544200349672429731860) (lf 8781397854696597929998) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17114718431) (lf 1071964470836232234) (lf 17114718431) (lf 17114718431))) (node (node (lf 85837127663781805736280084) (lf 810743601377476654) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 8187625505) (lf 4228309039) (lf 4228309039)) (node (lf 122060489179290) (lf 1062930883167993876) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195173) (lf 1071967769371230282) (lf 3195173) (lf 3195173))) (node (node (lf 819750800968704162) (lf 981894683016511560) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 57729259970569) (lf 7305658325498614562824) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 7453223280784909303834) (lf 66527500509225) (lf 66527500509225)) (lf 3277139))) (node (node (node (lf 43433863667727) (lf 900809545872900120) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 7895981166252251250712) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 909804095509250060) (lf 114912858300559) (lf 114912858300559)) (node (lf 16913465524) (lf 91262820892710) (lf 16913465524) (lf 16913465524))) (node (node (lf 118209782210711) (lf 981891931754414110) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 8855419042361449857082) (lf 12416639129) (lf 12416639129)) (node (lf 12617996333166656798742) (lf 1071934784022134798) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3260675) (lf 130850071887914) (lf 3260675) (lf 3260675))) (node (node (lf 990895282651873420) (lf 1144009973803499566) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9371806279240076607646) (lf 130850541650002) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 909808494092828692) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 97318121824421) (lf 1144026466477916236) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 74772294025224) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 1071941381091835930) (lf 1941613) (lf 1941613)) (lf 3473761))) (node (node (node (lf 14026907785) (lf 878288799225069596) (lf 14026907785) (lf 14026907785)) (node (lf 1974449) (lf 9372062965723380514840) (lf 1974449) (lf 1974449)) (node (lf 8781587041621250719886) (lf 76974001897484) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13872528070709319761976) (lf 7453367402570055188518) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 101715094446217) (lf 918826693899681832) (lf 101715094446217) (lf 101715094446217)) (node (lf 67623924949019) (lf 1044913185855119374) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 78073513525262) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 1062960569982206002) (lf 3326221) (lf 3326221))) (node (node (lf 122608365592731) (lf 1135006073083625524) (lf 122608365592731) (lf 122608365592731)) (node (lf 1663171) (lf 639585919380340744) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 738672807764066326) (lf 6375989279) (lf 6375989279)) (lf 3473729)) (node (node (lf 8560118005452542083208) (lf 981902379597906006) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 981897982156300482) (lf 1071931485487513608) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1135039063399416012) (lf 8560181047596826542106) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3309935)))) (node (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 6198808653873847435288) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 6051225687487578062860) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144046262788374702) (lf 882795691481907236) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 86321931657363) (lf 1080953531236483100) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148056213) (lf 8043537107742221467678) (lf 12148056213) (lf 12148056213)) (node (lf 1974481) (lf 6125057700878335901710) (lf 1974481) (lf 1974481)) (node (lf 14020102025499227422780) (lf 107756703334442) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 120407060603027) (lf 918841537910636588) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091067) (lf 90165456699425) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 747678904822841364) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293467) (lf 107760327475268) (lf 3293467) (lf 3293467))) (node (node (lf 1315079681447600132) (lf 1080966176089964602) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 963883583378350274) (lf 693629114908885000) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1810649) (lf 8560181045397803286550) (lf 1810649) (lf 1810649)) (lf 3244363))) (node (node (node (lf 1155085) (lf 878288798956634136) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 6420178589958019465240) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 8707610877302113878028) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464107210014928) (lf 8560199067492894195748) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 47830836387863) (lf 837759151492251678) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 7896017198347805163550) (lf 3825655861) (lf 3825655861)) (node (lf 14564368533) (lf 909805195020812302) (lf 14564368533) (lf 14564368533)) (node (lf 1056895) (lf 108859839004714) (lf 1056895) (lf 1056895))) (node (node (lf 103914386186389) (lf 900815593925050414) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341871) (lf 17247649842) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 891794094777843732) (lf 8389369947) (lf 8389369947)) (node (lf 3326245) (lf 1062977062656868434) (lf 3326245) (lf 3326245))) (node (node (lf 1384489) (lf 1135017070347386952) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 8781397851398063046664) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803273) (lf 747682203357724698) (lf 136905372803273) (lf 136905372803273)) (lf 3424597))) (node (node (node (lf 1216014783430770703) (lf 927848735823216664) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3288703017) (lf 7379481339386699038744) (lf 3288703017) (lf 3288703017)) (node (lf 122609439695047) (lf 76974001635340) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114800343) (lf 91264968376358) (lf 17114800343) (lf 17114800343))) (node (node (lf 963870386419859607) (lf 774711505823563816) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622837) (lf 693631310643806220) (lf 16711622837) (lf 16711622837)) (node (lf 14967038151) (lf 8707745986390446866446) (lf 14967038151) (lf 14967038151)) (node (lf 3350935) (lf 1044942872669356082) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915351) (lf 900827139937992756) (lf 52228882915351) (lf 52228882915351)) (node (lf 466977) (lf 130850071887905) (lf 466977) (lf 466977)) (node (lf 14832738461) (lf 1044916484390404116) (lf 14832738461) (lf 14832738461)) (lf 3326251)) (node (node (lf 128104984289447) (lf 981897981551394894) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 74774978379784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 909811792090644506) (lf 68726792233005) (lf 68726792233005)) (lf 3178857))) (node (node (node (lf 114361021612172) (lf 878296495806578716) (lf 114361021612172) (lf 114361021612172)) (node (lf 3959873587) (lf 7379409283991684235292) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 666610815679496206) (lf 1712209) (lf 1712209)) (node (lf 2039993) (lf 8781532975879558823974) (lf 2039993) (lf 2039993))) (node (node (lf 972861642219094152) (lf 954870334661230632) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12617998490) (lf 81372048007188) (lf 12617998490) (lf 12617998490)) (node (lf 14564384981) (lf 675621311321653268) (lf 14564384981) (lf 14564384981)) (node (lf 3293455) (lf 129749620506674) (lf 3293455) (lf 3293455))) (node (node (lf 855771350710796430) (lf 900819991971561526) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 46734143692805) (lf 6051198663690790535176) (lf 46734143692805) (lf 46734143692805)) (node (lf 17114587355) (lf 8560036930209727168534) (lf 17114587355) (lf 17114587355)) (lf 3178821)) (node (node (lf 163830319906859) (lf 1144031964036055126) (lf 163830319906859) (lf 163830319906859)) (node (lf 1679437) (lf 1071931486293049352) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 1044919782925287450) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3441009)))) (node (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693858444) (lf 6862891440528599253016) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 693631313932140556) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 1062939679261081636) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 1135014318951071772) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 7527046288075924013086) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 738668409717555214) (lf 6107619411) (lf 6107619411)) (node (lf 16980484285) (lf 129749620244522) (lf 16980484285) (lf 16980484285))) (node (node (lf 837756402579759250) (lf 954870334929666092) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12684992669) (lf 91262820859937) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 747678907507195924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490077) (lf 909835981883523142) (lf 3490077) (lf 3490077))) (node (node (lf 98967322140834) (lf 918844286085726280) (lf 98967322140834) (lf 98967322140834)) (node (lf 1646665) (lf 738665109035188232) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 1044917583902031894) (lf 1925315) (lf 1925315)) (lf 3391821))) (node (node (node (lf 1207006484530044932) (lf 878296495538143256) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 131404458746023) (lf 7600770210677578252312) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 891789696731267084) (lf 61028197556239) (lf 61028197556239)) (node (lf 1007699) (lf 1044925280483426340) (lf 1007699) (lf 1007699))) (node (node (lf 1252047979033067543) (lf 918823944785068062) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825639465) (lf 8043618172535514284062) (lf 3825639465) (lf 3825639465)) (node (lf 14295802005) (lf 1071934784022069262) (lf 14295802005) (lf 14295802005)) (node (lf 2105599) (lf 111058862293034) (lf 2105599) (lf 2105599))) (node (node (lf 121508719730843) (lf 954858789453594670) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325087) (lf 107757643005985) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 1062930883168059412) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 129750560243794) (lf 3309863) (lf 3309863))) (node (node (lf 57727112241189) (lf 954875282128011340) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 909801896485928968) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355549880520) (lf 8781397861293667696666) (lf 136355549880520) (lf 136355549880520)) (lf 3473751))) (node (node (node (lf 113811198828687) (lf 981891931351760920) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702697) (lf 9297942723055982067736) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 882782500966400012) (lf 122609439694991) (lf 122609439694991)) (node (lf 17047683286) (lf 891803990382493734) (lf 17047683286) (lf 17047683286))) (node (node (lf 84628054144109948558278664) (lf 810740302842593320) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9150418326558640242840) (lf 891789696731193356) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 999917878962077846) (lf 909805195557945358) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3514795) (lf 909835981346619442) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798358) (lf 927848737702264884) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564857) (lf 7231754255613330292744) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 1044916485598543892) (lf 6376087639) (lf 6376087639)) (lf 3309875)) (node (node (lf 128104984289445) (lf 1135020368882270286) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 8707745983091911983112) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314162220) (lf 1071941381091901466) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3342697))) (node (node (node (lf 10403094675) (lf 878300893853155356) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 8043492070646436053020) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448841) (lf 675618012786769934) (lf 5436448841) (lf 5436448841)) (node (lf 16712016089) (lf 8707755006783841157158) (lf 16712016089) (lf 16712016089))) (node (node (lf 1269787) (lf 1080956280485314600) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 82468875280406) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 7231817312605183361044) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 1071984262045827122) (lf 3211543) (lf 3211543))) (node (node (lf 999903581552427150) (lf 981891933365026870) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1459212463857246212) (lf 666607517144612872) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967038111) (lf 82468875354134) (lf 14967038111) (lf 14967038111)) (lf 3293509)) (node (node (lf 33538124898341) (lf 1135026963804553306) (lf 33538124898341) (lf 33538124898341)) (node (lf 42336231399437) (lf 8781289767206029213708) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856700463) (lf 1071941381897699354) (lf 62129856700463) (lf 62129856700463)) (lf 3539313))))) (node (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 1135039058432458864) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 7231790286609372577804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192090831) (lf 90163309264932) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 29139004497941) (lf 900827138327379996) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464596172608667668) (lf 9371729701549977747484) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948559) (lf 6125012664882062114830) (lf 16174948559) (lf 16174948559)) (node (lf 68727731871803) (lf 1044926379995054118) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1270046982769180699) (lf 810742501865848876) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107765) (lf 84670582890522) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 693635714663006228) (lf 16711884953) (lf 16711884953)) (node (lf 3375385) (lf 8781541999571487998020) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 918836589504331834) (lf 1368227) (lf 1368227)) (node (lf 116561924366530) (lf 675614714251886600) (lf 116561924366530) (lf 116561924366530)) (node (lf 761889) (lf 909809593067388950) (lf 761889) (lf 761889)) (lf 3293511))) (node (node (node (lf 1188989886728839172) (lf 3441023) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 26941189349391) (lf 8043483061248158040088) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 7305649320498383061004) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279995991730552880) (lf 8560172045895129923620) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 810733705035423890) (lf 774708756708950046) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416639127) (lf 6641611579735509680158) (lf 12416639127) (lf 12416639127)) (node (lf 46734814781461) (lf 7453232281387094294542) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093889002893577273406) (lf 107757643005994) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1286173) (lf 1116987276527599660) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 1071947978161569825) (lf 4228341807) (lf 4228341807)) (node (lf 122060556427418) (lf 882786895388819476) (lf 122060556427418) (lf 122060556427418)) (node (lf 3490079) (lf 8781695123058330501190) (lf 3490079) (lf 3490079))) (node (node (lf 161631833489447) (lf 954873085252239432) (lf 161631833489447) (lf 161631833489447)) (node (lf 48933166964745) (lf 8781388844198808289288) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 738675004102967322) (lf 66528037642313) (lf 66528037642313)) (lf 3440975))) (node (node (node (lf 112711552966797) (lf 819744752580083736) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071953480082833550) (lf 9371657641756916432920) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100949364644900102929432590) (lf 76974001569804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16711852213) (lf 1044925281691566116) (lf 16711852213) (lf 16711852213))) (node (node (lf 118208171548823) (lf 963859941058854942) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639513) (lf 6862999537914772619308) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 78070828908558) (lf 47834326425623) (lf 47834326425623)) (node (lf 3219847) (lf 1071984262045827114) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 1080959579020197934) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 111056177938465) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 8707745989688981749780) (lf 14832853197) (lf 14832853197)) (lf 3506473)) (node (node (lf 89462576903014139050622984) (lf 1117004868713644108) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912455598217) (lf 882780298319118344) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 909811792090578970) (lf 15906726091) (lf 15906726091)) (lf 3375457))) (node (node (node (lf 11879440521) (lf 1144003925751349272) (lf 11879440521) (lf 11879440521)) (node (lf 16174686381) (lf 9297996766251510611992) (lf 16174686381) (lf 16174686381)) (node (lf 131406606491791) (lf 1044912086343893004) (lf 131406606491791) (lf 131406606491791)) (node (lf 1693423836756508760) (lf 1071947978161668134) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 119307280507029) (lf 878304193193394216) (lf 119307280507029) (lf 119307280507029)) (node (lf 67624193450027) (lf 78068681285646) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973401625) (lf 1044913185855520782) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 108859839004722) (lf 3178765) (lf 3178765))) (node (node (lf 122606218076311) (lf 981883685752750132) (lf 122606218076311) (lf 122606218076311)) (node (lf 1153025970829459632) (lf 639585917232857096) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 8523604055) (lf 693636811490279446) (lf 8523604055) (lf 8523604055)) (lf 3375425)) (node (node (lf 6789194545579406164104) (lf 1117009266760155220) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459019851) (lf 909801899707416584) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104396091565) (lf 882790197547794458) (lf 139104396091565) (lf 139104396091565)) (lf 3211631)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 1144050655733727352) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 666609718852222988) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485263) (lf 1044925280483098660) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 7379454321087469649950) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712333) (lf 693632413443768334) (lf 1712333) (lf 1712333)) (node (lf 8255135803) (lf 8781695105466144456742) (lf 8255135803) (lf 8255135803))) (node (node (lf 102815008792731) (lf 900814494413422636) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107381) (lf 882795691481792545) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 738671708252438548) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522841) (lf 909834885056249924) (lf 3522841) (lf 3522841))) (node (node (lf 29139809902597) (lf 963872585778118714) (lf 29139809902597) (lf 29139809902597)) (node (lf 179226167279687) (lf 8781325793804024987656) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827037) (lf 7305793441184017317910) (lf 1827037) (lf 1827037)) (lf 3539273))) (node (node (node (lf 13490266249) (lf 734172511369134104) (lf 13490266249) (lf 13490266249)) (node (lf 61026049810447) (lf 9371648634557661675544) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898083468) (lf 8781388846397831544844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 8707755005684329529380) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087519273109) (lf 810737553727979550) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12282290327) (lf 6862999530218191224862) (lf 12282290327) (lf 12282290327)) (node (lf 12544200349672429617172) (lf 78068681359374) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114718399) (lf 107760327360554) (lf 17114718399) (lf 17114718399))) (node (node (lf 85837127663781805736280076) (lf 819750800632234030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 107756703334433) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 1071938082556952596) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 111058862358602) (lf 3227941) (lf 3227941))) (node (node (lf 95668787273890) (lf 1080973872671359048) (lf 95668787273890) (lf 95668787273890)) (node (lf 99135754527527676485877768) (lf 7453232278088559411208) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361844068098088) (lf 738675006787321882) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342675))) (node (node (node (lf 148437157003279) (lf 918823944382414872) (lf 148437157003279) (lf 148437157003279)) (node (lf 3288719405) (lf 8043555118842196099096) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 76971317280780) (lf 131405666967751) (lf 131405666967751)) (node (lf 138555109834932) (lf 882796790993469478) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 819742003801809042) (lf 1080953531370700830) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16711622839) (lf 9298140900131284402234) (lf 16711622839) (lf 16711622839)) (node (lf 14564384967) (lf 78073513263118) (lf 14564384967) (lf 14564384967)) (node (lf 3293443) (lf 891820483057057842) (lf 3293443) (lf 3293443))) (node (node (lf 990895282651824268) (lf 837768497676632116) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 516145) (lf 8187953185) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 8560199058696801173524) (lf 16980353237) (lf 16980353237)) (lf 3244331)) (node (node (lf 101716168335525) (lf 954876383787122766) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 1044909887320375304) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 84670582964250) (lf 68727060930637) (lf 68727060930637)) (lf 3490145))) (node (node (node (lf 14027202697) (lf 756694358065217564) (lf 14027202697) (lf 14027202697)) (node (lf 32439284441139) (lf 6198817663272125448220) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125297806) (lf 8781713105571002810380) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872528070709319761976) (lf 882796791933206566) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 119307280490633) (lf 918841537642201128) (lf 119307280490633) (lf 119307280490633)) (node (lf 67623924883483) (lf 1071934784021995534) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901705) (lf 8781695092272004923406) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 1071967769371164722) (lf 3211535) (lf 3211535))) (node (node (lf 105014031999119) (lf 1144013272338382900) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 8559928836122088685576) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 8560027923010472411158) (lf 8523603999) (lf 8523603999)) (lf 3506497)) (node (node (lf 8560118009301034123400) (lf 1117010366271782998) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1053955576194228418) (lf 74774978641928) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1135039063399415980) (lf 891797396802551834) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342703)))) (node (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 6346382606463792283672) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 693631311247785996) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913600174) (lf 909817289648783396) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 99516071190675) (lf 1080971123422527516) (lf 99516071190675) (lf 99516071190675)) (node (lf 846777897163456660) (lf 9297915704756752678942) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 50033618231379) (lf 738668407033200654) (lf 50033618231379) (lf 50033618231379)) (node (lf 114852675792889672121417788) (lf 108856349179946) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 102815008776339) (lf 927836092177694764) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058221) (lf 1062939679260966945) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961290) (lf 747678905359712276) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375389) (lf 1044942873877610564) (lf 3375389) (lf 3375389))) (node (node (lf 99517413531813) (lf 1116994973108994106) (lf 99517413531813) (lf 99517413531813)) (node (lf 113263121064130) (lf 8559982879317617229832) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810641) (lf 891795197779296278) (lf 1810641) (lf 1810641)) (lf 3260747))) (node (node (node (lf 42333143932933) (lf 756694357796782104) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403519221927) (lf 6641539518842936737816) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104534087) (lf 8781397853597086302220) (lf 52232104534087) (lf 52232104534087)) (node (lf 9445818464107209818288) (lf 8707773020082839044132) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47832447000599) (lf 878304192522305566) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655849) (lf 7379535385880762466334) (lf 3825655849) (lf 3825655849)) (node (lf 14832804037) (lf 78070828843022) (lf 14832804037) (lf 14832804037)) (node (lf 1056893) (lf 111056177938474) (lf 1056893) (lf 1056893))) (node (node (lf 121506572230805) (lf 918829992434565166) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341855) (lf 8187691041) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 909808493555761172) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 1071984262045827154) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663461) (lf 1144024267454660680) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 74770146476040) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 747682203894595610) (lf 136905372803241) (lf 136905372803241)) (lf 3359063))) (node (node (node (lf 11745353871) (lf 954852741401444376) (lf 11745353871) (lf 11745353871)) (node (lf 7583703085) (lf 7600842268271616311320) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717255) (lf 7453367388276404027404) (lf 131405532717255) (lf 131405532717255)) (node (lf 17114800311) (lf 1044926379994726438) (lf 17114800311) (lf 17114800311))) (node (node (lf 963870386419851410) (lf 878296496611885096) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416524441) (lf 738667307118895116) (lf 12416524441) (lf 12416524441)) (node (lf 122609976533143) (lf 8781532962685419290638) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 1062957271447273522) (lf 3416479) (lf 3416479))) (node (node (lf 34636696838159) (lf 918833290969448500) (lf 34636696838159) (lf 34636696838159)) (node (lf 401441) (lf 5460866824533992112136) (lf 401441) (lf 401441)) (node (lf 16980353181) (lf 1062930883168321556) (lf 16980353181) (lf 16980353181)) (lf 3506477)) (node (node (lf 128105521160359) (lf 1080977171206242382) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262138234951729288) (lf 7453367386077380771848) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639378441600868428) (lf 84667898675226) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3211625))) (node (node (node (lf 114361021612168) (lf 783715955829489692) (lf 114361021612168) (lf 114361021612168)) (node (lf 1378133375436881971) (lf 7600770212876601507868) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465229) (lf 5682272792713718054926) (lf 5436465229) (lf 5436465229)) (node (lf 16712016089) (lf 7453376409769309945894) (lf 16712016089) (lf 16712016089))) (node (node (lf 972878684850667668) (lf 963862690173468712) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12752216218) (lf 738672804677034006) (lf 12752216218) (lf 12752216218)) (node (lf 14564384969) (lf 675621313469136916) (lf 14564384969) (lf 14564384969)) (node (lf 3277077) (lf 130849266352178) (lf 3277077) (lf 3277077))) (node (node (lf 999886538786652302) (lf 900827140072210486) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1459212463857270853) (lf 6124985639985762959368) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 8781397859094644441110) (lf 14967070879) (lf 14967070879)) (lf 3195205)) (node (node (lf 163831125213227) (lf 1080983768276009050) (lf 163831125213227) (lf 163831125213227)) (node (lf 44535388921925) (lf 6124958620587021942796) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1071941381092163610) (lf 1957999) (lf 1957999)) (lf 3457393)))) (node (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877965025420) (lf 7526974227183351070744) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724033677) (lf 8707556834106585333772) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946281) (lf 1071946878650040356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339658901) (lf 1144003926019784732) (lf 99516339658901) (lf 99516339658901)) (node (lf 93694038668630720082395158) (lf 7822194193255813709854) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1522266157846528083) (lf 8781388847497343172622) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16980353213) (lf 130849266090026) (lf 16980353213) (lf 16980353213))) (node (node (lf 981871590655615122) (lf 963864889196724268) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980091053) (lf 91268122558502) (lf 16980091053) (lf 16980091053)) (node (lf 121510733373595) (lf 8560036929110215540756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3359007) (lf 8560199086184591867974) (lf 3359007) (lf 3359007))) (node (node (lf 98967590576290) (lf 918844288233209928) (lf 98967590576290) (lf 98967590576290)) (node (lf 44535120453701) (lf 7231862342004387381256) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 1062931982679949334) (lf 1925283) (lf 1925283)) (lf 3440973))) (node (node (node (lf 9887797121271134789636) (lf 783715955561054232) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 131403384938639) (lf 7822131139562495524888) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104501263) (lf 909804095509184524) (lf 52232104501263) (lf 52232104501263)) (node (lf 1007667) (lf 1062939679261343780) (lf 1007667) (lf 1007667))) (node (node (lf 10256777044239291973655) (lf 918841536971112478) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 3825639449) (lf 9297996769550045495326) (lf 3825639449) (lf 3825639449)) (node (lf 990910679573102740) (lf 78073513197582) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2105597) (lf 127550328815658) (lf 2105597) (lf 2105597))) (node (node (lf 103914386137229) (lf 963865988708352046) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325179) (lf 107760327360545) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 1071938082557018132) (lf 8389369933) (lf 8389369933)) (node (lf 3326247) (lf 130850071887954) (lf 3326247) (lf 3326247))) (node (node (lf 26940786663433) (lf 954875284275494988) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906183) (lf 74772293959688) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355549880488) (lf 747682208726433818) (lf 136355549880488) (lf 136355549880488)) (lf 3539287))) (node (node (node (lf 113261375897743) (lf 1080953530968047640) (lf 113261375897743) (lf 113261375897743)) (node (lf 1450159) (lf 7896026202248525037592) (lf 1450159) (lf 1450159)) (node (lf 131405532717199) (lf 891789697536802828) (lf 131405532717199) (lf 131405532717199)) (node (lf 17047683254) (lf 909818389160411174) (lf 17047683254) (lf 17047683254))) (node (node (lf 84628054252200188107210772) (lf 878300894658461736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 1062926485121409036) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 8560199055398266290190) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 108857154650162) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798350) (lf 954862087988478004) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564849) (lf 630578720125583368) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 1062930884108058644) (lf 6376087631) (lf 6376087631)) (lf 3391797)) (node (node (lf 101716168319113) (lf 1144027565989544014) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081294923) (lf 882780301943144456) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639378441399271468) (lf 84670583029786) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3178861))) (node (node (node (lf 10403111059) (lf 819744752848519196) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 8855148809891132719132) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965261) (lf 7453160223793056235534) (lf 7583965261) (lf 7583965261)) (node (lf 69827377979483) (lf 8781541983078813581350) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 32437673631771) (lf 1116985077504344104) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 82472029798422) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 7453178241490100633620) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 127551536955442) (lf 3227927) (lf 3227927))) (node (node (lf 270367) (lf 1116992774085738550) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 8559955857719852957704) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 1071939182068580374) (lf 17114587343) (lf 17114587343)) (lf 3342661)) (node (node (lf 24741897609229) (lf 1135026965952036954) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 5682263784414951669772) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438094895) (lf 747687701452734500) (lf 69826438094895) (lf 69826438094895)) (lf 3252619))))) (node (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 1144046257687216240) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 7453151215494289850380) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735759) (lf 882795691481841700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46731190542357) (lf 918823944650850332) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 8855274910680699322396) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712335) (lf 693632410759413774) (lf 1712335) (lf 1712335)) (node (lf 8523833435) (lf 1062940778772971558) (lf 8523833435) (lf 8523833435))) (node (node (lf 1270064576834273307) (lf 878300894926897196) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094009373) (lf 84671053381658) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 6125057704176870785044) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 891820486546735172) (lf 3408153) (lf 3408153))) (node (node (lf 1351717) (lf 927843788759089210) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7305586267904576503816) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 82468875419670) (lf 729121) (lf 729121)) (lf 3342663))) (node (node (node (lf 9740205152083657170948) (lf 3473791) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 34637770743847) (lf 8855139800492854706200) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960629901) (lf 7453223273088327909388) (lf 130306960629901) (lf 130306960629901)) (node (lf 111225898279994892218925104) (lf 8707745998485074772004) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 954848893111279762) (lf 878296495940796446) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015642742935) (lf 7379481342685233922078) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972254741) (lf 747675608972312590) (lf 48933972254741) (lf 48933972254741)) (node (lf 115457138711704186097745982) (lf 1044942872669356074) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 15944730714125) (lf 1135001675037114412) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 3355787297) (lf 4228341791) (lf 4228341791)) (node (lf 999920078253801626) (lf 909808493555695636) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522847) (lf 1044946171204354122) (lf 3522847) (lf 3522847))) (node (node (lf 161631833538599) (lf 963880284506996808) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259986953) (lf 747672308289945608) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 738675004639838234) (lf 66528037642281) (lf 66528037642281)) (lf 3457359))) (node (node (node (lf 112161730035853) (lf 837759151089598488) (lf 112161730035853) (lf 112161730035853)) (node (lf 1071961176731410574) (lf 6862963498122637312024) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300615) (lf 882782497342373900) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980287669) (lf 1062939680201080868) (lf 16980287669) (lf 16980287669))) (node (node (lf 118209782161559) (lf 963877533244899358) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 7527109346167288709164) (lf 12416639157) (lf 12416639157)) (node (lf 103366625961301253300994070) (lf 1044913185855258638) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3227907) (lf 1071986461069115434) (lf 3227907) (lf 3227907))) (node (node (lf 990878240020267148) (lf 1116988376039227438) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 1062960569982205985) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 882786899012911124) (lf 16980353243) (lf 16980353243)) (lf 3522857)) (node (node (lf 89464347826477860678582280) (lf 1135019267223158860) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502109321) (lf 891787497708077064) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 84667898609690) (lf 16040943819) (lf 16040943819)) (lf 3408225))) (node (node (node (lf 14026924169) (lf 1144021517937393688) (lf 14026924169) (lf 14026924169)) (node (lf 1450153) (lf 9371783742546483036184) (lf 1450153) (lf 1450153)) (node (lf 8781650092566125297862) (lf 1062926485121810444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693423836756508728) (lf 91267652796454) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 101715094462601) (lf 900812295390167080) (lf 101715094462601) (lf 101715094462601)) (node (lf 32439015923739) (lf 882783596853862414) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 1062927584633438222) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 111056177938482) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031887) (lf 981891933230809140) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 7231763262812585050120) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 693636814174634006) (lf 6376054815) (lf 6376054815)) (lf 3408193)) (node (node (lf 8560118009301034123428) (lf 1135023665269669972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416455883) (lf 1044909887320637448) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057627309) (lf 7453376403172240179226) (lf 132507057627309) (lf 132507057627309)) (lf 3244399)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 1144052854756982908) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 675616915422625804) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773255855) (lf 1071946878649974820) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182981059645284720644) (lf 981874339434151964) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685058213) (lf 7600815249972386922526) (lf 12685058213) (lf 12685058213)) (node (lf 16174948553) (lf 8781343811501069385742) (lf 16174948553) (lf 16174948553)) (node (lf 2072701) (lf 8781713119864653971494) (lf 2072701) (lf 2072701))) (node (node (lf 120407194837147) (lf 900827139401121836) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 891802890870751265) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 8560027921910960783380) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 1062957271447388228) (lf 3244315) (lf 3244315))) (node (node (lf 1315075283132653572) (lf 981886984287633466) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 179226167328839) (lf 693629112761401352) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827033) (lf 882787995840184342) (lf 1827033) (lf 1827033)) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 878287699444989976) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049777679) (lf 6198817661073102192664) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 738667312890281996) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 8781541981979301953572) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 878300893987373086) (lf 1237015) (lf 1237015)) (node (lf 855785096552431766) (lf 7379508364282998194206) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564368581) (lf 882783596853936142) (lf 14564368581) (lf 14564368581)) (node (lf 17114587327) (lf 108857154650154) (lf 17114587327) (lf 17114587327))) (node (node (lf 85837127663781805736230924) (lf 878301994572759086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341879) (lf 108856349179937) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 81372048080916) (lf 6241869909) (lf 6241869909)) (node (lf 3260709) (lf 8781695125257353756746) (lf 3260709) (lf 3260709))) (node (node (lf 100066833784994) (lf 1117002669690388552) (lf 100066833784994) (lf 100066833784994)) (node (lf 99135754527527676485861384) (lf 747672310437429256) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621357445551554600) (lf 8707601877799440515098) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375445))) (node (node (node (lf 148439304486927) (lf 918841536568459288) (lf 148439304486927) (lf 148439304486927)) (node (lf 3288719401) (lf 9371720692151699734552) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 1062926485121548300) (lf 114912858267791) (lf 114912858267791)) (node (lf 16644735156) (lf 891803990382428198) (lf 16644735156) (lf 16644735156))) (node (node (lf 963857191877664914) (lf 1116982328389730334) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416622761) (lf 9372026955618059157562) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 7453367389375915655182) (lf 119311441649815) (lf 119311441649815)) (node (lf 3318163) (lf 909834881834975282) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 878304193998700596) (lf 1302559) (lf 1302559)) (node (lf 516129) (lf 8658042962) (lf 516129) (lf 516129)) (node (lf 14832803997) (lf 8707773011286746021908) (lf 14832803997) (lf 14832803997)) (lf 3260715)) (node (node (lf 92919941079177) (lf 963883580894396494) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1062924286098292744) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930605) (lf 882790193923768346) (lf 68727060930605) (lf 68727060930605)) (lf 3514795))) (node (node (node (lf 96766553849992) (lf 878294296783290396) (lf 96766553849992) (lf 96766553849992)) (node (lf 3691421747) (lf 6346391615862070296604) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125265038) (lf 1062926486061547532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2040041) (lf 8560172046994641551398) (lf 2040041) (lf 2040041))) (node (node (lf 119309428007049) (lf 927833893154439208) (lf 119309428007049) (lf 119309428007049)) (node (lf 104466222637210) (lf 747678910661312532) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973286937) (lf 8781713106670514438158) (lf 5973286937) (lf 5973286937)) (node (lf 3244303) (lf 111058862293042) (lf 3244303) (lf 3244303))) (node (node (lf 122606218043535) (lf 1144021519816441908) (lf 122606218043535) (lf 122606218043535)) (node (lf 46734412161093) (lf 8781289765007005958152) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 747680004871340054) (lf 14967070935) (lf 14967070935)) (lf 3522881)) (node (node (lf 8560118009301034107016) (lf 1135024764781297750) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1053962173263995074) (lf 8781695088973470040072) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1080994218401956012) (lf 909811792627712026) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3375473)))) (node (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580074636) (lf 6420169582758764707864) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306960629963) (lf 693631311784656908) (lf 130306960629963) (lf 130306960629963)) (node (lf 1144046262788145326) (lf 90165456814116) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117108257235091) (lf 1116982328255512604) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 6862963501421172195358) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 7305649321597894688782) (lf 5839167571) (lf 5839167571)) (node (lf 14020102025498287898684) (lf 111055640870954) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 120407194820755) (lf 927848737165393964) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685058205) (lf 1071946878649925665) (lf 12685058205) (lf 12685058205)) (node (lf 104575551798932480008470554) (lf 7231871355800711905300) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3391773) (lf 1062957272387125316) (lf 3391773) (lf 3391773))) (node (node (lf 810742502202319010) (lf 1135009371618508858) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 117661167575234) (lf 6125057697579801018376) (lf 117661167575234) (lf 117661167575234)) (node (lf 1777873) (lf 909809593604456470) (lf 1777873) (lf 1777873)) (lf 3293515))) (node (node (node (lf 42334217805837) (lf 878294296514854936) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221903) (lf 6862900447727854010392) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197556295) (lf 76969169731596) (lf 61028197556295) (lf 61028197556295)) (node (lf 9445818464106941382832) (lf 8781559996377811468324) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47832447049751) (lf 900809546275553310) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 7527109338470707314718) (lf 3825655833) (lf 3825655833)) (node (lf 121510330671253) (lf 1044913185855193102) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056889) (lf 1062960569982205994) (lf 1056889) (lf 1056889))) (node (node (lf 103914386186381) (lf 927837191689322542) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 8658042930) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 81369363791892) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 127551536955474) (lf 3211559) (lf 3211559))) (node (node (lf 31338833174565) (lf 1144024269602144328) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 882780298319052808) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 7453232287984164061210) (lf 132506789159081) (lf 132506789159081)) (lf 3408215))) (node (node (node (lf 13892837519) (lf 963859940656201752) (lf 13892837519) (lf 13892837519)) (node (lf 7583703081) (lf 7895990173451506008088) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 882782498282045452) (lf 113813078204559) (lf 113813078204559)) (node (lf 16711868599) (lf 91267652730918) (lf 16711868599) (lf 16711868599))) (node (node (lf 1253401) (lf 783718705078321192) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 882782497342234636) (lf 16711622825) (lf 16711622825)) (node (lf 14967038103) (lf 8560181040999756775438) (lf 14967038103) (lf 14967038103)) (node (lf 3449251) (lf 1071964470836232242) (lf 3449251) (lf 3449251))) (node (node (lf 86440483642843358226989070) (lf 918841538447507508) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 96718788214909369626001440) (lf 6051162634893771505672) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9298154428528259072156) (lf 1071938082557280276) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3522861)) (node (node (lf 128104447402121) (lf 1117005968225271886) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 882780299258789896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639378441600868396) (lf 1044919782925025306) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3228009))) (node (node (node (lf 114361021595784) (lf 878297595318222876) (lf 114361021595784) (lf 114361021595784)) (node (lf 1482805) (lf 7822131141761518780444) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 6124994650483552600078) (lf 5436465225) (lf 5436465225)) (node (lf 16712016057) (lf 891803991187963942) (lf 16712016057) (lf 16712016057))) (node (node (lf 972878684850667656) (lf 981877088682983464) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548349) (lf 891795194289332246) (lf 1548349) (lf 1548349)) (node (lf 16711885015) (lf 6125012668180596998164) (lf 16711885015) (lf 16711885015)) (node (lf 3293461) (lf 8187953202) (lf 3293461) (lf 3293461))) (node (node (lf 999903581552459926) (lf 963870386754863158) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1459208065542299652) (lf 666607514997129224) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967038159) (lf 891795194289405974) (lf 14967038159) (lf 14967038159)) (lf 3227973)) (node (node (lf 163831125229611) (lf 1117012565295038554) (lf 163831125229611) (lf 163831125229611)) (node (lf 51132458688581) (lf 639588115719241740) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826572574799) (lf 84670583291930) (lf 69826572574799) (lf 69826572574799)) (lf 3482023)))) (node (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 7600761203478323494936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 693631316616495116) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279995991999184976) (lf 90168141168676) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 117108525703317) (lf 1144021518205829148) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437260579666835849238) (lf 7895981169550786134046) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1744981) (lf 747675606824828942) (lf 1744981) (lf 1744981)) (node (lf 1153060608667254972) (lf 8187691050) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 981886983952629915) (lf 981879287706239020) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091037) (lf 891803990382395425) (lf 16980091037) (lf 16980091037)) (node (lf 122610245001371) (lf 8707610881700160389140) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408159) (lf 909835984567877702) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 927851485340483656) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 7305649318299359805448) (lf 48933166964805) (lf 48933166964805)) (node (lf 1597603) (lf 1071939182068908054) (lf 1597603) (lf 1597603)) (lf 3457357))) (node (node (node (lf 11611119757) (lf 878297595049787416) (lf 11611119757) (lf 11611119757)) (node (lf 131404458745999) (lf 8043492068447412797464) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197523471) (lf 76971317215244) (lf 61028197523471) (lf 61028197523471)) (node (lf 679987) (lf 1071946878650302500) (lf 679987) (lf 679987))) (node (node (lf 1252047979033116695) (lf 927831144039825438) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639541) (lf 7822338313941447966760) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 882783596854001678) (lf 1761367) (lf 1761367)) (node (lf 2105585) (lf 129749620506666) (lf 2105585) (lf 2105585))) (node (node (lf 121506572181645) (lf 963877534318641198) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292335) (lf 909835981346619425) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 81372048146452) (lf 6241755165) (lf 6241755165)) (lf 3375401)) (node (node (lf 31338833174537) (lf 981896879892283468) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502125705) (lf 1044909887320309768) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033337000) (lf 84665751126042) (lf 131957033337000) (lf 131957033337000)) (lf 3359067))) (node (node (node (lf 9597722761) (lf 1116982327987077144) (lf 9597722761) (lf 9597722761)) (node (lf 16174686383) (lf 7600896311467144855576) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491847) (lf 8707754992490189996044) (lf 131406606491847) (lf 131406606491847)) (node (lf 16644751542) (lf 91264968441894) (lf 16644751542) (lf 16644751542))) (node (node (lf 84628054252200188107210760) (lf 819747502097350696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064487979) (lf 1071933684510367756) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973401685) (lf 8707773007988211138574) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 1044943972181000242) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550765582) (lf 954870335466537012) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 8707493781512778776584) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 693636808805924886) (lf 8523604059) (lf 8523604059)) (lf 3424565)) (node (node (lf 128105521160357) (lf 963886881576763476) (lf 128105521160357) (lf 128105521160357)) (node (lf 1486237360290627659) (lf 891787498513547272) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104127639757) (lf 7453367395972985421850) (lf 139104127639757) (lf 139104127639757)) (lf 3244397))) (node (node (node (lf 84672462880915) (lf 837759151358033948) (lf 84672462880915) (lf 84672462880915)) (node (lf 31339638464533) (lf 9150296715071022415900) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965257) (lf 675618014934253582) (lf 7583965257) (lf 7583965257)) (node (lf 69827377979451) (lf 909818389697478694) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029859676187) (lf 1134999476013858856) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107771) (lf 738675003700289562) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 693635711978651668) (lf 14564368537) (lf 14564368537)) (node (lf 3277079) (lf 129750560243762) (lf 3277079) (lf 3277079))) (node (node (lf 270365) (lf 1135007172595253302) (lf 270365) (lf 270365)) (node (lf 954875284611965122) (lf 666607519828967432) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14966972575) (lf 82471559708694) (lf 14966972575) (lf 14966972575)) (lf 3162439)) (node (node (lf 59926403964965) (lf 1144034163059310682) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 6051198665889813790732) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648386740367253550) (lf 7231871364596804927524) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3375481))))) (node (node (node (node (node (lf 13020446866) (lf 3506553) (lf 13020446866) (lf 13020446866)) (node (lf 97318390243469) (lf 1135043456478969976) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 666609716167868428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735727) (lf 891802890870800420) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801155093) (lf 927848736091652124) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622757) (lf 6420223629252828135454) (lf 12416622757) (lf 12416622757)) (node (lf 14027432137) (lf 693632411296284686) (lf 14027432137) (lf 14027432137)) (node (lf 8523833403) (lf 1071947978161930278) (lf 8523833403) (lf 8523833403))) (node (node (lf 1270064576834289691) (lf 837764099630121004) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107757) (lf 90163309215777) (lf 8389107757) (lf 8389107757)) (node (lf 51133398212635) (lf 738671706104954900) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424537) (lf 909834882371895364) (lf 3424537) (lf 3424537))) (node (node (lf 29140078370853) (lf 954865386523361338) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 675614716399370248) (lf 47834058006599) (lf 47834058006599)) (node (lf 663585) (lf 1044917583901769750) (lf 663585) (lf 663585)) (lf 3424585))) (node (node (node (lf 11342651529) (lf 3506559) (lf 11342651529) (lf 11342651529)) (node (lf 25841409253391) (lf 9150287705672744402968) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 738667310205927436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107241) (lf 882795695105933348) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087250813074) (lf 783715955963707422) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819292327) (lf 7527055295275178770462) (lf 12819292327) (lf 12819292327)) (node (lf 12544200349672429731908) (lf 8560036925811680657422) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 14093889002892771967038) (lf 1062957271447273514) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 85835946946058649289785356) (lf 1144008874291871788) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8523341883) (lf 5503270945) (lf 8523341883) (lf 8523341883)) (node (lf 120960977551514) (lf 81369363726356) (lf 120960977551514) (lf 120960977551514)) (node (lf 3178789) (lf 1062960569982271562) (lf 3178789) (lf 3178789))) (node (node (lf 100617059377319) (lf 981894680869027912) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 7231871349203642138632) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 7231862351899992031258) (lf 62129453998121) (lf 62129453998121)) (lf 3539279))) (node (node (node (lf 1171471) (lf 878304192119652376) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 7822194189957278826520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405666967755) (lf 891789696731332620) (lf 131405666967755) (lf 131405666967755)) (node (lf 16913465556) (lf 1071946879455838244) (lf 16913465556) (lf 16913465556))) (node (node (lf 100615985488019) (lf 981874339568369694) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639145) (lf 8043699252721969889338) (lf 12416639145) (lf 12416639145)) (node (lf 12617996333166656897046) (lf 1062927584633176078) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3252619) (lf 129750560243754) (lf 3252619) (lf 3252619))) (node (node (lf 990895282651873428) (lf 1135002774548742190) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325151) (lf 130849266352161) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 891794095583313940) (lf 14832853149) (lf 14832853149)) (lf 3162411)) (node (node (lf 89464347826477860678565896) (lf 1135019269370642508) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595131529) (lf 909801896485994504) (lf 128106595131529) (lf 128106595131529)) (node (lf 130857723322570) (lf 1062934181702877210) (lf 130857723322570) (lf 130857723322570)) (lf 3440993))) (node (node (node (lf 11879424137) (lf 734173611149213724) (lf 11879424137) (lf 11879424137)) (node (lf 16174686377) (lf 7896107267041817853976) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 1071933684510769164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1693423836756377656) (lf 7305793449980110340134) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 119307280507017) (lf 900827139132686376) (lf 119307280507017) (lf 119307280507017)) (node (lf 67623924949035) (lf 891790796242821134) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901717) (lf 1071934784022396942) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 1044946171204288562) (lf 3293453) (lf 3293453))) (node (node (lf 122606218076303) (lf 1080962877555081268) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630403) (lf 7453124191697502322696) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 6125057705276382412822) (lf 8523604047) (lf 8523604047)) (lf 3440961)) (node (node (lf 8560081976655523119240) (lf 981902377450422358) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 129207314800843) (lf 1062924286098554888) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127393965) (lf 891797394118197274) (lf 139104127393965) (lf 139104127393965)) (lf 3285391)))) (node (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 5829873772398985314328) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849541) (lf 8707538819708075819020) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144046262788374734) (lf 90168141103140) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10182981059645553156100) (lf 981891931620196380) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685058197) (lf 7895963155152276619294) (lf 12685058197) (lf 12685058197)) (node (lf 1712329) (lf 693632416128122894) (lf 1712329) (lf 1712329)) (node (lf 14020102025499227553884) (lf 1071947978967466022) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 102814874558611) (lf 918828892922937388) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 909817289648668705) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 738671710936793108) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277083) (lf 1071964470836346948) (lf 3277083) (lf 3277083))) (node (node (lf 1315079681179164676) (lf 981891933633462330) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 118211393167559) (lf 7305604282303086018568) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 8560172038198548529174) (lf 1827025) (lf 1827025)) (lf 3195211))) (node (node (node (lf 109962438312073) (lf 734173610880778264) (lf 109962438312073) (lf 109962438312073)) (node (lf 91277957943850287122137102) (lf 6346391613663047041048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523139655) (lf 747674507313201164) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057856689) (lf 909817290185850916) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 30238650343447) (lf 819744752982736926) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 7600869293167915466782) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 891790796242894862) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153061708313116862) (lf 1062958370958917674) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 86322065875085) (lf 837765199141748782) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228243487) (lf 111055640870945) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 882786895388885012) (lf 6241869901) (lf 6241869901)) (node (lf 3309861) (lf 1062960570922008650) (lf 3309861) (lf 3309861))) (node (node (lf 100067236438178) (lf 1135017068199903304) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912455614661) (lf 8560036922513145774088) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361843598065704) (lf 738675009471676442) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391829))) (node (node (node (lf 148439304617999) (lf 927831143637172248) (lf 148439304617999) (lf 148439304617999)) (node (lf 7583703087) (lf 6862972505321892069400) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967695) (lf 1071933684510507020) (lf 131405666967695) (lf 131405666967695)) (node (lf 16913170612) (lf 909818389160345638) (lf 16913170612) (lf 16913170612))) (node (node (lf 963870386017198226) (lf 1134996726899245086) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416622745) (lf 639588115115261964) (lf 12416622745) (lf 12416622745)) (node (lf 14564384919) (lf 8560172033800502018062) (lf 14564384919) (lf 14564384919)) (node (lf 3326211) (lf 107757643006002) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 900818892459933748) (lf 17044242358287) (lf 17044242358287)) (node (lf 499745) (lf 17247977554) (lf 499745) (lf 499745)) (node (lf 16980353229) (lf 909808496777183252) (lf 16980353229) (lf 16980353229)) (lf 3309867)) (node (node (lf 128104447402149) (lf 981897979403911246) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 1071931485487251464) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722466349) (lf 891797393312727066) (lf 62129722466349) (lf 62129722466349)) (lf 3539297))) (node (node (node (lf 114358739894408) (lf 774708756574732316) (lf 114358739894408) (lf 114358739894408)) (node (lf 3959857203) (lf 6420178592157042720796) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092016033906830) (lf 666610813532012558) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2040025) (lf 8707745999584586399782) (lf 2040025) (lf 2040025))) (node (node (lf 828746454143238280) (lf 954855490918711336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12752224443) (lf 909808493555621908) (lf 12752224443) (lf 12752224443)) (node (lf 8120901657) (lf 1071934784827932686) (lf 8120901657) (lf 8120901657)) (node (lf 3260687) (lf 127550328815666) (lf 3260687) (lf 3260687))) (node (node (lf 122608365592719) (lf 837769597188259894) (lf 122608365592719) (lf 122608365592719)) (node (lf 42336097181701) (lf 639585922064695304) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070927) (lf 747680007018823702) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 32438747504683) (lf 1135024766928781398) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173398212802) (lf 1044909888528777224) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135037413930401964) (lf 909811795312066586) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3408241)))) (node (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877965025444) (lf 6641530511643681980440) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121509793849485) (lf 7453178237092054122508) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144045712696787118) (lf 1044925280483164196) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 99516339626131) (lf 1134996726765027356) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796967) (lf 7379472335485979164702) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107603027) (lf 7453223274187839537166) (lf 6107603027) (lf 6107603027)) (node (lf 16980484317) (lf 5503336490) (lf 16980484317) (lf 16980484317))) (node (node (lf 120409073901723) (lf 954857689941966892) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091061) (lf 90168141053985) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961242) (lf 7305658332095684329492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440925) (lf 1071964471641882692) (lf 3440925) (lf 3440925))) (node (node (lf 94569275629730) (lf 1144016570873266234) (lf 94569275629730) (lf 94569275629730)) (node (lf 117661570228418) (lf 738665108498317320) (lf 117661570228418) (lf 117661570228418)) (node (lf 1153043565163249872) (lf 909809596288811030) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3342667))) (node (node (node (lf 1206988891270258692) (lf 774708756306296856) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 105015105872015) (lf 7526983234382605828120) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 882782497342308364) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818463007429755056) (lf 909817292870205476) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1252030385236410391) (lf 900827138461597726) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639543) (lf 7822257243650597011486) (lf 8120639543) (lf 8120639543)) (node (lf 14832803989) (lf 1062927584633110542) (lf 14832803989) (lf 14832803989)) (node (lf 1056881) (lf 1071967769371164714) (lf 1056881) (lf 1056881))) (node (node (lf 121506572230797) (lf 927848737299611694) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 17247977522) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 1044916484390141972) (lf 8389369941) (lf 8389369941)) (node (lf 3227943) (lf 1071986461069115474) (lf 3227943) (lf 3227943))) (node (node (lf 22542605918217) (lf 927853686511222860) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 891787497708011528) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 747682206042079258) (lf 136904835670185) (lf 136904835670185)) (lf 3424599))) (node (node (node (lf 13892968591) (lf 981874339165716504) (lf 13892968591) (lf 13892968591)) (node (lf 11879702701) (lf 8043564126041450856472) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491851) (lf 8707745985290935238668) (lf 131406606491851) (lf 131406606491851)) (node (lf 17114521783) (lf 882796790993535014) (lf 17114521783) (lf 17114521783))) (node (node (lf 13745439023113) (lf 878297596123529256) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 882782501436162060) (lf 16711622809) (lf 16711622809)) (node (lf 14430036119) (lf 8781541969884674048014) (lf 14430036119) (lf 14430036119)) (node (lf 3482023) (lf 107760327360562) (lf 3482023) (lf 3482023))) (node (node (lf 86441664234464075638292494) (lf 927840490224205876) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564861) (lf 630578717978099720) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 81372048408596) (lf 1826911) (lf 1826911)) (lf 3457327)) (node (node (lf 97318121808009) (lf 1135020366734786638) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 8560172030501967134728) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639371844329504812) (lf 1062934181702942746) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3309929))) (node (node (node (lf 10134659219) (lf 810737553593761820) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 7895918118056491204636) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965263) (lf 675618012249899022) (lf 7583965263) (lf 7583965263)) (node (lf 16711884985) (lf 8560181054193896308774) (lf 16711884985) (lf 16711884985))) (node (node (lf 972878684850651272) (lf 981891932425502760) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094124085) (lf 909809593067249686) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 693635709831168020) (lf 14564384921) (lf 14564384921)) (node (lf 3326229) (lf 1062977062656868402) (lf 3326229) (lf 3326229))) (node (node (lf 999903581552459918) (lf 981884785264377910) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1459212463588810756) (lf 7231790284410349322248) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587351) (lf 909809593067323414) (lf 17114587351) (lf 17114587351)) (lf 3260741)) (node (node (lf 1417261) (lf 1117012567442522202) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 8707502790911056789516) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574767) (lf 1062934182642941978) (lf 69826572574767) (lf 69826572574767)) (lf 3506545)))) (node (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 7822122132363240767512) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 738667308058443788) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991999184944) (lf 7453367401470543560740) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 117110136316053) (lf 756694358199435294) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 8043555122140730982430) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369477) (lf 7231871352502177021966) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089087) (lf 891820483057057834) (lf 2089087) (lf 2089087))) (node (node (lf 981886983818403986) (lf 981891932693938220) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564735) (lf 909818389160312865) (lf 1564735) (lf 1564735)) (node (lf 122060556427466) (lf 8781397857995132813332) (lf 122060556427466) (lf 122060556427466)) (node (lf 3440927) (lf 1044943972181098566) (lf 3440927) (lf 3440927))) (node (node (lf 30239724216359) (lf 927851487487967304) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 738665111182671880) (lf 57729259987013) (lf 57729259987013)) (node (lf 15705063586) (lf 82471560036374) (lf 15705063586) (lf 15705063586)) (lf 3490125))) (node (node (node (lf 13758603405) (lf 810737553325326360) (lf 13758603405) (lf 13758603405)) (node (lf 855780697969049742) (lf 8855148807692109463576) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100948774286038799349235726) (lf 1062926485121482764) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980582613) (lf 90168141430820) (lf 16980582613) (lf 16980582613))) (node (node (lf 100615582834835) (lf 954852741804097566) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825541145) (lf 8043699242826365239336) (lf 3825541145) (lf 3825541145)) (node (lf 48934106587207) (lf 891790796242960398) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162371) (lf 130849266352170) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730837) (lf 981880387217866798) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819292319) (lf 1071965570347876385) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 7453367392674450538516) (lf 8389369885) (lf 8389369885)) (lf 3424553)) (node (node (lf 57727112241161) (lf 981896882039767116) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 1071931485487185928) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355079848104) (lf 882790193923702810) (lf 136355079848104) (lf 136355079848104)) (lf 3391835))) (node (node (node (lf 11879440525) (lf 1134996726496591896) (lf 11879440525) (lf 11879440525)) (node (lf 11879686313) (lf 8043618169236979400728) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 909804096046317580) (lf 122609439662223) (lf 122609439662223)) (node (lf 17047404726) (lf 1044926379994791974) (lf 17047404726) (lf 17047404726))) (node (node (lf 84628054252200188107194376) (lf 878301994170105896) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638576115755) (lf 675618011645919246) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401673) (lf 8781559984283183562766) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 1062958370958917682) (lf 3211529) (lf 3211529))) (node (node (lf 87421577519247) (lf 963869287243235380) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 6124958618387998687240) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 693636809342795798) (lf 6376087583) (lf 6376087583)) (lf 3359031)) (node (node (lf 128104447385737) (lf 981901277938794580) (lf 128104447385737) (lf 128104447385737)) (node (lf 181424653697099) (lf 909801897023062024) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104127639725) (lf 882790194863439898) (lf 139104127639725) (lf 139104127639725)) (lf 3309933))) (node (node (node (lf 1220629) (lf 878304192388087836) (lf 1220629) (lf 1220629)) (node (lf 11363464596172608782372) (lf 9371657643955939688476) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448525) (lf 8781325797102559870990) (lf 14027448525) (lf 14027448525)) (node (lf 8389615707) (lf 8781559997477323096102) (lf 8389615707) (lf 8389615707))) (node (node (lf 50031738724379) (lf 1144006675268616232) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 84671052791834) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 8559982885914686996500) (lf 16711885001) (lf 16711885001)) (node (lf 3293463) (lf 130850071887922) (lf 3293463) (lf 3293463))) (node (node (lf 270361) (lf 900822190994817082) (lf 270361) (lf 270361)) (node (lf 112163609419970) (lf 6051207670890045292552) (lf 112163609419970) (lf 112163609419970)) (node (lf 17114587295) (lf 882787994900512790) (lf 17114587295) (lf 17114587295)) (lf 3211591)) (node (node (lf 59926403964941) (lf 1144034165206794330) (lf 59926403964941) (lf 59926403964941)) (node (lf 59929625468997) (lf 666609713483513868) (lf 59929625468997) (lf 59929625468997)) (node (lf 1648379043718479918) (lf 7453232293481722200100) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p32697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd543b3873f90061cfa3b6c3550b121f3c3b647638ec60d5284cc3550ede1db284bc461072d11be03d815f024111a6116822b1c99091e237858f08d1090e121835b048d42561b4859ea127006c84046c98d920002848c01b06ed1bc63e086f0a05f006c81747b98f4a1fd43dc508f837e068a846c01b06f1422e7a68748969f1e043f2c7fb0fc92cde28883e296632cdc31d863916612cde59b863d169d42260d286cb80021b2c39c508780260632842c4c32101420e03d815f01a53d267a487e4a1030e343bfc0010efe2034360507f82be016a83ec78f0c021f8e40687e2a0f73e240d24acb959217345655079873e0dd27d0cfa103e541de00880389ee3053c02886ed80023dc4376505382fa021415f80de8e17037c1d590530e1541d62c89073862a052a838c26100e141be2ff83df20db1e543f443d3892209a403943d187a216541e9506b863a1a727f7c47f1fdd41a624385430b2d188e35b8622a0cf123c038506584c2086a831c3090d25418638d8702a0bf03141649056a0bb13cc2ba84810b2d416e2e08616880f0db423c8406a07b162481e815ca0b305f417d80ff0251138e27180b101b514de35985370d293e460008f910205415e27b80f2a0ab08943b4473b8e76068a814d02906ed414e3b7878a8e4b14fc81f87250d2941461b383b506fd413e0c09048a09b14fc184869502521c9640c87198f9a1c6236dc6db0e49412e17581f28e2b139c0be82c3010a037c38a81288e831fd43a0503982fe40e2383c8030e0d412603c80068ebf207c3af4fd99fb204aa823c2c30cce037c822c8070e131f343845043849e1892820c0c501e940fe184812ca07b1c6c3e1503b80ba119a38dc81f0e350e0e1b28382a073037c38a812ca06f07340cc503581c201dc0675019a0320dda0ccc181033140ce05086468cd7162433586d50f8d40c61e3837ea05f0de4816d019031d40ae1ba9029a03206323f9c0a105251c5638a88130e091b5e36b87f28e8b1b6c3a2502780f6001a812c38b06ee408e3b8877ca0430c0c34a501f8ffe20464098810a03b1dec3988190a0373e4c0d150198e5e1de63e08778a02f0dec1e6501583260792809cfa70ffd1ea600087a90fce1b22808c0d71f0f000401286bf0dbb202c36e473b8e763e1c1c5500f8d7215ec2cb41af9fbe06ba806c3550cd21b543b3439786ce0e5a7fec4871ff9402e7ec812c821f043c00347cb8b121f2c2554ffb8b123fec35150098b123eac7fdcfd10f851d6e18a80970222051a369c5471ff50a0e369875b0505400e19e9002a00f0d14802c33d0cbd400e12c81a7047d207640e881f101d4006187833506c5200619e88009e830d841ac8f409fff095c10d4ffd86f60f3a7fdc56f0b2d3f6e11381a11e8a3e521f2c365090215bc7f98fdb0b2e0f9427c83828c6f1af424686369ff30dec2a484289fef1af431b4ff58a8615bc1f2851e9fe715042a183829fe30c341774fef87ca119a7f6c07901451d963b283549fd7306431e8c149fd3186c2ff47518ea23e1c1c44fe7844e06827edc4811fb6165a7f2c30b05dd06be0d781e29fc70d941c04fd39fa60d527f0c5790cbd3f7e0c0818303c53f760c181ae9fb70ec42334a698d621ad453447cf8db61f3a400c1a705591b5636a88009fb3162438a88130f89049e7e381269faf15bc2924fd58b8a167a021c551008605223e5c7c50f5f204c3d746d98db21f2c2c4453b860e14ea3a9c58d08cd14ee29d85d1040a101c3a9879f8f9a1e7a7e9c7631fa3207c40e46f9901a1be271bce3f0a1a38da386c7fb0e193f3e1748c349f9b0cd419d865a9f970ba4748475d90061d727e4c31304be0d8a7e3c71906aa1b643b54fc5866a0bb27e1c367000d3f061b280069f7f060414281cb03313ef61488fbb81463eec054474d8e1e1f9c3a64fbb89fa03d27dcc3f107bd3da61ef8f6903e53ede28080f49f6b3ebc3c04fb38e6a1e3a629c36506d2314a7d4c3091f513ec639b8faf8ff61bb2353c6b10ac61a9a361c3890efe1b0c3c783de87230d9c1c84fad8d62159c3534fab8d621a9a7d4c6b30a7e0d5409687651f4f204c38a47698d6e188c1aa87f30fea1da27d2c5890f7a207c3e147b3903e1eca3d0c81f0f413e8e3a387db90161f6a7d0cf6907c13e7e1138f9d9ede1d240f84f9b8522066a37ec7e70df91e0e3e087829f333dcc1f14f979f1e07d2362c6c500013e5611381f49f271c9c3994f919ee21c32368c6d10ea13e3e3a786cd80021b2e36686ca9f1b0f8c7b481f49f171b4439d4f898e760e347c3c6d10f091bae40686ea8f231fec3c8474b80361b1e3a5818d0d8e1caa398c6d10e613e161b4841307053e0e0c88f818e4e1d1a7aac0011eaa06427bfc7e70f513df611481f09ef708b40d24f79873e0e22047c1250022023a393c80b0e4d3dde04b80068dc7202c3714f7587c23dce00087911ee31fec3624f6f8e6a06827b6c01b03193dae7af83749ed31d3c3cac7c10f293d9e1fb83e09ecb0e347b1cf4d0f1d3d861f083791ebf1e343b8c80b0ee13d7600c83789eb70a540d24f59831e3d5e0008f558e4e202c35f4f53824a00ea7a8c3f706f13d3e3a781f49e9b20343bf4f4b8ff61d2a7a4c1a50d8e1cda7a3c2291e8606947a2c7490e6b203439a4f43845207d27a0c183047d3cfe23e82550b4e188a79ec1a703c9) (ReplayFast.packedGroup 6 0x1a428eac2c309de19a48e9c6230dae20128e8c2eb03e9473e06b8a5ea39b06c40d051cb89723f8a8e4d0a7238f00347ab51c58a220bac7c651c380360dd28e0c6d50f8546fe0978044a37b04bc03c80a8a37707d400d8f8ea37307d43788050a36f104c1f551b5886e1b0a8d9c019236343741bb51af89ae0e528d6c3330d4546ae0e6802e9fb305f418280351fb146a60dc81a0a34f07340cb51a586ea1dc43a3502b803640aa8d1cf8b0fb1451e0d89146a34317042cf50f3a1e60f7a8cfc14f00a1407680e8374a33b06e40d1519b91f223fc2fb88d4a33325242fa8942a32f0d9c8cac1830b3d464e06381748e971d2c0f951919fa23eaa8c7c6cb034546363708784a3170024366518985563f728c3c6d7104946160e681aaa307006c1cf902aa303170c20c83eaa2ff170c1f5517d90321a528bdc54d061e05228bcc05922e545de18c821aa2eb09743195173868605da8b8c02d05a603da8b7c3b11fc545b63bf8388a2d70e642de516980b6459e12d8074a2cb10d41ef5163886a42028b0c165046e016a8afc8110ec945767c781f2a2b7077c1df9129032e0e4c1319102a1a307dc868515982ea016a8abc31304ae0d8a8aaccbd047a0d8a8a1d14303e1454e7c781f0a16f06c485b5151a26e099c1bf84891fed453e1fd83f71889453600087711ea1452e27e80f2a293098c319514784ea06627d2cfa50a2d45160a680bca28707dc0cb4b9387422e4a8a0c483072544fe0e781aaa27b0ea4858513b8f220f8289cc2cd03d544de31b826704c6065a89ac2690c2544ce00c90dd1eb944c60ee912f850e0662896c48b20e144ae0ff8038a253077c1df85bca24f0fc41c150f3a1e61e5a892c6d10fd5448e00786c4a2431b1488387912015447e88f800f0016342288fcb9b00322dc288ec44b21e1446e7ab818ca233112c1db83929f9310dc7e451178e5644567a581f29f933f241c451138032341a888c49d221f43741bc500b8732402a886c48d09f20f3268ac0171a29442e39390a6a21307fc60f5107a1ba0dd2882c00b0d91440e2418632a203186c2d650ff83a206aa87ec11b026e165a378c6f10e9d43ee1e38fe28dd30dd401c86e90ef543e61cb8395085a0e6487bcf6b07bd43d612d8240a1e71b440f850f1875e0e4a877c3b30725429e0db90a6a1db08ac0f850eb801a1b32874c6f90179439e3918354a1cb089c0d250e387660e52870cfe306fe13c42a48596a1bf038401750dd8ee2000286dc0110d9943660fe8190a1af089c0f850d5874a0e2a869c291206d433e0fb90cf21a306c40cb50cf87e2173c1bf83990b592e3e1d48b8ea19b07340ca4f65886e3d941ef50cba06e073414681ab035a0cf41b150c981ae002c05cc0b9218f1bf436450c580161b3a861c28703960662860c48b00e542fe28180a685170a2c0cd50bd8aa60c740a547ff8ffe20443484233846642ee0e481aaa17310841c150b784ea065285ac33f02f142ce00586cca1630fdc0078374a15f07f485450ad85ba1db2855c4832155402e8058392a157099c7fb4f5d87ee128c7ae50a98382429e006818ca14b12f4851c42d072d4136826818ca14306c40d546e78dce1d3a84fc23b035541ae7ee81ad043e06c4835509d843e3f7284dc42d072541ae36381f0a0c708ec83f505980121b143728038a0a707c4826c1b1043e06aa823c3650b3d410e07080a4a07f1a3430c85d2a06307fc1fd85daa0430d9c0c09026a01710b41ef4fc987be3ea61cc83f106fd207e3608f4d0715204e0c0859e901b01e4097811e90170fec1ef480389720e0a385c4ed0e1520060be900a824f05f4093472582fa1c923fdc6b5208d1fd616388008e2b14e438a47e782fa41323eec17d1f511f4e274905289c705fc27144078a6a101a3e8c6b320c51f3635a90208f831adc821478982fa40fa3b7c2cd1f9119a635a86688ccb1ad433246638d6a198a095c17d025504a60be8128825b05f409646a38d621a8a352c6b10d491a8635886a08ccf1ad4333461f8d6e187a30ec6b70c39189635b862481bf05fc06f40d982fe036206dc17f01b503760bf80dc8d231acc34846958d661a52347c6b30d1d1a4e35986928c431adc31047558ede1d523b0c7cd0f111c8e3e687228d9f1d8436747018ec21c0237bc7610ded1ba63b086e88dc31d8437047118f821c4237fc7c10dfd1bd63e086f48dcf1f0437347a58fea1e923cec7f50f391d5e3fa87568f6f200c3db47b190061ec23c3c8030f0d1efe40987be8f33204c3cc47bd903e1ef2387c7e70e1d1bce3f386f28f931fec3ee46e58ff61b923e3c80d0fa51b7e40686de8f8b202c3e845898f9216223e1c7c70b111dae3e285888d7f1f0c2c443558ed60d52000c6bf00011b3e36780008d831b04000415782f6055a0acc17b02b1056e0bd815a82ab05ec0aa415d82f605727f7c56f1fdd1aee35d906a9ffb0c347ff4537860614da7fcc53320b13fce1b28ff29e7f13e47fe46bd890e3fe21bfc36506fd0fae1b483ea8c6b1af431a46338d7a18ca318c6bd0c611ae635b8f3e86fb0d941be439586ce0e521c9c36707250fbe1b483ee8357060c0d543e986d20fa21f6c36907d906b60c181ac8353060c0d441978302065a0cac1810329066e0c0819a8d5f1ae4357469d8d761a723e7c36520611d6e2a3875a80870c640214767838a)) (q (ReplayFast.packedGroup 6 0x4d0e2458044a6370cd41b1440d881a4c6a99fc335267d4d061f792b9242d48de14f923703594cfe19b8fdca67b1dec1bb533b98f231dc1728c72a67304d41b15337868a1aba404c6db10114cd6109820b06c54cce1d08b6aa66314341f0532f83aa00ba962c45307de4b141f5532d87720e4a995c2eb1e8532ce1148cb2a65315042a483eca64f035401253259eae3db2991c3bf07293dd62868f74a6430a5432f531f8ce6196298ec60d0cbd4c6e20b8596a63341a41f7531789ee0e4298ac25d047d4c4e091931183ee0112987c3f10732441a8eec6b123b940360bf900c811f00440474ffb82f63fea7ecc53d1fb11c2e0bf870a8cd705fc335522d875e48b2910c18124411c9618487248ff705fc3fd530188fe4c0266dc24f19b54b5e00992d6a51b0b1c94652a988224aa2957c181255d4b1e03b80068fcf1acc3f3529f8a7e4a7a04ac4fd012907a62e192c683cf07a41b081e6a3eb17048fa520d859248328fcc5c123f14c360ff81f08fa314fc3e847898a7e1e22966c33f259949f61a3927ca4c30d9493052038922480a8ffc2d723fd179e2a785e6a2e314048b846bb8aa61aea7cdc1811f354c2e00783a906ed4c262428070a60f0c6c2a5869ca60b189c2dd5303873e470a980c48106fd4bfe21e822d20f514a61ad83610559149e294858b0a4d4bf627585a30cd14bee12b823ea5f305fc15d8764a5ef08440cb52f5849e188a66dc5f90c45335666a8ceb086a336a979c36106be0a4a14ec0dd053a1d7c38152f18ae21aba977c7af0e094bb600a910e8d1f14fc34a45318a621a3a975c45b0e594ba62e1841907d9146629886830a314b9e0ef81969ee73dcc1ef52e58cda16e2971c66d0b75460e0dc9182a01b0b0c277900ca5c30b0c27786688fff1ffc33452df89de49fa3e1c7c30f6e131a335c6b5058613bc3354095812a03ca96ec413236e0fb41c783e506fd4b6e3c28388a5b3151c0a352d783f60632933d2c124cd29c60be817b005229c296ac56d09b14b4e27e80f6a5a308ac2ff52cf8a8e0522966c0c90af205d2965c02f00e54b2625684b30b2d4b1e20883eca58b0e5c8348392a5870aac92452c1872a12041cb52bf9f0607ca95ec31305254aee18d825704294ae61f6847f07dd1ca63e38728a56f120c31a52b5876a0e52959c4391f314ac624e80a8a55f086448752ad8c8e0b4432752ab88260fa2915c335033648ac0cc472d8b8a0fba047c1fb011e0644379872ca553481c2b783eca54f0ecc2de52a58406421a7c9cf9303194a8e3368648a03b006c80e52a18ad60ccc0ad529f86121a4294ec66d0b7d4a6e36f86c0a5330b240d65263890a498a94bc2cd058a06b294ac21103354a4e0af846f00f60464948c547029508761df8392843308641af821ca51f10dc84046e987f21ba2946c2c503314a2e017928989e6123c2cb4f79887a3de2943c6470c9a0c5c1668362a50b0d941b385910b260f32941c36506ce163c2c683cca5030fcc1fa87c2a4ff0b0c333527d8afe05e293dc4f909e20e5293cc58b0b2611aa104c20f04120d8a103c207041a0d8a92ec5c310250e3e22a83ea87030d9c1c7925d06fe15241c05277872e195c30a52758c6e45047fb527387260e5c27983d6a4e3124431a526f87f60f82936c5c508b60faa152c2a51fb91bde37b877aa4d7123c0395269835a0cf41628b30a4cf0f5c1ca4cbf997e49969328439087a3b62932ceeb086e3b82660c3470afe05da65fccc9197e10d4660526384b6015c038526189fe13ec1c0525f8c1e185c12e8ff6a4bb41742ba838109e2165a834c56d20d1496e30d85d6a4b30fe41ba52578af245ca92ac5510295494e2a6814aa4a3066c1668196a49f076c0cc524d891a18d2925c1cd2489492611d8fdca48f3b741d08ed0a48b065c1898198a487135c0675241a29e312291fc315008948f618a819aa477009c07b52398af61aba370c6e10ef548de16980caa46b035c012523386360d8a918c1d5035541a62799068a45f10e41f1522d881e0ec42cb522b858e4892914c33f019215e40bc52278afa15fc30b522584be488e1868362a4433e6c25d510b836e06848858732a43f122431a521d891a18c290dc57902e51c0605e838d0e021e1290cc3b520a23f8c1ca8393084211fc27892178aea165a855c6110c2e42ac0d5521587ee0f7a814c01b2051484e14c918ea423183c02b8610a41f1734310520d818203ca905c2bd0ccd18861298620a41306040035207882245fa2f3c31b0bce1a72902c50305ae03da901c26900e948062798501019d47fe28180f2a3fb04ec05146e783fe44ac37381f0a3f7108c1bf51f98c4e47d48fbc3450c1d47d63138612a3e701141308072a3e302a405282cf01e947be31385eca3db171420b83eaa2af1bac37c8051214a02f20e9c1d3054206b2598cb3122ad45565989154a1972cc486550e19662438287ecb3121f941a65989068a0bb2cc482e43e596620f92369cb310da51dbe598876ea0032cc480045979662165a1b1cb3106c50bce17382eb19ed0bc6178835705e547ae1f8842d07d540b600d902d06ed16b62d690d10bad47a60e681aca3cf104c3e751e5855606b28f1c4d7072d478647e88f90b9a23427fdc56b06663fea8efc6fd016d47762b583330ed9475e8eb8128a3b7475c09651d98daa199a8ebc7191032) (ReplayFast.packedGroup 6 0x18ec03f85c51e763b0430d945f1bea01ec6cf8b4d003216841b583fd07fe17f474490c321961bfc2168455275e33a237fc393091e49ca2fec63b00320a641148f49034a10b439c8737072e1bfc3bc87e5097a02f41d38ffb0bf9517e31d80f905ca01f48f1842d08a21154a38945f1d11176ea3785db1dca38541fb8d3527c63a5c77a851105d63e84a3cc1f71f35176ea37947327760fdc31d8f470c76355c76082911f360b940cc81f703e606c47b487490e8e10b43e387db0726176c1cc868d0b5e19843244f479aae01e46fa45d585ca0a647a345ab8e921d1c3e387db0b561754330868d0c9151bea3794791dc9473611493770d8207dc39a91cd032d42de36690b6a8f710e4a225479a8de51caa3bce8926e3430c8654773803201fc07c87729e9308a414c8f490bfd461685990c90fae0a549b850cba34e461412b90caa8eb08a414c9088a8e718ec795547184523d0c89285fea8df0fdc00c91208ee743e426b807c8b5b0dd43b987750f8e1f242d6546d80324d8c717546b89ae43e2a34cf8f1e85519e31e8d30a8cb18f478c54638a1a0fdc7b04059a3c645c402c9188a8c3128c98590c50ef5517e8b89173231151761a2860d247137ce6ce807b1be5516e7ab93cea8af515c8c4545985ca3e3c7ca51718556135c8b891aea8af0aac26b91af08a245cc8b8c1ad22e20342a2ac6eb00a143a600a8c2699330f7c64c878f029e43a28abc227029e3e548ab8748a16f1d643a7873905ca4e8c13981f7216e068aa29c00f28a30ea48834f4f8d9a08ac7a74fa3a74610967d185d6883b10742125441a8824ecaa27c1fd03e14c3e1c9930f07d5513677881fd214d512e625905383f60fe4a17872f0e9e414aa24c13b06c5511e06b81c11f0d51161158f70a8870ea491a47298e524402a20c3f7285d50fe1f891c288bf117c2268596a87b09bc95f543b89a250e622f8396a86f09c495f5435a1d6070439793cea8670644a18c72f285f1de43ca900b23850e9e1d384a506ed428e28686cf0f521e5c851542d8a1a448c3d48791214712f485183e2a85704d4022542989a2117622e8396a29b00648a650a583fa3db21eec3dd214a126aa13c6cb2351509631c8ee2a847053c113804aa84308ac8a9541f8d5e196aa0ec70f020d0ef626583bd0729506e19e823ea83307348c281ad067a096c02e8244a82f08ac0fa4f7b85323deaa0ac2e91d61504e0fe801b00021b143938f4b1ed9504632e940f868248e21ddc3bb2817132c1ca5059840641627b3c50d1ecd33dea058cf6a73f0fdc9cf540d886e3e626c1cd8300f63742a05c07900ee357aa04c437270d446e0dc911aa7ef16549a24d8d80f636326bcd3f71af1501e6b780771a31501621b8f709b33366403b8d50a8070b9c0fa4df19be201e46a854019be201ec6cc53ffa08a03729fec1fd22b94fee6a480771b2935a66a480791bd9342e68580771ad1366e1cf936a9aa7354c03b8d9aa7f301e468553f780ee349a9e4c01527914fd66848c2097fb00545fe53f383fe07ca9f8cd8500ee34d29f7c01303f63d529f6c01303f61b349f5cf5504df1d3c13781f2a7d3361403d8dd2a7cf18ec6cf4cfd99fa01e403b8d6299fb33cc03d8cfc981b303403b8c06a74f4e9c0dc873327cb1c9c9e753e39a6a01e46e953e183724b5a9efc4f3005d342600980111a113e4e0dc8f9323514f76155906a97fb00645fe53db8802443a8d9c4a323654dbe251936ea7b3419c01753d78802441a829d05325ad4f562009078a7a7005c6a051138036444a9e8c01b003234129e7c01704f6063a9e6c63b1e754f2e172915ca6a31a349a853c9873e441a9c0c00d27014f1e13d8d28a78b09ec9e1c2e5278307f495f53bf84f63d529dece15277718ec71f53b99d9e4ede31d8f10a76b3bbc31d8f34a76707f4397874f1edb414c7b64fb5a6f2053c7da53b18d9a1d3c86b53af8d9e1fac96853ad898610f484053ab843e46229d4c6610b5d3aae7558de305ca3b5a86cc01704f643629d3c29923393ed67da804c99ef33c403d8cf6a74b07f49d1c2e503e54d661559358a73f0e7c9cf53a185423f729cfc019220d2e861cf8ba0a73b06ac7ee82c703d94e6e5e593998c762fba6fdce17037e37ea9cbc3a1001e45b29cac1b7004540ae1cc81b120554e4e66193918c7633a29c7c6390c7a332a9c6c3a10efd4dd626187a9093a3dd440f83f126e9408e1d084a320454e2e1d08388a7130e948b653878a1a3e629c2c58b0b26119296dc6cf07424b6a9c1c3a117c94e067ab90ae8dc3096c1b1402581ae0ea498586e100494dfe006801716ed4df63f58fe8a6f7005c1d281c124694de6261838ca6ef08a48a9537587320df27adc21f1eb54dce86e930aa27744ec3ba47a98a1a1ea424d477f8efe4daa9b8c1ad036244029b7c01920470ddc811936aa6db10b48b6536b89860e2a812c4a309860e7c00c9024a6d313c425d53678b16164426c4425884a165a84dc39921354d9609780a4a6c70fdc89053618b2615248f9535f87de0fac2b685430a4543068608044a6bb0efc017535b8626085a999c39f26654d660fe906aa6870c54189934326af0d7c039535587d64d4e2b78522a3bb05ec8ee535183221cae2ed87c90e551d6e3ad8044a69f0e7c8b6534d8742441a9a5c2a7269308e47ee5347868a196a9a2c4270089))) (q (q (ReplayFast.packedGroup 6 0x1669fc8df100b24f6c00d81fd27f2440c00180050b3e1714a08863926ee3bcaa08d3db22064fe402c801b03fa000c002859f0b8a4ddc77f54018c723a5a9edd3f927b637c66f88e96a7b74fe402c93db0c72504c72e53dba7f24f6c73253f98c7a18ec8818003000a167c2e280590036517c79d81fd27f24ddc74453f98c7a0164a09945ea7b7504c02c53cfa61641aa881d3cf27b6440c77253db8c724f3c8818eeca79f18f431d91031e554ebe80d93cea6c70bac7d053518aee1aba985c2ab00f91bfe3bd87970dfd49ce3368f7f0c92152c25d510387ee016400d91209e4b12dc7bf4d9d89ae367a05ec0bd0d910e3e1c9838f072d1db60a7941d0d911bdea0886588b5709d49a843dd8cda4b942df8267220506ee250849f0ed902f637e80bc80b301642d540938a9a47ca02cc0931b3a06ec1ee877701f20014001836b26e2167c2e2917126c649cc21686f700fe016403e46f78c7218f47a48e9d0c7218f45e88eff271e003ca2243dd8eee4dc479284a30c7a18e45e890b722e23bec1ee86f726150f7600c83dca6c71154939c39324e64d762c9858f090e148c1f453198c7a42da6cec093037616ac6ce877726e252248a3c63d0c722f423bbc6390c7a39921eec0d7004a451c0464025803200920ddc093000a000c2d583dd03761ddc2cf85c5261f18f431c8efea2b73eac8abc15d0db71b6c41451298c7a432631c90b79b1201ec6ed47779e9200643bb4f9d8c7a37c631c8e9c83770f742d58093037637c27bfc66d0c990e3e22a9319071d37c600280030c7a18e42cf85c51d3a37c41148efe9be337cc07c8cf7815a01f45a4c29116923e6a0ddc019037633da6b4c13723e533de31e86391dfe1dde31c863d239a3a721eec0931ad237c41ee863d19ed0f7600c8f9d07ee51ac7ae87750f220fdc25187771efe0f7428590ad8c7a36227cec63d1b0537c66b480931be23d2631e86391e6734f403b8d889be3006425194631b3935a60498d691be23c9631e8ebb8c7237ce69e80791bb537c68998d9d8c7a366631c8eec9ad3024c31e86391dda52249b18f6717a200543c78e9d18a21bac02e9423271d355625b864e993300549ed4b8785223e6c1148b49833207dc0d88f9c968f08a40f890d1034116ae04983ff8c7a054e31c8e1c81274ef404985ab2905024e0a9809327c60ff631d8f4681270ff40a985ab277a024c6cc87730b92456c1ff84a59aaa01dc6ce43ffa7e218ec252800f17d5024e05693b501261dcc1ff8ef317d20a6400790b71d7d0ffe1ff8bc9001e473474b43ff8c76175476043fd87fa054c2d58cfd1be235a405683f707fe2d1c049c1df077e024ca0c935c968f4ebc7a443ffa7f236aa1fec1530b560ff42f983ff168e44a46cc4b478be644a45a3409383be0664049935c968f3bbca428299002a003c6318be51d760b948ab805d19c50ffe0a985ab1a1638e470a8e2f05320fdc9d78b9f043a4c8c2168461097a32621fec1530b5617241fe83ff1b324fec8ad83f7275e2e1c03b8b7887ff17241ff915b168e521c0078be8968f2d1c9b1800f179217545dd4b479dca175475943ff9dde3ccc2ea8eba87fb054c6858e151c7a175470441538b5651bc0a983fd0ee60ffa1fecf3307fa38f20a9d46f02a600641ff81bb1be601fc07c807d00323bcc75f82e50d9a1d3c7ca91e308aa339a1ffd46d28de054c2d5912907fd1be611485fd9f1e4742252d45f05ca51a21ffcf250bfa50020a9c5ab277a51bca45948d02a600640dd83fda2e23a1a0a9c5ab28de4ef4a45948d0032054c0ddc4530b8a4c3a0a9c5c91de6456c5f48ebf01ae0a645a38b490032431436680010d8243243bd874f0dba1be425e80b7072a0e5c2b2839908aa441c1bb923519ce0ff41ff84a5037606f47ca8153215952363b98f32a9170064a429129a9160014001859f2252523431d8ee529122f22a46cf2b29122faaa45c5c91e52456c5f4948987ee4ebaa43d3631e5152169b18f24a8df16ac9de946f29074ed48b894819cba51fe31d8e88a8df4ef400c946ea8fb19b4a3bc19b28e31934983d3070c9151be8e6945f9d8218ec74b5457881a165c28d83e8a83347fc2df4d598c7635629d7c00f22414b1631d8ceea4d319b432c5129843a180c89446ff87ee1bfa8c2c2e71b7545c689f81cf21970664934819696634a5c598500b86820ab27d1c65d0cb2503c1cb4f49972201e45bc4acd88c208ec93b924895930a340cd405980b2515c8f147e5a2e2462402c91e30afa45ca3b9c5c525891cde00280030b3d1bfe80583748bfb0fdc3b945db85ca0ba470745ab8bb60014001859f0b8a16ac2d6d3cd1de516ae2ed8003000a167c2e285ad0c3617f470a93e31d2e3bd469a82eb05223e6c0cc81f7036216ac0f945fd8c7638fc7608f471aae3e6c172807703ee07cc6cf8fa31e96175420091231d1231a4a0c8bea8b5b16b42ed80050006167c2e28ef30bb616b470a861b000600142cf801900fe16842e48e970bfa03e49f491cd1cba430c8658bc90752461485984bd0fd20e5c216845525a2330a2fecef51d2e17146e9807d05e20bac8f191af085a11541f3921d28e22b2472e868522e2330456645ad8bb618ec00c807f000a000c2cf85c51c7e3cec760861b28be37d403d8d9f0bfa16b41cc83a907262fac2168f4928ed17f600180050b3e) (ReplayFast.packedGroup 6 0x6ee1f981baa6df03d42c8814887bb08741df83dca633053c464438f88aa0e3a8b5c21d03aa51b2887c1831ec70da4003473588aa0e5a2ffc5ff0e692d3e31385b88f570b34326473b9fd22d3c1c447359e9a1cd41c4916b03411cde7b19330893719b40ea85be85b3078416c43a78e7618e498c87370e7618e431e8df3094600641d38ee3204a3bec9b783990cda4b942df82670922428c77684c30d9e420488787ab07b6126a9cac1cf03594376278865c9e9306640cd81cb040d366e15382371fb9342e0bd817f016d1f1697285bf09121f1267bc5bf0f8b099c319473b8e7618e431e8f490032128c3e28e1d19ee3994a2193711df64dcc5e84cf78c7a18e43e28e1d0e763d2400c8f9d000a000c36791cd0ef64c3ca248efd0b3e3d742e28eec8f8b1cec7a484a3003201fc31c863d272a3e7407c800500061f14732859f279e07f40fd948518a2143486e940d06ee4e3c1d08d0a8f8b1cec7a484a3003218e431e93951f3a1b3c366877b0e5e1ce41bb8399073e0e8477d8bd10cda16fc0d8942e8e773e7431c80f9015a01f49ca84c30c7a514400a801b001e31441ff8bd105223e6c9278199206e081c0d881df1cca3bec67b839f1b3608a439d877d1dfe0a543e286ab0b5e198432d54518c7218f49ca8f9d0d9a1dfc397873907320e7c1d08efb17a219b42df81b103be075470e8e65285f4b5c0d08c51044e50b602e938ea72b18e41d3863d1dc54cb600a86cea35319b432350f9852a06c40d450c98b2618d2851c5c30b8a18ca7d1c435270d3dbe2868eb89ebf4d9c9b44f1d8a1e3c721d3c3a70c72129474e4cfd88724e1a2efcf6f0d810e9e252863900b2000c002859f290a3d7c0569479074e37cc07c807d1f463bfc67e947b0bbe332c73291cd214644840008e1d06da0fe436e8c51272a342e02e8bd099fb18e400a801b18a20ffc1088f9a8bbf18e400180050b3e0164a3c8eff290a51ec665943b0bbe127425b927b285a117c2cb932d17a1177ea1d8003000a167c02c94850bbe38748648c511a163bec1dd8f7f083a33f2864c3f903f650bc87c906b04ea19543264d0b80ba342c5e84fa380b218e477e4d0b875251440e093e507e21f5c67e8d0a874f01642528639000600142cf94790032128c8648eff074e39948e6822900021b0470e87710e6a0ddc8d481a107323bec1dec1b125390e9e31c84a5000600142cf801900fe0164a3c948506d60e9c77d83bb03a619b48b8927328860a4c7d192bd290e0c542688c0d18a10e9e31c84a5000600142cf8b3500b251e477f807f09460064a42937317a24dc41de8e1d290e314402e83a7271d521e1b583f903f650bc87c906b04ea195432686490d2e12ea864c4a500b23bf27afc4a5219203e47a4807f00fa3d242518019219218e402c80050006167ca4291e3235e10b41cc94831ebe0ddaa42cefd0b863bb2a41c50d07c551e62e08efca8df150425d546da4c606aa3add2e9083208443ad9294a8d709940394d798b8635e2a34c66d1f45510e8b88e1ca87b123c1eb54338c4e16f28b5c1b122d550ae00c9442a7f3193c324932927f1501e01793a384ca07922ffc6190bfd33ce36590e4894b129431e8003000a0164a03942a894b18f42529472981b107402244a58c7a517c252943d0c7a51a2252c63d28be4e8c252863d181a01fc0569433277609ec0e983bb00fa00641b5942f0c7631a49398cf307e24482a19d43d289218ec606863d274600645a68e3f1e6a3cec13d943517d650bc634805d19d20e9e367843904561b14890877b0fd618047d783f507e60e9c7fd8050a85f07ec1fc9432981b18f4a39863d181a517ca179469894a4e8c00c80050006468431d8f3b28ea3a22606c63d094a4e8c02c942b22e24dc431d801917d63cd41d4945100020fe436e8c69181a48d2a24c00500064682a11c4bb0c9d4e8e0028003274650f4a03c5c30b3d4f9600786cca74718f4a2f84a50c7a4f949d1801b001e50f4a038005000618ec8d08e890baa3ceaa03d4072775041e0a78106a80f4dc4a2253a38c7a517c9f2863d287a501c1728005000646849d1863b1e7651a474453a385ca12949d194450c7638fc7958f3b284651ec634805d19d1511631d8beaa74703e417284a5015a01f48918f4b274607d431d81f7043e38fc7958f3b27423f74a11912128f60a9c63483f119d2011402f9448a80f4f94a0384a4a87b18f4a17c059285718ec79c542387f207eca17943ca80f02b407c807d1f1e51e49d153e58c7a0ff22efc2911f36177c327531185d23b1a6bcc44508a2165c20a851b07d9354e1fc81fb1f41342e9d4864c99fb09d404b93111ea933ce95e942b052530360d892f6894b0014001859f1af2006402c863d1aa633f400d8d0b002a170c2e08c0d00ee478c3f28d57085a1294a034c0d80b2354c60682111f3633ca7a1c50b05ce3e326bcc059000a000c6bc863d282201dc8f184d70fca508c31d8e891e72355c8d08f3b0dee517c33682e51e863cd43a381b927c9508ea08807b283b18f431d8df4a82318f49f353fb8f6613226bcc059000a000ca08863b0c7a167c71f8f390b82517c8e68f3a894b4fec2528d7904524712a0cc54d0975504631d863d1b3e1f947444f2585223c923f2c07700f61f92740c50d1d014fe627d84baa037406c0c653db858a1922881c26126b5)) (q (ReplayFast.packedGroup 6 0xcf40e188b303de22a20e1c17b164a2a9455382c903862aa427e80f3017e409ca6f81ef114d070e24e836d06fa2ce431e8b2a828705ec45188a5153a00a401f9027000e2a5c54c8111012a2a7c54d837d29c1025e0e1805d06de025c14082c902f6050c0a283190b22228c4528518850305ec048809b29de0c64130803d004e066410a409786de070c592817f02f620c4517803d00c60c640218143259e052410a8a3700fe28f42a68553251a482451d8a412002025c51a828114650dbe0e1817f02f60dbc18a8537105e20c402e8f77028514de18a809b00ba050a1b7c1c300ba070c5928537059222fc0a281490122038404e8065005222dc1b7910f29a922fe29b8b250a9a154445f8091116d22fe2a8854d0b2214dc1648b25117703cc05f88b783ee05ec0138029032a0df455a88b7117e0db445c88bb000d22fe46088bf000d22de45a88b7000d14de0e18b2502fe05ec5198063164e28d40f78a31067a498c5598ab70a9a154451d8537146d2ade0e1817b02fe018c5928b27146a07bc518833d15660d745198831105e07dc0a292c7055a1fd486694bb145914de0bd817f063a2904418882f0b0a160c2e88537101e205440b87bd0f621e7455b8145000e01fc25483a709552ade1f8817b02fe0c745208a390b0e160c2c0813f0a8e0fa451e83db0d062bbc28984a308052ace0a483630a9a154c165864a954b2acc0f78aa4956b2b540fd8b0a95532adc0f78aa8954f2a9c0f78ab48a7707f40ff8ad286df15440a28429013a3f8a0e1ca3f0386009c1b7809b032a027404880e1005205ec14a94ef0a760d9446088a1116e22b40c38af316160dc4685453b82f628fc0e1836f012253bc013809b032a03841648b25000e521c455889f0a52061c8008afd160e0b94a6f436f838600a40138a3f05922c940bd920f0062019c01f90010a760dbc1ab81470b2203cc05f94df03de53be45188a5000d537e45888b3000d0dbe16490010b0e0d4c0bd829506c60c7418a819529be07bc45888b3156a2acc5448abb06de2aaaa6fc2c902f6228c4528007017e02548ff864a8a77483c03381c329be0c5490781c300ce14eca6fc2c902f6051c1b18591067a03cc45488a729bd14ee0e1920f007e00a418e814129dd0dbe00381870a7602fc579836f1a1553be32784fd29d70dfc25d520f828605141af859300e12b46249868316951466a6f80f2850316142c18351069e16043418691101e20543de875d0f620a0425582e506da2b4437485188387070c51fc319007a45ec2c98148838705ec0bf8b250b0e0d4c1a8834d0b0200745178b27146a07bc5189003067a096c122823f145a17cc0ce94eb06c60c7418a8a411466061c0e1873f219a2bf441187f105d61a949078a430c0e28faa75c17b02fe28bc59282c5234e28cca5dc18715fa0b94583517b807a41c2102cb2502fe05ec10287f983de28c23aac14322f6029a310c03f29750816592862102f605fc12d9263006200fc1028a368c4305ec0bf848506ae0d7c18c830f063a0c540388a2f146a2904519803f03de28dc51885d1200609143048a2d032a17c4a7542058b0e0d4c1a7817f02f6400c19e8245047e182451683630be64a5c51f8a330b9e18840c387f90eaa081280fc05d203d53b619f810d0ae6534c0ba501f867e534c0b847cd8f9a407c33454eb830e2c4aa74c5710a3d539e162924ea9cb06ac15654e385920ab2a5ac491296953861b684931671537e05f8006a9bb1934a6dc3170c8d53662a9864e83af075c0cb54d785261932a6ac3570559534e0638006a9a30c648bbc26106c5431e12f91769f8b042c593c30f1f892c965928b269a17431c68554cf876a472a592c63d164941061649040a99b05fc0be8a23145219ec515531b858a4c6aa65c229034142ee11890ba854b08e41524425884a07c2a64c0a3014e15340a4504189ee4102a63c5410ae2165a04fc09f01e553166458cd90a2233a26d5cdab2987530c286850f1e15530e78885111e0d36ae6f18ddf0a1637726d4ce371b5e36ac2858da89c6f38dc288850f1c5d3a067478db90a2239fa6dacdb51d1236dc2888e7c9b6b3a04287850b1b693a067408dbaa95f4ca4a575175890618248ba4d739b72053c6b954c1859e032aa5fc57f0d5d52f62a68146a97715440a454b98136051aa5bc57d00aa05caa5ac26900e152ce19e825d06c552c606b800b011952be2789340a95b150427894ab8ada165aa54c4850725529e3238317052552964e292af0b9a2702a51d0bf0c9952861fc83e0a93f04f42aa549da572403c1f747f38c92191c32e8315058a1fcaa4dc2f129330bbc19c811aa92f060c724863d1ca152560019493825e046a72ac2e91ca9524616381e2a91f253c4ab838712bd45061db91410b71523608c8573023d522e209837e9d533aa41168e4aa913089c1158e86a90f060c003547b844e08b474d5479852206629aec48126b94f5600a93d4a047006481146e9802a1ba27fdc6b11ff548d600592349b1b36346ef47258d661c92684c0151a11336e23b8cdaa553170c95453178a024c5aa36c12f02315146028850505b6053409054498a3a0fba93ac26724e9510e12f831b043550fe1cc943e804b128c012501b8372406a229c453072d0efe1df85bea29312348a4542f83aa06b29e7c21f085a47d2853cf57214d) (q (ReplayFast.packedGroup 6 0x42e21b843d044e2c8c58f91ed29561cb2025c17d0122026402580c785920cfc060922902f205c40a1888b0b1a412490640b7897a0e5c04c809102fa05ec0638a7114e60e1c025cae7164a0264048817b02fa009c084886710d20a5402586ef0dfa1c3c05b902716022cb41728102816f05fc0bd80b715e9042610f822703562c72063c4bd072e0264164809102fa0cfc060814302f249f40b8858d0ae648344069049113a223c443802900ce220c1b1838706222d0433d889881330244592817f02fa05ec507833f013248a4510810902f249f42c785730afa288c50e810b018e284c0208a1b07d20f6c57b810f072e2cf2087c4c31685031e0bf809102fa05ec5078099067e04240b88b252452288493e81790b1e15f408580670ae6288c07c8a2b0b1a20b42c1835306a20d342c081f7008a031c50a823f048a06741cb94870be6044c50c86890d4a208441187bf0e7e145c2498a1f20060074508802f038a168480b40c782fe05f4415817b141e20b40f780c71431042e0be817f143a28aca5a807120e22894132825b142617d430a8add03f6065c58a4109812205f40bf817b141e20ac41694d2813305f40bf8091105605ec507882d29a605f40bf809102f6283c0298a15164a026450981ef143220ac416800702260bc2063c113000d026602e809906ba0e4204cc17d02fe02440bd8a0f067e018c1b18313142e0c3450c831b1452014c02e882b105a16142c1834f069a160415694e5039a086400385c9013205d408a8a230d061a4c40788151fa21b54351920b1456194c513409982fa05fc0bd8a0f00aa28740298a150ae615fc51594cd20b617ec5a8409182fe024419f81110386042c0018005018e0424a768175259a162c2bf8149028a0c641878099021e292c5228a49148e293424986891695043e59281110122042c084833f018e05d42c58149062a0c641ae82ad219a0a042be92cd072e000c00294ed0afe0c3c18e835f0b1e05c40e1817f00a6539482d81d5005618d408781ef14ae29445298a5914aa0e1c3418b40821f05fc5278a5f14ba298c5308a650bf219ec5a8410b81220cfc0858315058a0d8c1b78261164a3f140e1853a82171464087810a8a33042c187835f0a32070c592817f0cfe400c09c467f838604449ec410f861e14640e180910cfe2c92085c0910dc214640e18111067e2c940bf810b06c6025c12d810e8dc314640e1811101222c941b0835d058e4f6433f810b82161d5233fc0530a7705fc09cc097021f043c09c80068a330444048833f063253441c8c36129ce08520e1c0910222070a140c53b162607ec56d41c381820b2419f8027038605c4102c05329c9070e01380c105920cfc0e1836f29c9070e06082c9067e0d7c09894e5241a014c2ca80708223024419f81110592030402e8067267205c20a1c1830559044602e8091067e2c940bf803d00ce00fc7e2814306c604d418e817102ee031c2b9857d012e0fa40e1901f290e20dca0d8110838705fc2cc884d10b220e443088510bde17441ed8b4482872c9404880671f8a00f419f817f0286042404b81c3000e043c150823e83873d0409c414380ce0cfc592817f02e2031c14f941b012e043c80f8139906e04460f7883a821f20e40f7883c812f21144238006812305fc048817b027200fc51b803d145e019c02e8097025e04d4418882f164a04440878a3d146a07bc1028a3114720fa419e836f047e0f6c16291a715de2cbc519827b161d04e60bd817f012220c4417809702724a340a18a2f063209841b19001068228d45218111147a413c344814b24aa15341c18a3b16762d2c2518af0828705ec0bf8091106220bc04b8b250286043c51a83910ff1050e0fb8197027305ec0bf8091106220bc04b8b250272050c5178281061e0c7418a8a35148228cc0f78a31072228b40c381c3162d0e4681387f48503025c048817b02fe20c4417810f164a025c048817b02fe04e40a18a2f106220bc51a81ef14620dbc16282c7146628b40c3811102422c4403c83a70296495455a854d0705050e18c8214827305ec0bf8091164a098412d8a2f146207bc51a809702f605fc0488831105e043a048c139013a026c04b8131026604bc048828105920dbc014802701d6038459288b70916165c0a18121066a53920a1c51d2396050a1b7c33d0dc1050e24584288273050c85e802702860dbc1c88519033204e228cc2c902f613f42a680f3029602fc18c94ee82730dbc0148143012e3f8c82f817b0272052c18c830f1146229454e8aa115362a540888ad1153d04e682f85510a8e04e428c853784c2085228cc17b153a2a5c54c8a9f29c22a6a1c8c02702860b2404b831520e641d42c980f30526065c832917b04120cd4949436f804e0b240fb836f062a065c149436f83ee00a4013814320be025c592817b032a14dc1878519155a2ac455581ef1546498c557839106dd14de0a182c9164a052c92a85910a9a22ea28cc1f7032a05ec187851915262aec0c38b0705ce2c5a28cc30f03ee06540bd8519116222cc5448111030e2ae433f8b168a3307dc0ca81ef038614640c38b168a3305ec5458a87151e498c1c88a8d06df0e1c56c81fb1619070e0fb819502f60b9c3418b07030e227c4508a91022304440034143812e0b2482f803d028604d4592817b0052019c01f900106c6) (ReplayFast.packedGroup 6 0xfdc60b4a158a92152c2a68a11060a12dc50986430b3617bc02285412652164c2958003030217442e689bd138627047fb85a10ffe0c2c08f89831b521a0c07f820318391ffe0c0829306b20abc167884b09de1ffc34182ef1305284e0c092f29423225c2e88884941f319431e8c4c9337164c2c592c90706153c323499983060ab4460c3410cb122fe16085a50cd122ee265846c916f0b3c07748b3872e4b042b78596914b057c06648a182360c3c177489386ce521a434c07701c20332426c553063a051a423c47f07830f041bf48398aea0dfc23f90e090631a5c32746c78d8e07ca416c35d059a5322369c57d00aa1214a5b817706b60cfc03986d3206920766fa82e71ba51fe611391b88da7121403980710ff21214038807700e6038423684670b8a2074a5680a5099e1b4a3fcc0e100ee1fe409e84b701492076a5783ed007e02923fcc4cd0b2e0ee4a5447f79f1206823f8c9991336167a05fc3af08120dfa04ad42f265e02fc16480948fdb059c8b447bf819a0b2407b47a3830646823c5c43707bd1e1e26191628ec310d459b47558f2a45923a2c5c321291d0e0d88f9e8e8302d40d2473f8a221db239ec1fb222e4b5a396cf8321ad1bee0ff93ca8ddf089c48046ed8dda013a0aad06102a91b8694d80228d7310e4a4146a5801207ec8ae467f83f63da22c1c5831f29188e00d818e8c0710441bf45878306411a2c2c00d036e3d622c1cf4521c916061b385188a7743143cb45198b82204a28bcf57215114561138f92895f029413a849d205d110e114843521e50eb607183ab896202921c8c371217245bc2cb4371895e12d42cb43538aa6052a1a8c2d5069f097c0f5434d8332066c0e49232850313ec85f4205838e3f741a18362839b0fe47b041c7835a09647ee409f89fa027a0e2c3830799070e13280748227064c32741118c6a46847fb410f85d6042e1738da4820713c42a58596818f0cfc0678172818b0c1417d8ac48177033c0ba40b78ac619f4351881d0d21026604e9056812302446f28f1d1e3102460488f210a22379a048c50d0a1637aa025c0990122030419f804b0592009c102409180960264048817d02f600744348a7110ce009c014805d00c6019405b926314e6001c05d819d213e05f40bd8a6b0b0e16141a98351018a29ec31a85a10b7e071432a874314ee1d841c383aa818b05f40bd80bf0592025453a858506a60d442d380c7038a1fc43a086b9100a17d43348a7f0ca629f205dc0bf067a538a05bc17d012205ec04c802714d6012c032806314e2011c59285870b02007405b8a7b018a1e8c08185a1021e02ec31a8a7714e617cc084c3870885040e062882302f605f4048801d164a0264538802714d629bc43388690592161c2c2835306a20d342c08295000e02fc04a8a7502060eb41d383711a162be2081c0bf05921e2c3a281c5033a08a47d5900b14fd03160bd817d012200745928099009629c4032802714d602dc53d80630b0a0d4436a810314e6031453f865314fa16a4334410382fa05ec43388690592001c05f809514ea031c05dc86710d2168405d40c78f621e1c36a817d02f6161c2c2858306a20eb433483a714fa47fc03f84a8818b1b54048817d02f629bc04c802714d6012c53880470b0e16141a8834d0b0217ec7d588250f4a110c1c38a77021e19543348a7c816f05f40bd8a6f0b0e0d4c1a8834d0b02169c05b81c50452188c3f687f11fa21b5411481030ca64bf453e40b78b4e1cfc3f88cdb0d7229cc2f985f7281e29fa025c09901222c942c3835302fa05ec00e804b016e29c401394b514d629ec2d380c514e64c24931826114de29b4063873f0fe21ae4312822b03fe2b3a063c35306a207140e3822703f62b3a062c5a702f605f42c38585018a29fc1a080c719b61ae453785f304b60912063c7f70ec20eac1c3865714ed03162d3858706a60d342c085f50c4646443f640b781320b24048817d067e03040bc8171028616349068079018a0264060833f02e205e42c6920d00f248a42be83970b1e0b240a1927d00960244592817d004e52d403880b704b6185408480c7110e001a063c387018d04264458006818f05f45738b3f021217d454140c58052220c00340b79126001a025c099009602dc19f80c10afa05e205bc04b013202440be817b10d229c4433802700d2019c53580b70b42169c53d80bb8c6a180c2cf40b782fa02440bd8099004e29ac03380690052219c538804b164a007405d819d283629bc113822915d22bac2de8603016e411c57240b782fa05ec433886906a60d4414a80b70e7e071c00d8007017e342c56f40b795d605f40bd8587069a160441187f125ea02da05dc17d02f629ac43388690592161c2c2858306a60d442c081c50e7a1d0c39f8fd10f7a1d843f883ad07560e1405d824708da0f642b7800714f202fc04a83a70a2a29d428982eb06e23e4205dc17d02f629ac1a685810be61ae405bca7b0c0a040a025c099012205f405b80c7005229c41c980b7009605f40bd80910132031c5398a7709ee031482f802714d6019c0348b2506a60d441a68581003a043c05d819d0356071419e810b0489043e2d4865514f9042e2f9873d0e7e3f443f886b914f6181c081cfab14fd02ee0bd817d10d2219c8248a7702fe0a54a0d8a6f02162b8456f80bb0df61c3408182e515c5))))) (q (q (q (ReplayFast.packedGroup 6 0x13a434888150f62228a518c59b07da06044e289f9143a080c6d44a218b360fb44cd8a29146227144fc8dab07ee2882518c5d10d0626f2190c59b07da060410185d11b5226f2159c17d00fe164c2c5852b030601d40708027055a05d447a8977118e094419082b301f628be1aa8719025128b64ca85d1130528ae61b8c3507ee0ba461d851b182528a60c08c2d03fa310a50bc90f08020fec038926d0d023c2a4dccf151d4e0b9c769499b98da31341738c3e8fff06044be8dac8f3720746e24715830237dc6d781fd1b9512ae2cd850507de164c2c586af08b601c2062c5450b36153c1f680810006154c18b808d04ea164c29581810c821a5c062829300fe029425587ff0e2a046c19c811e8e2b0d6c0228383030606041788da91b6a36ac4cd897d0e2a21f450b81011102219c3cd833f068621ac43d819f10e51c5618280ff1306264c4c3803509ce0db438a812c9337243c43789171246241c1b6899a8fff14ac040808d062e15142a785530c82164c34b80c503020a4c03f8003014a12ac022859b07da0e0c0c1836305de047c6d48db51b5626e450b87ff144b243c1b68916942f22241b688849373020400185450a9e0e0c295808d062e154c32085930d2e03140c0829300fe0294255859b07da0bbc08f8dab030636d46d48363008a09d42c589b910de21f44be810110ce05d406080c30cb926e63ff89171246241c4cdc4e71ff21c5638a87168fff1ffc07f897d92fa080c0fd8dc692fb306c0fe8c128e2b1ec436a8715205a228e24b84a88fff0c144c18993130e00d4273812d0e2e1b5438a826511c11c5616081b90cd112ae48e89f513be26f4446830509ce00d40be812d0e2e1c6436a87b109560db44d387150d6a0c7c1ad879b11ea094416083548f3700b47ef471586c6199c160826511e90316022859b07da0e0c001835906c20b3416782c505120bbc08f80c5123a215c4ef89bd111a021401a8c0518120be61fb8c02818b01140c181811b5236d4062886f112a21ac415887b10fa1ad412881b906420be480640c5870636ac03a801d0f361ffc45189c3109603144c180ff0e29228e01a83f9080220dc0428d4c8fff245c01a89b88f370f5c3cd898701fe3faa3cdc003010a128c04b80ff18310f5e6028c0b0a222fea046c181011a153c2a986971451023618980810302191c1688293011a14141eb949f0a610f5e18985910b1606041eb841d0a6d0f5e0c0804104310236451808d0aa2150c446408d83020c4c040864705a20a4c03f808d0a56000c2cd83830a6204f43ff80a5111222142e485e907ae1e6c44048a383020c4c040864705a20a4c03f808d0a56000c2cd8123014a228c4fc89e50a863fcc4e285310ffe17242f483d7135e1e6e272836d080e12ac3d8879a87af164c2c880290b620f5a298c59b030214c410c48a3811a060439285c9220502361898181006214da040c59b030215242a5808f010200c40468219062614c62f48263042902064cd85410a9a152c2a4859b265209d40c088a30bde12dc32181f7257a0c4c1ac82af059a0b3c1628081111a225c4158895144a285c2984789803a0372040c52b145628bc50386b50f120204177897d11fa27e40be852b0006060c0c0811f132a28b46d48db505f60c8409581b31f8d28be29583090e4a1a54040881510321b5438c812b145a4b7c4fa4a2d83023d5471b4a2b8006215c42f83090d2a206438c812b01f203fc1768096933715342a481810b92266c514c7ff04311e2629584ef0f1223f44fc800303060604177811f132a36a46da82fb036e40e23c4c58b0a56000c184878920721c5c38c87071032036c3e880ad05de047c0ba8a2712ee02bc4634a27830606043418da91b6a06dc4704a258d060bbc43e4a238306182412048a38a9a152450787ff8302440c022408f8b26162c964408d811e15344378549121e266c2a0891d0b36152c2f780450006060c04683f907b639bc753891324c624041138cd100aa228c08d80fd1bc102360c0859b2652152c2a485ef1336023c48787ff0a9a21bc019849d04ea3c240c8872f0dea1de41bb859b0a9615242f7932913361534047886f124a0c2424e82750a5612dc32186951a9a248c40a808d09d61b5493f499b8a9a023c4378549121e166c0228541265209d40018181096e190c4cd8a231a1210041fd8d3f1c3e3a8409293c11bba0b6c08f4a23944224741fb8c550a163162510cc5f0c7a312250fce090c7a380a50ec1810ffe07ec50aceb507f23a9a3ffce2507f238ca047c59b0a9615242f7854d008a1504994849d04ea000c25b8a150ffe0c2c08f808f143a27144fc8995006a03fc60d4a1d8302283c01a89bd1306286e6d48683143307ec763408f8006047c0c0888d112e21f46d486831ab63b1c636808f1bed1ffe50a8643096e152c2a6852b03020a4c16787ff112e225441583070d2a285e40a86d525bd1ffe0c084b705260b3450a8a130c86166c2a585490bde153402285410b2614ac1828a17141e00d44de89c30ffe23a42d085a51fee270250bc9c5006a283a50ac4b71426190c4cd859b0a9615242f7854d008a164c295818114220c1450a89c5140e00d42e78a031fee168450b830b05260d6415782cf05da217c07c84ef0256404c3344a178a82152c4fc8549138a15342cd93290006047c4ca8dab01fe) (ReplayFast.packedGroup 6 0xc08f80c50102191c2c58181131a21f41928417082a17363ff897d03fe368a20bc1811b5207ec2554325931a00c4001859b0a22143c09280fd29be33041a3805300aa194432981750d5e0fbc30980bb1a92038490142018266045c2a182fd0a36022406c808d0376000c08f859b03020c9420b898d10fa049407e94df1982080402a81fb07de36a220bc2fd000604cc08b85430a36047c0448325082e3a74253c63d1d8106ee001811f113627f44cb80ff0d060c92046c0d90266045c2a1851b011a19f433d898c811b0bf406c83070d6602240018133022e150c28d811f018a020432382d1011a14ac0c08691101e206c7e883250376263443e812501fa537c10081ff03f636a420a8e448403166c7608d2d0a1a1b4c1f78eb8837700c432381830b3606041938417292e2ca470782010406129c84c81bb036a17ac47a85558b664e8a253c3270aba1a8a20bc18103f60b9470e432583020c9206cc089000604cc08b85430a36047c17e80c50302225c4ca89f901fe03645068689064b372c0fd8dae81b3031404089e5022e150c4fc80030266146c08f8995112e03fc3cd849313da19443234089800604cc08b85430a36047c06280810c8e022444b89e5132a27e407f879b01b2124c34489ed0ca22832044c133022e150c28d8081064a02244c389df01fe1a0c06c4325800604cc08b85430a36047c17e85910b16060443e888d0d060364253841d082e36a419284c59ede3b02192c2e503fa3bf206cc0030266045c2a1851b023e0bf42c8858b0e2a107460e408985fa0c1c08b8543018a0204323852b0112036426286830cfa231c4fe832501f604ac32886530e26279c4bb871b0aca02d40ac44c5818a0204323808901b20bf41838133022e150c28d852b131a22c433d855f01fa265c09587130ca2194c3d9898b12de124c05a84dd098d12ae6e1850b1b89036604481170a860bf406280810c8e0b4406c807f051e1c942e684c50d0619f44f984ab13f9131609981170a86146c06280810c8e0b444c689910cf6265c255c34704d20d8a06cc08905fa0c1c0018133022e150c28d811f018a020432382d10b1614ac0c1818114260a4c1ab817702ea02b425580d9082e01740f185550e0a3e9c095812d0d0213122aac5550d06215c3b588f48d0303fc17482eb10ae021469045558006263404b88e1144e1f4a06cc3070006060c0c085550e2e1c6406c87071032007434a81e30b921a041cd809711c21dae04284e9057e036a2aac003025604b41cd84c5810a025a06cc30700061c5c38c870710321a542e486810736025c04284e901b112ae2c580030266045c2a1851b023e060406280810c8e0b44149835702ee0bf418385910a5603dc02e84ab02561a0438c85c922f912ae0c080c50102191c168829306ae284c04480030266045c2a1851b023e0e6c4c6867b0a22143c4cb84ab18bd0e6e45c8fce81130bf418386b3000604cc08b85430a36047c06280810c8e0b442c8858b0a56060494f880f102a206440887b30f7a1ec438c812b025a01fc044808505260d5c1cd898d10ae03ec07b88c702ee0174253c8cf18850e6e0be800301fe03f404b94df23fe030c056898b0ab2124c26e876b098a144c253842f073645b217ec1170a8604cc062808d0102249417e89168a37000c28d42fd80060bf4483851b8616526a17ec91d10de000c16d80ff0d06047c24b8df4822f04cc062808d0102164c2cd83830aaa01142f7811705fa243c49289071146146c2e5892104d2285c319451b93720fe44e48e991d8e3ad4174851b1b8d27264e48efd1dd20bac28d8dd693930b9c1728df70a363cba4e0ced307f23ba2451c08d018a0bf4492813310de045c4838081121e166c2f780450aaa0e0c184852b1336228c46780f90a3604ac38c88190d220b9c92048cf917231441728c1c91730bac1738c14914728ac62142fd822e166c04680c50bde04cc02280810aaa0e0c17e8897138a265401a899b10f6146c3408a2905d628aa43dc18110f607f461b83f7187521ee61083f718491a060c0897d18210bf608b859b011a03142f78133008a21ec4c182fd0d0206ea17ec87b01020314046859b0bde191c2c985cd138209a417e487b8ba202040628133011a01142cd85ef0aaa045c1c1886710f621f401a863b189921ee4cd8a1d0a361ffc17482eb1d31219e0dd8c6d006a21f2190c1811306272433e81bb1452080c0ff8e0e837706044cd8a191c89045e2cd808d018a17bc0998045010215541c1818306160bc4177851b022e0c7c19d8335066e0c8445188971112221444d887b10ce21cc50886b3060e15ac0bd824b143a315c6268c3118c2319414b81ba91470c8418582ef06760d6c062808102661554178811701f2060432382d1052601fc04680450b2614ac18281290e261c6c45c8a1b141a228c4674a1b8ba21f9a45cc9c91172228e950804700e10c8618582ef06b60314040813305e203e40c0864705a20a4c03f859b011a17bc2c9890f124a21bc3f385cb12420bf63368ff682670314040864705a202342958181062a15442a3829300fe04cc09e809b05e2166c1f685ef07060bf44c68907130628b43ff8a1d18c2144463642fd8b3617bc1c182fd124a28c451042fd8b3617bc1f6838303020bf45108321143a286c4de42fd85fa247441b89170d06)) (q (ReplayFast.packedGroup 6 0x283a13ec96312d2000c4a5811f01fe1a0c6fb40c5822e036406280810306166c0c0827d0a9217a4133864905aa16cc0f2427d822e036414d413383020c3410a412b822e0364040859b04fa04ac0018081057a028c08b80d9018a164c2c581830b36060432793290a92150432492c905aa0acc02281f704be085c7ef830d00ba047c099801704f639849d88cc685670acc13d82e0857b09f408b80d9018a02042c9858b0b360af432784b725924ca42a485e905a20b866a18d4d181207ec1fc92ae85a30b4c022825f004e3f7a15ec0c505a6164403f923a856731340fd89c1255d09f60628267022e0364040818303020af4062811701b202042d98648822f0314040852b10ee045c13e889705a216842d985b5112a220427582b285a3031408b827d0102099c0c18181057b079416a864885670af43e641178102166c13e8117025717a4094c5490c9d045e040887704fa225c1818891018a14ac0c181810c9e1524442811708f60d5c1af835d03ca168409481830c3a1f042f9824110e5045e0408003022e020413e88970c9e15042cd9329000606ec08f812b026509f604088770006166c2a2854b0a9e0fb444680a911120e0c34b869b0376047c6d5813304f6128c77840c58102060406280d910ee21ac0c3886f0636098434b821683670c6c0c085e304c6085a093c2df05a10366093854501b20204001854b0152151408f854b0a9e166c2a283ed0d2e06ca0dac2f3131a14442878d48836704cc13d808b1dfa375c1758986826734046a68d5b0a220bcc4c641278a96153c1c18081000602a42cd854507da256c4b18127023e252c07f8dab103a128c34b8d00824f151406cc3110375031604080030b3604cc14d93290a92150409382db018a254c4b182f10376046c186814d0bde011448181fb18c20f6c3fc895700aa2fda062c127053615042a4859b026603140d981b50372061c12b85ef124a21bc487891d02fa09f406c835f037509f648e8925124e19ec1788efd01f209ec3f340d986061acc2c9852b067603642f9827d1242181c30289011226089c112855b08e60f6c84c87a7088109f62f983030c3e04a613e87ee81b3060c31982411242240423d822920a9031606280d90252095e18681bb8006526a094c59b0bde011462640d9806207ec06c88d0824f0a6c2a081330102000c08f812711b223f443588e111ea03fc3418ddb018b09ec06241278006150408f859b0a9202040d981b5024e17bc0228129030e24944378907123a095c07f868304f6376a094c94b120607ec4cd4127836a06cc2a080810a56049c159896910ee252c184812905be06ea159c1270a8206cc0da8257132a21f44c6830302fa1acc2c9852b00061a5439287e7103600c407e909929be08948388053125d095e0018541023e14ac17b81bb05ca0b9c25b8d028377000c08f82d103761acc09482b3111904a6359817d0eca20447d387d105d604a20ddc89713f205f407f8ff915fe3f1a093c5490a8206cc0da81270006047c2cd9329010206ec4b48897132a27e413d80ff1ba2376c2858dd2837706d40d980030a82047c2a480810a561acc095817d061206ec4a5896301fe1a0c3e88ddb10360b7c84c41bb8d6606e40da81b3030609ec34a880f102e206c3d086d721320894168898d130624bc0dd92fb04ae17cc023861f1322288c4c2855b08e60f6c22042d185c20b8c6ed412b8006150408f859b2652020443b887d111a09ec3418eed1bb6143477a4127810214ac18f83570a6200c4093812b0d660b4443b887d111a0c0c13d82b38d062ccc15942d18d6614ac0be830905671d9413ec8110d2904ae001811f010214ac4b48897132a27e4180827b02fa03fc57f8fc70255049e001811f010209f44b48897132a27e418080ff024e2c141738afe84fb000c08f80810a561acc3ee887710fa223418186830d26206c84c8b3305ca2c0a0ddc18304ae0902062c18111fa21ac062872501f20b9401881fb11c2234418682ed06b60852099c0810c9e020409988d911fa0c0c43585930b1614ac0c1859b265215242a088e911ea1a5440c8719037609ec72d92c91cae39741fc850d025506ee0c181ba826704cc00181830b3609f414d85490a820acc13d8db31cc2047c08d85ef061a0ce417742b3810214ac001818312d221dc4b183090d2a206438c812b006207ec4818531061a252c08f86831b750a6e040864e84fb04cc04080f904fa09ec17282f1129509f603f80810a56060c2cd8b1b1cc22c643278649265215242a08e5d1cb617bc2f4850d04c622344fc89630602049413e80830d2a30bc42b880f103647fc90282d70ebe02b402e9335063e426414d824d12ee0806a0d893e837706ec25b8d128377060c25b81ba8267060c0998d13037718f468c41338102000c08bc4b7015103661868530818b23f43f3886a811b18f471d40898c7a3822040c2fd022e150c09980c50102191c168858b0006166c0c0851b023e022401880d90d660c1c04681bb04020c94341888d082e0ba4175812501f6380c69088c704060294660834700aa014c74c86af056618a43094417822e150c04080d904020c9434189df0266223404480030a36047c17e81810f36105c2e4841f0fce128c6df81fb1b4d105e01881810b990c961008133022e150c17e851b0112036404681bb0062) (ReplayFast.packedGroup 6 0x1f0621a82291f191ece24281c28f63003c00a8b548f4f13fc24085968ed7218c41b882f0d620cb47d682ff04a205ec7e94765926a274c2fb89da8273000c09c475f8006032c2bc80ce85c30b84421471989a20e5a38bc48f005d18ae31585bc8e2b3a2c0e08e008e27057c065471187420e946c74705830606045c48b7f03722e0236dc1c11ae11b4e6fd81b70382397a34acd05037e3432190c90f06422712225c18108951a4e0dc8ba7073e2ea2348c1b916e51a065ce8ba11735112e2258b988c3b0ba41728bc08b9b23b4472838711e5154627484ed1341112e0c1844a8a6311ec5e18bc5073e2f2a23dd247074a0ea4765444b974a06e45e5441791aa061c480439b91ba007c4b84325864a25d405788c2864b02c405988ae860f362c6c883a917090bee043808311110be6a338d4685c320cc0cf883a825b0c04041853d025a2bb47d392f8857b0bec182830115850ace16f856b05ca0b9c0ac86db0d450a6e0c0809b052509f600182f1066e228213bd3150c1d095e0408395072615d42258596837707ec00991528323006c80c8190836b519476c413d8116021c415411783020b3ca5340c78006263407e94de818b23e447d85a311c9023e0638176811b000c0b3805b02320cdc044c31105dd020609e859b022e152c2a4808f018a17bc04081810966022470181b51c3102260c080810112045c0c0813d0966166c2a58549011e03142f78081011a06d604780c50b36045c9948549010206040ff890f08020fec70f413d822e152404780c50a9a01140408181183e18f4613412b932e17ec49740c5822e15342a08256811f166c08b93290a9a150404080030302047c047898d021e031470182e91b45045e001829b0a8a166c2a783ed0706154c040818104fa1a6c09581bb0432047c6d4888d137a24744c6803510f61ffc1cd8866821f060408780c5830238742ed8dae811f000c0c0811f1b51020604085930006166c0c080c50b92023c09e81b512d2045c0fe890304ee15042a4854d2652258c4a985cb04c2259c10b8ff7061a252c08f82e505ce37bc1fb83db1bc612d41bf83b31a060e64048801722d909de040864f036b04f406285c90102166c0c0854f0a8a152c095895307da0e0c10c8903040621ea08bc13d0102045c0948952822f020409e8969018a17240c085cb0ba2259c4818263042e0c641868325022d04f604082bd0c9e12dc15e81b5056604f4047827b04ee0314040852b0c9e12cc24e854d1a46349c00d83f70c72518c4e291d711090af6159813d011e09ec06285c90102000c2a7854b0aa604ac05482f317fd0ace09e808f04f60204001859b0566153c2a2854b0aa60fb40548d24856704f4047827b0102166c15993290c9d0ace0408d551a4906d60408128827b020417080c50b920204159812b0c9e0af406285c9056604ac018808f04f609dc2958181093a15042a6804504c2085c18681b507ee04f44e291db110906d6001854d0a82047c1ec808f04f612cc25b8d45036a33e215ec0c50b920acc047827b03020af42a6804504c2085c18680030a9a150408f859b265212dc67d81b51a9d0af606285c9056604ac14d42b3818a07f4047827b0b9202040c08219255e0af449285cb12420be432785c90b364ca4957859304d2480c7fb87cf096e0aca17cc181018a172410c81fd255e023c13d82bd124a172c4908277010214ac179864f0a82153448e886f07b604b4489871910324a7c173867b120e249c19d82e38c0a48e215ec0c50102000c2cd85450a96154c1f6838301520acc17982f8856730142008d3e811f03142e480810006166c0c0808f05c60acc2a785450a96154c09583ed0152086474a8d3303fa0af2171c2e3011e03142e480810b360604183854502560fb410c8e9503fa240a183c08112a603142e4818112d2172c2e889671206098c10b8319061a0c1c192c5410c9d0c1e4a5887712d2000c4b1811f01fe1a0c6ed408f818a1724171808f05e630d40fe92af229e0bf6259838285e7172410183fb255d023e17180c50b92000c0c0812b011e0a6c00b849d0a8215340228261042e0c3408f84b31be20bcc6e6813d1bb50bce1688ed728c63bd2168c51105a104ae0c08553008a0c6c09542e381020b862a78128857b245c045886e85670204094808f00fe03142e480810b26162c001859b03020acc15e804504c2085c186864f25924fe42a08ee51d2a047c7768dd10a1e0b46175898c857b02042a6864e8567023c03f80c50b9202042c9858b0b36193c96493f91d2a3b3462481fd08024aba047c0810c9e03142cd849d265215242a082b3096e3484699813d011e34ba09ec1fd07ee04f44e289bd0eea1a0c88a42b3896e34f209ec01b1ea104ae1308216818b04f425b80c502560acc13d863d1a4d0ace0628df0827b0314095813d027e09f60408830827f4f1c74c413d8102000ca6c80a882570204001859b025609f4054813d027e15442a385530a62254c1c183ed0bde285461f427d810204ac4ad864f0d2e153c69483831d7a128c753412b8102166c2a4854b0a9a15044a98877022e095c48185ef008a00d461f411792c621dc4b480031296047c07f86831b95031604080c50a9a536206cc74f0e220412062c081018a045c06c864e818b031408b80d9010204ac2a4854104fa095c481804503f6))) (q (q (ReplayFast.packedGroup 6 0x3754158c01b28090a0e1b283670a6109fe0d9836706ca19bc1e6864112a22604141897304d60bdc31f89a304fe0b541338a8f1fee18d42f193490b1109fe1b38365079a25444b982b10b320da40cc88e704d23fdc2f085e30d2e1fc44868597030e155c7088b0704fe38547098b09093e1d74940428383660d9c1b2866f079a19044a8898105ee0b2c32989b5064e1dac41a8269036619044a8876b11ce0ae432a89a50ca626d42b182cb1fee18d454785e30be60aa44868fab23fe061c410807f050520d61b38365079a1664134927125963fdc547823d0d2e185c23185968ed70b2c32082671fee2a3c2f182a70b110a060d6836506ce2a2c340883506ca0d9c23d801f11c609ac46f41b38c8229f433880810006060c3b582810c7e165c0538a93036615e432f80c1067e0ab20d9c003050202042cb863f01522a4c18e8557014e01fc2cd8a91285229ec1e681b312b625ac4a788ab0d6205ec29989530bc2109c22b925e94f702041c185e10d3906ce04085970ce250a4549831d0c7e155c1e68a7b0aea15bc22b81b3144b178421341b38cbe0c74040869d0302060c3388a950366000c3148a8f20020aa4090888100962a6c51288ff11de239454c88e8953727f44de89df134e2a66358853294f7155c0c08183152a06cc001859b0c62416c2f0862929660fac547865f066e15b40908a7b144a27f44de89df118e269c358817b0a6528960c08dab1b52061c512890a94f723fc47788e511da29ec47a889f11d2238427284730d123fea3b5ca7d0ed60204337859715271aa4548c2690c691dae53e876b0cde2a44338863f04d202042cb865f01aa06040c18a950b363fdc31a8a8f0bc250a419e81c50c2e118c9654a9181aa06040c18671152a020427a863f0b2e15d426886310bc207141348635151e416c11e92ca951b020c042895a8ed729f4040876b0a0647fc2cb84d515251dae1348a7d107e06040c18671152a20cc15c81b3010218d42f98a91151a197c421866f0b2e15d42bc876b109d2a364318655151a158c42a4a9194fa2a44040875f152f19bc2cb4a9584ce0792549c65f152306cc33880810cde165c2ab8a8d055209a4547cff70d320d8a546c671030606048ff81430a5220fc4318837063e0cf419f863503ca1ac417f883b105e17cc419824b02f63eac15c8fd28c63166c92f863095171e7434083a9074238a23cecb9b1c4606fc6fe469196f61a445b8453388f214d4299458985aa066c0f244078a6a13942c4879d080d2a260db81b917792a1e114822d18ed1c56541871517612a0e0db81b917d929fe708863d1c411a9e19686a68f6f1edc2634a7d84d2044253dca7b0a5e14d45604a7b957e14b455e48978d62225a53cc54f0bba1a7253bc26d286d29d627984f5169d29ce2c7859509b11026204859694e32edc1b58b97292e060c5de81e707a206e41cf88e494df15bc2b9805a94db4aa49648449240d0d461488f9b28f20d443264a6b8cba196c19d935094cb071c7ee92970fdd298e09780a294c3103c2048451245a502c2cb4a5f875e165a52ec35906ba0bba52ccfe325ca12249644a578cda197426784d50b2d295622483ea908f0e541c988471435294e07080ca94a34a6c0104a4fa7521972526c1cf28f1292e0079147288a003c524d1471791291e6cd81c706c529162b6852494870cd419f811894831fbc1a18118947b08e485583411fb928ee1b39208947318f45dd473b887a1cea51bc48b0bd928ae5158019001e18f45ba4a358196133c07b4a3383b2065a518ca31003200540078b52946328c45bb8009180528c6008800b16b128b65158bd500163502515c019001e2de2514c50f0a223aca513d07d245d1d4e2ca875294471e0c3ca8fc88f9b0e5c87887cc92c700a44b14a2186164c6a50dc57521c128663368f7f0a96192250bc4fb21b902561b283c721f60254a434a1588461f3a508c35706be08fa507c369258d27ce87190ef076615d41b84751a1da10f43a84603a5d246042b784190c064c041c184f91fe6165a4f2c19b24a209643f749c98bce193a4e2c2d303d51ede3db8822938319c4151865c86e30dfc7f1847f06e123f62f685ef0d3223f24dcd20124cd1ece3d9805a9337266c1cf8b9293372e3c6f4497d81c225d6017848f079921ce08d8873023d25c61fb91b492d34f545ad4967a0f20dd41d48bdc92c7096c9354831868e20c248bc0c102f123f613382c706c5042623a810891bb0cac2b4815c9173304c45c8c1c916317a495d85ec915f18e431e8dda8217001408c83691b52263c464888f01f636bc0858da291470da4a74489b800a15f42ba80cc8d1f0b541b1430986121a3a3e5c2670b6a4932299c4e506da1f2a0bec17d0a661b6244bc563201122467658f0505ce3a7a446c6790b2d0f3ea1c83ce9113178431940dd815e0ad406e44e789ce482a442c5692079220616b850301e921ce19c817890cf0304418c57f02e9206e2a48819890e165a084c5610211205e40c88171d5e080c61c48199c56308c0ff8e06902f07f40fd8c5c902b13dc2cb480f83ce07ac12f8f9a8fff3294a448e508ff308b41148cba8fdf0c2c19b83628fab49dc7ee45d78c3644042eb87c90fa91f7686581aa8fa70cf459841e9a40e07a41f286028fa307fc818868303e51f367c294ad25551ca60e08729215d) (ReplayFast.packedGroup 6 0x1934075811692d7060c87a470583060604a0346db83061c1436d896a911b2234192882e8db706dc36d496d914e02c441d496b830606043828d67037e35aa4aec4f90c99256e2cb88f181c613f4478495595122e5c0df8e0a92a7089c1158e8a929b254c0c1894d1939254e0c182270456398a4a8d49728f632aa4a6c229199124460c0831520660a4a486c09d0c9d24265108648920b264c0f7894491c70e5427f88e291e3045c32648eb8922183a471c0811165236e0c184470892090a3b2c66d01151afe26f838708ea4fec35f45d18b9e174450140ff8eca46642fd85f91409031e06380ff01f6231a469c18103062a2c46981c1036e39b2469c18303021a045eb469381022a5a340c6930d011ede3db8ca4913b060402085368d2b0d1c02d46919896049469a416f8d2205bc34a488d829a12f419280b5108521fe2c8859508511a862b591570d4121e635885338ad614ca438c88d0c6921b62a194aa90cb13fc1e647b78c7a3272353c571152d18963db86a684a7094c23e8624908f1e745eb81b9174d036e82280da906b46a481f92e48a1346bc15591e50b6e1422410c2a705420d8a06cd04b05d6036204fc2cf013d1d6e0c0875b000d20461d0843522d91dae31e8d6e8e9335bc31e8d6c8d2f4f4468a8dfc8bcb4b241c14553891e0dfa295c51d2555142626b865c89f7532c7a28f7c86f3002c9c443278766211a184c63918a10c0e36693b285f31d243f182818d0a180213fc22b21da44947f441c38dc61dc401d837902464ac20b7c1b70382346a085c53502dd02de1338ff70c6a02dc0854087810e0aec25492ef01b5042e13382d5021505f621b8f4282df11e41b684028217170440991a10306079205bc08b0c9e099c7fb827f0bca0d941b3863505aa022c24e84fb221a05bc193852b0b1612dc2a082f90a1202dc15482ab050102de16a80050aa619542f985c923fe02dc18f83350386042c35886971f562084413881102fa21e444c888b060621fa0bec30913de26c44e389fb08f2137c0be46978aba15ac464410b92da22740418864816f001408d82d503ee0d941b481b104120d8c91282f5016e042c0e18dab002e4c922a9c33f041248940f2811f055605d2284c2671fee18d413f82d509f60be419384b70b1600141b385c10cbe4d9c91d80cb07ae185c1a18053266a41c21ebc36706d2015423342f985aa194c30386ab1fba0a061048a9483870b541b383690b82070c0f281ed0502017499a84670d5608e430b428185aa07940fb800506ca0d9c1b481b100e2366c9619249042a489426c865305ea047c0ba82f9021602dc6d59029073e35446a5850d19fd02de4fd898f13fe27a414080b68387001416a81b1042208240e18071063e1aac01391ab047a416c02a811b05e20d2414a865507ae25944fd898f13fe27a4181c303016d0f5e1b2836907ae36ac6da8015231d0c9e16a82670c6a09fc7fb85e509f60d9c1b2910d02de0014a7580a3004e070c94a81ec8503263c19389fe82df0c642a683630b2e45ec231816f047a016a13fc36506d2099c7fb86350b820b54045819b0bde07b4327854904fe00fc214427f800a0d942a484fb0976009c051408b8cde022a0d9c0d305520bba045c26924e2022c2c5827f06221a7433886a9151e0cd419b865f0aea416a045c1b304c60da41b282f70b2e154c022863f000a190405485450ed60d9c1e685090502239c47888eb11a6236c436808b006a300a284c04506ca0da44a8895d12aa241443c896509ca11e41b6803529862b5c6298c550a123f62140c1b306ca18fc00286410b2e154c054854506ce0f341b482f704c60a0448c890d1222247c438808b1a7e35042858d44850309fc2cb85530a8a06cc002864104c6066c1b4818706ca0bdc1b383cd0c7e0a0434b8da902360ce4044469792d626a2140c36514fd09fe337827f0b2e1a5c1348ff684ff06cc1b4836505ee18fc140876b04c619040cd827f1da2388c7528f1305ce24244a6818711c509fe3b581b306ca09a433892710d522a3c31f827f06d20bdc1318641000a16644a9833d067e185c2b78121106a25044b288f7137e247c4f088c913fe093417f82b908f214d427291dc85ef153c51242818cde1dac13f81b30c82098c4ad828104d20bda140c2d705960a0217bc66f1fee1a5c2cb86990c6a06cc320827f0ed6098c4ad819b000a16641b48a8f0d520bdca59833f0c2e15bc0908da912d726fc1b689e085ef1dac0d9864104c6066c1b482f712a6197c7188e391c8615b4285826a8ed7098c32082d504ce1624547863504721dac7ee426384c6178c7fb495b91b624440c3895d06da2552488c91906da244246dc8f106da23aa140c1ad03320d941b3897515160a0446d49538cde0bdc4a9859704fe19040d9800512d6256c090857f1fc1256e0d9866f05ee254c2cb88a39146256a4b9c005291925ae1b488350a4e09aa4adc56d0cbd254e13f8641036600142a2855304d6047c41ac36506ce0da46d5839f012109ae4b2898f04d625e217bc1b30c82066413f836706ca19bc002828312ea0b5c1349271151e3fdc1ab86ab0d2e197c2cb85750af215b426a905b0242087c11e82f7106a0d941b4839f22aa35fc6e68ecd1d9e237e21b8fb4906b0d9c3f8cee30ebb18e476d42f786ca0d9c1b48edd1da2331470b8ee71b0e)) (q (ReplayFast.packedGroup 6 0x2e3e5d98b63044e2e925a2c00d16892e1613d93ee970307240e5836296ff07240e58f4916f70a341b1473183f61cc43688f6c94db104453683828b573dfc2d591a896ef00bc03a469b962242dc6e9850b1b051a3e12c8f3c8c17097c34743e784660e541cb942906ce46541f3860b10421964146866f0f4e499c34d84b30c9d2dce93692eb08b6150c83f805b02da148a5b8d32909f2165a3a5c1fd0e95293e25e8a4e84db09b40d14b6183fa46747a281f296b308b47bd8fb1233d2d5621b92da96a702ac1b68a5096a30fe4a1892d6968b07ec8534b43836e2c925a0c1fb03e5299e2bc80c302e921b627b886c89cb139426e8a66967f122c43648d791ae23540034b3d86ce136259dc02701952ce62b4815a9663010489641598ad20562597c833000d2cb627984d8965747d4594842d1f712ca62e091ee964f10649364b25844e177a3e6c0bd0d9e1e141c68049211110960ff842487cf3f7498e83968127104c7c2948b07ce0fa4828927b075e115422880930b2d0f9e96e83e70f992c8e22c8596963f38842528e14963b2c5c1c98719245a165c7f983e896372c4c07746f18de2013a58cc00d00262d5a58bc3b128152c5690d81730afa0e5a589c2d325312c465888ef50a223b92588c50d0a1e3bb2587c1b9002e516a586c1fb22352c2e826944e961307f413f418fa38e063a379c7e500f902ae88286f32961010e05380ab00f2010a55ccb091572327a584cea9044e08ac738483587ee3d441ba849d073220d2583c66d24d219741a092f0960b15f4047462d8c5a16ea0eeca6903ba07641b14b0389f2531a467c33f232522e646788b9186a0ba46214b018462208452343cf90360dec1e74aff8556034a1dad2b5076a2bf657b8a1b07252bde98090f095eb0fe4a29418f838200340c74a4186b629021e7c58f079d0a7615a829c95e712c4a514abd848e2af2350c3330d4118962b18624810f13a40434af1801e4d32513c439144d203e16a880e8fdb163c3f64aef84be4052449c7e511252bb61b48fd4875b01dc1d64adf80fe2b7a569c33315a52226244888894c701e4531475b86d21d6a1ebc57d07ad02de2d980b695d715ac8d642f789120bda48bc33f122d219e19f88668f63006c3d848a580f62292574c4610725206e27c881a95cf19b432383171efd2b9632e85770cb529a6146869925451f2e03d80cc87bf108c10887cb252909ce17282728057123c015946a8343089c21b81a11f660f7a3e5c19707060dfc32285f10bde17043e54a3386c6081c5194a518032035c5284a5986fe2964972866d0b1e33da4e3c05b14d2271c8b34add8cbe196c9b38a730af22a2e27a859694d3123c8b448638476016a417c343067a032a299cadd105e21244298a6910c614cc42548d3856a0b0c4bd45d18306060446985d115152b4650e8a7c94e329c45da4ac58aea15dc30b4a7f921e060c1138e8d1cfe39ec0fe84371225243e54f818303022b12179c21f12a20bcc5688ae5121e29fc1fd840119992b960fd8203196d0bce6768cdf05e61bba571c35f028d2b861728f9695bf005c00c93f495bb05ec0bf882e91d7113c4754adb8d661ad450346e788021b9a56cc5750aee183a56bc49115ab019450242578996095a569c56b02b92b460c18a9f17e608a45fa4acf8306060412c81e306b20902562ce0d044e3802561d28b102b121440a44658aea165c2658464946f124451b4ab99572334a4a8c1830302254464d4ac1862a52e24a9ca9f12a63b0a494c4f50cb522ae4948957009222aa55fc2990b052af665f894d12692aeea568646957308a465649ab830632841148cae8bf326ac2fc899c956f060c5b0822916bd240e19e9346818b240c0624ab5926225142d488d492a3324c1148c90929b25344a84ab38306329c6758229196922ee488864888ff11fc45d4ab18996165a554c1810e0a0d7429b48bb9176165a38ac18303021c522f4c219155217a2557ca130c992ab62cb84f700e201bc132928a9347060c4d14aab85120d8a553c2e1154d2aa60c0831b0a6d2a9e09c9496954b20cc47d84ef01b52486188864890ef244c49085f5124d1bbe0c0821903062fe46208a9d0dde30ca41fc645014904f609e883f10ed1ed6278864c8f5f27d44f1852d13d6156424987ae81b70b0c06d92de8f5f131c25487af0f69099e0c181811fbe079c13385b88cc7198c16193fe81770d1c281865301752a8e27e85030c990eae00183aa945f092c5174aa18b3608d489a4a9f845a08aca4b4a8d84d249c241fc13d151a20fa2e7c87101fd0bee2e788e8827b04f417d885290df0b1c32e47158e2a21bc70081bf1c812a760c08c2b188207f46354a9b886e45b254cc59b090a183a549c1b9152307ec27d4a8f936626ac2fb8930950709eca474a0183060d0c87a4903920628042d389ac920716942d489aa90df060c0c08ba315062ec241bc5a523a9020e4378903010620da2e7c8f90b9e234253fccdd19a20fe45fb45d1874206dc73b45cb8ba2172a53ec183030230c461481b716b929ee0c1818104ca009c0f149258cda07922e5c9210b962492512c4910b36121450280530c2528160c1859b090a268c3094a03889e27fe2cd84910c2527ee0c18c7718ea08a463f45558ce2060c0c08554938f122c1bf49b5890a016a4d2c7f30231268e12d823e9303) (q (ReplayFast.packedGroup 6 0x994038841926be15c431885b30cb10c961928299111a296a1bac1270b360fbc04085230b1e51aa093c59b26be000c1f780810a4615cc06685710b1e060c96585290cbd043e040859b021e049c10f8375129a277c44b861686eb043c0408127043e29bc2914127821e249c087808126a60bc422e891d132e043c31b88e306ea166c0c083eb130a049c243875d10ca16c44c8860f0bea3b5474d91bb1c351d760c0841308220864483875d1c06442470c475d8cd63a641018c348cd707f40fd8c4c824f117417889851316043c31b88e3024e25fc1c3875c8c6f043c04088970cb1117648e894713be27d432c83750b360fac335858d0b1e0e5c09389fd04ba18dc3b2839705e2117420e46378b620f34208863688bb3044506867d08ba27b2506c9f1070e26ca4fec59b0c1e27e6802896a93eb247409386871291277e08789bd81024d4a4a3c10f124f02042b685228f8b16e42f087c4923b043c45cc081112f15c42914689926624e41b689308d0b166c2408b708cd7043c260c0810a4512fe49a893b070e24c2087c12705e212fc4c6866b05e212fc4c6810f06ea166c1f683ef024e02040c18dbd1b6622e448e85e713f219f44fe949d28ba26f449f845b044e321a25fc2f1024e0dd42cd83ef0d1212fca2e8685132d12fe344837513be166c1f7812705e2060c49784bf0a1e397411482271de6116c66144bf8d120bc449784c113160dd44ef8897097e060c6e98db30986089c1148d5f190e2dcc6ec468986ea277c2cd83ed07de049c0408183021e1a2434182eb1b6622e4493949d28ba26f422d8c87044e251c2f38900924f28342f38926917307ec0fe88b925d2309a4efc1271b7a143c74b49bd89820dd42cd83ef134f19bc37b48978b360fbc040845308a220661ca87a70ded13061ba859b257202042608ab1097d13062cd808106ea0fbc82e85752572438425e842d024e0bc41b884c1131a19ae1759400898306042878ecf2126385225fc12705e2373c6088edb0a1e2632250c0811fad0dd609382f10a4e12841ba83708943149c1788dd109422c444c644a1824e37441758e9488bb0bc44ca89af070e304220ec98513b619f44eb43f58b6219621f9c0811fc60e0c2798818821f06040878e0287cb142c2888dd286eb0b44a004371915e374a0c6c59b0c2e2af2093c1811c3a376c09380170026006c0068d3d18a23b5c5e894cf1dc606347768b110a4e0dc44e7843718510dc6a678ee31dea10b41f1878f1e9a0e241c69379073212f46c483710afa21a20c6c0810b36522c20991b707da0f941e28448824f2c346288c331dfa107409391810ade4ba2093c41d1bb63bd40c68ed71d3a2ccc1788eed1622149c4c6812706ea279c24a8f6107e60fd42508eff08ba1aa477189fd097e225a250c1831cca3a742f98229127e090ca1d8ee3093f10d47cc43759dda2c4477a84bd0aea15dc2bc87a9139e27f4463849f09423fec2398c2f0f1a1dc423a8374883b13046ed8ef518663bf40c68ed7161a3144040841d0a46165c9748eed162226f433584bd0f520db494489a68cd74b044f38ee3092a1b3c7cc877b070e0dda260cef518663bf40c68ed7161a31446ed80810b1a148c9748eed162230dc4f384950cde277c7b089f524f613e427e83f307ea3b8c4d38857073e13043354c3789e613c44d389df06da3dd2426c08f019906365868c511d3a060c73281811c3a21346158efd03fa47245e886cd0e5e12e40c690fb03723bea615c423100521365868c510b3630cc77e8423185607dc022884d0bdd30ae74e8b0d18a2060c732818118563872619cb0d18a23a740c18e65030238740fe8c2ba3924ec45e88c2980ba332a586cc2b1dae30cc1bf8c291d3a060c73281811c3a47245e883c7161a3bea619c3f10d8a1b946148038985f3bb458883e09857376c61783f1030238746148003185530be0c08e1d1852376c0018c2f18571b140008f550dca09d46154c2f8102166c1fc8eed26aa0fb2615cf53038634f2614c1811d3a07ec70e4c27984e30a49888dc698530b9c1728df6984f3a6477e82eb1bad01661d38059094a3bc2612c1fb1f3d308e0b185969843513c7c090ae975b44dc1bf44ad895a3e125cfcbad17ca06e45cf4c1f89ae034a60ec48d0b2d2c8e19d86ae889311245914c1b86fe0e0c9b8917109f20f5260ccc19045a08ac7274c19994608a46584bb98be61ffc1168cb29757522467347bf8f7e034a5b3cb671756089c5dc4c1780a645ca60ac61b04521092609c5e70d3a0c5c0cd4c1198223a4ca0a8dc09823304460482eb1dc530466e782e71bd5036609280d898130ba41728eb0980b301463281fb1c7530160ff8ba3184d2ffe0c0818303cd2fee57b90e097f307f47cf4bf583fa1b1a558c4d115612fce1c190691fc50f0e1e18596881f01d48b3835b22b1102620784088e9b170c6bc83ea820f0bac8e8874d020d1336266859697db0f0c1bf4bdd8f2e1dec1f084971ea1211e93e8adc8f3b1e744234bd78c7a2e4e31c8ed68f3b1e745c981c11cd92f1631e8c509783005400c8c06976f16d493a4b9b802a10045cd4bb58c76312a5d9c01b21d12e9679c863b1de12e8e10181fd1879105631d8cc288171054205859697433aac5d082eb05ce37325d0cfcb1b7d2e761738abe973746949864b97802a4f5a5c9c1b70f39) (ReplayFast.packedGroup 6 0x115c262c59709ee13062818658877305cc06380b3098218c41788081030624bc1138a9f090a36e44de8457131a165c6db84f709fa0ee2260c0c70166043c17880810306323c64182e7125e08a46468457088e26f42cb898d09ee13f464583b99316124c4c34173818e02cc17884a1077226340b98c89191e142ca624173898205cc17883b9125e089c22e44c185e202cc25083b9095626321fac63b1b950ee6063863085a30b9c1138c8e82e702cc0c18a111e8251740a283f50aea0dbc32f4145890a02ca080c10f03064614a4b40c781660514063848507e9031e0a2810f02020b9405982f10102148c0ac898d0b2e136c27b84fd0a02140c4c58987072a124c23685f302e6031c43e8ac10c9905ce0a2810f02020b941788cc102e6245c4cb80ad0c490516087810105ca02cc17880810306166c2c685750ade15f44c5898d018e21f4168845707da090c49783b90926261c04e84bb082605121dcc18317722eaa168c2f1021e0b94059856f131a15ec2ba845d07720b442878cd92642160a1dcc0b308ba000c178810f05ca15f4a6f856f131a15d43b280d3052a160c670850d2989040608780b305e20ee425084c5131a0ba40808ec087eb02042cb846709ee14041ca43b9821e0ee417484a6877302cc0ac89bd292e0bc40408183131a0ee42cb8457048624bc1fa850f0ff23b221fac18317723afa1dcc2f109ee13f44c589870926517a0acc0810b36163c29192b881670564059882f0a4e0fd2100c183030228447a08292820318f408740b3820202cc6088159021e08041dc82e7191e10dc6f743b9990a10dc6e1420185ca0ba475c8437197502ce0598159072e15e426982008167056408080b301aa043c0408181098220bc2ed82e505d2525c75c8cbb086e10e4604889707264c5c1cc8597223244741dc8ba11512187400d8f86905f0404318c631021d17ee00d8ba0898302040ac85250202273c25fc63709550fd64e781590202043c17284aa82b3166c1f784c102b2166c1f78101021e060c2b885730ada276c45e8397139a304432f896d0c2e24d444b8bb9153e130c159827791c632ea0acc59b07de0fac08080b302b221b426083970b1a15c4608865f12da185c44b80ff04ee0fd41e681e9243909de50685fb097d05662cd83ef0102163c29141018b3604041f784c105e22614080859b07de0564497810f000615c42b98617025609dca6f41598b3604041f783eb0166060c12188b90c1e20bc244886c820302040ac8525123a15c4080882f92da197a080c159010214942b8800305e20404a6f8985021e166c4978617025609de02492c482b3000c178810129be26140598081131a09dc27b81590aee165c417892f009224fc4a683db0916260a4a6c1831832337a49fc08109ee27fc2cb482f868a268a0acc0b305e226344c280030202537c2b481830b36265c4a68333048617cc3078fab104e1c8c10080ad1e82060c508833305e202040ac80fd10fa258c1e98a7b21be051a13bc00305e20404a6f820101a609dc4b6894c84ef0bc44c2898b131a0e5c048838712fe02cc4b180b305e226144c5898d072e02441c3897f0a0212ac22e80810b3624bc11489fd0c261aa460e41018202049e58a8171067e211a080c0b31982030c060865e81670bc400181830b36049c059810113ea09dc30b893f130a537c497812b105e263474089fd1d923adc2888dc893fb0bc41138c8d19be0b44677482f810215cc29242778006060c2cd8243105e09da49fc0b313ea049c2cd893f0c2e225a4fac003198203344efc657019524fe08789f5292e24fc1748eb919761fe44ef41018166049c08780030b36053406680cb123a195c4b68617129a225c4fa810105d224fe6e18c85153e277a080d4971b961fe4080893e93eb043c0c182e505ce37bc6dd8c8f0452277e21c8934912f043c44b82e505ce37e24b6c1830b36090c5088f412966183a4a6c2f1130a166c4978617025601246468cdf19de0b4465c46258c4a25ba4a3c2d118f524ee6bb8d5d0a2235f21bac18306e9249e087892705ca0ba46be4927821e35741738d64923b020452248e385d2321244bc10f1b920ba4764488d92da24ea1bac529283502ce093859b0a4e11741008b15243633040b8833f0686185c44686370956215c4bb89e701660dd2446c45d0a4e0bc4001898d012e262c4b7892f095602cc11389fa84031174293810f05e2000c100898d29be12ac3ae87650a22143c6ca8b9d19b11d963b2850d19d2053c6cf476599c2053c6cb475d85e2149c4c684ab08ba043c3ae8d65157e323a3aec75d19162e746b1475d8a16358455f8c88895713142558dca898b28a426242018a4e043c31b820105d23ae47608d7d197614340a788c6840318dc22e8527021e060c3cd8dcb1aba370c642850b0532273c4638977009214a41004637821e0b94318c63d0f351176293810f05e2060c6da9497131a0b948c241278102166c1f7852326be15c432f81270b364d7c00183ef0102148c2b980cd072e15c42c783eb030614a432c941b0c2e01c42098b0710c90dd6178859b0c2e0dd45438935125e304421e933a86eb043c17892c51b4235ec1738227125d049e2cd935f07de02042918571024e0dd422e860f0cbe0b1c5838704890f060c74786391d0d11762cd83eb07de0204291858f024e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b415e412b806a031c05981590cbe196413b8c1705e202cc01a8159132e031c4c589850ac2011c040892f02560cc47d58825042b1e94084897f091e13fc2cb41598d5e4cdc34a4035818e02cc04080350cbe51742bd9239068e26d40a4c46b0b2d038e27e80e3022d00d601a80fd80aa02ca01ac03505e2031c4c580b3008e043c00194df0aca03f491c899706662b4c39188270c761a8a07ec2f1018e262c00194df0aca00d40598047063e0d6c1a0833d02ba24bc3918827132e262c2b28fab0bee264493492b6806b0bc4063898b0166043c0408183030202b407e829912de14a40ac82bd097e09dc164842d09421bdc0a1898d0a0622041ab833d1b5212ac22f892f012208a402e84c3042a05246338f29120e21f401a867e857b060c418833f0cb219c4156427784ee016a0acc2f1021e03f414c896f016602042cd815907de148c5378277867a25aa0acc0ad05e2043c07e829912de031c059808108921bdc338850302860cfc25f40fd88ba02cc06380fd0b360204291815907de269c2cb40fd8b3611641f7857113f229ba063c10f05e202042cd80c7125e03f42c6856d268225ac19e896f04ee0a6422e427781fa15b42c6859b01024d0422e82f101fa15dc4cb80b3008e000c2bc94df15a61c8c41387210f4a1c7c36a871d0f3215d4063892f12d60d6c2c7898504ee17d44c886330b9218d42d0833d12de1ac4199817b0ada26342ab810f052e1a8c33d89951112260c332847307b614bc4c9843f080622142d8839d12fd09de17880c7125e03f42bc896b067a25bc2bb89970006537c199856d131a16342cd80812682155c0598047021e060c7d58e81104e0a643918ad281fb0bc4063892f0166020499b899701fa165c13b89850922123c0328991159e17d447082b58b7a1c5213bc08101fa095e242859681fb0bc4063892f266e24a417880c7125e0cf412b40c7818e02cc10f92cd00b607e412b835906ae0bc400184f7012e13d44c982c309e2261ca6f817b0aea195c4cb83310d6226d4040859b0302119429183ed131a188444e852d014a21f4483829301fa021415e8a2e84af13d40c184cf055a05ae16287b4818f087c05982f10102031c42284f702d607e42bc8a670b2e0d1c12b41f98102016c4da921682d70bc4063884512de067c470810185a629ea063c2f112de0ca405980810006060406a817f056a031c065875f02d64d444cb86b1099e165c0a282570a4a067c4c688e10aba196c2558da9045208847d5882921320bd40fc860b120d031e178896f021e000c06380af05320404a6f425785e2265c10f80b30102060c0a28525131a3a0409585f7130a120c4c841458b36122c52a4101906202cc2cd845d071e2b72063c10f03061dac08780c7045218ec6be40c7821e18ec6d040b385e2000c0c180c704ae0c9490d8101012e537c13b896f015e02cc121892f13f62a7c2698d7281670bc4080832504ee02cc0408575028a111c2cb84f505a224bca2e865a85a30bc40808325010202cc2ba8145088e165c27a905d018e000c04b827712fe264c2f9865b0c0a2644127847c84ef031c17880030202025c0598081064a41744bf84ed04ae486ca6f865706ea19544cb892f13260cc42b582c304ee17cc7d591d9104509de0598081064a15d40a2859b08fe148c1f64101864a12f412b8145016610b40878081124e09dc17282d102020a6483d844484ef095c4938325097a0514059810f0102525c14c82770772225c97f84459822111455843b983020ee46d1827704ae249c0879497053202cc040832520ba12f40a28773088e304450d85fb0f990ee613b8257124e043ca4b8299064a12f40a280b3085a0ee4174814f0ee61c04758427784ee043a192c257028a031c059818308a615f422b8243090e249c192888d05a20ee46424487830602cc0a2845308ae090c2be8257018e0bc425f892f13f62a7c24384d3844e35ea168c10f05ca0b42229c003018e023c08782f108a612fc266c63d021e1e6c17282e91d8112fe001850d012d114e12b80b3018e114c040814502b2165c235837508da0bc4493892f0006025c2f981830cde19644c986050d562644156824f058a11f44bf86850c9911f623e85a323a911ae337865c88a70514059808108a62062192c1830486095c0638927112e2a7c4464257818e02cc001846b028a056405985750102133c2cb4145816612140a280b328ba095c2ba84d284af02cc0a2945d018e000c12b857d019a0dd432f425781660514a2e84d2828b031c05980810006051422e8257064a11ae58280cc864b15d4266846684af05140598081064a41742ba846704ae11aa192c2f10166031c0a28325097e143c25086370956215c4f380b109a615f4463450f8006025c26985750afa14364c580b129bd134e0408467156219643d38394897f02cc25082f1124e24bc4c6893b044e31ec639851119010c9605984a1018e0bc40018cc113ea1174192892729be24bc4c6875d09561d941138946864b02cc2508081028a403c3a9927b08ba043c1788299064a195c4b784bf12ed0c9606389f5016615ec660810f01020e5419287a713320fd6162864c85a30b4408043b9a92e02cc216810f05d2225c4938b5919750316062939a82e7120c30840c7818e043c0b983b907e905ce0b980b30102060c121945d11b6) (ReplayFast.packedGroup 6 0x50c1ab829326ca2dda00fc5750102007c561801f003a043c0238575006a0204001818303020554248855504d22a542cb865b0b42136c27b84f10c0a0b8c02a805d08ca29ac319835707b2048408c85c91fea4a4403f80dd1092210c42e8853056e19a4403884b0f3e042a06ec03501f21fec46680dd12f5056e09c87fb120a248a0aac01f021e15d404081550b2e13d427b85b90e0905562268a72803f15d4040801f018b13d412b401f821e196c13385bf003e031424886050c6a0d6c17140c7a732112a00fc10f04ce16fc0638057043e20e40408155090a0154558815b003e239444f80af0e220c1a00fc01f0db602bc45a415b8b7e060c424885d05c220cc2d48e6d074239da0aac39b108504ae28f8120821f19c452e83590aea00d404080030cb648e422d851f01770154090405780ae02ec08780c7107605540958bff02b60d6433885b905c6196a095c9310aea0204001818311ae04ac00f84f50b2e120c4a185bd0b4e2eba0adc18104ca06ba0aac183030214a432a9491025724c4001818311ae16fc55a801f175d043e02b8931008e00d407c8183003a056c02a802f1076229c27680dd125604ac19a82c70559037619580af02aa037205dc0bb0aea12f421680810fee06c456184bd085a02ec3fb81b120f6015c2ba8081018e20ec24280550b2e229c27a80af0b7e1b6a063d041018d03f6040851e818f15d404084f7110203d42cb8359089e507a05dc081017603f406380470aea00d407c818100ae24bc498815b10760154017805d09da07e44538265026613d44808945102e0b0c52e87050b4229d4591810f1291056e2ba8081102903f624280810aea165c27b84f51436056c0638ab10cb651744978931125629ac07e86050b720c1a0adc48502b6057619a82ef06ba050a063c2db018e12140adc12b030614a432b85750102165c2788047006a03e4040800300ae015403a89311292229c49c8121023200c401f92a10a3e24cc344871d07b211e429a8799080904ae0c185290caa033432b8047006a03e4001818100aa00bc09087f5058e079424294ad128a20ec4a488a70b421544161810fa542202433440cd8aea020427b904100ca165a063c0c70aea033427b84d8819b031c06680fd00ae24aa07ec05700aa20ec05788a6819b36046ba82e71b25031e04080bb889a2ac205ac48f0c5502ce47c88ff0bea23b204bc6590c0a1bda01ac035099a043a01ac0b305e202040018035012e033435480b51406165c06389910c0a016c41884cf01761972063c2f1012e020401a80cd0d5202cc05a8a030b2e285c4c384db12de24bc1948047021e000c2cd8619049e184c22d84a1131a117414c819f11c2015413294df0abe0574063871f0ce20b3436a899309ce252a05ac0b300a60bc401a80cd0c1a261407e898b0ac21aa404b865d12de17cc05980470102000ca6f832b016a057410a872081fb0bc401a80cd0c1a2614303899108ee1adc354809712de17cc05980470102000c3288993056e03f4a6f817b0ad20cac944897f25fa13ac3fe88070f421c6c36c844102b60f6428385251319033617880b3132e04ac497805305e2265c095892f012e197c4b7832d006a17cc0598047021e000c2cd94df0ad6015c7d58985104e4d7c391845d0532237204bc0350be602cc02382f10006060c04b834b044a264c0668657259a265ca6f812b0ad624bc7d5823d05a108961788653045e265a066c097006a0bc43308659019a5174302892f049e2642066c0350cc21964355809701660bc40c180cd057a0ab402d82c70c0e238412a8990819b0bc44c280350cc21964354898b09c2025c2f980b3008e020400180ad05460cbc4bf822501fa033424785010b2d089612481830b3606044978613049a23842da81e481fb014c0594097806a17cc178800303020c944cb86570ca6262c4c9827910ce20c404b82a301fa18343038985132211dc8ea85a10b4a1a3c47040fd858605fc41880ad0d6a138401a86ab0d5217cc059804705e202044978a030b2e03f44c28aa10ac20d8c17a832f12fe13e42918b73130e263422e84930956131c11290990f750cbe2b0838702121ee4264427985e20c944cb86531326195c4c584e1016600d435586a90102000c13c8143019a0cbc501895a865f00d42f982f10c1a181c4c2899114f611dc47088bf0b4a474a13cc00305e2537c19289970ca6264c35a8657131600d42f980b3008e043c15782c9058a0b1c04b84bf1296238413c832f125e18343038985132211dc41b42798aca05ec0ae871f0e361c1c3b1827909c50c9601a85f30166011c178800303061a7c095892f047a08bc4c98659259a537c2b583331f560b4641188270daa1c8c56980ad055a0b2496f8096845f00d405982f1025624bc11e85f3008e000c33886550286262c0568563045e05b4a6f833322b508be05980350d3e02042cd866f11d6165a095c69f006a17cc05982f10102166c10f83311406185c22d84630942165c4c6855d1f56208c36a866f05e200d4059845b0942263404084630b2e118400189930cb2417427b90e112fe025c6d58091073e4b82063c2f112de24bc19780350be602cc023810f000606040ae871f0e421c1c3ab822f052e067c4708a7b035e1e2404b4035806a031c059812b05a2197c2bf86ad12d6016a168c0b304ee)) (q (ReplayFast.packedGroup 6 0x1abc2cd86130102165c029811684f3000c1448af2822f022400f80350102000c08b8119063a1aec28f918104f20d4c5508aab15e509e635d801f0b360fac2f082699346184a133c57f0ae2045a124c08d0492196a12bc18129b60b34149424984920314046824f07ea196412ac5790205093e0a180c90cb10926062808d010209242cb86590206193412782c5099e050a127c9290cb109260628117011a092208bc0350006046c090831d05dd031604680350102000c08b80c50b2e093c01a80030ae20cec090424f95ca0cd409082498ada1962062c11701020d5c34e801f006a000c2c680c5049e460428f82490241093e08b8035018a02041ab84b10006052c08c8249866a285a062c4db022e03141ab835b06b2023401a8003030219341499365049201c4062803500060d5c1ac8181011a1934149936500fe045c1ad831f003e03e4023805b00ea0cf41a2823d003a1c142d087c50a66234c06f87030e121c6c403866913aa2ce44664249803e13cc124824da00e016a124c35b00e1045e1a3833f011a196a062c081006a03141a381690989031604083570d3a023401a8003018a07142cb81170492093408c8353097600a48fd424d866a2b92124c117006a000c04e8119023608be19a822e822f0d6c01a80030c9a045c04d811902362884117c56d0cb9071627e8980818b00d40408003018a165c27b84fd0c9a045c04d84c106760462062c35b06b200d4001858d01ea03dc05d864d013a046408d856d066a034a05dc0350006026c08c811b144215b4069408d8c8218fc05d80810d3a031427f8597003e1c6433683d5038a21942118029003e00d400180a724aa0234833835b05de5232062c08101761a7431f8641018a19b404580810a06165c09e8fe30b36060411784290a6e17b2117c671006a000c8de91ff240a058c26a806701a60aa41b14215a58a05f600f8183115605f413d84171a56089c68f417d830238d44878e2d1c8e38f40be8e0c827b007c01a859b2891031632080030c7e029c05d80c506a6020434e866d0116036e2cd803f007a17b2062c1810c82000c31f80a7003e19c401a8081030604f4337866d0b2e1c145ff808b02de155c04688ed106621ac47788d911ca23e423a84ed0a720c0435b806f0062200205dc0350102000c18e83110232047c02ac573152d007e242801f01b61a4c02a405796ba2f641fc8be0803f020400f8575018a015200fc0bb00aa007c01a80810b361f2c0b1810d00ae4ae454b405780aa015c05d801f006a1f2c00180cf0ca6058c452839508ce091c2418a9880af0154040905d00ae1e9a05dc0550a06020410a80ba83c7166c30883a907423c8c2e8919a8367166c30885bd11ca2a3c38a40bb80aa140c04084850b2e015e02b80bb061e036e00f80350006058c2b7811a8177007c01a800302c606cc02b4097858e099a02ac01f01b6133c04b80db003e133c05d839503c6036c2ca801f006a000c32e86f7055201543a988f1005e4b2c3e5806f06be0984177822f1fde00fc08f422f806a166c1f6810d008901562c680350102000c02a845b0a3e0896450812083c702ec2dc80db003e000c0c1818103ce039c38282c7099e033a06dc01f006a020406d816304ad036e04081e30102036c10ac57504ad06be1ad835f05dd036e00f800301a60cd41778fe5124102ee040905d090202ec8078658817700d400f808120ba1404452802b003e00d4040905d0a021f2c0b08003240213e426d80ad0302257416286590dee0b8c2f994db06c60a4c124807f014a1fcc0868aa50d7617243d782c10cce036c402885b0dae169430f401f810202ec00f905d02ba015c3d386590682050c240859709f20fd20a4c18112aa525a05dc081003e417432f865d0af61e9a00fc1490176007c04084c1035e05740f1c05704ad052605d801f006a000c2bd814906ae0d641a3833b02320a6c551857b0102095a0a4c6af029219740cfc2c902850526040850311022b5c2cb40bb803e060c0c080bb0292121413281e503c6085419d819e842b078c0ae801f0cbd07e60fd801322b9078e0c181490176060413281e5090a007c04080570b2e4c7c040848500ae165c0c181490176060413281e5003e067c1a0846a833f060c156819f0cb9052600f867110de02ee0d7815d029200d400180bb003e05240d7815d00ae020428f844908b6269a0d7c01f0102121432f846b201d067e040865f0ce6403a0a4c02f029105560ae865e8293007c0408183090a01cc1ad835f0a520bbc0a48057806a000c2b7857d0241007e01a8081000615d400f8057090a165c27a84f709e200bc556807326ca2aba087c183171e089c085c63b16dd04060c18b6b175e2f2c5f78bbd173a2e2202bc10100ad03762cd85ed0b965292066c18318da31345fb8c3f18622e7460740578aea020412b84f109ea165402b801f0aea060c0c084cb0cb611b430285b903ce1eac3824057803e15d401a80810006060c0c092290a5219540ae82c7024204640f285b909062ac4a56846d169e1aec323401f806a000c0c1818100ae087c00f85290cae19540ae80cd01ba0b1c0f18143003a012c02a805d06ae07e4090811909b613c47fa929100fe14cc3fd8a0b119a26b44f18879138503760c1801f0caa14a40668575006a02040018181090a165c27887b5058a) (ReplayFast.packedGroup 6 0x18e02580630cda036a081c01f006a166c0b3805b066e09f44b585712421036e04084ff0b2e007c38c83d480c7020402584ff0b2e04f402a867100ea007c01a80030b36060406d8719018a2194031810306ae0d6c19d8335066e419c0c686170cbe18d42b680ff0236525406382930429040e1778fe506be0c3c186864f20ce0dec0224063809619c404084ff0b2e036c062813d00aa01d400f81830b36016c02e8063066e1fbc13e81330482193c2b8925f0d7a17ba06dc66d00950156001803500aa048402586710102036c062859681b719bc02540558096020402a80810096038c33880350f96036c0a1809701022a5c02540db8102012c071801f049a020402586a70102012c071801f072e401406d40e38ada2a2a06dc35b06ae000c01a8119009619c403a801f0306166c0c0861701b645ec038812f007e0a4c1f585ef031a18cc07f817d0cda162206dc01f0b36185c1ad804b006a020406d818d199214742e740db803e166c30b835b009600d404080db07d614742cb8679258a487c07f40db803e166c30b835b063e01d401a80f90006036c65c8cef19ae337c173841d0866537c4cb8b390e46209c7d540db803e166c30b804b01fe155431a85b12595032600f81811936254464b8c95086a24d2062c01f0e3200d40b1816902ce050c42340978ae2197a025c07503060314071833f00964f6c156404b80ea191c06280e3067e00d40b180c90cb21abc15180810b2e136c00f815f015a025c03a8adb0b3613e406d82011222184c1e9801d00961c142d081090cc62154427884910be040c415410995b6007c4ea889513d626b450381038ac214fc35f40e380ea02043238ae5142e165a06dc0750c91031e0c08319007a14da062c075006a000c062811b0242297445d40c580ea2aec03a80350f96000c0c0865d02ba269204bc0750c8e025c06294ad1606196204bc035012e0314086812f018e00bc037c01f22d201ba063c035012e0314086812f00ea007c132807100b62aec01a87cb0fea1972062c0c5006a025c03a80810006060409080c70afe0d1c2cb80db02f2133c3f940db818e000c01a80c5024215fc1a386af0102165c00f8097025e04c4550836301b6197450b84f3014e0b345bb40db806a025c0978131003e031c00180c5024215fc1a386af15420d8c0408597058e0b1405384f916ed031e0018035018a048404080c70cb2196c2bc824f02d6165a063c33f0cb5031601a809702623f341774097806a02047f683ab0b2e02347f2822f0a35023601a80032919020e0c08a7080eb00d40408003011a0314044824904ce165c063811901b601d441f8fec80eb023406280810492099c2cb8003011200d4063811901b6047c357818301c6285c27c808302f214a40a1835d058e1a74017851f164e01d2041c081018a0924133859701c613e4081808d0006022401a80c70232036c08f86af003e27040af851f01061a745a791810e0a01ba041c01f0b36031412482670006022401a80c7023e020404685970d5e025c08c80db01c613e40af851f07d6179c1f880ad0c8a12741b584db0d1a060c0c0835f14221a643098ff7085618642d085bf218206c400e8083143e42348178775027e1f242e940e3811a0314040824904ce165c07184cf138219340c094a681c7023406280810492099c2cb8003011200d4063811901b6047c357801f02f22a84071835d07ea1a7432e864d0a3e095c593928b00e9038e1b183170c99036e0c184f70cba0b2406082ac818f0204062824904ce165c04680c709fa071432680e3013622da063c08d0102031412482670b2e0c7435d86af0be6136c044801f018e285c08184f909622d3c85e918101b6000c01a80810a3e048415789c1058e05e401780470212045c36d4109803e23b447d88e511e6199c08487a51009045e0178183030205bc0a4811701ae014c01e8138822f060c0c0844b0c7a2e7a063c08d0102031412482670b2e0c7435d80970d5e022400f80350006193408b84cf0cae13cc5588a7502b60d8c13c82cd20ea4a2c8c0851f024205e4029803d007e2a9c12a80c70db5095647788e506da23a2063c36b030606040b780d7173e031c25186811341056e062824904ce1abc00f803500060d845098aa10e0a4d940374117803e00d40c1859b0cba0b141568363114a095204bc249018a099c04085970d5e0224046801f006a000c2cd815b023e0c7435d80970c8a045c1b18aa104ab18a4134411789b61abc00f80810306060415782cd059e0b14982865d07e613cc945879d11da23ec41988ef11ca23d423a86b50cce05fc296855b2381025e0408003018a022401a815b023e0c7435d808d0492099c2cb86af022e007c0c181810c9a2bcc27c92c9217a0adc12a8a1724f62d3c02e80970f3a173444888e0856f05e426789c101b70d8c31480da82b7031412482670102147c04680c50492099c04085970d5e045c01a8183056e0d7418b815b02be0ab450b864c82b70adc18b835f003e166c1f585e7018a092413386af0ee600d404680810b2e045c08684db0112060c0c08179047e02b426786130cba178448b8ff71fda19342d08b03259216fc04b801d0106348c74f8e9115063812041c15b0272020c3318904856f031412482670d5e007c2cd83eb01021a742f086131346007c062824904ce))) (q (q (ReplayFast.packedGroup 6 0x18e013804b043e007c032848f0922280c2c7815901fe06c415a40278096009c031848f00ea020e025849104ca16e43388fde80eb012c24885bc80c7012c248802700960f249724027843e007c2cd808d0c26012c2458063009602042cd8075004e123c03487170e0a2aa4166835d0ce228dc04e407580c6087c00f802924fa03fc025858f02f20d5c2cd83eb0102123c034839306fe025c51b869d05e60374064402780c6012c247837f004d018e025848f0096122c00f8393043e018c04680830302060c0f380290b360fac1bf8075157249f40f181b28107012c00f89fe80c7087c025801f0306166c5c780630176184c2468489010502ee014818316da2ec45df8bf1173a2e2a041c01f072600a408081830b3606041f5837f16ce020c0878ba7172a2ea45af801b00db0e7c54d4029809612440144063953e2ada014c029009611c400f80350b3a000c0c1859b030201b4031848f09160fac04d80c520fe03fc05d80c7012e01a40f38715036601c4597886b11d223e447688ff09da05fc29e86b70ace0cc480440bb803e01b403180c501fe00d483f809b0b36012c24583eb091e0e4c0c18181146e02ec02280690d76079c38a91e100e233b4064ca7f1d8903160368029003e000c0c18243140209dc06540bb8096166c51b802900da026c00f848b07d6123c1bf80bb0e2e030e38a80c191d2234417d8a1d153902ee025859b146e026c0408183030209940f2835d0ce20b3404ec69d0c91026e0258099891e4b9204bc04b0916166c0c085e880c7012c2c786af068e018a036c04b003e166c3078613068a2894031c029006a000c4ef87ca8053012c245806d00962fb4031806d011a00a4013c01f0b360fac0258065004e01d43078613068a2b5a03ac5bd003e060c0388ab900ea274c4ce88ed0b4e254c559407580e216f400f839300de025c472889f073e012403a40978306090c00f8393012e22d42fc8049195206e40644097873e169c03a8049119501c60c182430b7a007c1c98935128624c446a85a700df33540378f2d086e3c8a037c43d08723c6a036c04b0922012c245806f00e2018c0258595003e00d4001859b07d6025c090811b14ba06bc07b812f00d9025e025858f01f901c6031804b003e00d404080030b36060483f896b0206122c030835725260464458869d00e101be031804b0b1e007c01a80810006166c309848b07d6147c037408d8922012a03ac9ab19ad018e061803502c2030432f804b0b1e2894357404b806a0204001804b01320234031807501a6039c61140758132018c025807523fe197203ac081011a012c075859700c6026401a800300ea026c04b811a81370204046804b01d6165c07480c480eb012c03a807080c702640258075006a000c164809d00c605740a18659067e47fc08c807181362432031c01f0b360274031896d0c2e012c164808d00ea00d404080030302038407380c100e20d5c1ad8335052604640a580bb01fe18d43198a15284502ee001804b018200d4038833502320b2404680e103020d5c149801f00c602744b68099072e02040738597027a06342cd86170176031c53d817c8177018c00f8099072e166c04e896d0c2e0204046804b01ce165c09e92c5031901c6040808d0096038401a80c1000602ec08c807106be019c0a5407180960b2401a80c1000602ec08c806306c604d403840bb813202740c1804b0592196400f806312da0e5c040808d01ce165c09e818d018203842cd8617030206bc51082ef061a19b40f2927101fe085204ec04b0592023401a80810006060c1a082ad01ce03042cb85710242046c0d79000811b0264025808d1102196432e8341033d023604c804b00ea02044e0809d017603c42cb80f701b60232078c09d009601d407840bb813a012c03a8081021206bc04e80991382012c001858d018a03dc06980bb200202a204ec0991382018c025808109fa4b4c2cb809d011a06bc03941098b2e03c6281864681b7026c3274099800600d4040804b09ee165c2bc856d0242297408d830f053601d426a80990c9d018e025801f006a0204001806309ee165c2bc856d00b601be13e812080c7012c00f80350102000c1cb80630a02165c0b3805b0052096c3f6806f210627043df836f017651b409780a9061a3cfc022406f806a000c07a80f114ba51b2031c04b00ea00d4040800301b601bc33885030b2e155c0468167024229ec2b8801f00b6031c02381830cbe09dc19e836f0be60ab417a8315015a018c3598109021a015445a89b312fe19f4350406f81b6012c00f80350102000c0c1865d0cb20b241a082ad08de057c83f857102320dbc2cb813501ce01ba081c33712d5036e06d810302ba1972081c0db035e01d401a89092105036e0d78a5d008e012c03a801f006a03e404085030b2e155c08181670aaa016c19b896b0c0e1fbc17785f305ea0c3432f815d015a018c3598109021a01544a788b51366239406d890a821b007c01a80f913b622f44ab88ed01b6244a084c03501f2230c4f8895f123623cc06dc17b02ae0ccc15c825121cd018e00f89d7135e27b402ac4df065d012e02a81af0302060c0258671124a012c0408a9700aa012c338801f006a0204062806300b6040c19b827d12d6181c07187cb02a9018e031802f00aa036c9ab82ee81b7018c017835b00e5) (ReplayFast.packedGroup 6 0xd9c70a8cc300361b3c7cc86ff0872111e778844581e23bca220ceff07b703c477e404d887e013431e93bb0c76006c6748e8928b23b02026c43f0c7a4e449dd80f9009a060400d863b1b3e1db41728ec0809b03e428881811b3e006c3628faf029e44841ed804c887f2f5c9dc4433802a0044697441d802a1072215c6c9043e1bf48a2805a839b00540e6438f8b860e3a214cb53224110761fc8f6b2941105e58980f4880f003c8e6440585d6505a201c5c301110fd62e1919687e70b947a743ef85ce3d3a1f6cd1f003239c21ebc3d7001600445ab43d796ea0024600432186422dd40068d068643005c19043d382f248a41ab8204879f28ac5e1800b1a5d0926124911e878b389c0068bda86df342456f836f18050f0e1e1801b001e2e621e1ce11001a2f0a083c511020d0efe39c874f168d0d3e0cc834f03350ee69d890d116490ece0cc90c703350a0621c87970fd60a0491743ab893a09d4055439d838250aa1cdc3f721ed0e5e0fe872f0e9e2c2a12bc18504ad03761d380dc870f0d64520437d85a620b21bdc0770219010e0218f9a86eb01e49b243738a9e304a1b8c4f9079d0dbe00d8bfc816b02d4a3c435389d213921a5c07928d90cce03b8a5286630b34577432f890a0f5a196c00f10210cae175873e86530fe400f4023837e0ea40114325889a43c2190c00b17310c3ea6591a322010c1e1cc9010860307ec17286c685f703c462742f981e23b8217ac36701e10bce3c1879505c10b8e75684a51d450b8621a91651f520e22168d29d22924b8a167c43503050b0e31e8bde85832b1459e42bd8a9212ea0e1c1fb03850ae60dd8c48846b08d41b142b7878e29620a5c14b26d50ad6261928e855f0fe4890429b8512298a142c2271f2e09c467941c387f2070a13ec63d1d6509e69178ef284ef0d9408b426fa30e2baa0d2c229034909b621a948284d30034133c1b70201096e241846684b311e420340fd887a08b407e4257833a06dc5cf41c38386000212ac3f909464bb2127c26f27dd09368f98ae300e5092600d937e845f08a40dd421987321dfa10ac369074e001a101d3e100263d5a0e1c1c31ea908062518c98838709d40e141e383fa14520e8c01b1d9d071621a8f9909324202062c0c505aa07b20d9cb1303d9067e33680c4831b50741b841838972472c1c1839907e21b0a0c0d18905561f948f18c1f0afa45e20bec077021105ee2858f9882df0fdc5ee416b846243fa0b0cae9159a2edc84f415da5661a2c7a7415b83aa0efa0acc0170d99055e3ed88348293052432e415586ca022440184b915ce29e48d4414ba31a48d20a4c39927510516101872b210d050e1d09234827f125440f41118452509a001c003022104f60018a0e8273000c576413380064b1a08bc003204d043e0019048821b000c7e1410980063f02003c003000d040e00d81018d9a3d6439c826c81ff07f400d83f7222216aa07ec7e30bfd03de0018365234103c600191a081d708a421a80eb0d0e1a2c300906d07c503ae21a82290f820be40fa40e9a86650fc59440dd894a374a06dc3f925d903360659257019d03261488f9b23963edc02140c7819e06c499340c58cb619745729337231229cc59690e0818719b487180c32282074c26881d101824b2457340c3a1de438c2ba83b303564a9c2df825d22ea182424188712592107c1be40c190420d8c9a38fdc81771b2ca6540b585223e6c8e5802d008502ce57e8394808712e40218382813b37b431e8dd0813729a40ee83630c5e4b8a04bc35d1f7502361dd92728113000c2cf4083893a01d60e9807481030e84848407595ce0a4c7bf4071850a493a035c0030e890196155942e80c708b439d4057873e25c2025c0031ec500d61e283c28053002c808402783f6004c95f401f803e0e2c24a849922760dca00fc77d0f021dc43c88373092e0f82001c04b0916007c046859b0006184c307834500ae2b54025400380ae012c0c1800300ca090a001c01f004e24d40468943006a166c1f5800300ae00a4025848f00d2019404b8a3707261bbc066861b00dd00d6046801f0b360fac0018057004e00a402581830f9e01a40328097146e0334121890110f624ca001c04b011a122c0018057004e012c00f81830b3624cc03580650069000e01880970b360fc42f68003003e0fac02b80270096060c247806b00ca0dfc50e8901006b090c8fb823e800700c402b80290096163c01a8081000606042e4821901ba1a7435d831106ae0464032817880af012c24880630096007c2cd861300ae2ffc12c8fdf0ce2123c2dc4057803e166c031860f0c260d140258181144a123c2458a05016a0e4c1f5837f00c2025c458807501ba01c447288e911a2015c50e88170742315a038c027030606040a480710f3a1ec453e81bb1f2e0b9c7224075806a000c35d8089023101c60c181810da6112a031c04b00c60234038848f0b7901c6031804b091e020a031c04b092206040c181e7004e012c2c7801f006a000c2cd848f09160fac1bf807102b2018404b8a3700c603fc05988771402040c08c86bb01ba2b4419040638096166c0c0818303ce009c247801f09160fac0388061012e28dc1bf80c2804f012c2c7801f0306166c0c0821f004e280c248815900c2051407f848f0916019404b837f146e018c03a81e7018101d602584910135)) (q (ReplayFast.packedGroup 6 0x361402e8b1b239e2f2212ccd571dea09ec0ac875904e5009e01382590a4b18ec69a4259802e0dec288863b093e3bca013cf3b1aae3cac77a82e504f6009c63481091e220546196805d17d502f67ce8065221e06341ff85252492427c9618295036218e40a1863d1a7a2cd45998d89002e130c0ac87a90efe02f40a88f750e5e0e5c96b82588a4b443c03283ff031a18e40a1863d1a7a18f4227c01704933e8c77f41438c7a3bb2041cf9d28bd0196032945f1f3a019626380650476427c0d88083021248c4961852506de1b34397855f25ae18ec227408380ca427c0d884c7221e092496180830aba146c366872f0d821b7c2af863b1a6a2f240a18ece8abf3c446ab8ef504f6188a2aec3650d9a0e5c283863b0ab703c4778450781e23ce2041d249052a08ec9d080830212156c28384c3017a053402d842d00be15747cc4083a4920a5484f823b0a0e130c04145078c7242b2041c0bd029a1eca032c4c7221e0194041810906f602e41b7863b033e3bca1b7c01b27a5067e21a863b1ee63b3c1fc844e8173355c77a8b8500ba31a2041c0b900ca443c263824906f6146c3608f4d0106067c31d8ef317920cb4767419f9e763c445f584352715020e12486c10dbe366c041863b1de634d45e4937b086a3bbc0b581d31f32420428284bd033e49a4a5f851481073cec6ab8ef517d610d413d83790156020c79a42b98c763b92032c0650172042429240b982be141c1558b3b23c9019688784c7017204249188065043e017415c836f0abd0ae631e82b88173443c12485070172157e31e86390aad02e6124850701720a540cf855b8c72156a05cc5070171157628285148ab72f8c6cb8f0b2046353a05cc639017218f42abceff0f0e362205ccbe31b2e353c06b84c30171092600383650491155631d8eda8aa3355c79c93c51de903660fd80d88a9f4f949d945478c7a16b229fc53d0c763bc43948bc88a7b2fac3948f388a7314cc29bcedb0c763c82299c63d284914b67678c4b0e623a5a294ceef1d9e3bc49ea8c4a8a4b18f431c8ed71b123bec8128d3c8a374f9c6c24519851a193a28ac1212002046a287c21f0bf9103e22a83b50126103a286c1bf164913aea1d92c909d5141e0af82ab15fe48dc51a4503831e38ba0e3c2ab038d13fe24e94b089ef42e48d48ae70d3913c62b7851e89d73f8c8b790b92876297a274c5470a3d139e8b3907e89cb18f470e43c188360f020e3caff019e2c4c10241b38022343a066c2ab231247940e381b30199138e10f8ae0818f0aac06391e489c31ecc0d544df8d9e1e143cb82e089b7002437644d380163e5a264cfaf0dd61e043c78fc8818b13248c482ab23ca08c406244cfa2da3ea47b944cda7e600247c744c98556067a263c495098b131431e8e3e898b18ec24a445988b214aa260c66d14d512fe21e92d0895729b40f444a189723e1224bc43d22d912560a98e148927436c3a7930c8817170c224840b07d512461cc80b2884310846b4448d8caa19bc93344898fca46bc26b82ab1371121e31e818e88db147c2a3811884cf01e4084418fa776063c133442986ce043a0c7c18f08da18ec21480c3276a03e408494351e8d12066028480885318ec1b3810f1126367c6ab800d04f610a47884481801a43ac9f5447da45e10e41159451282d11b62369444831f4eec0c7826788da18ec5f5800d04ce3a220c7c63b1c7e18ec220846d28be0424193919708fa2fac0c093b500fa12e40c7838304ea17743274391a8760e4223fd12724b511f631d847d001a18ec87583971e7111f62368bea8503129422e421d88da0134088cd991dc901361da828108da0134088810d043a08b41d3805927c6006436683bf08e5087674883a71d2d0446236810d02220e9c5c94111809a11b40c6810d00f20a047678e1500b2444c77a8e970d8a3d2c0888eef043a10b47cc83670d1603c40fa82291de50446088847288ef18e477d444d8c7234f2140c3b5050204341d3844c88eb142c76b444d88da2e4a222c1fb00265082140c46d1cba3b3c9b8846d1c2a11342368367000e016470a801b0d9e3a5c77a844504560a02226ccc3089a3a5a239c2f51de511c631e947288db0ed4220446b84e23e5a232c63b18d1117e31e945e88bb18ec31e8f1088af18f4a3f415ba64650bc32a815a805b46bc8f282ab005a490a225c0190771013622b804d1b32112a22bc63d089701341bdd4731dc901361da8441009a114c5c9404d809a0dec574839908823b3c2278b1108390dee1bd845308823bcc225837b009a3a5c9b88e5d00ba312c58894a10f2e1b449958ef4884b186c212444b86f6112c229c3a70219112e2208e9708823bcc0268453043a10b42258e5d0452471477a4453888238541bd804d1dde113472e81b916a2113e02e8c4a889b0174a25444b80ba45aa1bdc441045b2e4c7674107802a4962026c04d0882041c1bd858126e218e49c78eff045a39921bdc107088201341bd9371271e18e47328efd1d3a44cc1138b491a7908b635c8439045a1e3c375804e86f711045c98107888201341b38ecf1986041c9b88e5d1dea0dec28c8ef286f710e411691c51d2d041e77883f726e2397489080191a6a0dec6c28e97044e041c77a44418c7a0d9c9db84a5000d013621f804d1622112c0a9801b0c720d9c66586cf0f2e3d9c35c84408897) (q (ReplayFast.packedGroup 6 0x3c4479d832d17d6050c0a8809082873bd4172807d23ca06c402e8564817301e405c836f0c763b6c7678ef31dca0cb40cf8bc881733c847958f111e7602e41968bea80eb009c0628105098e01d40a180050c76374c0e886cd0e9e412c8ca81fd0b863bc20a1cdf51dea3c4400d81432795054e2e1919480eb03142638105004e01e403a836f000a18ec76786cd232a170c9d98ef080eb0314263802701f23c8477a8f111e8e3cec13d8b8518d201ac79c90d90e5e1bd403a8f35073e017429f4075804e01ec0628d9f01f23d1c03c805d00ea13fc5f5414383fa048e0358f38820b0314013810502b20c940e1812300f20e440a94123818a041401381590de603e402f81c3064e0ed405983990c762f241908eef1a6a511c9f441058286089401380c5031a0494082909f24920c0411d930b04ca055402e939c820b092474b8ef51db6093c58882eb0f261e5c38786d1020a412c5a0812303ee07f4625804508463bc2124c2490c763c8479582cf1e75092631d8f211aae3cac1368f3a844b050c0628027044a29b426382491d2e374c77a8ef31de207f482587470fb609640aa84b908fe4ed212ccd352616005c8354249849218ec7608df51e7207f49e5801309723e1463442498c763b046ab801704b1050e0628027000a01e4092814304923a5c69a80170d9a0e5c2ad4143828604940138079018a092469a8edb1dca3bcc136c01709bd092601380c500f204940a1863b1e423b046ab8f2b1dea005c36686c50d821cbc3c88f4d21b23ce417080f71e75050e092802700f203145368249028618ec6258e971de2004c36681bb0e5e087c85092a482873b046ab8ef503da30149df4125a77a031601380c50249045608a83e8818b18e40628159076a0c94a1d8b170b2e0c9c2728143090e2f4477d8e9d27023bf420f85e482b30c9422a8b1c818b03140138125874e2f5a062c5331f3a04941ff80c5004e056431e8639213e492411d80271dda09b403f8f3304ca4dd40aa8013273a0174628426d81f24c2a0acc63d0c7200146f9801702b20e5c1ed41258c7214cc06283ff004e0494237863d1dda09b421a878f1e9a4de42278f32824b063403d863d1dda37cc00b8556806f005c36286e503f6049401b421985d6412c989810483db004c00b8c0a818b18e401383a703da086401382251f0a092425c807d00ba0312124cf852916116424792c884333e7431c8027074e07b412484c7004e29b431e8ee30cd63144009906b26160aac8e582191b1109267ce8639004e131c5e2853303f6004c07c912920d6130c8428295037610b4215422584764924975845b0b8a016c08a9227119d009e086802682a7063410e805f02a60bac15c818f18961a945e441539d2e063c759405f9e56063c77a4027898e017c0a9910f031a009c29382f1098208940038599083a0924174441d80360c0484f81b124923c847608ef505ca1b1c3a581f71e72366c47e805d07e22bc45f54301a13e06c4180945f083a2ed2180cec118d23bd4009830089830bc42938091044a001c0a884c105d33a5c75982e90a22263a260c52704930bac4c7863b162105467908f3b02a23caa048c4e104923ab478c8c5b182202446a9424984921304a2f44e18492517c17584c11e32316c780809103f63e841f8880289832ed41758b410e9e1e5431d824f9de61d8477242499d8231a477a801303f64f2a0a9c10d049e443c124909f249208ec9d080272586054c02e8265104204ec1478fba82a718f40a942498a6618e412784c7221e017c0c6801b0c7a0924776446f8c7a3bfa20ec01303f60bac363424f80be443c112c2f10a4e04240038ba11b56263a0f6c63d1dad070e2818e1480bf043402f41319e7614f479a405f8262009c133910f00be070c76d8ee51c2a01747678c4b046214b41fc839f0f2e3bbc8b281d5213e3bca0e1c05f004e443c098826700ba009c9dd93b7176618ec7608f2b038631a202fc131221e009c133805f1db63b945e48ecf1c2a0e841128d9b0462043c09781ec84633b3c625852d0ef6041a112c131004e099c7678bc907420894282841d0982312a0b5c3f915e1017e02f8569221e04c4013824f021e04bc2378d9b0ab9017e013815f044a08c411d9063054a4e8402f84e11fea05ac1a59223237d08c60138225221e13c4260823109cd15a609893ba8acf01ac778424f8c763b045f58c6903f6462c12745659d821cf463445638c72387474e8c5120a63bb2098c10d0261157e17384cc8263009c133863d0262001c1b4805d0abd158631c8d888abf2e4c0a9c153003618e47ce8c5103863bb20f6c55d08dd04c6299863d004e099c1e18131172618e46c4938d17a104c60af9189246e07b4580813102320c2c18892a28983057c15592c3069613040f644e78a3e164c273446f825e203499f8096844b057c237933f0449157604b89730a3e16442a0841706e915460b3851e89e34e14278409785de0c2c04b42318ade1fb202fd39d00be13820f6d18923ca48dc11881ec8a4b121c238449f8c763bca1bdcee51622127a06bc0d723be441212cc5511be903662928d56804f043401340bd97a231440fd90b30e5e42a40618efa80cb18f469e4027804e14dc2998027817a517c88780bd00ca063429393bd004e4924961829504b20dec292851105d60bc431d80d91896) (ReplayFast.packedGroup 6 0x48c79b40cd8172117c31e80cd009e03dc9e6404f8d821bac21e822b009d033631e86cd0e9e03342d6813902173c9c0918f2a819b08ac1f7944f1e710316297863b251e2a6c5f58b4d169615641d184791f4902f631e9444804302e401080bd07860c8458c800d16c62e3425c8bc91f0a2f1c46f8b8300ee055406640bd831a008415c80b9017a00840e986cf0f0a042c0628075033e084c04082f10a4e2c44a068eed1dd60bac4c780f084273b34a048ece818b03145e3410b8d9a1d3c1b28b11281a2f1c776810b20963bac0fe80f1033d074e05e802101721b343a7806b03a607d677e86391de1074e0fe8143209604e477f41c1886e0e841cd419f9dd25024778414383fa10f411586f121d9042e36086eb0d9a1fa43a7843d0456125c20290ed097e4e24a27860100a209bc12940c5a8122f2205ec0211be1021e1d087850ef64e2c8f591c28043008400680bd010e042a05ec021001a084a043c0210172021c05e81c1028603146158230818b00340cf8437018a0b940fe93a51ed21d3c1f887950706520c25c8124833f003416140c58c7a2f9a05ec00d1471021e00d80870286104c7c2948b26ba12e4259824c810f031431c83c480430a3c05c8021031a1b343a786cf0f2e021c1f982e5274a074c1b5847103ea10dc05e94092796087c0cf8f3904b22faa0e9c6cd0e9e4e9417283f30d9e1e5c0e981f5086e02f4a0493cb043e3ce45f58f3b04b307dc59593891e69074e366874f274a0fcc31e8f071e5203dc7934087831a1b3c3cb827d017a129a010c0210319020621e938a804302e436086df0d9a1d64367877b0f0a074c1ec82590c7a09b41f982e5059e0e840408af12716207c29a843b09ba09cc13d84a90f5a1ef431d80210a261db4043427389c609ca167c1391e1d09b61b48ea30742125c06e8ebe84b31b343a783690c7a2eec12c83f30f462fa20e9c1d304da12e47c2838307e2104431e8481187a416475e426d84da507213cc6c10dd61b3c3f5843d04563d3c842860105660142136c6cd0eb218f431d826d15c2087c13c827384e643e47ac427984f6355a136c63b1d8109665dd93a517cd074e12c836901ba074a12cc21307e628e2118c63d0249074e31e8be8838318f406241438c7a050a0cfcbf125b63c5a05ec437166d02e605c8495098a02e605c80bd0fe1056e26c865c828b18ec79083a71e09048e17393fc81bb171404440c38c7614cc79040bd8c7602f405c8f20817b14cc05cc0c30572048c0618145017a056c0cf8327045a3b94a208ef1043a2f2477a83c321d6448436086c50e9e0fc437587910a1202e46c28b2906563bcc0c680dd08f9067e31c81450186048c05e815b064e08b477694411dfa0e9c10e83c306ce03c428483bb03a619b4a348eff2282134467e92b307a6063428290fc82b702f409180c302b6158ca258ee482b7030c05e814502b60c9c0cf415b8c720c9c76b40bd828a048c061815b017a2f240e083271d9e00343b98ef31dea0c0c7a78ef105d6207420c83bb0e9907063b98ef3088a312a05ec123018605140ad863907b20d9c5e8800d017a3b5c1819485011102f604989f3017a34f20a2c12301860b3c0a28231043a09b47778bc904b23b3c1d4800d03821b8212cc21d179200340e093811de247ec1cc86e08463024c31c8ecf00960fd402c414582460b3c061814506d6096410e86391dde3b9411883a9179109660618123059e05143b9826d1dde312c77982590acd09b631c82ce828b09b410e8b190c723bbc7728c4b179207040fd92d7028a1b1c3978ef10d161e5417a827884db1dcc31c8eef1d9e3bcc136822b1de230841da8bc8859f048c0618ef51df60b3c62882e11dae0b8c10e8bd1075207041d3801b1eb24dcc7c38275093a128c06a80a71a790b8e10a8ef485c30d9c77a8093043a2f441708eff270203dc77e42e183820034776822b19fa30840c68efd021e04248fd8d3d060e42da167cefb05c21dcc1678eff1dae09640358efc85c307ec009821d0a2e2f42167cefb0ee63bfc115826d1dfa0ed46108bd08573332c31c8cc2824737c4061c63b018618f467440c38a4a117c061863b0ee618f479d40c38572056c061863b0c7a2fac2a78122818718ec15c863d01863c4215cc2b9094a012a15cc63b057218f41da8f10857308ac31e8f3517d609b46108f38851f18f49c8426d86ce100a12cc40104561092127d1bd09fa298a122c62f0489092666183a7197908ee1f888b0844b0a3c8fe42198802514a109c63d1721082e2848488828b0e5c5fa83fb0f2a051434183e083f33bfc62782eb03f107460af8118833f3c1c0c78ece82a30c9427540c5803603120a1c013001a2d6a092c017001a2de2082c2f30e9d03160068bd4817307dc1058213104241aa048d2150f2a4eca03ac6cd072d009e03a8385020a0314013809105c63a5a048c027018a041403a8b1f01220e3c10e805f01723b3c77281d11792414c62587e51b0a43ac891874f22421c341f880dd1622086206ec1d10d821b7c76780dd27c601e45a9839d04ea023477740b9831e1294783409180b24ee203ac0c528be01d40138105018a049400280910c763b3c0e886cd2766156a048c0051e22006c36693b30a0d01d6062945f018a131c082802700ea02e40c680910aaa127c31d81d106f5024605c8f211e56))))) (q (q (q (ReplayFast.packedGroup 6 0x3e6c31c863d0a6608c40ef8efb073e007c1fc83f718a208440f442318c7a18e4148819d04162f4494a83a106523142116c083001a10fc09c8215170e16b2109d3c91ddd082e14894791f3651f41a8880f260d02de2e086ab20b618442418263016e1922101c12f293220320e9c2eb0a223e820e6c50b039907469b78fba836710d41df80230f061e541fc838d07c6126462540238eaa0efa007c00f004505f60cc81b30335005600a800f16b505561038196826701dc16982a30e260df2098d32d267904467c586d1168d033631c930f0c7a07a49c7853300c63bea043c4710221017e58b9429223a165a006c1d30106003404384c7001a0334098815501ee017c615804f02fa18ec7798133022105f677a93ed18d1017e61591cb10060e641f8805f276a18ec0dc8c4b184a330a02fc05f1e563c848da8ce8826703ac76d4131898e00340aa813118564c3c31c863d18a22a4c77d413181ee0032027d43b162e0c942cb400d83a2020c0878155001a131c0fe804f276a12e48e58803027206e47c2839907e2175c1018c66809f131c006815503fa18f431c91cb100604e477d8eff07320fc40dc85d6801b020c0aa800d098e013c087c1e91749013e1b281fd009e200c1f881310c763b94087818d07ca4d8a098d3b506ca3bd40be851b021e0a640c682e516c1013e1b291cb10060e641f885330c7a18e4088817d1b12043c9b58737115d0036041800d0ee604cc4f984c70942472ca6783990416013c12b81311f3e1052105c19d0c7a29240f4938f0da62fe2006c00d010507e63e8926e83d318e431e8efc801b27cc26381e903f207f410e825700be10a40c682eb0d8e18ec0068a4883f33c9c0b78ef083d308744f984c70c7218f45248efd27023bea0eac2f3077d074e25c8f9b10060a444e441d1833a02d40e881d2833f0a540df83a5149e4352099c455076a024c09989c70af21cd2099c365021e04cc0cf41d39f3651e4021825f1389074625c91cb28f2200c14885b706e6192a0e0d0d121ad06ce0fb8742833f02fc207418f80121b820c1c07b03a105ee2c98420805b00b41054179817e2c720b7c185031d00b63f2802c80870a44021415d80ee410a026c3d90099009e013802082a7150c291814380f2048e025851e81d32fec1ca40cd883e12d41c140b98ae605e2010c021092a00842624091836630b2010c02105720a3c010c0210036024411680910042005c05c80cd086e060c06240cd8122008400b8013012a04442098803018b113469a40958612312a048c021003611740488021002e02e431e863b1e5610dc06240918042006c22e8021002e0244209863d0c76200c6ab40918042004c01ac63d08c9008601082b9051e008604a80210122170409180b9006a03a476786cf019a1e143bd8eef073e4c0c1c48a9b07e210b41f58ee481d302540108123012202e401a813901d2033431c811100da3bea074c6cf0f2e3b3421b847507c50336367877b0b820754a1792310c4e50cc98280e9067a0e641659107266a08ea04ac123017202540488035004203341c28cbf028645b40ea942f24620e6419e82450b79033676680cd1d9d050e8b6839f1dce3bbc0e28ef88247025405c8021024618f431d8f2b15360e641cf849b1e69048e01a845c812b01ac048c0350172025409181431d9e3bc474b8ee5086e02420a1c095017200d409181430d9a1b3c397874f02a63ba40abc4371f321264947415382de429474a4143812a02e401a81231d9a3b4c21b81428247048c7678ef106063a5a091c215045903360e28ed4812b02e401a8021012a18f436686cf0f2e03340918eb328263c9a04ac63b0c7a1b3404a945f27663ce204ac74f0e5e0da47868ea3274a43646ef80951a81048e54d878b07320e7c1fb849b1e61033678683971d45025603c9486806b033415c80cd017200d407b81e902220e1465f84ce806b033405c8035027205ea01ac153019a008405c8385006a32fc01a80950d9e1e143cb8fc9024500d604a827702ae3e14a4584b3073200d49b6852a82af057431c930f275a36220a9c0b902ae03340a9817b8d9e1e143cb8fc90221054e1b2815282af033405c8157031a0444588940c82af04e405c80cd02ad05767778ef11d2e013c779843d04fd055e0ab841306fe0e6424b810a82af1b343a7818d1be219ac87681f882473b9c7748eeb16123a52066c28f0172033436787970f0a3f22066c0cd051d021e208880280eb45b421e93cc809f2e8c6028ebc8043013c01080750786099c1904075809e003405e404f809e0ae405c808700ea013c5aa8a4880eb02e4043843700ea013c767817b1dad021e043804f00d60442043c0750172013c04384370246055c96d8ed282af10dc0e08ecf02873a440fe93dd210a35fa091cbc3179a015c1fb8bcb0f161e343b8815682174c3c77940758172013c085807506ca1e8c0918ef31d2e057477a40758172042c02781431de201d474b4143886e18e47ce90851dfa4d646c44123838a4c3a085c04f010e17242c3806b290a18e47724087809e02e404381390221021e0438f9d261e18e40a18efc810f3bc477981431d2d013e14780b90042021c02740c58306355a043c63d086e03e47b980c51f31013e22f80b9019a18f4367804f010e01aca3940878216048c2e2863b08ba021c5f541239e76) (ReplayFast.packedGroup 6 0x4bda055d1310c7a10fc1ef83c10cda51f427b8275051a127496480ab14662b94154851a816f0ee41474051800202f4005863d033e4ed2000c7f10046014400081a1010602dc0b641a180020144011808300321b3c3668797077e068497b82110362177c10f8b2b0215068600c86cf0ef606841d090b103e906865e68f5d1791000602880230002020c02e816d803204ca000c051004600640ce800101a34a5497b82652271000600086dd0d9e1dec06883a1001e42c477b40d1979a08845e5405180a2034421f40b7a5ce084405b40d180460344020c7cf00824b9a068c13101a2020c099c3b90571034609886cd0e721b3c3cb83c106ca44c400a84cf085a04cc056811702121a6c1f083f106fe0e0c1cc92d32592207c0b684bd00b63d6c068413387be29240d08639026636220d0c3df1b0a04ce27b83ab28f904c60058a4880a3014421f40f7886e0752028c02300a203dc36787850f2e3f2402e82b881ef29240cf825880a3008c0058a4900a20f7c31c808303d23bec07b818d00ba332c06d93310f2e1b440e081a081ef0f7c0f4863906ca045c6c484c301ee036ca1640f780ba3d9466540519d2e3bbc02883df1de2036c02e8cc281b7288c12b405187be3bc477a8e9700a20634178852707ca0bac0e98ac703ee106c1b981d71fee2b2a028c365022e146c02e9393086e132451182271eca014439c87408047008c0da802301ee030c6238ecb1dc63b6c25181cc8047021c01c81310346005401184a3026606cc06d8c4e8047068c00a80f7041604c410983f91d2e008c2d64213986a47346274131834604c425180db012904c609881a283ab068486890f28263312c1fc803b0262084a0d1c43f01ef03dc133836500723ba474a8c49002247340788eea81ef00e413380f703aa00540d18e9306ca473417c41d580723b7a07bc26d04de075400884df01ee4c3a0eac03906ca075461a426f84da099c0f4426d80723b6c133826d00220d9426f844684db0d9461a8c47189a07560ea82fa83b7076c89742678072099c31c8c5104da020c776825587f60952136c01118a1099e01c8e9718963b9400883fb0d8a1b94895404d9db601345e441a387ae004410e8c4680e30dac03881a284c70164086425f8566515212cc4771ddd095e3a787d7219e435a0cfc1bf0d9e463c3c287d9033d09560ff80010dc641da129c6cf0ef6259c88393831e3d08f600a8a2d239902de02e80b68013002411e8b78849b066c0cc834f05aa51c2122c36924b908f6004801116b508ee1d98315046b494c92a838284630cdc10a406fa11601ba116c211181901be1c5838d00de0e7c86a8b6501362f4a10ac363040e075a105c4331802006462241a39d96085476d4039807600e4041863d002a068c1da822c834708743b9863b0c7a16b4a3a82851b3a1cd46744039810618ec31e81a30071080663480111aad00e6100863b0c7a00e40d1c1a3002231a20d1c0151aad00e631d863d18d2082c1b2863b0c7a3cac0d180f10d8a3ce43728038841718f400a820b045a080609c8200841718f400a820b045b2f046a0801118a9082e105803a84430fdc83c420b8c7a18ec06186cf08ba1dec634820102623cac79a839f020d02de0ef80b683f3077c16892e68263077c973866d248a18b4982821a807700ec52480bd0077020c01d801507ae04c421f8365012a1b3c00086cd0f2e1f84371874f077e03a431c930f027203c47768efd007307fc1fd803881d33bd4779813901e2021c0fc8ef0807703a401d80150c7a002431d8ec10c7a0ee49c98159009d00ee01d845e8013002c0048c0683a306fc1d2830e807703a431d801500760744100c63b0c7a05ac79d41d18016002460541a39e423cec0ea8f2a80770d9406e83650c7618f463480090d9a1ce400086e30d9e1f843cb85f30c7618f47908f2b18d22d2c6ab80f100763ce2074c13108b900ee0ff84cd092609c416f82dd0442423c01d404f86ce204c193804f287612cc0de80e90706171c89b837308c2425c3238519255a19440d141bd883e0bf20d1c615047a08d201dc03b052e06f40d1403b87f6202c01d842f0ed21764359915f253d069605e8a48826304c400a8a2b034a14e4041809503a2021c3b9806b041618e40f482011a79082e2d68ef104521b9a0e8c3f9002a28ac89041a5945618f431d80c3010631a41429393055e021c3b987350b5a51d46ce417d90fe0af20b5c6cd0e7208a423581a48267348461a82551d2904c600a8083026204cc6258bc902fa05ac772417d874204e477982291736159a099c131017a18ec634939715e210b41f883f90802021c8bf8f38826328ac31c863d1a7a2f4462884a3074204c205bc197248a419204dc43708723c0a04cc1d12991007e1a4812102321ab42744015801a10fc041801f06ce02242298015043a01ac038c059009500561488f9b03ee003421f819d04164a542e0801526ee16b200fc291010605f4a3c8f9b001a10fc1168087003e4e4c04c81df00e22d2410f82290b5a02dc02e809b0a6d02de05b820881374ed421f839f0362510c32486610b5e1f5c3bc810708ca14a204cc29102fa003421f801f272651e40d88f9b03ee06741059295002a026428d92131db6292462583a10dd10266148929528f23e6c099834f01364a8c79282a90bc6026452b401fa8f2)) (q (ReplayFast.packedGroup 6 0x1ac39a8ef307263bc42658229073207f45cd86f91f26312c0c680392769003e77a801b001e01fc08693e300b21be4239400f870a3b94026801b06d61b042c286df04ea003c04693b480730edca2b4023887e004401192190072003400a80010642018c5a18a48807300440a8802380220ed401c801480231fc400880150082008c00d805100c62c9436081b900e1014602881fd00d607d2011c0150022008c00d808700c6089c01bc43702ae3e5c7cc868b1de9008e00a80110036008c020805103fa07d400d836b01e200dc02e8001033a29241e881e7050606dc4734041802a0104008407184b20da406e80fd0215018e9c793928083010404a8369037608a406e810a8083021c04a83f903f6110c8c1810b04b203fc33681f5169e40ac98240378d9e1e1431392e525c60e640d88389279e177a008c43f0fe200dc1138001098e018c09c8041003a06ec04a8603002207d2031c0370002131c043843714461ce43a78062806f00dc15c4011801a00040fe8bf92762062c00b8071012200448f38b7c812318e415b812480e307f45fc872d0372005c05b4063899e3f9c0c490d6809f0f1c94e4037802a00dc21f8139009e08bc085404f8126010201bc43f00e250940068071002a013c04880ab0066003400286391a7a03c401b81e900c60252028c05d00a102ae00b844c812301c400a804f012200cc0068005010e18e40788d3d03d207f48e48a4904aa024e02e80948123005c75d4071802a013c76d8ecf1dca00140068d35002e1b3436287910fbe1d3c26f8ef301d203c46258ef100c701740fe8051a3922922027c109087d0106020810b149208a488581fd0072180c0f440419de62f240db8a912996312c39986030e4e513201cca49168a0252011c0230067021c0e2810a80473b9477980eb1de9005600084c6802307b40484001810600e40198023002200043ad8139002a07e451591cd0a8d00e601980010272008c008875b002a07e451581308067000409c802300221d6c05580390066010422e4033800204e401180110eb602aca3e819300a200e41ab80150066117201cc011004600043ad813903f202ac01c81b10022000400a8041079e2c9465e40418056522a01cc0010272008c008875b015651f40c98051036207e41ab801500663b541e780ba8067104c7c284ad078212cc0228449259214aca5e4023800200443ad803300460ed40258059087d008e00a8039016e00e4088802280730344041804f0046000409c80410a8e0004008948b07320004008875b0c7a18ec061828f00c63ce2011c033000204e4008875b00463a647498e9b007232ac0318399073e522c74840238002004409c875b009e024c099802300e20e7c0664133800204e4049801129160e64066c00100221d6c06693930a6e018c7784093800204e40854023800200443ad819d197a3b2c55c8ed31daa10f4011404f806600e602e80108067000400a8033009e00e405b8015018a00540008011012634845ba8c6f079e1432027c0150066013c05bcd591a6d013e00081390066044400080110eb6005469c8d211a7634c40e88b74806700040198039009e020c000801101260102027c0831492002c099403988aa056439a8393099650f2019c083009e002c01c80b70065013e05e8032807300040088039027200cc22e808300020da431d8007074e08f479d40338066000409c80110eb606741268287009e07ac0cb81f71492067c23d816c833f000409c8033149200440ce875b049a0a1c02781eb032e07dca45839902db03340b681bf1ddd05b600080110eb6020c0668f9f1985013e008835b04ca055201dceef1dba013c5e540338022000409c8039006600ec041404fa046361a01dc00106d2001c1d3823d1de500e6a4584ad00c20f52019c00100221d6c7698bc31d963a4476a81d11da10046000806b0066000409c803b03f2004400a80391a4234e46008d37009e34ea019c001027200ec0fc8015002200e46908d39180234bc69d8d3703fe13ec11d82290c3606c42128197248a47341f88fff00662eb45404011807200420a4cdd3074e3732027c40118290046041804f012a0044098d1cd0215013e09c8001809e0004088c015018b18f431d8d56809f000400a80c48003021c09881110002013c1ef8440809f013c0888051002a04c41ef8001043a0f3c0a48453087d05261c28ecf009a3a5c1dc840719863bcc23091f8826300040988263087d04c60008327009d03460a48258809f013c000821d033a0344088404f809e04c40a4c63d276904c60278001043a02f400590c5037e1f648c78295026246bc26b8148826306fc9099410809f000410e804f2042478c8d78131085a0e64524816d270e06320b6ceef037e1b82027c001043a04c4524816d0c723bec31c94611dae0004041804f0772332a0b6c6c10dbe1b3c3bd8eef1de236140df913d246a124476741118002087401d40f78ac2361206dc1db040e2b2410a40018002021a055c2d1032d0146898820702aa066c0ec8b7a804704449be40018046030c00040238106008c0558001008310fc225828e804702ac02880010046010404183df0c7a18ec9da828f1e72089c06d80f68157008c02e80518046000402880bd0106002c31d90c50d9a1dec1df80ab07424e5c858842d0c7a16b479c91f903ba) (ReplayFast.packedGroup 6 0xac2cc801d0116184c35580a3008e0d941b480cd0c4e07842d98363007a164421380d301f6055409a8a3f03710556a38804481f74af491f40d3800a04ec8fe876f008900f601586ab00ce03340f08599003a022c30985b30262034c01e82ac81a700ac3558067019a07843548599003a022c30985b30cba2cf401ec1b500790336033802b0b32007404586130d521aac05180470262001454a82c705aa19740668b3d0196068c66040cd85aa0b1c50b92868117028c023808a814706cc098805d0f6d022e0988345031100f60df81c4803b0174066801d06d2028c0c6803d005606cc098800506ca0d9c2cc875302e205542c5858f244e15bc2bd889b01a621a430882a90976019c1b18ae70cb20da4045864f05e236d4560898f119203ec447415586ce0da40aa417186ce0da426a8155890a119a066c01d06d2028c0c6803d005606cc09883670b321d2402e87b70ea6053c0a582c10199052e09383670b320da415683410c22120c233856f01bf36d446440cd86d2197c2938db50d5605c200ec0a3031a06cc0988359003a01741b480a58a4e0da40e8401d86b2028c1ae82ed007a06cc0988369003a02b407282a3033e149c6da89f71282263c4bc885909de0c8c14e40a3807a00ac1b3859906d201a4033805d065e119c562856f0af6028c0cf86588147001428a865e81430d9c1b480a10ade01a481d403d80ba04c4197803d085a06240d981310f6e131c10f836506ce0da419e833706660d2c3a4818d1ee2055400d8e6911be399a01ec365026206cc34b802b000a0d9c1b4806900ce017411f8467066e15bc01e8121031900f6304821f085a04c4002859908c62b643db941b1ee20732015c36706d200ac02e8246805706cc098802b06ca1a5c1b3836900ba1edc121808f02a224dc01f8157013500ae0d98131005603843a4805d007902860029492807b0d9c1b484c70f6e091c121803d0036023c0a88937007e0ad404dc4691cf500fe60c8e7e805706cc098836706d200740bb806700ba1edc015802f036207942d0803f011f023c73984391cf5023e21e84371cfd00fe263803d0036090c1b38369048e1edc03f800502a2267c428893702fe13b401f83f108f20db44e5808f14c6028c8fe8959031a28fc1b182bb122a0c7c06f870b05fe092c384940916420d52047c07f00620284022935b0c8a17240dd403f800a26dc01f84af014500f6121836706d2091c3db83651cd22ae404d893680570d9c1b4805d048e06cc09887b7098e019c034808f02ee01fc0028365006200741cc802b079a168401e80cd07e200fc05180a504ea12742a484270b920894321864506c616ec18f8619029606448168251037649940e98861141222640bf82bf0d6a0c143b341d384861c9443a863d0ffd06ee443872513b106460ea87b682970d9c1b482470f6e131c1b289150296407404d403d83ee00f405180a504ea12740c840cd86ce01741b48247036604c43db91bf031a149c1788db5131e2744066926482b30da40ac408f8b1a16440d98131000a0d941b3859906d2019c02e87b703a613e427983cb00560dd40528521037649c40c6808f147e00fc3a485ed029e008c46484991189074e098805d036612c40e941d59cd22ae4738809b20dd074e121858d0b2200141b2836906ea0294290803f1b6a25044df89e113520db455c4177851205dc0028af282ef01740cf800502ee00bc16682c700d2028c053854d15ca165a0bbc359036604c4002836903a6078416682c725064a1453181770a42063406581d083a706cc09884c7000a0da414d8289014628fc0acc5271b6a05620e8cdb502e106460c88e671c961d4473841718f6e1d240b89318839b034c3a441b380ba06ca0e2d4dd29ad07061b2836727be25d20dfc365283212ec2a4854b008a4af432441bb81c200141b2836712fa00bc2c684f309f20dd442641b38366020a0dcc36506d24a8c9398a190d320c749fb41b5836a2aac0708005044906d6070800523fa0d8c151819f05b106ce00784c706ca018c21f801b0509068e1b08365059a4a1c53186490a964da20d0c961115a02c4420419f86ca0d9c16a82d70cee19d44ba418b800a0da409a811902360c3402285431146147a0c3c1310486061c0c4c067047d061e0028367067a1aac1a189030cbe048427a92d482db003c6f8415992ca23dc0c3891e82ab39ac73a82b11cf905461b38369048e1ffc49b414b9bfe407473441339a22393472590251ca504c69b88026824b1dcc10e4111916652b45f9410382d20472048cfbf041202440cb40eba66603ac5b240fd83fa4f2c00840eb87420e9466740e9874a052a06ec1990336083c5c040cd85ca395205dc2a50176024492240bb84660a941b1829f054a2e040d64021a586008205bc2c5298102ae11c913f1479024e8618b7f02a901b672f8e5b1cb201b464e409197020824145408da52e2dea038d0c30412065c0cd828d1701015e0dc8b0f0c7a18ec08180519aae0034788404d9ffa27940cb40418c7a003a01cc63b001d008e73e8e751d0a39ac74180571949003e007802308a60042007c0150046006c008800f198600e4772877300d63bc45fc81e3036e4ed41ee8bc88073004400a8023001e330c1138ef5070a01340db8bf91fb63bc4343868b144e11ca007cef5003650ec007877308aa))) (q (q (ReplayFast.packedGroup 6 0x7c2c885930a82150c8de8387006e008c097807923e241fc8f94037825e007400f806d03ee10b401b816506960b6c04383e30f2e1b440f98082806f164c93c91f3024a119a00fc06d003a0d5c042401d825e01e401f801d1fe2007a015c02323e5007601f812f00f200740248163006e0c34015880d26c2048a01bc069051201240978363075a00dc0b1840d00f2022c2cb85430405022e2c9808580f20212034c04902c6007401f812f00f246f49b08068810b147c10140499fe20d2a01fc07900920c4c01f815f016e45da01fc12f00f200fc0118097069500fe03c812f010a164425b803e810b059c024831300f201a60918202809301e4011805d025e46f412784b700d23eec1b0835d042e0bbc1a5804902ce102a034c12f1fe2060a02ec12f00f201a4011805d101a046c0b2815f012d01767cd805d0ae60d2c2b6807900d2008c097820d05de0d6452190831f7901760a1854100b901b603c804a80d301a45988f9a80d301e48df8037041a080c01780730b26163c28f813d025e01e4148947914c60b4c7dd40678836154a02ec29123790126406834b0a821542022c48b237d00fe01191f0806f09848df402f80f2008a015c13b00ee05749a180a8803b007408b4023803a001a00fc11f0172046200ec01d03b601740338131003a00040158749000a0d9c1b487b7003e00dc1a2834312060cf40c3865f14e64d9c27a80e3167a01242ba898f11922744608814f086e027200fc01d000204c43db8067000a0d9c1b480230d561ab41a3833b0682091c047803d003e36d44e840238262007400083690f6e0d9c017801d0046000409887b700ce00ac3a48599000a0d9c1b486170c22120c2338ac5244e15bc32f80a1066a052c024814f1b76263c6d882e71b65008e00e800102621edc033802b0e920d9c1b48023007e01a43558247008901a63db83670b320da4034824702e6119a034c3670b320da430b8045811e24da01fc00506ce0da42c686ad01e620f401f8045067e22a4058893d25aa01244a0404586ce211c1a4403f86720cd445480af1259008e1b4836706ca04c400e80010b3200ac3a487b700da019c1158023066a0cec32d865f09ea1364562808f02a200fc04d83ed0569008e00e800102621edc1b4836706ca00ac3a4806d0446019c1ab8031011601a4011858d0d5a03cc0228169024d01162c580010f6e0da41b3836500da08ac0028045028e02142828048810b00043db83690a4e23244478859029e021467a40458f6e00141b3859906d204842b786170149008e00e8131000200ac3a4806706d20d9c1ab8023008a028c0a392d90b224d9c0798db510b2232405889e8814700141b48137025501161b390b5108d008e00e8001005604c41b280310e92019c3db836906ce16640368223011608ac011864d0c8e028c539936720ae119c94581df0662011417b8613014b023c987815080470004337866d045a008a045c31f000a0d941b4914b0116028c33794190976162c2a0854910e6049c3218db50342223c42c812d137d028e460865c81170d941b38f5e80d30da41b28131003a0004015874900ce26240348211011639ac73e8d19229a3a12045c7b706d20d9c1b2806d045616640458e671572130c35586170c2227743a9857509064d9c2cb408b86ce0da40458e731cf244cc68b408b8f6e0d941b3859906d2130c4ee8a7326ce109c4dd808b1cfe1aac30b8ac508cd022e0ab83f700323472036ce511c9a393c7258d1100320ad2034c00102620d941b392e7123207bc0998e5080cf036c00e4049824236d2015c05d003a0004098836706d21edc0248247048600aa024c01d0092036c1b3859906d20aa4355865f0c2e1844562825a809300740988599000a284410a835b068a0d0c48182a90cbe05c4307866d00d22cec97b8ff6807b00141b485270a3e04dc08c4037803a04c45088230805f091c015c02b011e18f40a8402b86ce0da47248e5b1cb210dc731822b126d008e011863d1cae344c00c806c803b04c41b28599036600ac00e80a3008e00bc30b860f043e284412e823f28360d641a183370cbe00f419984d50d2e0a4c0028369006e11b4293403786d200141b381211b6a263c1358c111c9200dc72d403d803a00bc09880a3008e166401586170c1e0974a0d865f047e0d0c494833703660d9c1b48749030e4b540c6814f01bd00be0518047005606cc09886ab0d52019c01780a506c60124156803c809300ac35580670d5200bc052836300d2022c0518047003a06cc098800506d2038407385970282032c066811f198236d44e8894100922322066c141061a0c2c18881290089032e2a194c70a8a03ec327403da4fa062c01e40a586ce0394076819f0592056a017c02b0d521aac0518047036604c40028369019a0d74177802f054649f401e846d024100f61b480a5031900be01586ab019a0d74177819f007a00bc0338599003a022c30986a90146011c00283670cba2cb494481c10196189c6608217026e047c2a18044819b019c01586ab000a0d8c112802b0d56019c1b1803d005e01a4354836506ce033407d881b15ce2194a6e40cd80561aac0338363007a00bc0348599003a022c30986a90146011c26381b3026203340698045266a0c6c9518ff681a70d941b482f71036193a066c135147e056201ec06700d2) (ReplayFast.packedGroup 6 0x5e001811e802b02ec0104011806a0252007c359007d00361d08a50801704fc1bb400588ae3992001c0030c7a0012001c16d00060344023800c800700141d3843f0016000c00880ad004e4dc43ee81b10396013403e80f9000a18e40088a4901d237ca001c0050016000ca12400b8016003673286390009002e002800f1f3900267a687c7149e0e2a002c009000a115c00a4005802a002c03c863b1bea005c005800d2772006c00a84a5010618ec00880050baa03f4283801e802f00042628015801200ba005c037002a03140028011001600dc14c8041002e00649d393af06d606c40db80d10c7602f4044929d25c60f2c1e4927300863ce497990a3010e03fc76040438c76004400280f10b5a51d476040418016131201bc0092901002e00480012901002601b800b004e45c40ce8011015a01047778f1f0012010c6a840418092009c02081b10fb9010601b8027002202b40218040809b02d40644041804e4dc400880ad00fa03e4020804d00aa0ff469a405580520042026c037004e06745e4800916f1010601b8027033a0e641d28fe3009a2f24004804116f1013600880ad206e027c8d54041a39600de013917101a210fc024839f004e4dc4525804122e24d3c3678435087a1dec043806300d600dc29480350c764f5c79c4049801614e2020c43f0016009c8b893711496010476d8eef179211ec77981391dca2bd454d8c4b006e0922020c43f0016051401393711496067431d8beb00823cec1d281391e562bd454d8035006e33a2005c00b004e4dc4001804922e23b3c7778a4b07521f740d886e080170a04001c0270fba07240e580b3075e01cc9b89171002202b400288130086000c03e800b00aa171c02f942902c20f9c0bd838107a608ec3ea804d023901265e484a517a9002e00880ad008602cc1d783b100e606f4038859707be0d5c99f823502050026002804928fe00249b880590016087c7ee82a701ba171c4094059a6e201647ee821f0017017400580870c76137c79d405d97d22fac5ef8bbb020a500a02cc057032e0724146882080af064c0d687d303550026024947f01060e1403384ab00da45c400480411e62318c2af8be480130e1403384ab00da02f403f838500ce004405684ab00da00241d2807500d2018a024c049052a51fc03f823326e2430c7ee821f0472024c1b18009051a066c027c1f70d9a1d3c0f880828093012409c9472809351fc9b880490c760102024c0110c762fac00583a506f2035c54d842d029a218c03140419d1245c479a4019830a009c00c802f802a397200cc185004e115c21f801105324ebc0db81b1274e034402780bc8023010402e807701b200bc00084c7002201040178015801e3a5a008c02f00220104002863b01e20124760401180ba01ec0c68015087e010402e807701b201640178041002200bc00084c7008218ec00c827b1e724f0c04140498082005c0b585ac802b012400a802e809300bc02080490022015c02e8077018a005c13d85850c7601045f583c7077a040202bc0650082017403b808500ae3542042cb0f01a1019602080490023004474b40498082017403d802f00020ed48f1842d009206340e1808702de01949f8853b179101960b78b371de9012602e8af70092478a017c041005e5202020c083005e01043bb402f80ba01ec0c0802f0a7100ce1528092805f017403d818d010a019402e802f070a00cc03384ab004e45c403b80d10c7618e409c918923ca3bcc348804d22a2186c11d808305d62a12042c065005e00cc255863b03e9019602e802f006612ac1c28067010a01dc0328bc5010607a49d58492810b0e1403384ab00ee01ec6fa8ef51e7231a410086fb1d8100ce041805d00f6063402e80270116021477a8f331dda4dc45e8800b281200cc9618062810b022c02e82eb026218e49f88bc9010a4622045c05d0c760b9401380770c7a355c8c49371043e134c5f54085843e134a017c05d004e01dc042863d005e36348c49371043e3a8c5168ae0805f021402e808b004e01dc06291e526e206c401780bc8117021425280c2810b017421f83a727e2006403d81491d2e3bd4287918880874dc402191cb0a02105a039c0b3075e0ec47f9811080db492c036406780ce009a036d065234d019e2098067183501a685d8d9b21860d8c922828d033651dc1a6811324c212e4259807d08921fb44e3840902290176a0880f680ab02fc0bc804994c211442f24047a2e2009a022ca310d9d00fe1ab833f040900de6cd8092806318ec72e402f803200ae1d086e0803f151c085401d80f204bc00e91bf008a00dc00f802f0696046c7fa81af00e600ac19b805a805700dc8de801d237e00bc015812f00f2007c08d8b3f008a0d2c0d7807306e2011c2a485970a3a3fd402e8027006203e403f82ef012e0c440568109022e41fc21382410b9217cc0dd803f00aa222c3f389ee807f220c3f389b0806f00ac00e8045237e04bc03c80370a863fd42cb857306963f941ad8387005e016c039402b849e00ac01bc079101a0c2c101402b803a16340a991be803f007402291bf237a298c1278549005e165c0b3816300e60d8407a401d80f200741ab820303ee01b4282801f0ae60d2c16d802b07e2021c7d080828057007400f857306960cdc2b7858f00f204bc02d802a803f141400e812f00f2)) (q (ReplayFast.packedGroup 5 0xbc66c40098a72073c0d8800326e228ac004801707423e1c40f80d5003d005e04180ad14562f245f38be500960e7c5f48b9700662d6a004c53900064dc451580170d8218f429880091795005e001937114560e8431e91b30d8234dc7a686df00864352005c4c7000210fc002801b039e06c4007800326e228ac00e8539004a1b3c00b877b004200a41d0800a805314e40ab863d178e04e45e740218a72000c9b88a2b0d9e1dec00b802b00422fa49a58092804b14e407580250c7a31c45b4802918f900965b18c6f198633140128c78803b00fc263401b8106000c9b88a2b0d9a1d3c0d4821f2285005e36787851ef2020c3678785070a125c040853104f22f92007d3952186000c9b88a2b001e024c97b835706b606c406881a507521b343eb93a90181003e9b8909d00c600440d2806b00aa136c04384370a71001621f84c70002430c002800f2492291c0418fdd043e0d7c9ca93710006005c0688011034a0ea45cd810e802f083c34c82450a3205f450b85f121924882007c00f051a42ec410400fa186003c0e78195227e08dc104909f05a1003e0cd90c3001e366c104400f8556003c18d9371002e14e42468648802f005c0d38198802f005c001800f06360d5c9b88a2b0c92193c33784bb0b1605d402d842d25b6069200bc00f061a0c6400b831b00061924327866f28dd003e00290bb043500160028d9b1e91001601a80070b3200bc861800300ae065c002801b003a069c1468b81001e02ac030805b270a01349a2401d9fba08dc049401b800e015c2cc9171218600649248fdd16020c5c54685ea80330a9c0494005800e42ec00c8049011a003c0029160803329947ee8b01062a014c00c4015807634da001d0d30106006c04883571f7e000c00a91711f3607dc00e9189005a0104035821f0a7212f403781f0803b366c0484003949a006c001801d002203440d28f9b00d60ea40fb86e9010d000e00d8fbf01220d5c148800280432f9c4b48be48037006c8c482ab23d2292c10f804f1f35006e00d803f0a71006e0418a4d070a3e6c14890c3206e07dc01b801d00b2127432688810035000e94a8002800b00842b7803c8003131c0008005098e000431c8030808712f4021405d8eee520200fc4bd003d01665258059133646c202cd3cb0d9e14c499e4055835a06c47ee821f09b6426c0c74037876600da026c147063248f2025c22b0d9e10f43608f4f0fd6097c3004049944248aa001c0030131010e00180c68083000c0e3403f800628ea01bc0031f7500d6001810c805f000c02540238006008a010c0030241007e00180ce8037000c053401980060462003c003000d) (q (ReplayFast.packedGroup 3 0xbc1cc8107010d0026008800100261b3a003c63d000b05b4001c05d004e0614000c00106ca001a000c4c7000210fc00280090016000c9b88539001a0e7c1d082ab008e4e6400a400d80c6000c9b88a2b0a72003c15082ab054e011c077809307a20114129916d103e1dec218843b097a0ddc29a8353001a069400b8a510189005e57d8af90f8500366c28d35001a2f22007d1b30c7a1dfc1558cf0801700242638001087e000c9b8800b232e28ac0d2804701a20abc10c80870b86043a005c01900210026002843f098e0004005802d0036073c007800900064dc429c801701d618f48d98c6e802f338c6388ce5273e) (ReplayFast.packedGroup 1 0x28003000209a400180830012001c01c8bea8013008c04180010006001400380090ef618ec00881fb00262e1453b810100a2406c0d880d1253a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32697 : (runProg 6 (evenMask 217) (s32697,get4 s32697 0) p32697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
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
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h69 h72 h85 h89 h105 h114 h115 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u80 := (R u112 (R u96 (R u72 Z823 72) 96) 112)
  have good : Claims4 f s32697 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3860,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1107,Z4710,Z1107,Z1107⟩,⟨Z1943,(R Z6906 u89 89),Z1943,Z1943⟩,⟨(R (R Z2813 u51 51) u53 53),Z7497,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z470,Z4150,Z470,Z470⟩,⟨(R Z1330 u58 58),Z5111,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u112 Z2061 112),(R Z7067 u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3112 57),(R Z7611 u125 125),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z634,Z4314,Z634,Z634⟩,⟨(R u32 Z1531 32),Z6313,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z7197,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3430,(R Z7734 u105 105),Z3430,Z3430⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4516,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6766,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2460 48),(R Z7344 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z3882,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1149,Z4915,Z1149,Z1149⟩,⟨Z1968,Z6949,Z1968,Z1968⟩,⟨Z2864,(R Z7524 u105 105),Z2864,Z2864⟩⟩,⟨⟨Z504,Z4192,Z504,Z504⟩,⟨(R u123 Z1395 123),Z5220,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2141,Z7098,Z2141,Z2141⟩,⟨(R Z3233 u59 59),(R Z7644 u85 85),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R Z670 u69 69),Z4354,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1573 32),Z6419,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2343 u105 105),(R (R Z7227 u85 85) u89 89),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3464,(R (R Z7781 u105 105) u125 125),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4562,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z6800,Z1822,Z1822⟩,⟨Z2628,(R Z7394 u125 125),Z2628,Z2628⟩,Z3680⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4072,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1196 u85 85),Z4935,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2001,(R Z6978 u85 85),Z2001,Z2001⟩,⟨(R u122 Z2985 122),Z7553,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z544,Z4228,Z544,Z544⟩,⟨(R u32 Z1431 32),Z5398,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2200,(R Z7120 u89 89),Z2200,Z2200⟩,⟨Z3319,(R (R (R Z7672 u85 85) u105 105) u125 125),Z3319,Z3319⟩⟩,⟨⟨Z717,Z4404,Z717,Z717⟩,⟨(R u96 Z1605 96),(R Z6597 u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R Z7250 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3512⟩,⟨⟨Z1005,Z4606,Z1005,Z1005⟩,⟨Z1856,(R (R Z6828 u85 85) u125 125),Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z7425 u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u72 Z383 72),Z4116,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u96 (R u72 Z1241 72) 96),Z5008,(R u96 (R u72 Z1241 72) 96),(R u96 (R u72 Z1241 72) 96)⟩,⟨Z2022,Z7011,Z2022,Z2022⟩,⟨Z3052,(R Z7583 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z593,Z4270,Z593,Z593⟩,⟨Z1480,Z6109,Z1480,Z1480⟩,⟨(R u48 Z2248 48),(R Z7151 u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3359,(R Z7701 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z762,Z4448,Z762,Z762⟩,⟨(R u96 Z1652 96),(R Z6736 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),Z7299,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3613⟩,⟨⟨Z1035,Z4656,Z1035,Z1035⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6858,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2774,Z7448,Z2774,Z2774⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1134,Z4724,Z1134,Z1134⟩,⟨Z1951,Z6912,Z1951,Z1951⟩,⟨Z2823,(R (R Z7505 u85 85) u105 105),Z2823,Z2823⟩⟩,⟨⟨Z477,Z4162,Z477,Z477⟩,⟨(R u122 Z1349 122),Z5197,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u112 Z2070 112),Z7074,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3121,(R (R Z7617 u105 105) u125 125),Z3121,Z3121⟩⟩,⟨⟨Z645,Z4328,Z645,Z645⟩,⟨(R u32 Z1535 32),(R Z6359 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2306,Z7205,Z2306,Z2306⟩,⟨Z3437,Z7743,Z3437,Z3437⟩⟩,⟨⟨Z895,Z4528,Z895,Z895⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6773,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z7352 u89 89) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3658⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3886,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1161,Z4919,Z1161,Z1161⟩,⟨Z1972,Z6954,Z1972,Z1972⟩,⟨Z2870,Z7533,Z2870,Z2870⟩⟩,⟨⟨(R Z510 u66 66),Z4200,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u123 Z1405 123),Z5228,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R Z2159 u58 58),Z7103,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u123 Z3254 123),(R Z7648 u85 85),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z694,Z4370,Z694,Z694⟩,⟨(R u32 Z1577 32),(R (R Z6489 u85 85) u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7233 u85 85),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3489,(R Z7799 u105 105),Z3489,Z3489⟩⟩,⟨⟨(R Z984 u115 115),Z4572,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1834,Z6809,Z1834,Z1834⟩,⟨Z2648,Z7403,Z2648,Z2648⟩,Z3703⟩⟩,⟨⟨⟨Z320,Z4082,Z320,Z320⟩,⟨Z1201,Z4960,Z1201,Z1201⟩,⟨Z2007,(R Z6984 u89 89),Z2007,Z2007⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R (R Z7567 u85 85) u89 89),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z557,Z4236,Z557,Z557⟩,⟨(R u96 Z1445 96),Z5743,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2214 u59 59),(R Z7124 u89 89),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3323,(R (R Z7684 u85 85) u125 125),Z3323,Z3323⟩⟩,⟨⟨(R Z721 u80 80),Z4418,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1624,(R Z6639 u105 105),Z1624,Z1624⟩,⟨(R u112 Z2385 112),(R Z7265 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3519⟩,⟨⟨Z1016,Z4618,Z1016,Z1016⟩,⟨Z1863,(R (R Z6832 u89 89) u105 105),Z1863,Z1863⟩,⟨Z2734,(R Z7430 u85 85),Z2734,Z2734⟩,Z3761⟩⟩,⟨⟨⟨(R u72 Z392 72),Z4124,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u96 (R u72 Z1247 72) 96),Z5055,(R u96 (R u72 Z1247 72) 96),(R u96 (R u72 Z1247 72) 96)⟩,⟨Z2026,(R (R Z7021 u105 105) u125 125),Z2026,Z2026⟩,⟨(R Z3077 u59 59),Z7589,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z605,Z4278,Z605,Z605⟩,⟨Z1485,Z6145,Z1485,Z1485⟩,⟨(R u48 Z2255 48),(R (R Z7157 u105 105) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3380,(R Z7707 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z766,Z4462,Z766,Z766⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6741 u105 105),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2410 48),(R Z7313 u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3617⟩,⟨⟨Z1039,Z4676,Z1039,Z1039⟩,⟨(R Z1919 u69 69),(R Z6865 u105 105),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2781 u114 114),Z7455,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,Z4905,Z1140,Z1140⟩,⟨Z1956,Z6932,Z1956,Z1956⟩,⟨(R Z2835 u115 115),(R Z7512 u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z486,Z4174,Z486,Z486⟩,⟨(R u122 Z1353 122),Z5203,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 (R u72 Z2076 72) 112),Z7082,(R u112 (R u72 Z2076 72) 112),(R u112 (R u72 Z2076 72) 112)⟩,⟨(R Z3181 u58 58),(R (R Z7633 u85 85) u89 89),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z651,Z4336,Z651,Z651⟩,⟨(R u96 Z1549 96),(R Z6373 u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,(R Z7215 u85 85),Z2315,Z2315⟩,⟨Z3447,(R (R Z7753 u105 105) u125 125),Z3447,Z3447⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4538,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1812 u115 115),(R Z6786 u105 105),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2477 112),Z7364,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3665⟩⟩,⟨⟨⟨Z247,Z4056,Z247,Z247⟩,⟨Z1180,Z4923,Z1180,Z1180⟩,⟨Z1984,Z6966,Z1984,Z1984⟩,⟨Z2887,Z7540,Z2887,Z2887⟩⟩,⟨⟨Z519,Z4210,Z519,Z519⟩,⟨(R u32 Z1414 32),Z5241,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u122 Z2178 122),(R Z7110 u85 85),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7659 u85 85) u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z703,Z4382,Z703,Z703⟩,⟨(R u32 Z1581 32),(R (R Z6508 u89 89) u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),(R Z7239 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3496,(R Z7818 u105 105),Z3496,Z3496⟩⟩,⟨⟨Z989,Z4584,Z989,Z989⟩,⟨Z1846,Z6814,Z1846,Z1846⟩,⟨Z2671,(R Z7411 u85 85),Z2671,Z2671⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4092,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),Z4969,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2014,(R (R Z6991 u89 89) u125 125),Z2014,Z2014⟩,⟨(R u123 Z3031 123),(R (R Z7571 u85 85) u105 105),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R Z563 u67 67),Z4254,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1452 96),Z6041,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2232 123),Z7132,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3328,(R Z7691 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z737,Z4432,Z737,Z737⟩,⟨(R u32 Z1637 32),(R Z6697 u125 125),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2389 112),(R Z7272 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3525⟩,⟨⟨Z1022,Z4632,Z1022,Z1022⟩,⟨Z1867,(R (R Z6838 u89 89) u125 125),Z1867,Z1867⟩,⟨Z2754,(R Z7436 u89 89),Z2754,Z2754⟩,Z3793⟩⟩,⟨⟨⟨(R (R u72 Z403 72) u80 80),Z4132,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u57 Z1267 57),Z5063,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2030,(R Z7046 u105 105),Z2030,Z2030⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7593,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨(R Z613 u80 80),Z4288,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R Z6229 u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2269 112),(R Z7177 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3388,(R (R Z7713 u89 89) u105 105),Z3388,Z3388⟩⟩,⟨⟨(R Z771 u80 80),Z4474,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1727,Z6750,Z1727,Z1727⟩,⟨(R u112 Z2430 112),Z7326,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3632⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4690,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1924,(R Z6880 u125 125),Z1924,Z1924⟩,⟨(R Z2786 u114 114),(R Z7468 u105 105),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u85 85),Z4910,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1960,(R Z6939 u105 105),Z1960,Z1960⟩,⟨Z2840,(R Z7517 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z492,Z4184,Z492,Z492⟩,⟨Z1374,Z5213,Z1374,Z1374⟩,⟨(R u57 Z2095 57),(R Z7088 u105 105),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u122 Z3202 122),(R (R Z7638 u85 85) u89 89),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R Z665 u69 69),Z4344,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1559 96),(R Z6405 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2319,(R Z7220 u105 105),Z2319,Z2319⟩,⟨Z3456,(R Z7769 u105 105),Z3456,Z3456⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4554,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1818,(R Z6795 u89 89),Z1818,Z1818⟩,⟨(R u113 Z2516 113),(R Z7377 u105 105),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z4064,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1192,Z4929,Z1192,Z1192⟩,⟨Z1993,(R Z6973 u85 85),Z1993,Z1993⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7546 u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4218,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5263,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u122 Z2182 122),(R Z7114 u85 85),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7666 u85 85) u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z707,Z4394,Z707,Z707⟩,⟨(R u96 Z1601 96),(R Z6541 u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R Z7243 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3505,(R (R Z7826 u105 105) u125 125),Z3505,Z3505⟩⟩,⟨⟨Z993,Z4594,Z993,Z993⟩,⟨Z1851,(R Z6821 u85 85),Z1851,Z1851⟩,⟨(R (R Z2675 u114 114) u115 115),Z7419,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3721⟩⟩,⟨⟨⟨Z346,Z4104,Z346,Z346⟩,⟨(R u96 Z1232 96),Z4977,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,(R Z7000 u125 125),Z2018,Z2018⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z7579 u89 89),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z587,Z4262,Z587,Z587⟩,⟨Z1463,Z6065,Z1463,Z1463⟩,⟨(R Z2237 u105 105),(R Z7145 u105 105),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3337,(R Z7697 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z747,Z4440,Z747,Z747⟩,⟨(R u96 Z1644 96),Z6721,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R Z7282 u125 125),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3560⟩,⟨⟨Z1028,Z4644,Z1028,Z1028⟩,⟨Z1871,Z6843,Z1871,Z1871⟩,⟨(R Z2758 u53 53),(R Z7440 u89 89),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1313,Z5068,Z1313,Z1313⟩,⟨(R u48 Z2041 48),(R Z7057 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 Z3092 122),Z7600,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z618,Z4298,Z618,Z618⟩,⟨(R u32 Z1521 32),(R Z6265 u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),Z7192,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3424,(R Z7719 u89 89),Z3424,Z3424⟩⟩,⟨⟨(R Z775 u80 80),Z4496,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6757 u105 105),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z7336 u85 85) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3639⟩,⟨⟨Z1100,Z4702,Z1100,Z1100⟩,⟨Z1931,Z6897,Z1931,Z1931⟩,⟨Z2797,(R Z7485 u125 125),Z2797,Z2797⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨Z1945,Z6907,Z1945,Z1945⟩,⟨Z2816,(R (R Z7501 u85 85) u89 89),Z2816,Z2816⟩⟩,⟨⟨Z471,Z4152,Z471,Z471⟩,⟨(R Z1333 u58 58),Z5114,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2064 112),Z7069,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3115,(R Z7612 u105 105),Z3115,Z3115⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4318,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),(R Z6345 u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R Z7201 u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3432,Z7737,Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4518,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6768 u89 89),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2464 48),(R Z7345 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z3883,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1151,Z4916,Z1151,Z1151⟩,⟨Z1969,Z6950,Z1969,Z1969⟩,⟨Z2865,Z7525,Z2865,Z2865⟩⟩,⟨⟨(R Z506 u66 66),Z4194,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u123 Z1396 123),Z5222,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2145,Z7099,Z2145,Z2145⟩,⟨(R Z3234 u59 59),(R (R Z7645 u85 85) u105 105),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z671,Z4358,Z671,Z671⟩,⟨(R u32 Z1574 32),Z6433,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z7228 u85 85),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3465,Z7783,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4564,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1827,Z6802,Z1827,Z1827⟩,⟨Z2645,(R Z7399 u85 85),Z2645,Z2645⟩,Z3683⟩⟩,⟨⟨⟨Z293,Z4074,Z293,Z293⟩,⟨(R Z1197 u85 85),Z4936,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2002,(R (R Z6981 u85 85) u125 125),Z2002,Z2002⟩,⟨(R u122 Z2988 122),(R Z7556 u125 125),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z545,Z4230,Z545,Z545⟩,⟨(R u32 Z1432 32),Z5432,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,(R (R Z7121 u89 89) u105 105),Z2204,Z2204⟩,⟨Z3320,(R Z7674 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R Z718 u80 80),Z4406,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 Z1606 96),(R Z6601 u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),Z7252,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3514⟩,⟨⟨Z1010,Z4610,Z1010,Z1010⟩,⟨Z1857,(R Z6829 u89 89),Z1857,Z1857⟩,⟨(R u113 Z2713 113),(R Z7426 u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u72 Z385 72),Z4118,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u96 Z1242 96),Z5010,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2023,(R Z7016 u105 105),Z2023,Z2023⟩,⟨(R (R Z3073 u58 58) u59 59),(R Z7584 u89 89),(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z595,Z4272,Z595,Z595⟩,⟨Z1481,(R Z6125 u89 89),Z1481,Z1481⟩,⟨(R u48 Z2249 48),(R Z7152 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3372,(R (R Z7704 u89 89) u125 125),Z3372,Z3372⟩⟩,⟨⟨Z763,Z4450,Z763,Z763⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z6737 u89 89),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u48 Z2407 48),(R Z7300 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3614⟩,⟨⟨Z1036,Z4662,Z1036,Z1036⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6862 u125 125),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2775,(R Z7452 u125 125),Z2775,Z2775⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1137,Z4726,Z1137,Z1137⟩,⟨Z1953,(R Z6916 u125 125),Z1953,Z1953⟩,⟨Z2827,(R Z7506 u85 85),Z2827,Z2827⟩⟩,⟨⟨Z478,Z4168,Z478,Z478⟩,⟨Z1350,Z5198,Z1350,Z1350⟩,⟨(R u112 (R u72 Z2071 72) 112),(R Z7075 u105 105),(R u112 (R u72 Z2071 72) 112),(R u112 (R u72 Z2071 72) 112)⟩,⟨(R u57 Z3124 57),Z7619,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z647,Z4330,Z647,Z647⟩,⟨(R u96 Z1546 96),Z6361,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,(R Z7208 u105 105),Z2312,Z2312⟩,⟨Z3439,(R Z7747 u125 125),Z3439,Z3439⟩⟩,⟨⟨Z897,Z4530,Z897,Z897⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6775,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z7353,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3660⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4050,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1164,Z4920,Z1164,Z1164⟩,⟨Z1976,Z6955,Z1976,Z1976⟩,⟨Z2872,Z7534,Z2872,Z2872⟩⟩,⟨⟨(R Z511 u66 66),Z4202,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u123 Z1406 123),Z5236,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R Z2162 u58 58),(R (R Z7107 u85 85) u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 Z3255 123),(R (R Z7651 u85 85) u125 125),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z695,Z4374,Z695,Z695⟩,⟨(R u32 Z1578 32),(R Z6493 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,(R Z7234 u85 85),Z2348,Z2348⟩,⟨Z3491,(R (R Z7802 u105 105) u125 125),Z3491,Z3491⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4574,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1843,Z6810,Z1843,Z1843⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7404 u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3706⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z4086,(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨(R u32 Z1203 32),Z4961,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2009,(R (R Z6985 u89 89) u105 105),Z2009,Z2009⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7568 u85 85),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R Z559 u67 67),Z4238,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1446 96),Z5745,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2223 123),(R (R Z7127 u89 89) u125 125),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3325,(R Z7688 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R Z723 u80 80),Z4426,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u32 Z1629 32),(R (R Z6649 u105 105) u125 125),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z7266,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3521⟩,⟨⟨Z1017,Z4624,Z1017,Z1017⟩,⟨Z1864,(R Z6833 u89 89),Z1864,Z1864⟩,⟨Z2748,(R (R Z7433 u85 85) u125 125),Z2748,Z2748⟩,Z3762⟩⟩,⟨⟨⟨(R u72 Z398 72),Z4126,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1255,Z5057,Z1255,Z1255⟩,⟨Z2027,Z7027,Z2027,Z2027⟩,⟨(R Z3078 u58 58),(R Z7590 u105 105),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z606,Z4280,Z606,Z606⟩,⟨Z1486,Z6153,Z1486,Z1486⟩,⟨(R u48 Z2259 48),Z7159,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3384,(R Z7708 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z767,Z4466,Z767,Z767⟩,⟨Z1712,Z6742,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z7314,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3618⟩,⟨⟨Z1040,Z4682,Z1040,Z1040⟩,⟨(R Z1920 u69 69),(R (R Z6868 u105 105) u125 125),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2782 u114 114),(R Z7460 u125 125),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,Z4906,Z1141,Z1141⟩,⟨Z1957,(R Z6934 u85 85),Z1957,Z1957⟩,⟨(R Z2836 u115 115),(R Z7514 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z488,Z4176,Z488,Z488⟩,⟨(R Z1354 u89 89),Z5206,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2084,(R Z7083 u85 85),Z2084,Z2084⟩,⟨Z3182,(R (R Z7634 u85 85) u89 89),Z3182,Z3182⟩⟩,⟨⟨Z656,Z4338,Z656,Z656⟩,⟨(R u96 Z1556 96),Z6381,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2316,(R Z7216 u89 89),Z2316,Z2316⟩,⟨Z3451,(R Z7758 u125 125),Z3451,Z3451⟩⟩,⟨⟨Z920,Z4542,Z920,Z920⟩,⟨(R (R Z1814 u67 67) u115 115),Z6787,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),(R Z7369 u125 125),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3666⟩⟩,⟨⟨⟨Z265,Z4058,Z265,Z265⟩,⟨Z1181,Z4924,Z1181,Z1181⟩,⟨Z1988,Z6967,Z1988,Z1988⟩,⟨Z2890,Z7541,Z2890,Z2890⟩⟩,⟨⟨Z522,Z4212,Z522,Z522⟩,⟨(R u32 Z1418 32),Z5258,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u122 Z2179 122),(R (R Z7111 u85 85) u105 105),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7660 u85 85) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z704,Z4386,Z704,Z704⟩,⟨(R u32 Z1582 32),(R (R Z6529 u89 89) u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R Z7240 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3498,(R Z7819 u105 105),Z3498,Z3498⟩⟩,⟨⟨Z990,Z4586,Z990,Z990⟩,⟨Z1847,(R (R Z6818 u85 85) u89 89),Z1847,Z1847⟩,⟨Z2672,(R Z7412 u89 89),Z2672,Z2672⟩,Z3716⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4094,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u32 Z1216 32),Z4971,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2015,Z6993,Z2015,Z2015⟩,⟨(R u123 Z3032 123),(R Z7572 u85 85),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R Z564 u67 67),Z4256,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1456 96),Z6045,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2233,Z7133,Z2233,Z2233⟩,⟨Z3331,(R Z7692 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z741,Z4434,Z741,Z741⟩,⟨(R u32 Z1639 32),Z6714,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2390 112),(R Z7273 u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3533⟩,⟨⟨Z1024,Z4634,Z1024,Z1024⟩,⟨Z1868,Z6840,Z1868,Z1868⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7437 u89 89) u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3794⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u80 80),Z4134,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5065,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2032 48),Z7053,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 Z3086 123),Z7597,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R Z614 u80 80),Z4290,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z6237,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2273 112),(R Z7181 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3417,(R (R Z7714 u89 89) u105 105),Z3417,Z3417⟩⟩,⟨⟨(R Z772 u80 80),Z4476,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6751,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z7328,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3633⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4694,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1925,Z6888,Z1925,Z1925⟩,⟨Z2787,(R Z7470 u105 105),Z2787,Z2787⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u85 85),Z4912,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1963,Z6941,Z1963,Z1963⟩,⟨Z2841,(R Z7518 u89 89),Z2841,Z2841⟩⟩,⟨⟨Z497,Z4186,Z497,Z497⟩,⟨Z1381,Z5215,Z1381,Z1381⟩,⟨(R (R Z2105 u9 9) u33 33),Z7091,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u122 Z3203 122),(R (R Z7639 u85 85) u89 89),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨(R Z666 u69 69),Z4346,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1560 96),(R Z6407 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2330,Z7221,Z2330,Z2330⟩,⟨Z3460,Z7770,Z3460,Z3460⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4556,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1819,Z6796,Z1819,Z1819⟩,⟨(R u113 Z2517 113),(R Z7378 u105 105),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3674⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4066,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1193,Z4930,Z1193,Z1193⟩,⟨Z1995,(R Z6974 u85 85),Z1995,Z1995⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7547 u105 105),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R Z537 u3 3),Z4220,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1425 32),Z5266,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2184 u105 105),(R (R Z7117 u85 85) u125 125),(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7667 u85 85) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z714,Z4398,Z714,Z714⟩,⟨(R u96 Z1602 96),(R Z6565 u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),(R Z7244 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3506,(R (R Z7829 u105 105) u125 125),Z3506,Z3506⟩⟩,⟨⟨Z995,Z4596,Z995,Z995⟩,⟨Z1852,(R (R Z6822 u85 85) u105 105),Z1852,Z1852⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7422 u125 125),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4106,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 (R u72 Z1235 72) 96),Z4996,(R u96 (R u72 Z1235 72) 96),(R u96 (R u72 Z1235 72) 96)⟩,⟨Z2019,(R Z7002 u105 105),Z2019,Z2019⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),(R Z7580 u89 89),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z588,Z4264,Z588,Z588⟩,⟨Z1466,Z6081,Z1466,Z1466⟩,⟨Z2242,Z7146,Z2242,Z2242⟩,⟨Z3339,(R (R Z7698 u89 89) u105 105),Z3339,Z3339⟩⟩,⟨⟨Z748,Z4442,Z748,Z748⟩,⟨(R u96 Z1645 96),(R Z6724 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R Z7286 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3564⟩,⟨⟨Z1029,Z4646,Z1029,Z1029⟩,⟨Z1873,(R Z6847 u125 125),Z1873,Z1873⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7443 u89 89) u125 125),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1315,Z5069,Z1315,Z1315⟩,⟨(R u48 Z2044 48),Z7060,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3108,Z7601,Z3108,Z3108⟩⟩,⟨⟨Z621,Z4302,Z621,Z621⟩,⟨(R u32 Z1522 32),(R Z6267 u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),Z7194,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3425,(R (R Z7722 u89 89) u125 125),Z3425,Z3425⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4502,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z6758,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R Z7339 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3641⟩,⟨⟨Z1101,Z4704,Z1101,Z1101⟩,⟨Z1934,Z6902,Z1934,Z1934⟩,⟨Z2807,(R Z7490 u89 89),Z2807,Z2807⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,Z4718,Z1121,Z1121⟩,⟨Z1946,Z6909,Z1946,Z1946⟩,⟨Z2821,(R Z7502 u85 85),Z2821,Z2821⟩⟩,⟨⟨Z472,Z4154,Z472,Z472⟩,⟨Z1347,Z5144,Z1347,Z1347⟩,⟨(R u112 (R u72 Z2065 72) 112),(R Z7070 u85 85),(R u112 (R u72 Z2065 72) 112),(R u112 (R u72 Z2065 72) 112)⟩,⟨(R u57 Z3117 57),(R Z7613 u105 105),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4320,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),(R Z6347 u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,Z7202,Z2295,Z2295⟩,⟨Z3433,(R Z7740 u125 125),Z3433,Z3433⟩⟩,⟨⟨Z883,Z4522,Z883,Z883⟩,⟨Z1765,Z6770,Z1765,Z1765⟩,⟨(R u48 Z2467 48),(R (R Z7346 u89 89) u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3651⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3884,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1159,Z4917,Z1159,Z1159⟩,⟨Z1970,Z6951,Z1970,Z1970⟩,⟨Z2866,Z7526,Z2866,Z2866⟩⟩,⟨⟨(R Z507 u66 66),Z4196,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1403,Z5225,Z1403,Z1403⟩,⟨Z2151,(R Z7100 u105 105),Z2151,Z2151⟩,⟨Z3235,(R Z7646 u85 85),Z3235,Z3235⟩⟩,⟨⟨Z676,Z4362,Z676,Z676⟩,⟨(R u32 Z1575 32),(R (R Z6449 u85 85) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2345 u125 125),(R Z7230 u85 85),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3467,(R Z7797 u105 105),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4568,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,(R Z6807 u89 89),Z1828,Z1828⟩,⟨Z2646,(R Z7400 u89 89),Z2646,Z2646⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4078,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1198 u85 85),Z4955,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2004,(R Z6982 u89 89),Z2004,Z2004⟩,⟨(R u122 Z2991 122),(R Z7560 u125 125),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z548,Z4232,Z548,Z548⟩,⟨(R u96 Z1440 96),Z5455,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2211,(R Z7122 u89 89),Z2211,Z2211⟩,⟨Z3321,(R Z7678 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R Z719 u80 80),Z4410,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u96 Z1607 96),Z6609,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R Z7256 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3515⟩,⟨⟨Z1014,Z4614,Z1014,Z1014⟩,⟨Z1859,(R Z6830 u89 89),Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R (R Z7427 u85 85) u105 105),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u72 Z386 72),Z4120,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u96 (R u72 Z1244 72) 96),Z5011,(R u96 (R u72 Z1244 72) 96),(R u96 (R u72 Z1244 72) 96)⟩,⟨Z2024,(R Z7017 u105 105),Z2024,Z2024⟩,⟨(R (R Z3074 u58 58) u59 59),(R (R Z7587 u89 89) u125 125),(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z599,Z4274,Z599,Z599⟩,⟨Z1483,Z6129,Z1483,Z1483⟩,⟨(R u48 Z2253 48),(R Z7153 u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3375,(R (R Z7705 u89 89) u105 105),Z3375,Z3375⟩⟩,⟨⟨Z764,Z4452,Z764,Z764⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6738,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2408 48),(R Z7306 u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3615⟩,⟨⟨Z1037,Z4666,Z1037,Z1037⟩,⟨Z1899,(R Z6863 u105 105),Z1899,Z1899⟩,⟨Z2776,Z7453,Z2776,Z2776⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,Z4730,Z1138,Z1138⟩,⟨Z1954,(R Z6925 u105 105),Z1954,Z1954⟩,⟨Z2833,(R Z7508 u85 85),Z2833,Z2833⟩⟩,⟨⟨(R Z483 u9 9),Z4170,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u122 Z1351 122),Z5200,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2073 112),Z7078,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3158,Z7623,Z3158,Z3158⟩⟩,⟨⟨Z648,Z4332,Z648,Z648⟩,⟨(R u96 Z1547 96),Z6365,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z7209,Z2313,Z2313⟩,⟨Z3445,(R Z7749 u105 105),Z3445,Z3445⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4534,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6782 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z7355 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3661⟩⟩,⟨⟨⟨Z187,Z4052,Z187,Z187⟩,⟨Z1167,Z4921,Z1167,Z1167⟩,⟨Z1977,(R Z6958 u125 125),Z1977,Z1977⟩,⟨Z2873,Z7535,Z2873,Z2873⟩⟩,⟨⟨Z512,Z4204,Z512,Z512⟩,⟨(R Z1407 u89 89),Z5237,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u122 Z2176 122),(R Z7108 u85 85),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u123 Z3256 123),(R (R Z7653 u85 85) u105 105),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z697,Z4376,Z697,Z697⟩,⟨(R u32 Z1579 32),(R Z6497 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),(R (R Z7237 u85 85) u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3493,Z7804,Z3493,Z3493⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4578,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1844,(R Z6811 u105 105),Z1844,Z1844⟩,⟨(R (R Z2651 u50 50) u51 51),Z7406,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3707⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z4088,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u32 Z1206 32),Z4965,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,(R Z6987 u89 89),Z2010,Z2010⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7569 u85 85),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z560 u67 67),Z4242,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1450 96),Z5749,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2224,Z7129,Z2224,Z2224⟩,⟨Z3326,(R Z7689 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z724,Z4428,Z724,Z724⟩,⟨(R u32 Z1630 32),(R (R Z6651 u105 105) u125 125),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2387 112),Z7267,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3522⟩,⟨⟨Z1018,Z4626,Z1018,Z1018⟩,⟨Z1865,(R Z6834 u89 89),Z1865,Z1865⟩,⟨Z2749,(R Z7434 u89 89),Z2749,Z2749⟩,Z3763⟩⟩,⟨⟨⟨(R (R u72 Z400 72) u80 80),Z4128,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u57 Z1258 57),Z5058,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2028,(R Z7030 u125 125),Z2028,Z2028⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7591,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z611,Z4282,Z611,Z611⟩,⟨(R (R Z1513 u85 85) u89 89),Z6183,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z7163,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3385,(R (R Z7711 u89 89) u125 125),Z3385,Z3385⟩⟩,⟨⟨Z768,Z4468,Z768,Z768⟩,⟨Z1723,Z6744,Z1723,Z1723⟩,⟨(R u112 Z2428 112),(R Z7321 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3619⟩,⟨⟨Z1041,Z4686,Z1041,Z1041⟩,⟨(R Z1922 u69 69),Z6870,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2783 u114 114),(R Z7461 u105 105),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u85 85),Z4907,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1958,(R Z6935 u89 89),Z1958,Z1958⟩,⟨(R Z2838 u115 115),(R (R Z7515 u89 89) u105 105),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z489,Z4178,Z489,Z489⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨(R u57 Z2086 57),Z7086,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3184 u58 58),(R (R Z7635 u85 85) u89 89),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z657,Z4340,Z657,Z657⟩,⟨(R u96 Z1557 96),Z6385,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2317,Z7217,Z2317,Z2317⟩,⟨Z3452,(R Z7762 u125 125),Z3452,Z3452⟩⟩,⟨⟨(R Z931 u114 114),Z4546,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6793,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2481 112),(R Z7370 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3668⟩⟩,⟨⟨⟨Z267,Z4060,Z267,Z267⟩,⟨Z1184,Z4926,Z1184,Z1184⟩,⟨Z1989,(R (R Z6971 u85 85) u89 89),Z1989,Z1989⟩,⟨Z2891,Z7542,Z2891,Z2891⟩⟩,⟨⟨Z531,Z4214,Z531,Z531⟩,⟨(R u32 Z1419 32),Z5259,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2180,(R Z7112 u85 85),Z2180,Z2180⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7662 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z705,Z4390,Z705,Z705⟩,⟨(R u96 Z1599 96),(R (R Z6531 u89 89) u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),(R (R Z7241 u89 89) u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3500,(R (R Z7822 u105 105) u125 125),Z3500,Z3500⟩⟩,⟨⟨Z991,Z4588,Z991,Z991⟩,⟨Z1848,(R Z6819 u85 85),Z1848,Z1848⟩,⟨Z2673,Z7415,Z2673,Z2673⟩,Z3718⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4098,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u32 Z1219 32),Z4973,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,(R Z6994 u105 105),Z2016,Z2016⟩,⟨(R u123 Z3035 123),(R (R Z7577 u85 85) u125 125),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z565,Z4258,Z565,Z565⟩,⟨(R u96 Z1457 96),Z6061,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2234 123),Z7139,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3333,(R Z7693 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z745,Z4436,Z745,Z745⟩,⟨(R u32 Z1642 32),Z6717,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2399,(R Z7274 u105 105),Z2399,Z2399⟩,Z3534⟩,⟨⟨Z1025,Z4638,Z1025,Z1025⟩,⟨Z1869,(R Z6841 u105 105),Z1869,Z1869⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7438 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3795⟩⟩,⟨⟨⟨(R (R u72 Z405 72) u80 80),Z4136,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1307,Z5066,Z1307,Z1307⟩,⟨(R u48 Z2035 48),Z7055,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 Z3087 123),(R Z7598 u105 105),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R Z616 u80 80),Z4294,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1519,Z6257,Z1519,Z1519⟩,⟨(R u112 Z2274 112),Z7189,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3418,(R (R (R Z7717 u89 89) u105 105) u125 125),Z3418,Z3418⟩⟩,⟨⟨(R Z773 u80 80),Z4490,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6753 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z7334 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3635⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4698,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1929,(R Z6889 u85 85),Z1929,Z1929⟩,⟨Z2795,(R (R Z7473 u105 105) u125 125),Z2795,Z2795⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R Z1146 u85 85),Z4913,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1966,(R Z6945 u125 125),Z1966,Z1966⟩,⟨Z2861,(R (R Z7521 u89 89) u125 125),Z2861,Z2861⟩⟩,⟨⟨Z498,Z4188,Z498,Z498⟩,⟨(R Z1385 u59 59),Z5216,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2136,(R Z7096 u89 89),Z2136,Z2136⟩,⟨(R Z3208 u125 125),(R (R (R Z7642 u85 85) u89 89) u125 125),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R Z668 u69 69),Z4350,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1561 96),Z6413,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2336,Z7222,Z2336,Z2336⟩,⟨Z3462,(R Z7775 u125 125),Z3462,Z3462⟩⟩,⟨⟨Z936,Z4558,Z936,Z936⟩,⟨Z1820,Z6797,Z1820,Z1820⟩,⟨(R u113 Z2520 113),(R Z7379 u105 105),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4068,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1194,Z4932,Z1194,Z1194⟩,⟨Z1996,(R (R Z6975 u85 85) u105 105),Z1996,Z1996⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7548 u105 105),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4222,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5383,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,(R Z7118 u89 89),Z2189,Z2189⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7668 u85 85) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z715,Z4400,Z715,Z715⟩,⟨(R u96 Z1603 96),Z6569,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),(R (R Z7247 u89 89) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3508⟩,⟨⟨Z997,Z4602,Z997,Z997⟩,⟨Z1853,(R Z6823 u85 85),Z1853,Z1853⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7423 u85 85) u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3733⟩⟩,⟨⟨⟨(R u72 Z380 72),Z4110,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u96 Z1236 96),Z5004,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2020,Z7004,Z2020,Z2020⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R (R Z7581 u89 89) u105 105),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z590,Z4266,Z590,Z590⟩,⟨Z1471,Z6085,Z1471,Z1471⟩,⟨(R u48 Z2243 48),Z7147,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3351,(R Z7699 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z749,Z4444,Z749,Z749⟩,⟨(R u96 Z1648 96),Z6726,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),(R Z7295 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3566⟩,⟨⟨Z1030,Z4652,Z1030,Z1030⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6849 u105 105),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2768,Z7445,Z2768,Z2768⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z455 u89 89) u105 105),Z4146,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z1321,Z5070,Z1321,Z1321⟩,⟨(R u48 Z2047 48),(R Z7061 u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3109,(R Z7605 u105 105),Z3109,Z3109⟩⟩,⟨⟨Z622,Z4306,Z622,Z622⟩,⟨(R u32 Z1523 32),Z6293,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),(R Z7195 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3427,(R (R Z7726 u89 89) u125 125),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4506,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u114 114),(R Z6763 u125 125),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2436 112),(R (R Z7342 u85 85) u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3642⟩,⟨⟨Z1102,Z4706,Z1102,Z1102⟩,⟨Z1936,Z6903,Z1936,Z1936⟩,⟨(R (R Z2809 u51 51) u53 53),Z7491,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3863,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1133,Z4722,Z1133,Z1133⟩,⟨Z1950,(R Z6910 u105 105),Z1950,Z1950⟩,⟨Z2822,(R Z7503 u85 85),Z2822,Z2822⟩⟩,⟨⟨Z475,Z4160,Z475,Z475⟩,⟨(R u122 Z1348 122),Z5194,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2067 112),(R Z7071 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3118 57),(R Z7614 u105 105),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4326,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),(R Z6357 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2304,(R Z7204 u89 89),Z2304,Z2304⟩,⟨Z3434,(R Z7741 u105 105),Z3434,Z3434⟩⟩,⟨⟨Z894,Z4526,Z894,Z894⟩,⟨Z1770,(R Z6772 u105 105),Z1770,Z1770⟩,⟨(R u48 Z2469 48),(R Z7347 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3654⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3885,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1160,Z4918,Z1160,Z1160⟩,⟨Z1971,(R Z6952 u105 105),Z1971,Z1971⟩,⟨Z2867,(R Z7530 u125 125),Z2867,Z2867⟩⟩,⟨⟨(R Z509 u66 66),Z4198,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u123 Z1404 123),Z5226,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2157 u58 58),Z7101,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3236 u59 59),(R Z7647 u85 85),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z692,Z4366,Z692,Z692⟩,⟨(R u32 Z1576 32),(R (R Z6465 u85 85) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2346 u105 105) u125 125),(R (R Z7231 u85 85) u105 105),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3488,(R Z7798 u105 105),Z3488,Z3488⟩⟩,⟨⟨Z967,Z4570,Z967,Z967⟩,⟨Z1832,Z6808,Z1832,Z1832⟩,⟨Z2647,Z7401,Z2647,Z2647⟩,Z3688⟩⟩,⟨⟨⟨Z300,Z4080,Z300,Z300⟩,⟨(R Z1200 u85 85),Z4959,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2006,(R Z6983 u89 89),Z2006,Z2006⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7563 u125 125),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z550,Z4234,Z550,Z550⟩,⟨(R u96 Z1444 96),Z5720,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2212 u59 59),(R Z7123 u89 89),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3322,(R (R Z7681 u85 85) u125 125),Z3322,Z3322⟩⟩,⟨⟨(R Z720 u80 80),Z4414,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u96 Z1608 96),(R Z6637 u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R Z7258 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3517⟩,⟨⟨Z1015,Z4616,Z1015,Z1015⟩,⟨Z1860,(R Z6831 u89 89),Z1860,Z1860⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z7429 u85 85),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,Z3760⟩⟩,⟨⟨⟨(R u72 Z391 72),Z4122,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u96 Z1245 96),Z5015,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,(R Z7018 u105 105),Z2025,Z2025⟩,⟨(R (R Z3075 u58 58) u59 59),Z7588,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z600,Z4276,Z600,Z600⟩,⟨Z1484,Z6133,Z1484,Z1484⟩,⟨(R u48 Z2254 48),(R Z7154 u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3378,(R Z7706 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z765,Z4454,Z765,Z765⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6740,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2409 48),Z7307,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3616⟩,⟨⟨Z1038,Z4674,Z1038,Z1038⟩,⟨Z1911,(R Z6864 u105 105),Z1911,Z1911⟩,⟨Z2780,(R Z7454 u105 105),Z2780,Z2780⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,Z4904,Z1139,Z1139⟩,⟨Z1955,Z6927,Z1955,Z1955⟩,⟨(R Z2834 u115 115),(R (R Z7511 u85 85) u125 125),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z484 u9 9),Z4172,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u122 Z1352 122),Z5202,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u112 (R u72 Z2074 72) 112),(R Z7081 u125 125),(R u112 (R u72 Z2074 72) 112),(R u112 (R u72 Z2074 72) 112)⟩,⟨(R Z3179 u58 58),(R Z7629 u125 125),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z650,Z4334,Z650,Z650⟩,⟨(R u96 Z1548 96),Z6369,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,(R Z7214 u125 125),Z2314,Z2314⟩,⟨Z3446,(R Z7750 u105 105),Z3446,Z3446⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4536,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1796,Z6784,Z1796,Z1796⟩,⟨(R u112 Z2474 112),Z7356,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4054,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1173,Z4922,Z1173,Z1173⟩,⟨Z1978,(R Z6960 u89 89),Z1978,Z1978⟩,⟨Z2879,(R Z7539 u105 105),Z2879,Z2879⟩⟩,⟨⟨Z518,Z4206,Z518,Z518⟩,⟨Z1413,Z5239,Z1413,Z1413⟩,⟨Z2177,(R Z7109 u85 85),Z2177,Z2177⟩,⟨(R Z3261 u125 125),(R Z7655 u85 85),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z702,Z4378,Z702,Z702⟩,⟨(R u32 Z1580 32),(R Z6501 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),(R Z7238 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3495,(R Z7811 u125 125),Z3495,Z3495⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4582,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1845,Z6812,Z1845,Z1845⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7410 u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3708⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z4090,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u32 Z1210 32),Z4968,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2013,(R Z6988 u89 89),Z2013,Z2013⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7570 u85 85),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z562 u67 67),Z4246,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1451 96),Z6029,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u123 Z2225 123),Z7131,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3327,(R (R Z7690 u89 89) u105 105),Z3327,Z3327⟩⟩,⟨⟨Z735,Z4430,Z735,Z735⟩,⟨(R u32 Z1634 32),(R (R Z6652 u105 105) u125 125),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2388 112),(R Z7271 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3524⟩,⟨⟨Z1019,Z4630,Z1019,Z1019⟩,⟨Z1866,(R Z6835 u89 89),Z1866,Z1866⟩,⟨Z2750,(R Z7435 u89 89),Z2750,Z2750⟩,Z3764⟩⟩,⟨⟨⟨(R (R u72 Z401 72) u80 80),Z4130,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u57 Z1261 57),Z5059,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2029,(R Z7042 u89 89),Z2029,Z2029⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7592,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨(R Z612 u80 80),Z4286,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z6201,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2261 48),(R Z7169 u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3386,(R (R Z7712 u89 89) u105 105),Z3386,Z3386⟩⟩,⟨⟨Z770,Z4470,Z770,Z770⟩,⟨Z1725,(R Z6747 u125 125),Z1725,Z1725⟩,⟨(R u112 Z2429 112),(R Z7325 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3620⟩,⟨⟨Z1044,Z4688,Z1044,Z1044⟩,⟨(R Z1923 u69 69),(R Z6873 u125 125),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2785 u114 114),(R Z7467 u125 125),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u85 85),Z4908,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1959,Z6938,Z1959,Z1959⟩,⟨(R Z2839 u115 115),(R Z7516 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z491,Z4182,Z491,Z491⟩,⟨Z1362,Z5212,Z1362,Z1362⟩,⟨(R u57 Z2089 57),Z7087,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 Z3201 122),(R (R (R Z7636 u85 85) u89 89) u105 105),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z660,Z4342,Z660,Z660⟩,⟨(R u96 Z1558 96),(R Z6397 u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2318,Z7218,Z2318,Z2318⟩,⟨Z3454,(R Z7765 u125 125),Z3454,Z3454⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4550,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6794 u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 (R Z2487 u80 80) 112),(R Z7376 u125 125),(R u112 (R Z2487 u80 80) 112),(R u112 (R Z2487 u80 80) 112)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4062,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1191,Z4928,Z1191,Z1191⟩,⟨Z1990,(R Z6972 u85 85),Z1990,Z1990⟩,⟨Z2892,(R Z7545 u125 125),Z2892,Z2892⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4216,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5261,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u122 Z2181 122),(R Z7113 u85 85),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7663 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z706,Z4392,Z706,Z706⟩,⟨(R u96 Z1600 96),(R (R Z6532 u89 89) u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R Z7242 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3501,(R Z7823 u105 105),Z3501,Z3501⟩⟩,⟨⟨Z992,Z4592,Z992,Z992⟩,⟨Z1850,(R Z6820 u85 85),Z1850,Z1850⟩,⟨Z2674,(R Z7416 u105 105),Z2674,Z2674⟩,Z3719⟩⟩,⟨⟨⟨(R u72 Z336 72),Z4102,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u96 Z1229 96),Z4974,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2017,Z6996,Z2017,Z2017⟩,⟨(R u123 Z3044 123),(R Z7578 u89 89),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z567,Z4260,Z567,Z567⟩,⟨(R u96 Z1458 96),Z6063,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u123 Z2235 123),Z7141,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3335,(R (R Z7696 u89 89) u125 125),Z3335,Z3335⟩⟩,⟨⟨Z746,Z4438,Z746,Z746⟩,⟨(R u96 Z1643 96),(R Z6720 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,(R (R Z7277 u105 105) u125 125),Z2401,Z2401⟩,Z3540⟩,⟨⟨Z1027,Z4642,Z1027,Z1027⟩,⟨Z1870,Z6842,Z1870,Z1870⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7439 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1312,Z5067,Z1312,Z1312⟩,⟨(R u48 Z2038 48),(R Z7056 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u123 Z3088 123),Z7599,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨(R Z617 u80 80),Z4296,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u32 Z1520 32),Z6261,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),(R Z7191 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3420,(R Z7718 u89 89),Z3420,Z3420⟩⟩,⟨⟨(R Z774 u80 80),Z4494,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6754,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R Z7335 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3637⟩,⟨⟨Z1095,Z4700,Z1095,Z1095⟩,⟨Z1930,Z6896,Z1930,Z1930⟩,⟨Z2796,(R Z7482 u125 125),Z2796,Z2796⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨Z161,Z3881,Z161,Z161⟩,⟨Z1148,Z4914,Z1148,Z1148⟩,⟨Z1967,(R Z6948 u89 89),Z1967,Z1967⟩,⟨Z2862,Z7523,Z2862,Z2862⟩⟩,⟨⟨Z501,Z4190,Z501,Z501⟩,⟨Z1394,Z5217,Z1394,Z1394⟩,⟨Z2138,Z7097,Z2138,Z2138⟩,⟨Z3211,(R Z7643 u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z669 u69 69),Z4352,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1572,Z6417,Z1572,Z1572⟩,⟨(R (R Z2342 u105 105) u125 125),Z7223,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3463,(R Z7776 u105 105),Z3463,Z3463⟩⟩,⟨⟨Z941,Z4560,Z941,Z941⟩,⟨Z1821,(R Z6799 u105 105),Z1821,Z1821⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R Z7382 u105 105) u125 125),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4070,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1195 u85 85),Z4933,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1999,(R Z6977 u85 85),Z1999,Z1999⟩,⟨(R u122 Z2984 122),(R (R Z7551 u105 105) u125 125),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z541,Z4226,Z541,Z541⟩,⟨(R u32 Z1430 32),Z5385,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2191,(R Z7119 u89 89),Z2191,Z2191⟩,⟨Z3317,(R (R Z7669 u85 85) u105 105),Z3317,Z3317⟩⟩,⟨⟨Z716,Z4402,Z716,Z716⟩,⟨(R u96 Z1604 96),Z6585,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z7249,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3510⟩,⟨⟨Z999,Z4604,Z999,Z999⟩,⟨Z1854,(R Z6825 u85 85),Z1854,Z1854⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7424 u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3735⟩⟩,⟨⟨⟨(R u72 Z382 72),Z4114,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u96 Z1238 96),Z5007,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,(R Z7009 u105 105),Z2021,Z2021⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7582 u89 89),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z591,Z4268,Z591,Z591⟩,⟨Z1477,Z6105,Z1477,Z1477⟩,⟨(R u48 Z2247 48),Z7148,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3352,(R Z7700 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z761,Z4446,Z761,Z761⟩,⟨(R u96 Z1649 96),Z6735,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),(R Z7296 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3572⟩,⟨⟨Z1031,Z4654,Z1031,Z1031⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6856 u105 105),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2769,(R Z7446 u105 105),Z2769,Z2769⟩,Z3816⟩⟩,⟨⟨⟨Z459,Z4148,Z459,Z459⟩,⟨(R Z1329 u58 58),Z5072,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u112 Z2058 112),Z7064,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3111 57),Z7608,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z628,Z4310,Z628,Z628⟩,⟨(R u32 Z1530 32),(R Z6307 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z7196,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3428,(R (R Z7729 u89 89) u125 125),Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4514,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6765,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2437 112),(R Z7343 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3644⟩,⟨⟨Z1105,Z4708,Z1105,Z1105⟩,⟨Z1941,(R Z6905 u85 85),Z1941,Z1941⟩,⟨(R (R Z2810 u51 51) u53 53),Z7493,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32697 ok32697)
