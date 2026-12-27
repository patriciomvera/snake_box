import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s19980 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9372081006510169096264) (lf 90117) (lf 90117)) (node (lf 16711622837) (lf 891797393312530454) (lf 16711622837) (lf 16711622837)) (lf 128108474212521) (lf 3391869)) (node (node (lf 927837191354318991) (lf 141304022384662) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 15302492360) (lf 9076707896060143026202) (lf 15302492360) (lf 15302492360)) (lf 9372063017957968232630) (lf 963869282075574307)) (node (node (lf 999903581619609742) (lf 9002641686692668473352) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 999913480378695822) (lf 1126010965704917042) (lf 999913480378695822) (lf 999913480378695822)) (lf 3293443) (lf 9371657643955939688476)) (node (node (lf 59926403915789) (lf 7453232280287582666764) (lf 59926403915789) (lf 59926403915789)) (lf 8389369885) (lf 3211591) (lf 1135001672419541036))) (node (node (node (lf 1122313) (lf 9372081009808703979598) (lf 1122313) (lf 1122313)) (node (lf 4094124085) (lf 1098969576328445974) (lf 4094124085) (lf 4094124085)) (lf 7583948847) (lf 1080943082922860560)) (node (node (lf 12080873624) (lf 1157559255659610148) (lf 12080873624) (lf 12080873624)) (node (lf 1035945575865450695) (lf 90167201644580) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 2056315) (lf 1117002666804314179)) (node (node (lf 10773132748219717271556) (lf 1098953083653898248) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1786070) (lf 9224480031222948347974) (lf 1786070) (lf 1786070)) (lf 3244303) (lf 9371864810638310735902)) (node (node (lf 7583703081) (lf 1044913185855029262) (lf 7583703081) (lf 7583703081)) (lf 14967038159) (lf 3440987) (lf 9371909855430677545006))) (node (node (node (lf 110512261243017) (lf 1157516372826439688) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228309039) (lf 1107996566926999574) (lf 4228309039) (lf 4228309039)) (lf 2007283) (lf 819741997224189982)) (node (node (lf 32437673631771) (lf 17247862834) (lf 32437673631771) (lf 32437673631771)) (node (lf 99739700883462732043010058) (lf 1125990074984267812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 68727732084845) (lf 1144031961552699459)) (node (node (lf 15503581351) (lf 7305658325498614562824) (lf 15503581351) (lf 15503581351)) (lf 1108007568621101254) (lf 3440925) (lf 7896026211044618059816)) (node (node (lf 1482805) (lf 738668411462385678) (lf 1482805) (lf 1482805)) (lf 2105553) (lf 3342697) (lf 9371864823832450269238))) (node (node (node (lf 94568470151309) (lf 1157536164438687758) (lf 94568470151309) (lf 94568470151309)) (node (lf 1564857) (lf 9076545766473557393434) (lf 1564857) (lf 1564857)) (lf 1135043461982748852) (lf 963862685005709347)) (node (node (lf 10478020867438799962124) (lf 141302814310504) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 990906280989769868) (lf 8560199068592405823526) (lf 990906280989769868) (lf 990906280989769868)) (lf 1056895) (lf 7896026197850478526480)) (node (node (lf 128104447402121) (lf 9224281838754483224584) (lf 128104447402121) (lf 128104447402121)) (lf 104576584825608357357895706) (lf 3195187) (lf 9298086847040151207976)) (node (node (lf 135252682408119) (lf 1098956382189010958) (lf 135252682408119) (lf 135252682408119)) (lf 15638257831) (lf 3252619) (lf 9371864826031473524794)))) (node (node (node (node (lf 548875) (lf 9372026965513663807564) (lf 548875) (lf 548875)) (node (lf 1531963) (lf 1125984577425457174) (lf 1531963) (lf 1531963)) (lf 8855486620552901755048) (lf 3383707)) (node (node (lf 82209907429036952849072136) (lf 1157533966220705818) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 47834058006599) (lf 9076897047244492931098) (lf 47834058006599) (lf 47834058006599)) (lf 2039929) (lf 927841584031383587)) (node (node (lf 270353) (lf 6124958618387998687240) (lf 270353) (lf 270353)) (node (lf 5436448785) (lf 8560199086184591867974) (lf 5436448785) (lf 5436448785)) (lf 3416479) (lf 9371927859933582409756)) (node (node (lf 846773498580074636) (lf 7453376395475658784780) (lf 846773498580074636) (lf 846773498580074636)) (lf 16980353229) (lf 3342663) (lf 7600878309163263246382))) (node (node (node (lf 40134926082057) (lf 9372026971011221946454) (lf 40134926082057) (lf 40134926082057)) (node (lf 8389107741) (lf 127550328553494) (lf 8389107741) (lf 8389107741)) (lf 201218144714798) (lf 1134986279256612880)) (node (node (lf 47832447049751) (lf 91268122558502) (lf 47832447049751) (lf 47832447049751)) (node (lf 14027399367) (lf 8560181053094384680996) (lf 14027399367) (lf 14027399367)) (lf 69827243499579) (lf 1144026463994478627)) (node (node (lf 98967590600869) (lf 6125012661583527231496) (lf 98967590600869) (lf 98967590600869)) (node (lf 186923151458389) (lf 9224416983027188301898) (lf 186923151458389) (lf 186923151458389)) (lf 3227927) (lf 9371927861033094037534)) (node (node (lf 11879702673) (lf 6125012664882062114830) (lf 11879702673) (lf 11879702673)) (lf 14966972575) (lf 3473761) (lf 9372062977818008420398))) (node (node (node (lf 1812062219) (lf 1157559253780561928) (lf 1812062219) (lf 1812062219)) (node (lf 12819325103) (lf 7305649328194964455450) (lf 12819325103) (lf 12819325103)) (lf 2007157) (lf 981871586225446942)) (node (node (lf 10404224882845128286218) (lf 1157536168196784198) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 120410416455883) (lf 909818389160411174) (lf 120410416455883) (lf 120410416455883)) (lf 1153060609606975676) (lf 1117024657037197347)) (node (node (lf 31338833174565) (lf 1044909887320375304) (lf 31338833174565) (lf 31338833174565)) (lf 8120901705) (lf 3227941) (lf 7379535391378320605224)) (node (node (lf 12685058213) (lf 747675606824828942) (lf 12685058213) (lf 12685058213)) (lf 1892581) (lf 3309933) (lf 9150512902146787754038))) (node (node (node (lf 25840603766799) (lf 1157560353694859278) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548465) (lf 84669643505690) (lf 1548465) (lf 1548465)) (lf 66528440148023) (lf 1134999473396146216)) (node (node (lf 12684861595) (lf 141303619682412) (lf 12684861595) (lf 12684861595)) (node (lf 5302214671) (lf 9224281855247157641254) (lf 5302214671) (lf 5302214671)) (lf 2105599) (lf 9371864802941729341456)) (node (node (lf 8560118009301034123428) (lf 6051171644292049518604) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14967070923) (lf 3326259) (lf 9150548923247225389096)) (node (node (lf 1515577) (lf 8560181040999756775438) (lf 1515577) (lf 1515577)) (lf 1108013067185733798) (lf 3408249) (lf 9372026955618059157562)))) (node (node (node (node (lf 2483134469) (lf 8043744299713359953998) (lf 2483134469) (lf 2483134469)) (node (lf 11585104751533025091634) (lf 909817289648668694) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 68727060930637) (lf 711647908310794256)) (node (node (lf 7674638256168252850316) (lf 1157560354500165658) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 118211393167559) (lf 7453232293481722200100) (lf 118211393167559) (lf 118211393167559)) (lf 113643749955258445145505848) (lf 1116992771199623222)) (node (node (lf 1319057) (lf 8559928836122088685576) (lf 1319057) (lf 1319057)) (node (lf 14027448465) (lf 9224281872839343685702) (lf 14027448465) (lf 14027448465)) (lf 3383707) (lf 9371720695450234617886)) (node (node (lf 11879702695) (lf 9002920912068589207564) (lf 11879702695) (lf 11879702695)) (lf 6376087631) (lf 3244363) (lf 8855337970971087274030))) (node (node (node (lf 11342585993) (lf 9372063014101892137072) (lf 11342585993) (lf 11342585993)) (node (lf 12685058221) (lf 1044943972181000214) (lf 12685058221) (lf 12685058221)) (lf 7584194609) (lf 783709902542848024)) (node (node (lf 1252047979033116695) (lf 1157552658723962918) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 15638077641) (lf 9224263839749136498724) (lf 15638077641) (lf 15638077641)) (lf 140204713140443) (lf 1080977167783411747)) (node (node (lf 1368103) (lf 8559982879317617229832) (lf 1368103) (lf 1368103)) (node (lf 65426915254343) (lf 9224471026222716846154) (lf 65426915254343) (lf 65426915254343)) (lf 3408153) (lf 9372080983420424912926)) (node (node (lf 16174686381) (lf 8559982882616152113166) (lf 16174686381) (lf 16174686381)) (lf 1827033) (lf 3195235) (lf 9371864822732938641460))) (node (node (node (lf 15944059559941) (lf 1157552656979132428) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819292319) (lf 9002749782979330211866) (lf 12819292319) (lf 12819292319)) (lf 68727329169461) (lf 1116979577060089886)) (node (node (lf 120409073901723) (lf 1157560357452955718) (lf 120409073901723) (lf 120409073901723)) (node (lf 14631420107) (lf 1107976775717503014) (lf 14631420107) (lf 14631420107)) (lf 8523833463) (lf 1144046255204073507)) (node (node (lf 57727112224777) (lf 8560181037701221892104) (lf 57727112224777) (lf 57727112224777)) (lf 14564384921) (lf 3162407) (lf 7600959370658021179432)) (node (node (lf 34638307680295) (lf 747675610717143054) (lf 34638307680295) (lf 34638307680295)) (lf 16443580645) (lf 3285391) (lf 9150548930943806783542))) (node (node (node (lf 9961593097067841052682) (lf 17247387670) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 2105521) (lf 7453376403172240179226) (lf 2105521) (lf 2105521)) (lf 1684412239320891446) (lf 1116987273641484332)) (node (node (lf 8117414157133615939724) (lf 1157562559563251828) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912858300559) (lf 1044943972181000242) (lf 114912858300559) (lf 114912858300559)) (lf 3162371) (lf 9372026932528314974224)) (node (node (lf 8560118009301034107016) (lf 891789696731103244) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 122610245001371) (lf 3350935) (lf 9372062974519473537064)) (node (node (lf 8120639529) (lf 9002920913168100835342) (lf 8120639529) (lf 8120639529)) (lf 62129453998121) (lf 3506553) (lf 9298086864632337252424)))) (node (node (node (node (lf 1368207) (lf 9150666037728258162766) (lf 1368207) (lf 1368207)) (node (lf 16845889723) (lf 1125990074983677974) (lf 16845889723) (lf 16845889723)) (lf 1639371844329504812) (lf 900799095143686160)) (node (node (lf 12080873624) (lf 141298250432548) (lf 12080873624) (lf 12080873624)) (node (lf 14430052551) (lf 9224119724561060380708) (lf 14430052551) (lf 14430052551)) (lf 9445854497302812360888) (lf 963872580610506787)) (node (node (lf 1351717) (lf 74770146312200) (lf 1351717) (lf 1351717)) (node (lf 16174948553) (lf 9224416980828165046342) (lf 16174948553) (lf 16174948553)) (lf 3178765) (lf 9150404802561591132190)) (node (node (lf 855780697969049742) (lf 747675606019391502) (lf 855780697969049742) (lf 855780697969049742)) (lf 14967070935) (lf 3359055) (lf 9150512897748741242926))) (node (node (node (lf 13490266249) (lf 141303619682337) (lf 13490266249) (lf 13490266249)) (node (lf 16980091053) (lf 1126008766681628694) (lf 16980091053) (lf 16980091053)) (lf 140753663295664) (lf 711654505380560924)) (node (node (lf 10330573028833030774792) (lf 1157562554328760358) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 15638012041) (lf 9076707901557701165092) (lf 15638012041) (lf 15638012041)) (lf 1144052860663316666) (lf 138546787287107)) (node (node (lf 100617059377319) (lf 7305649318299359805448) (lf 100617059377319) (lf 100617059377319)) (lf 16577667287) (lf 3277083) (lf 9150368779262130241576)) (node (node (lf 11289668611578937106466) (lf 738668407570071566) (lf 11289668611578937106466) (lf 11289668611578937106466)) (lf 1810641) (lf 3342691) (lf 8855337975369133785142))) (node (node (node (lf 81000834017453136196747268) (lf 1157515273717448718) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 17114325151) (lf 7305658335394219212826) (lf 17114325151) (lf 17114325151)) (lf 9298276040563618513076) (lf 774711499381112872)) (node (node (lf 119859250970779) (lf 1098989368410800202) (lf 119859250970779) (lf 119859250970779)) (node (lf 14832738507) (lf 891803992932794406) (lf 14832738507) (lf 14832738507)) (lf 9445881521099733975230) (lf 1144052852273938467)) (node (node (lf 97318121824421) (lf 8560199052099731406856) (lf 97318121824421) (lf 97318121824421)) (lf 1794139) (lf 3326247) (lf 9371864816135868874792)) (node (node (lf 65424633159703) (lf 891790796242960398) (lf 65424633159703) (lf 65424633159703)) (lf 16443547813) (lf 3178869) (lf 9372026953419035902006))) (node (node (node (lf 13892722831) (lf 141302814277654) (lf 13892722831) (lf 13892722831)) (node (lf 614467) (lf 9076689881661633511450) (lf 614467) (lf 614467)) (lf 140204310323415) (lf 1080959575597105187)) (node (node (lf 34636696838159) (lf 630578717978099720) (lf 34636696838159) (lf 34636696838159)) (node (lf 999913480378728646) (lf 1126008766681628722) (lf 999913480378728646) (lf 999913480378728646)) (lf 3227907) (lf 6715371531134182948888)) (node (node (lf 1523884) (lf 738667308058443788) (lf 1523884) (lf 1523884)) (lf 138003407790235) (lf 3506497) (lf 9297969755648862617644)) (node (node (lf 12416639129) (lf 9076897040647423164430) (lf 12416639129) (lf 12416639129)) (lf 1621357445551554600) (lf 3244411) (lf 9150548940839411433544))))) (node (node (node (node (node (lf 286725) (lf 9298086866831360507980) (lf 286725) (lf 286725)) (node (lf 12416524441) (lf 909811792090447894) (lf 12416524441) (lf 12416524441)) (lf 136904835670185) (lf 3416479)) (node (node (lf 1187857) (lf 1157515274522755098) (lf 1187857) (lf 1187857)) (node (lf 1867976) (lf 9224281848650087874586) (lf 1867976) (lf 1867976)) (lf 9150697582724241866934) (lf 1080962874132160564)) (node (node (lf 270367) (lf 639585915353808904) (lf 270367) (lf 270367)) (node (lf 999912930287337614) (lf 1099005860212703282) (lf 999912930287337614) (lf 999912930287337614)) (lf 3318163) (lf 7896026204447548293148)) (node (node (lf 11879686309) (lf 9076545758776975998988) (lf 11879686309) (lf 11879686309)) (lf 14832853197) (lf 3227975) (lf 9372026947921477763116))) (node (node (node (lf 22541666230281) (lf 1144046255204073556) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094074925) (lf 1125991174495322134) (lf 4094074925) (lf 4094074925)) (lf 8523472943) (lf 1116971880478433296)) (node (node (lf 30238650343447) (lf 1157560355171254308) (lf 30238650343447) (lf 30238650343447)) (node (lf 1646665) (lf 1107975676205875236) (lf 1646665) (lf 1646665)) (lf 69827377979483) (lf 1135017065582231619)) (node (node (lf 10773132750418740527108) (lf 1107960283042856968) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1982678) (lf 1044946171472969802) (lf 1982678) (lf 1982678)) (lf 3293455) (lf 8855364983772758523934)) (node (node (lf 7583703057) (lf 1098956382188781582) (lf 7583703057) (lf 7583703057)) (lf 17114587351) (lf 3318163) (lf 9150666020136072118318))) (node (node (node (lf 1006739467) (lf 1157536164036034568) (lf 1006739467) (lf 1006739467)) (node (lf 8523341871) (lf 1126034055449444374) (lf 8523341871) (lf 8523341871)) (lf 16846348531) (lf 837756396606275614)) (node (node (lf 50029859676187) (lf 141303619682354) (lf 50029859676187) (lf 50029859676187)) (node (lf 12175202411205714526218) (lf 9076897052742051069988) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 114852675792889672658288700) (lf 1080983764853276707)) (node (node (lf 1035927981531660455) (lf 7453232278088559411208) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1777753) (lf 3490077) (lf 8855256902879259574312)) (node (node (lf 64324987412517) (lf 9002749776382260445198) (lf 64324987412517) (lf 64324987412517)) (lf 9445732885817342951584) (lf 3178861) (lf 7896134305132256542774))) (node (node (node (lf 112160656195725) (lf 1157552657113350158) (lf 112160656195725) (lf 112160656195725)) (node (lf 1564849) (lf 891797393312727066) (lf 1564849) (lf 1564849)) (lf 2023543) (lf 1080956277062393896)) (node (node (lf 10478164998020239958042) (lf 1157559260223012968) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1695823) (lf 909818391442309158) (lf 1695823) (lf 1695823)) (lf 1056893) (lf 9150404794865009737744)) (node (node (lf 128105521160357) (lf 9003056017858387312648) (lf 128105521160357) (lf 128105521160357)) (lf 14832853195) (lf 3227955) (lf 9371873823335123632168)) (node (node (lf 135252279746726) (lf 1107963581577969678) (lf 135252279746726) (lf 135252279746726)) (lf 16577781959) (lf 3277175) (lf 9150512904345811009594)))) (node (node (node (node (lf 1161964990027087876) (lf 9298276018015710412876) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 33539064487963) (lf 747687700647411734) (lf 33539064487963) (lf 33539064487963)) (lf 9150634525732254580904) (lf 3539327)) (node (node (lf 82209907429036952849055752) (lf 1157552657918656538) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1468216364308684866) (lf 9224470999834437779482) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 66528440393833) (lf 1080963973643681827)) (node (node (lf 1319071) (lf 639585917232857096) (lf 1319071) (lf 1319071)) (node (lf 7583965201) (lf 909835983628353606) (lf 7583965201) (lf 7583965201)) (lf 3449251) (lf 9372026939125384740892)) (node (node (lf 1433647) (lf 8560181039900245147660) (lf 1433647) (lf 1433647)) (lf 14832738461) (lf 3457353) (lf 7896026214343152943150))) (node (node (node (lf 9740205152083120300036) (lf 9372081014206750490710) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12685107381) (lf 7248166934) (lf 12685107381) (lf 12685107381)) (lf 201219084238894) (lf 1143993478645309456)) (node (node (lf 1252030385236410391) (lf 141298384650278) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 14564270279) (lf 891802893421166628) (lf 14564270279) (lf 14564270279)) (lf 1702429936701104218) (lf 1144026463994478659)) (node (node (lf 125355869667493) (lf 693629112761401352) (lf 125355869667493) (lf 125355869667493)) (node (lf 1531287651155116117) (lf 1098989367538319434) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 3277079) (lf 9150666011339979096094)) (node (node (lf 16174686383) (lf 693632411296284686) (lf 16174686383) (lf 16174686383)) (lf 17114587295) (lf 3514795) (lf 9372080992216517935150))) (node (node (node (lf 5033287691) (lf 1157560353292206088) (lf 5033287691) (lf 5033287691)) (node (lf 12819325087) (lf 7453223280784909303834) (lf 12819325087) (lf 12819325087)) (lf 68727597867093) (lf 1080950779503992862)) (node (node (lf 10404368998033204142090) (lf 1157552660871446598) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 119860593524939) (lf 1044926379994791974) (lf 119860593524939) (lf 119860593524939)) (lf 1153060609606779068) (lf 1117024657037197379)) (node (node (lf 22542605918217) (lf 1098953083654127624) (lf 22542605918217) (lf 22542605918217)) (lf 8120901657) (lf 3260709) (lf 7600896320263237877800)) (node (node (lf 16443154597) (lf 7305658328797149446158) (lf 16443154597) (lf 16443154597)) (lf 1990885) (lf 3342701) (lf 9298086854736732602422))) (node (node (node (lf 43432789811215) (lf 1157562552718147598) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105533) (lf 1098962979258777626) (lf 2105533) (lf 2105533)) (lf 69826975031351) (lf 819749694678155308)) (node (node (lf 14832345243) (lf 141303753916524) (lf 14832345243) (lf 14832345243)) (node (lf 5302181903) (lf 9076897053841562697766) (lf 5302181903) (lf 5302181903)) (lf 2105597) (lf 8855364976076177129488)) (node (node (lf 8560081976655523119240) (lf 6124958620587021942796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 16846151899) (lf 3391797) (lf 9150666016837537234984)) (node (node (lf 8120639543) (lf 9002902898769591320590) (lf 8120639543) (lf 8120639543)) (lf 1908841) (lf 3424633) (lf 9371864833728054919240)))) (node (node (node (node (lf 1171593) (lf 9150548944137946316878) (lf 1171593) (lf 1171593)) (node (lf 12685107355) (lf 90167201529878) (lf 12685107355) (lf 12685107355)) (lf 68727060930605) (lf 783705503086960656)) (node (node (lf 7674638256168252850312) (lf 1157562553523453978) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 127007486189767) (lf 747687705345048612) (lf 127007486189767) (lf 127007486189767)) (lf 113643749955257345633878072) (lf 1135007169977540662)) (node (node (lf 303139) (lf 9002650693891923230728) (lf 303139) (lf 303139)) (node (lf 14027432137) (lf 1044943972449714246) (lf 14027432137) (lf 14027432137)) (lf 3178761) (lf 7600842271570151194654)) (node (node (lf 12819226791) (lf 9076707888363561631756) (lf 12819226791) (lf 12819226791)) (lf 6376087583) (lf 3260747) (lf 9150485876150976970798))) (node (node (node (lf 13490069641) (lf 9372081028500401651824) (lf 13490069641) (lf 13490069641)) (node (lf 12685058205) (lf 108858899480598) (lf 12685058205) (lf 12685058205)) (lf 111225898279994892218925104) (lf 927825091357073432)) (node (node (lf 1253401) (lf 141298385125414) (lf 1253401) (lf 1253401)) (node (lf 14027399305) (lf 8560199067492894195748) (lf 14027399305) (lf 14027399305)) (lf 139105067032763) (lf 1135020364117164099)) (node (node (lf 1324083581899038754) (lf 9002704737087451774984) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 48934106488855) (lf 9224480033421971603530) (lf 48934106488855) (lf 48934106488855)) (lf 3424537) (lf 7379481348182792060968)) (node (node (lf 11879653521) (lf 9002704740385986658318) (lf 11879653521) (lf 11879653521)) (lf 1827025) (lf 3228003) (lf 9150666023434607001652))) (node (node (node (lf 24740957921293) (lf 1157559254048997388) (lf 24740957921293) (lf 24740957921293)) (node (lf 17114325175) (lf 9076536759274302636058) (lf 17114325175) (lf 17114325175)) (lf 1675407239156768820) (lf 1134993975837745182)) (node (node (lf 102265185861787) (lf 1157562556476244038) (lf 102265185861787) (lf 102265185861787)) (node (lf 1679437) (lf 1125991174495420454) (lf 1679437) (lf 1679437)) (lf 8523833439) (lf 1144046255204073539)) (node (node (lf 89462576903014139050622984) (lf 9002902895471056437256) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 16711885001) (lf 3211559) (lf 7896107275837910876200)) (node (node (lf 30239992635415) (lf 9002758783581515202574) (lf 30239992635415) (lf 30239992635415)) (lf 1908965) (lf 3309935) (lf 9298122883533751631926))) (node (node (node (lf 9961593105863934074890) (lf 141300532297750) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 2105505) (lf 8560181047596826542106) (lf 2105505) (lf 2105505)) (lf 1684415537855774774) (lf 1135001672419401772)) (node (node (lf 1302559) (lf 1157562559697469558) (lf 1302559) (lf 1302559)) (node (lf 122609439695047) (lf 108858899480626) (lf 122609439695047) (lf 122609439695047)) (lf 3187075) (lf 9372080975723843518480)) (node (node (lf 12550791341) (lf 909804095509020684) (lf 12550791341) (lf 12550791341)) (lf 16846119115) (lf 3408193) (lf 9372080988917983051816)) (node (node (lf 8120639513) (lf 9076707889463073259534) (lf 8120639513) (lf 8120639513)) (lf 66527500509225) (lf 3539321) (lf 9371873840927309676616)))) (node (node (node (node (lf 1630351) (lf 9298239990318203011150) (lf 1630351) (lf 1630351)) (node (lf 16845856923) (lf 91262820859926) (lf 16845856923) (lf 16845856923)) (lf 1639378441399271468) (lf 927820693310300176)) (node (node (lf 1278104) (lf 1157536165915082788) (lf 1278104) (lf 1278104)) (node (lf 127008023109831) (lf 891802890870865956) (lf 127008023109831) (lf 127008023109831)) (lf 9445854497302812229816) (lf 1080966172666970147)) (node (node (lf 29139809902597) (lf 891787497707847688) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027399313) (lf 1098987168515063878) (lf 14027399313) (lf 14027399313)) (lf 3195149) (lf 9371783745845017919518)) (node (node (lf 3288719377) (lf 78068681195534) (lf 3288719377) (lf 3288719377)) (lf 14967070927) (lf 3391829) (lf 9298086850338686091310))) (node (node (node (lf 92919001391241) (lf 1157502079175065608) (lf 92919001391241) (lf 92919001391241)) (node (lf 16980091037) (lf 1044946171204288534) (lf 16980091037) (lf 16980091037)) (lf 1153054011328954544) (lf 783712100156727324)) (node (node (lf 972878685320454280) (lf 141300532297778) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8560262142083443769480) (lf 9224281854147646013476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1135045111048782010) (lf 1080981565829988387)) (node (node (lf 11745435815) (lf 7453223270889304653832) (lf 11745435815) (lf 11745435815)) (lf 14967038151) (lf 3293467) (lf 9371729708147047514152)) (node (node (lf 1378131176279400482) (lf 7305649321597894688782) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 2105565) (lf 3178857) (lf 9150485880549023481910))) (node (node (node (lf 95118293082253) (lf 1157516373229092878) (lf 95118293082253) (lf 95118293082253)) (node (lf 499761) (lf 7453232287984164061210) (lf 499761) (lf 499761)) (lf 1135043461982863540) (lf 783718697226534947)) (node (node (lf 1286173) (lf 1157559258209747018) (lf 1286173) (lf 1286173)) (node (lf 13758980237) (lf 9002902911963730853926) (lf 13758980237) (lf 13758980237)) (lf 1153061709118423230) (lf 1144052852273938499)) (node (node (lf 101716168335525) (lf 909801898767892488) (lf 101716168335525) (lf 101716168335525)) (lf 67626206978123) (lf 3424553) (lf 7896134297435675148328)) (node (node (lf 135802102669479) (lf 909805195020877838) (lf 135802102669479) (lf 135802102669479)) (lf 1876133) (lf 3277173) (lf 9372062982216054931510))) (node (node (node (lf 13892837519) (lf 17247862806) (lf 13892837519) (lf 13892837519)) (node (lf 15369609417) (lf 9224263834251578359834) (lf 15369609417) (lf 15369609417)) (lf 140204310192311) (lf 1135002771930857507)) (node (node (lf 999887088878043278) (lf 7305541231908302716936) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8191291231262545068174) (lf 1044946171204288562) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3252619) (lf 9371765728147973521432)) (node (node (lf 1523886) (lf 7305649320498383061004) (lf 1523886) (lf 1523886)) (lf 9224371956933029609626) (lf 3522881) (lf 9371765739143089799212)) (node (node (lf 16711622839) (lf 738675003700232214) (lf 16711622839) (lf 16711622839)) (lf 1621361843598065704) (lf 3277179) (lf 9298239987019668127816))))) (node (node (node (node (node (lf 548869) (lf 1144026463994544204) (lf 548869) (lf 548869)) (node (lf 16711622825) (lf 1044919782924828694) (lf 16711622825) (lf 16711622825)) (lf 9150666052579048063176) (lf 3441021)) (node (node (lf 9346855575561) (lf 1157516374034399258) (lf 9346855575561) (lf 9346855575561)) (node (lf 1867980) (lf 9003056027753991962650) (lf 1867980) (lf 1867980)) (lf 9372063017957162926262) (lf 1116991671687995444)) (node (node (lf 270365) (lf 5682236760618164142088) (lf 270365) (lf 270365)) (node (lf 7583965263) (lf 1108013059601662002) (lf 7583965263) (lf 7583965263)) (lf 3326211) (lf 9371783744745506291740)) (node (node (lf 12684992677) (lf 891789696731332620) (lf 12684992677) (lf 12684992677)) (lf 16980353243) (lf 3260743) (lf 9298276000423524368428))) (node (node (node (lf 40133852274697) (lf 1144052852273938516) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107765) (lf 108856349179926) (lf 8389107765) (lf 8389107765)) (lf 201219084517454) (lf 1116971880478695440)) (node (node (lf 47830836387863) (lf 1157562554194542628) (lf 47830836387863) (lf 47830836387863)) (node (lf 57729259986953) (lf 1125990074983792676) (lf 57729259986953) (lf 57729259986953)) (lf 69827377979451) (lf 1117004865827602499)) (node (node (lf 99517413531813) (lf 1125974681820774408) (lf 99517413531813) (lf 99517413531813)) (node (lf 1982682) (lf 9003056054142271029322) (lf 1982682) (lf 1982682)) (lf 3440913) (lf 9150512888952648220702)) (node (node (lf 11879702701) (lf 1107963581577740302) (lf 11879702701) (lf 11879702701)) (lf 14967038111) (lf 3375457) (lf 9298239972726016966702))) (node (node (node (lf 1812045835) (lf 1157552656710696968) (lf 1812045835) (lf 1812045835)) (node (lf 8523341855) (lf 6125057707475405668378) (lf 8523341855) (lf 8523341855)) (lf 2023667) (lf 927828389891694622)) (node (node (lf 50031738724379) (lf 141303753916466) (lf 50031738724379) (lf 50031738724379)) (node (lf 12175256454401242972170) (lf 9224480012531250675748) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 114852675792886373586534460) (lf 1135026961187029059)) (node (node (lf 1384489) (lf 891787497708077064) (lf 1384489) (lf 1384489)) (lf 8120901719) (lf 3178789) (lf 9150404808059149271080)) (node (node (lf 93091568025198314593337380) (lf 9076536752677232869390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 548899) (lf 3195245) (lf 8043708257722201391158))) (node (node (node (lf 112161730035853) (lf 141296774512654) (lf 112161730035853) (lf 112161730035853)) (node (lf 2105535) (lf 909811792090644506) (lf 2105535) (lf 2105535)) (lf 69827109511255) (lf 1116985074618007587)) (node (node (lf 10478164998020239958028) (lf 1157560359734657128) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 5302214727) (lf 9002920926362240368678) (lf 5302214727) (lf 5302214727)) (lf 1056889) (lf 9371765723749927010320)) (node (node (lf 128104447385737) (lf 639588114377064460) (lf 128104447385737) (lf 128104447385737)) (lf 16846135515) (lf 3277107) (lf 1080956277062533160)) (node (node (lf 1107989974287311014) (lf 1125977980355887118) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16577781927) (lf 3309943) (lf 9371927876426256826426)))) (node (node (node (node (lf 872488965) (lf 9372062994310682837068) (lf 872488965) (lf 872488965)) (node (lf 67623924949019) (lf 90163309215766) (lf 67623924949019) (lf 67623924949019)) (lf 9150666052579047833768) (lf 684626312694005776)) (node (node (lf 6493974569610265067656) (lf 141297579819034) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1468220762355195970) (lf 747687701452734500) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 66528440393817) (lf 1080963973643788342)) (node (node (lf 1319069) (lf 7305550239107557474312) (lf 1319069) (lf 1319069)) (node (lf 14027448525) (lf 9002920943954426413126) (lf 14027448525) (lf 14027448525)) (lf 3482023) (lf 6715371534432717832222)) (node (node (lf 34637770711055) (lf 9224263826554996965388) (lf 34637770711055) (lf 34637770711055)) (lf 16980353181) (lf 3162443) (lf 9150404811357684154414))) (node (node (node (lf 9740205152083657170948) (lf 9372026973210245202010) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12685107373) (lf 137447141163030) (lf 12685107373) (lf 12685107373)) (lf 7584194665) (lf 711652308504789016)) (node (node (lf 1252047977422454807) (lf 1157533967026012198) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 15638012103) (lf 9002902910864219226148) (lf 15638012103) (lf 15638012103)) (lf 1702428837122097210) (lf 963883575726948387)) (node (node (lf 125356406538405) (lf 7305604282303086018568) (lf 125356406538405) (lf 125356406538405)) (node (lf 1531287651155116117) (lf 1107996566927278154) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 3293463) (lf 9298239963929923944478)) (node (node (lf 11879686313) (lf 7305604285601620901902) (lf 11879686313) (lf 11879686313)) (lf 106390194915959185433296928) (lf 3539297) (lf 9371765743541136310324))) (node (node (node (lf 5033385995) (lf 1157503178955145228) (lf 5033385995) (lf 5033385995)) (node (lf 17114325179) (lf 8560027925209495666714) (lf 17114325179) (lf 17114325179)) (lf 68727597867061) (lf 1080950779504255006)) (node (node (lf 10404369013426501148682) (lf 141300532609094) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13826097355) (lf 91266713272358) (lf 13826097355) (lf 13826097355)) (lf 1153060609204125884) (lf 1135039055815114787)) (node (node (lf 57727112241189) (lf 1107960283043086344) (lf 57727112241189) (lf 57727112241189)) (lf 14564384969) (lf 3309861) (lf 8855274917277769089064)) (node (node (lf 1098981675520925860) (lf 7453232281387094294542) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1990887) (lf 3211631) (lf 1144014369366638646))) (node (node (node (lf 43433863553039) (lf 141297579147286) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515697) (lf 1107970178647736346) (lf 1515697) (lf 1515697)) (lf 1684415537923154006) (lf 963864884028997667)) (node (node (lf 12684861581) (lf 141304022384748) (lf 12684861581) (lf 12684861581)) (node (lf 100948774286038799349235726) (lf 9224471006431507546150) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2105593) (lf 9150512881256066826256)) (node (node (lf 8560118005452542083208) (lf 7305550241306580729868) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14967070875) (lf 3391803) (lf 9298239969427482083368)) (node (node (lf 8120639541) (lf 9076689875064563744782) (lf 8120639541) (lf 8120639541)) (lf 66528037642313) (lf 3449251) (lf 8855365006862502707272)))) (node (node (node (node (lf 1368201) (lf 9298122896727891165262) (lf 1368201) (lf 1368201)) (node (lf 16845873339) (lf 1098968476816801814) (lf 16845873339) (lf 16845873339)) (lf 62129722466349) (lf 819734300642795536)) (node (node (lf 7674638256168252833928) (lf 90163309215777) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 13893181639) (lf 9002758795676143108132) (lf 13893181639) (lf 13893181639)) (lf 136905775554793) (lf 1144014369366499382)) (node (node (lf 319523) (lf 9076437670186895654920) (lf 319523) (lf 319523)) (node (lf 16174948557) (lf 9003056051943247773766) (lf 16174948557) (lf 16174948557)) (lf 3260681) (lf 8855220868584682405918)) (node (node (lf 11745419407) (lf 693632409685639182) (lf 11745419407) (lf 11745419407)) (lf 6376054863) (lf 3293515) (lf 9298077843139431333934))) (node (node (node (lf 11342651529) (lf 9372081032898448162936) (lf 11342651529) (lf 11342651529)) (node (lf 16980091061) (lf 1098987168514752534) (lf 16980091061) (lf 16980091061)) (lf 140753663492304) (lf 1116976278524944408)) (node (node (lf 10330573028833030774806) (lf 1157559255793827878) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 15638143177) (lf 909817291930681380) (lf 15638143177) (lf 15638143177)) (lf 1144052860663513306) (lf 1144027563506122787)) (node (node (lf 1324087979945549858) (lf 9076491713382424199176) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 65426780905495) (lf 3490073) (lf 7600842277067709333544)) (node (node (lf 16174686377) (lf 9076491716680959082510) (lf 16174686377) (lf 16174686377)) (lf 2105567) (lf 3260771) (lf 9372026952319524274228))) (node (node (node (lf 42333143965709) (lf 141296773808142) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226783) (lf 9224110711864247484442) (lf 12819226783) (lf 12819226783)) (lf 1675407238955171892) (lf 1134993975838007326)) (node (node (lf 119857371906203) (lf 1157552661139882058) (lf 119857371906203) (lf 119857371906203)) (node (lf 59928551710733) (lf 7453376409769309945894) (lf 59928551710733) (lf 59928551710733)) (lf 115457138711704186634616894) (lf 1135043453861691459)) (node (node (lf 89464347826477860678582280) (lf 9076689871766028861448) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14564270233) (lf 3260711) (lf 9371846801737359360040)) (node (node (lf 65424633258023) (lf 9076545759876487626766) (lf 65424633258023) (lf 65424633258023)) (lf 15638241445) (lf 3457393) (lf 9150666024534118629430))) (node (node (node (lf 9961593105864873598986) (lf 141300800765974) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9445588753034933305504) (lf 891797395863027738) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136905775308983) (lf 927837185984806947)) (node (node (lf 17044242358287) (lf 5239505895649074839560) (lf 17044242358287) (lf 17044242358287)) (node (lf 113813078204559) (lf 1098987168514752562) (lf 113813078204559) (lf 113813078204559)) (lf 3195139) (lf 6198817661073102192664)) (node (node (lf 12483674284) (lf 6051225687487578062860) (lf 12483674284) (lf 12483674284)) (lf 14698504347) (lf 3440961) (lf 810742496564248620)) (node (node (lf 12416639157) (lf 9003056021156922195982) (lf 12416639157) (lf 12416639157)) (lf 1621361844068098120) (lf 3187075) (lf 1135017065582329928)))) (node (node (node (node (lf 1630375) (lf 9372026966613175435342) (lf 1630375) (lf 1630375)) (node (lf 1126004373065261210) (lf 891803990382395414) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8523751503) (lf 963849490866135056)) (node (node (lf 1474712) (lf 1157552658589745188) (lf 1474712) (lf 1474712)) (node (lf 14430101703) (lf 909817289648783396) (lf 14430101703) (lf 14430101703)) (lf 9445854497302006923448) (lf 927851479636181027)) (node (node (lf 10773132750418941878306) (lf 909801896485765128) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 16174948497) (lf 1126008766681940038) (lf 16174948497) (lf 16174948497)) (lf 3293453) (lf 9150485867354883948574)) (node (node (lf 7583703087) (lf 891790796242731022) (lf 7583703087) (lf 7583703087)) (lf 17114587355) (lf 3424597) (lf 9371873826633658515502))) (node (node (node (lf 110511187435657) (lf 1157503178686709768) (lf 110511187435657) (lf 110511187435657)) (node (lf 1564735) (lf 111057922768918) (lf 1564735) (lf 1564735)) (lf 16577896691) (lf 756691601501478942)) (node (node (lf 1269787) (lf 141300800766002) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 9224416962136467374116) (lf 1663051) (lf 1663051)) (lf 1144052310303523002) (lf 1117010363385823299)) (node (node (lf 15503532199) (lf 9224110701968642834440) (lf 15503532199) (lf 15503532199)) (lf 16577716439) (lf 3375389) (lf 7379517376979811090472)) (node (node (lf 1378133375302656034) (lf 7453223274187839537166) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 1777873) (lf 3211625) (lf 9371846809433940754486))) (node (node (node (lf 112711552868493) (lf 141296774037518) (lf 112711552868493) (lf 112711552868493)) (node (lf 96718788214909369626001440) (lf 8560036932408750424090) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1117027414004498612) (lf 837761893560287267)) (node (node (lf 33537051025421) (lf 1157560357721391178) (lf 33537051025421) (lf 33537051025421)) (node (lf 14027432077) (lf 9076689888258703278118) (lf 14027432077) (lf 14027432077)) (lf 1153061708849987774) (lf 7895963147455695224848)) (node (node (lf 92919941079177) (lf 9002920909869565952008) (lf 92919941079177) (lf 92919941079177)) (lf 67626072629275) (lf 3457321) (lf 8855364989270316662824)) (node (node (lf 104465954168998) (lf 1044913185855258638) (lf 104465954168998) (lf 104465954168998)) (lf 16577798375) (lf 3162487) (lf 9372080996614564446262))) (node (node (node (lf 13892968591) (lf 141303619682326) (lf 13892968591) (lf 13892968591)) (node (lf 15302492360) (lf 8560199061995336056858) (lf 15302492360) (lf 15302492360)) (lf 9372063017957968363734) (lf 1135002771931029550)) (node (node (lf 999903581619609754) (lf 7453115184498247565320) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 936862535504150670) (lf 1098989367538040882) (lf 936862535504150670) (lf 936862535504150670)) (lf 3260675) (lf 9372026936926361485336)) (node (node (lf 1417261) (lf 747674507313201164) (lf 1417261) (lf 1417261)) (lf 6241869909) (lf 3547567) (lf 9371864818334892130348)) (node (node (lf 12416622761) (lf 747682203089190934) (lf 12416622761) (lf 12416622761)) (lf 128108608430249) (lf 3342715) (lf 9372026963314640552008))))) (node (node (node (node (node (lf 286731) (lf 9298122895628379537484) (lf 286731) (lf 286731)) (node (lf 16711622809) (lf 1107970178647539734) (lf 16711622809) (lf 16711622809)) (lf 9150666052579048063144) (lf 3359103)) (node (node (lf 44531361898509) (lf 141297579343898) (lf 44531361898509) (lf 44531361898509)) (node (lf 1630279) (lf 9076843004048964386842) (lf 1630279) (lf 1630279)) (lf 9372058511608756486326) (lf 1135006070465912884)) (node (node (lf 270361) (lf 6051171642093026263048) (lf 270361) (lf 270361)) (node (lf 5436465169) (lf 1108019656671526962) (lf 5436465169) (lf 5436465169)) (lf 3350935) (lf 9371864809538799108124)) (node (node (lf 11611185293) (lf 909804095509250060) (lf 11611185293) (lf 11611185293)) (lf 14832853149) (lf 3293511) (lf 7600869301964008489006))) (node (node (node (lf 40134926016521) (lf 9150666042126304673878) (lf 40134926016521) (lf 40134926016521)) (node (lf 8389107757) (lf 111055640870934) (lf 8389107757) (lf 8389107757)) (lf 201219084517422) (lf 1134986279256350736)) (node (node (lf 47832447000599) (lf 91262820859937) (lf 47832447000599) (lf 47832447000599)) (node (lf 12101532535098593321030) (lf 7453376408669798318116) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 68727731871803) (lf 1135019264605519907)) (node (node (lf 125905692598437) (lf 6051225685288554807304) (lf 125905692598437) (lf 125905692598437)) (node (lf 16242131158) (lf 9076843030437243453514) (lf 16242131158) (lf 16242131158)) (lf 3211543) (lf 9371873817837565493278)) (node (node (lf 11879702697) (lf 6051225688587089690638) (lf 11879702697) (lf 11879702697)) (lf 17114587343) (lf 3408225) (lf 9298276001523035996206))) (node (node (node (lf 5033271307) (lf 141296371859464) (lf 5033271307) (lf 5033271307)) (node (lf 12819325111) (lf 738675004639838234) (lf 12819325111) (lf 12819325111)) (lf 2056435) (lf 963857187447529502)) (node (node (lf 50031738740763) (lf 141304022384690) (lf 50031738740763) (lf 50031738740763)) (node (lf 12175256455500754599946) (lf 891803990382493734) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1153060609606975708) (lf 1144034160575987747)) (node (node (lf 26940786663461) (lf 909801896485994504) (lf 26940786663461) (lf 26940786663461)) (lf 8120901717) (lf 3195173) (lf 9371765736944066543656)) (node (node (lf 12416622757) (lf 9224110705267177717774) (lf 12416622757) (lf 12416622757)) (lf 23757078562) (lf 3244397) (lf 8855364996966898057270))) (node (node (node (lf 1171471) (lf 1157559254183215118) (lf 1171471) (lf 1171471)) (node (lf 1548473) (lf 1044919782925025306) (lf 1548473) (lf 1548473)) (lf 69827109511223) (lf 1116985074618228776)) (node (node (lf 10537361549) (lf 1157562558757945448) (lf 10537361549) (lf 10537361549)) (node (lf 43435743043599) (lf 9076707902657212792870) (lf 43435743043599) (lf 43435743043599)) (lf 1056881) (lf 9150485859658302554128)) (node (node (lf 6789194545579406164104) (lf 5682236762817187397644) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 138003542139083) (lf 3309875) (lf 8855401018067335692328)) (node (node (lf 135252682399910) (lf 7453376396575170412558) (lf 135252682399910) (lf 135252682399910)) (lf 15503777959) (lf 3375481) (lf 9150666026733141884986)))) (node (node (node (node (lf 2483101701) (lf 9372081008709192351820) (lf 2483101701) (lf 2483101701)) (node (lf 11584834534455804051482) (lf 891802890870751254) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 9150666052578913616040) (lf 702640709056036880)) (node (node (lf 7674566190327676371080) (lf 1157559254988521498) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1468220762757849154) (lf 7305658340891777351716) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 113643749955258445950812216) (lf 1116992771199516707)) (node (node (lf 1319065) (lf 7453124191697502322696) (lf 1319065) (lf 1319065)) (node (lf 14027448521) (lf 9076707920249398837318) (lf 14027448521) (lf 14027448521)) (lf 3514795) (lf 7895963155152276619294)) (node (node (lf 3154436111) (lf 8560199054298754662412) (lf 3154436111) (lf 3154436111)) (lf 1826911) (lf 3195211) (lf 7600959373956556062766))) (node (node (node (lf 10268844169) (lf 9298276037806919712880) (lf 10268844169) (lf 10268844169)) (node (lf 16980091067) (lf 909835981346619414) (lf 16980091067) (lf 16980091067)) (lf 7584194641) (lf 783709901133471768)) (node (node (lf 1252047979033067543) (lf 1157536166049300518) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 13490512009) (lf 9076689887159191650340) (lf 13490512009) (lf 13490512009)) (lf 1702429936633724986) (lf 981897974504865827)) (node (node (lf 125356406571173) (lf 7453178234893030866952) (lf 125356406571173) (lf 125356406571173)) (node (lf 1761367) (lf 9076897073632771997770) (lf 1761367) (lf 1761367)) (lf 3326231) (lf 9372026940224896368670)) (node (node (lf 11879686289) (lf 7453178238191565750286) (lf 11879686289) (lf 11879686289)) (lf 1827037) (lf 3162467) (lf 9298059832039456702516))) (node (node (node (lf 1155085) (lf 141296639590412) (lf 1155085) (lf 1155085)) (node (lf 12819292335) (lf 738675008532152346) (lf 12819292335) (lf 12819292335)) (lf 66528305913909) (lf 1116979577059827742)) (node (node (lf 120409073885339) (lf 1157559257941311558) (lf 120409073885339) (lf 120409073885339)) (node (lf 14631403723) (lf 1098969576328544294) (lf 14631403723) (lf 14631403723)) (lf 2089087) (lf 1135039055815114819)) (node (node (lf 57727112241161) (lf 7453376393276635529224) (lf 57727112241161) (lf 57727112241161)) (lf 16711885015) (lf 3326245) (lf 9150422822457658785832)) (node (node (lf 1499191) (lf 8560036925811680657422) (lf 1499191) (lf 1499191)) (lf 16242229476) (lf 3244399) (lf 8855401025763917086774))) (node (node (node (lf 43433863667727) (lf 141298384551958) (lf 43433863667727) (lf 43433863667727)) (node (lf 2105529) (lf 1125984577425653786) (lf 2105529) (lf 2105529)) (lf 1684415537923153974) (lf 1080958476085649452)) (node (node (lf 14832345229) (lf 1157560360539963508) (lf 14832345229) (lf 14832345229)) (node (lf 114912858300615) (lf 909835981346619442) (lf 114912858300615) (lf 114912858300615)) (lf 2105585) (lf 9371873810140984098832)) (node (node (lf 8560118009301034123400) (lf 7453124193896525578252) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 138003676356811) (lf 3522875) (lf 9372026945722454507560)) (node (node (lf 3825541145) (lf 8560199055398266290190) (lf 3825541145) (lf 3825541145)) (lf 66528037642281) (lf 3473785) (lf 9150512912042392404040)))) (node (node (node (node (lf 1630345) (lf 9371909873022863589454) (lf 1630345) (lf 1630345)) (node (lf 12819325083) (lf 1107975676205760534) (lf 12819325083) (lf 12819325083)) (lf 68726792233005) (lf 900799095143424016)) (node (node (lf 12147990681) (lf 90168610930724) (lf 12147990681) (lf 12147990681)) (node (lf 127008023060679) (lf 9076545771971115532324) (lf 127008023060679) (lf 127008023060679)) (lf 9445854497302812360920) (lf 927843783054671907)) (node (node (lf 417827) (lf 693629111150755848) (lf 417827) (lf 417827)) (node (lf 14027432081) (lf 9076843028238220197958) (lf 14027432081) (lf 14027432081)) (lf 3326217) (lf 7896026205547059920926)) (node (node (lf 12819226767) (lf 738668406630432782) (lf 12819226767) (lf 12819226767)) (lf 8523604055) (lf 3342667) (lf 8855364992568851546158))) (node (node (node (lf 13490135177) (lf 141302814277665) (lf 13490135177) (lf 13490135177)) (node (lf 12684992669) (lf 1107994367903711254) (lf 12684992669) (lf 12684992669)) (lf 140753663492272) (lf 1134990677303123992)) (node (node (lf 84628054252200188107210760) (lf 1157560355305472038) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14564270217) (lf 9002920925262728740900) (lf 14564270217) (lf 14564270217)) (lf 1144052860663513274) (lf 136347495596099)) (node (node (lf 1324087980348203042) (lf 738665109035188232) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14564384967) (lf 3244315) (lf 8855220874082240544808)) (node (node (lf 16174686353) (lf 6125057700878335901710) (lf 16174686353) (lf 16174686353)) (lf 1810649) (lf 3309923) (lf 8855274924974350483510))) (node (node (node (lf 81000834017446539126980612) (lf 1157509776159227918) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 17114325167) (lf 747682203894595610) (lf 17114325167) (lf 17114325167)) (lf 1135043461982863588) (lf 1144001175226703902)) (node (node (lf 119859250954395) (lf 141300801044554) (lf 119859250954395) (lf 119859250954395)) (node (lf 14027432139) (lf 8560181054193896308774) (lf 14027432139) (lf 14027432139)) (lf 1153061709118619838) (lf 1144050653250650179)) (node (node (lf 89464347826477860678565896) (lf 9224263824355973709832) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 16711884953) (lf 3309863) (lf 9298077839840896450600)) (node (node (lf 65424633258007) (lf 9224119712466432475150) (lf 65424633258007) (lf 65424633258007)) (lf 2007269) (lf 3482023) (lf 9298239977124063477814))) (node (node (node (lf 10671497359) (lf 127554154201110) (lf 10671497359) (lf 10671497359)) (node (lf 581699) (lf 9002902905366661087258) (lf 581699) (lf 581699)) (lf 135805995245751) (lf 963865983540641827)) (node (node (lf 52228882915351) (lf 630578716099051528) (lf 52228882915351) (lf 52228882915351)) (node (lf 122609439694991) (lf 1107994367903711282) (lf 122609439694991) (lf 122609439694991)) (lf 3219847) (lf 7600770210677578252312)) (node (node (lf 1425580) (lf 7305604284502109274124) (lf 1425580) (lf 1425580)) (lf 16846119067) (lf 3473729) (lf 9150395803058917769260)) (node (node (lf 12416639145) (lf 9076842997451894620174) (lf 12416639145) (lf 12416639145)) (lf 1621361844068098088) (lf 3219847) (lf 8855401035659521736776)))) (node (node (node (node (lf 108862792384648) (lf 9372062995410194464846) (lf 108862792384648) (lf 108862792384648)) (node (lf 1548349) (lf 909818389160312854) (lf 1548349) (lf 1548349)) (lf 8523751471) (lf 1080943082922598416)) (node (node (lf 1474716) (lf 141298250907684) (lf 1474716) (lf 1474716)) (node (lf 15503909063) (lf 1044925280483164196) (lf 15503909063) (lf 15503909063)) (lf 9445854496202495295672) (lf 1080973869248479299)) (node (node (lf 10773096719422698307588) (lf 1044909887320145928) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16242131158) (lf 9224471024023693590598) (lf 16242131158) (lf 16242131158)) (lf 3326221) (lf 9298077834343338311710)) (node (node (lf 3288670225) (lf 909805195020648462) (lf 3288670225) (lf 3288670225)) (lf 14967070879) (lf 3359067) (lf 9150548926545760272430))) (node (node (node (lf 110512261177481) (lf 141296371154952) (lf 110512261177481) (lf 110512261177481)) (node (lf 8523341883) (lf 1098989367538040854) (lf 8523341883) (lf 8523341883)) (lf 16846332147) (lf 783713199668355102)) (node (node (lf 17044376608779) (lf 141302814277682) (lf 17044376608779) (lf 17044376608779)) (node (lf 12175256455500821782594) (lf 1107975676206350372) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 2072701) (lf 1144031961552699427)) (node (node (lf 12282355879) (lf 747672308289945608) (lf 12282355879) (lf 12282355879)) (lf 16577650887) (lf 3391773) (lf 7600878305864728363048)) (node (node (lf 1378133375436873762) (lf 8560027918612425900046) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 2105561) (lf 3260777) (lf 7896125297933001785398))) (node (node (node (lf 112711552966797) (lf 1157533965415399438) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564861) (lf 9002758790178584969242) (lf 1564861) (lf 1564861)) (lf 1135041812513980596) (lf 900812289283219496)) (node (node (lf 51129237069837) (lf 1157562556744679498) (lf 51129237069837) (lf 51129237069837)) (node (lf 14832738445) (lf 9224263840848648126502) (lf 14832738445) (lf 14832738445)) (lf 2105473) (lf 8855220860888101011472)) (node (node (lf 128104447402149) (lf 9076707886164538376200) (lf 128104447402149) (lf 128104447402149)) (lf 12765570287955624935450) (lf 3162419) (lf 9150512894450206359592)) (node (node (lf 1107989974287311014) (lf 78072573739022) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 15638257863) (lf 3211639) (lf 8855337977568157040698))) (node (node (node (lf 113811198828687) (lf 141303753916438) (lf 113811198828687) (lf 113811198828687)) (node (lf 1671368) (lf 9002920919765170602010) (lf 1671368) (lf 1671368)) (lf 9372063017957968363702) (lf 1144009971319816227)) (node (node (lf 8191210140627843104910) (lf 8559919828922833928200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 999913480378728590) (lf 1107996566926999602) (lf 999913480378728590) (lf 999913480378728590)) (lf 3285391) (lf 9372080980121890029592)) (node (node (lf 59927477723173) (lf 7305658327697637818380) (lf 59927477723173) (lf 59927477723173)) (lf 8389369941) (lf 3162439) (lf 1116987273641623596)) (node (node (lf 12416622745) (lf 84665750994966) (lf 12416622745) (lf 12416622745)) (lf 136904835899561) (lf 3375485) (lf 9372062992111659581512))))))
set_option maxRecDepth 524288 in
private def p19980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c4137832b0aba23a420083eb02e209ec0e5846088030cac2ae88e911c210045f0455d89d213b43ed84eb0fba112c3e6432b89d213ac3ee855d09da1f6c26f87cd08960d1c1bf85ef07d60caa2f7c4eb09d21f743e684ed0fb6112c13d84ef0fb2055c01084130ef609c41378171024a118421688e282af13a427687db09de1f6427587dd04e209bc0ab83eb07de1d1c2f7884702e2104c1ed877b024a1eb4230844d109117be27484ef0fb213b43ed815707de00e43a3408b81161496292850b0a6602e20abc1570abb13a427687db077e09bc0f98bed0a1b2eac37d415789d213b43ed87cd068e13ac3ee844b09de1f645f484110f82104c3bd84df04e209ac24985eb0a1614940ab884517c6212437283d10346118422b8be7079a0624092840682af13a427687db0f9a0d1c27587dd0896137c24985ef0a1a15742f5850b0a4a13bc3ec8be908221f04209877b04e209ac5f58be7031209ec15c811911c6055c23081250e8d2f9e027805d0dca04245f34bed83e207cc3a380410df52fae0d081a30e8e00fc3724be9908e0ae44704be78616022a5f2c22509892f8e1e0827304e2017404a4bc988960d1c1bf832b89260cac5e485e897c311045b94bdf8bea16ba5eec26b04ca0a7c10e4bd7888e2f5a5edc2e511a5144e2fa851297b3223409b4bd789d613a45eac4b506ee0a7a5c8c5590a872e44146424189d20e9c1e141eb868a13940f5824108d2097424885430ae903fe13283b501fd2f4e1e98284887713bc18c843a97a313bc21d4bcf85920bea2b9c57304b92f36216842897970c84191844706f52ea609d8198890b2ea4222847e890312041e684848a87142c2f540e18a86038202fc10d0716017c0784bc98c06166a303c6090c0d149e2fb8526978f05bc00e82ba978b11240e645378bc214da5e1c3d305052f061ed812c977f0d1c19644038806127a5dec3db025d2eee123817a9773043c5d583bf04e92ede22183ce976b08c40e64bb387c20f3a2a1c54304ba143c2bc4bb1871213325d7c1c702b604b25a1c52f16860f1a5d6c10f06aa02ea5d5c10f01752ea61f283e3003d138e11484e2974f17842904ba587b60f3a2eac33f064d138e271838104ba03942b986030a7d15de12e85d50bae15da5d1c0050002033429c84ff0b260b1a2fcc5e10bf12e8615682a08b8717d42e14b9f839604ba5cec88d02652e6e2d883c68e9f1554295c5d10a551d361e0827304e20174048474989de13b43a7874907da1d32279c44509e52e662d1858689f313e4005455196fe15425c6c4ef09da2e32281c00b0a03140c2804b97858e2d5414545078a0e15625cac55917270a3c5c8c5070b112e3e13b82e716c92cfe08a8b3f026d1f5627784ed07e20fcc3ea4b8d87e20fcc4134b8b8bc2164214fc4eb09d20a7c22384b489e313c40054b7d822a2df25c4c1d910e1153e283854e970f0b6c1424b4f80162d3c0914b85828a04aa5b7c423083e1f1a346c1150d192d1627784ed09d21f6c3ea841d0f9122361e385530bee16c2346c18f026d0a7e098811509d613a41378265088e0dcc25b8209053e13cc0ef888d16de1a3446e827916691a3608a84ef09d22cec0df868d0d2a158420f8b4496df07545bc4b5b829a04d25acc2e511a12cee08a81d5166b0f1c5b781be911b22f413c8359022a13ec44388bd009a09e459d82c705d2006c42e44f389da13a4137826503ba11fa14fc373053e221c45e804d07920d645ad429f888e0dcc27584e9096e04c41ac888d041213cc5ac8115053e074c59a429f853e0704223837309d613a425b8359111a082427983c9022a04b40a28135167f154c27b8561037d0a7e223837309d613a425b8359111a0eec098820909e62d64135827301e20a7a59ac37306b22cd45c3804d10e90a7e1048115077e09cc137809b06460cbc14f80bb00262cfc0e98b8710aa012c43a4b3f967a04540dc8b850ac2063c27b886110be160459f4b8790ea213c16a8b74970b04540dc813717072d042b041bb8376158427b855302692de60e9887e96b30f241388265030e04ac0bb819907920f041df82830072006c1fe82ba89e70f2408a826f04d62dcc0e684f311b62de45ac88ef16fb07540df4b5991b604c427783c1076a09c413783e307ba0be4467816916b2238c172842d0eb92de613c8b788d0716d41e344f389de13ac5be889b03862ddc2af856509e613fc2a285b5078e001434186870826048a5bec279078e16d427f856517060f245be4b8396ee2dd40268882911b223446b4b818abe2dfe2fa8544911b0f244468b5b96b62df6169828496f72ddc5bccb6f078d2236026888c96b709e408a8b5a96ef070c0de45198bea14625bac27916b52dce27684eb08ad2dc60de8b6f8b6a2db62e8856496d7178427c4b6988d61ea25b3c469103d2d8e0268b6296cb13ec1634b63878e0b942db8b61858e2d7e2d1859496bb226c0a688d496b713ec1624b599142053447144fb89f616425abc28f16ab2d242c74b5389da13a419f847c96a309e41e34b4f8a8a17d42784b4d878e0a3c5a5c5b1169317dc2c044fb89f62d1e2d983c68f0f13b427587870f3211343cd4b4589ee154c09b4b438a0e16e25a0c5f70aa52cfe172828e967b09dc13c88c89677221c45e88bb04f2013417282c69673045409b4b37822e06ea59ac37710d9) (ReplayFast.packedGroup 6 0x116c43e437f9116122c448430987b6096e0c3812a81cb13ac27484ef01ca20ca113c3d717c1067e10e87e882ab09bc13581cc816f0f4c202408b89de13a427683b504e609c4137826500360074080816f02ce1cbc1ef83d5100a10144148295014a2074035885480b7067c01184e909da13bc41881f30696041c26f83c1077e14cc2ad85eb016e00dc15d83eb02aa12440988463101100de27784e9076a09cc13282950036207441e810100d61cba017c4e909da13bc418802f0dfa07cc1a5804f09d620cc135803704b608a4113870b0f06039c02f805b01c21bc4184808b004a008c3fe876f17a61aaa01bc4e909de13ac419803701cb0dfc411408b820e022a01bc4e909da13bc418802f0dfa07cc1a584df0fc2006c0098019101a0fac07284910926118c2248809006d039627484ed09de20c401786fd03e60d2c083804f09d620cc1da827304de09942f485f10a12143c29f853501ca02d438580e701fa1cbc0518746901b0f041df827104de05bc15d84f6901313bc27483bf076a09bc132834103ca20a405381568fc313a4277802f0dfa0efc1da827304ca040439787e110120294414880506821114406802f09d613a4277883309da20c4411809b0896039c44780f510cd20361eb8b72901313a427684ef106200bc37e81f30696041c02784eb1066137c1dd83b510ea02d401b85310892142429f860101ca130c38584a101ce0dec436835d10591f8616d87e0900b13bc27483c104e609c414e80170532207404987fd0de20094035883c8fc30cac3f082ce806f13a427684ef106213ac419803710f91f8627484ef076a099413981010e5e13ac41984ed10620dd4411844b111e219c07a887c89c713ac27484ef106613b441880378896208a017c27104de09ac1328bb9009e13bc27484eb106613b44188035006e1f8401780130ede10343aa872f0de207c441b887910c6067c07c80f509c6222c073870a891f07cc24780b90be21fae2d585348e430fc439040e5845203923acc44d17c9074646188b504de099443e81dd03a11d5627784e90eaa0fb43ac475589de13a43aa87fc80f30f04139827100f202423f0c3bf076a09cc13782651756004c08047db85ca207a3ecc4ef09d613a439884110e5d1f3623987c18ac2177e2fb85de8f7b083459a47b18226045c44c47ad89fa002a3bec87b118209bc13281e111d61dee0eb8156837704540dd4225918223ac137826504491d661f9876e8eab0fbc3aa409789da13ac04b845a8e43009c422470789da13ac274883508d220aa1ecc1cb07b2026401a812c8df709c4137826b04ca00545dc44f789de13b420684e910621bf43b787fd07e600a442241ed918a2de445b40e1865603820e2c21d02f5038627484eb101e03841f581c509da203426f826f04d607343d881ed17922012207c2b90501058627784ed07c2058420341d183a6055a070c1c509ee13a41358271031213b440684ef10121bec3ac83ef106e06840f8804f09d6203c26f83c104e61c8405e80e70e0e018c11480e103a2005420741d1917e09bc13288b103a21d1e0ee81568e4313b4274880d09de202437d875907de22fc445872111620a7c5ee88e7041a1f82390c4ed09d2203427788090df61d641f7888b076a09cc132801910f203f443180f50e411bee0e286e984e209bc0b8801502d114960f9852489ef13a4276880d09d6203c27788090efa104c47083ed07de1fac3558758838b13a4276880d09d6203c277880909ee1d641f781c50efa04ac20983d511c11b965a583c6838b061c27684e9101a13bc40481c507de1d6427bc4f7024e0a12355c3c1077e09c41378039178d15ae00e816e89ef13dc27484ef101213ac407877d082623a41ec8b9e89ef13a4276880d09d61aac40741c589da13a440684eb101e13bc40481c50f6213dc2b581250efa104c35588e88ad713a4276880d09d6203c2b586ab88962012354c4eb09d207545ea88f28b1713ac27488c1115613045ea88c68ad7162c27783d509da101c27b86e9118513de27481c503961ec21fec3d509de13b41f0815f080d089637288b2838b13b427581c10b160f540e2844108b1071627484eb101e13b440681ed044a11340e0858b07aa046435486ab09be1bec0e2856b0a1217a424983490fd60f1c09683fd09ed1bee2c584ed09d22034275880f089a1aa435586e909ee0f1a374c26f04ca0f841ee88b511de1b960ef85ef83aa055a27bc5b109ee16042a984ed09d22034275880f089a20e4112858b07aa1aa435584ef10120f041398271080e10140a2816502be0a8c04a88b50dd204cc09a81a303d60a3415688ce8b1713a4275880f11c21aa435584ed101a162c471844d0982239c22384eb09d212dc10483c716e222fa2ebc565037916be2d783c68b1713ac27681cb08b5103e00c8092881b103c1e4840c8abb0f9c47581d9116511862eb858a88b711841e5845a8a1b09c4137801302dd055e27484ef0fb213b43ed81570f7a0fb427587dd0f9a112c200c28317860f5c471415789d213b43ed84ef0fb213ac3ee81570f8210443e6844b11d20cae1eb828482af13a427787d906561d1c0ab802109d61f741df826f0802104c3bd8be30dca008c286440189d613a43ee84ed0fb61f3422584ef0fb20cac3a383ef11c223a41e88be08657055c01084ed09d6)) (q (ReplayFast.packedGroup 6 0x14461978b4c8a1f09dc147800b0b0217dc27a450989de13b428487d50f720fbc3dd450b83da07545c4450989de13b43a1874507da1cf227fc88d026913f63e7874107de1f4227bc75d0ebe0fb43a844e389da13a43aa8770898b134421544c397b6231c46983bf076a0d04440833503ae1f0a0e8c4ed09d20742249c4ef09da1e643cb83ed0f1d123e43c88bf09a21dea0e8c1d1091e119c232878a891f13a427681d102ae11a43d044858bee173201bc26f04ca077c01b815688ef0fb43b4445b8b720f1a219c82f0eda0fcc3fd440f87820efc00982ba87b312a425380328777107436f806b0e290e4e2118421005d0d862d98b50869704545ce434789de13a43938723083e1c4a196c78f0fe6107c3f6431d81ea01d40058b6b0a410c2e0d7809085db0e7426e41d18f1a2da43cf41b9863a06dc049419f8476132a07bc30d179d039618983830785038e1e9840e818b0ebc1d982e0817f0d341d0830f078502d622083248113110c25b407b972204d2019c4e909d609cc1378033077e004c05d86ff003201ec05b83eb09da20d41da826503ba1f7404480a710560d041ee84f281130d2c0f9810709be02d4438886f0a6a07542d585f1092101ee019806709d613a42768835005e0f041df80bf104a0d1c06283ed07de20043b982bb007e0104010807b0de61bfc084830b0a4a0222062c0bf006613ac274827307820efc138826f0026006442282bb02de02ec400877300521bfa060c2e104fd02fe00d8032816f13bc27683df055a02da045c3e3088a2d4a03dc02f09d613a40d081a30ee600fc3794033876a09940198015002e0f0413883010332022a019c4eb09d200cc400827307820efc1da827104de099404986f300f6007405d81010dfe1cc4012883d00d206643d5407b805e13ac27484ed106a00cc40083ed07820ed405f8863119601ec46a82fb05ce208205fc3c104e200cc27784ed076a099420683011752022e27584e9104200bc21087aa80f713a427583c104e209cc04986f3005e13b441a803310020fb44318845011602141ed828105b62142019c03309d613a441084eb09d200bc27683bf076a09c413284210f56066437d813f002a007437f87dd090a01ea019c3c1076a0a54180403189de13b413983c104e2024c01980310819026613983c104e20254009809080f70d0403d409787820ed417f408b805e13ac27483c1077e09c4137817105761dcc390880080f713ac27487071056029c43f407987ce0f7c458805b885a22ca02ac3d7079d00f601e87090e0a031c380403d807a1c6c06187e480a30fbc0f88577086500f606280c10e5100de45888e5006b075445f402f805e005c27484ed09de20c401a870b09c600dc04b86fd020e00bc01084df0696123c23183bf076a09bc132801503ca0d042874037805e138c00a81d0805f138c0178037007a214a01bc4e909de00d4385809700a213a427786fd078209c4139802f012a1bc4045876f09ee008c01b405189de13a401a870b104603942768831012e1bf40f9834b09c6137c1e083bf07ae0cb4141859b057614241f585e9092500f627484ef078209c4139802f012a1bc42718849010a219c271801903a100d627484ef104600d427584e909de20cc114838109da20c426f83bb076a09cc132844b068e00f405e80fd0e5e030c416837b0942014201ec4e909da13bc4188347007900d627784e9006a01541ba882c807b13ac41982290702041401e405586b200d406d83b504e6099416880d500f60402029c26f04ca07741f281e0806b0af427784e9006a20b427484ef04ca0ed413980fd0e5e0e4c06184eb106608a41c0810504d6038c29e85110b3e0d8425084a7033d00d601a84e3044e223a01ec44b01c600f42a040518986181401ec50b0b3a0cb201ac4e909de09941da803504e603f439780f5005e09c4137826b00a2014c07082cd00f21bc402a884d002600645dc883b02ce00f437e4053857a13bc27482c900a62072028c03501ea036c1df826f00b601445d584e307b2219a028c4ef09d21b4c3688035017e0f041388273005e024437880f5109a014400584fd09fe159406080db0dfa026405181c10372217202dc4ef09d209c4137826b04ca004c00d801917721bf440680a5014620241ea882902ae0f7423b83ce80a713a42778265076a00d413980fd0e5e02fc07b80f5005e0f04138826f04d6014c2ff86010c0a1444284850b0b32169c1768013003202545dc81670de21bf43b7805b09ed0bb627584e909de20cc1c08105005e1b4c36884ed1062137c1e0827304e2024442688590de20044183800b075a0bb428283450692150a029c4e909de00bc275883309da20c4138826b00a606243c1822702aa1ed422688a10302214a029c4eb09d213bc4198229070213b441884df04de09ac3ac84c5178a1ed201dc3db050500d601a850909d213bc01d8822807b008c3b7403b89d213bc2cd84eb10660e04276883108962efa01ac4e909de041427688310a6200d437e834b03e602d201ac4e909de116c3da85e909da20c4138826f04d609945dc84e310fa208c0e58347007607c401a876e807709bc271802f109e09c4132826b177213a427684ef1062137c249803b0de2014c0c48782807700ec01e87548a1f20a4234815688b713ac27484ef106613b4418844d0382) (ReplayFast.packedGroup 6 0x13b4274827302ee00d40e883df07c622dc472818f08660a4c2e682e911ba0b34369874d01fe0eec2dc41d1806a014403383c1076a07441f488b707ba0c0429f85cd11610fa60e8803502f6014403384ef09da13ac27483c1076a2f5c5ee83010da62cf42a0879d0b9a1e6c19683dd081a234447988dd0546128c0258b96865b01442a08b3d17ae13b427483e91196239c46a84a300960b1c2c785f70b02154c147868d065e073c240428b91160d1c07a887883a300d402886ab115a22dc13b83dd0a7e0cb4151828b0b0217dc2d888ab00f3045c1e3403580f2169c1ef86df03a200d414b8bd7086622c236fc46304de09940f2403587be074414b8433006a239a369c37505a11aa63c484ed09d21e7423387988b4f01e4231826f04ca079423183bf076a0d040e8407980a213bc276807907be103415186ab115a14fc45582770516045c372457780a20f3427584e904d6099410e8885096a18140248359058e22ba03cc46302f6014403382730d521aac1c980790b4e086c07f8885068e03d44374079852615dc03c46ab831e0142354c46307d118161e6860189d613a42ffc373096917ee1b9821c8be309dc14784710b0a178e2e885e28bdf17442fd45cd89de13b439a879907de1e5a2dcc02f0f520fbc39d45a789da13a41c9818f116222dc45c84d1005e207c1f787628aef09bc13288b1116e138c23581df0a110a6e13983b504ca040203cc05100ce0f9c132827103320f8c1ef826f05260a6c03c88b111ca063c0ef81d08a870bac46544a58a86138c20e84a48a7b15dc40b443389da14f2196c06704ca09c40cc83b507820c0427784ed116214fc19684e309ee107c21944f789de13b427b44fd89de13b427e44a58a8613b427585ef094a1d2c1f787e28b231aa44634545822e22fa29fc2eb115914f629e853f0e720fb4399407989da01e42a2454185d20bac46444778982233a03cc4ed0a822e3423b4051879a13ac274805107ce01e425b84b504360d642c8885f10ba215c13b811706e62d8c4304593809a2d922c8c01900a106fe08b81be8ac717dc2c0855d84ee0a2a03cc051003201441f283e110d6218c43484d100f200ba2a2c5410ff20fbc3a945338246016e1e38bdf0a8901461e684eb09d201441f1805b096e12d410d829f1156045c29985690ae216e41b98b51115d14ce4558117041217c2214c26504de077c0f685330a1214c202dc0510852016c2ae442980a20f8c214405b80a2134402d4079885a219202dc3e304de09940f2802f07be055c03c81d900b610b443c403589a2055c27180351161157600d886a8853006c43440f389de13ac01784a31035016e1f1855d10f501461e684eb09d2014425b84b504360d6414f885b110a158c1ee840f06e622c4456827704120f041da82f9115e0b9402682c70b1e164c2fb85d10b9a14e406680f30b4e062c02d84288ac713a41e684eb096e086c14f8885096a0d6410483731156045c4568277115e0b9402682c70b2217842b185f183da06fa2f7c76107e21fc22f5c277051e10a42cd85828bd3112c3b245b389820f1c25685f90b65175e21688cc8b9f107c20e85b584ee2e5459c432d89de13a419645ab89d613a440a8817094620422d3c3c902ee02040098be30501166e2f085ce88670fcc40c40518b4e10cc028458b822e2cd2261c2e305a110ce1ee8433115a232c45d80530a1a103c28481d310e510ce1ee83cd079213b427584e904ee14342078053090214cc261858b116222ac08b859b0412016c21988b309820f1c45a85b508b217440e085d68a7b13bc276853c8b37143420788b100b6150a2c5c40f0a1a0f341e4859b117e230421684330b162f84461459b881e14341e481d310f221ec216843309822f8443e4587885a21ea261c32f04ee142445888bf022a130c1048b3f037e0e4c5c985688a6722e447385330a1104de09b8501801614042ab4535885a2302299c8c703a62202285c1170f79130e0ab832f02f6062c13b84ef09d6045409b85570b46161c147828d083a0a8c3db87d7094a239c286850880a3169c0b3826504de077c1e083bf076a01441a081ed0a6a055c17c830509a2130c46f430584ca09bc0ef81ed02ae13ac47988b7118a2374172859b094a1f2a028c0510316059c132826f03be0c140f6827702ae134445c811517b10c160f6805c82cf099413781df11a623444568533117502661e3800b0a0216da02ec8f3116e2314448820d167d0146132826f03be0f341e083bf076a09c4135817702f608741a081ed0a6a0c9c17c80d1019e020404c8013030e01740b3805107820ed417c815709de2d145b784650a1501460ab84ef09da13ac26f87d30f861e2c3e887cf0e2e1c0c3df8741060a090c0ce81030452104402845a787820ed4138826510b6066418085a68b3713bc2cd45a782f6082442e805309de21540e9859b967e2dbc0ab459983162cfa2bbc7c308ce204a2b2c4ef09da209c23387ce8a8313bc2a0450b8f122d6446e41ed8a1621bc0f681d71155150e27184ef09da10cc25287490fce0fcc3ef443389de13b427584328a831d9c5c687f689c713b4274802f0eaa138c1f887fe8a7f0fbc1f887928a7b1e8c39b83f30f2114d61e68375064d14ce26885ee8a63123c472452591e6234c27783bf076a0d04440833503ae1f3a290c1cf1669))) (q (q (ReplayFast.packedGroup 6 0x233202ec3c1076a09c41358265053e017418081990da6071202ec3bf076a0d0414f807d0da609ac132821d02f6062c0f6826504de077c0ab8b4500ba119407f841d0ac901f6132829f04d6103c1ba821d00fa05ea207c3bf076a0d0419043e7831605ea028c27700a10d1e22083ce860b13ac0ab87cb09461f1214fc3c1076a0be41df834104ca09bc0ef830503da03fc0ab82e509a2237a14dc3d3079d0246167808985b6062203ccb490a8d014608a807a806f00c427684eb09d200dc03c8447117612d425b811706e6082459e80510a4211fa028c03700f213a42758447096a0dcc45d8b3d07820ed417c8051115a0efc468801910be0d040444079806e234c01884ed09d209cc1e083b504d60994048830110be01e422288bb08fe045c0e7887302020a6c3698889043a083407a864316690a6e08b8b3d119215041e38b35009616dc1ec8b6085170824079c17d02f102460288037003222b2044c11709d613a44648541009603fc1e381cf0b6e2cd42d182090b2a12e41ac82c680f3024401bc03709da13a4018844508fa0cbc23f81cf04ee13ac03c8089096a13cc104835906e60064196828f0b0217dc2b0858f037e217445e804b058d01e60188037088a13b4274847d065e09dc279801900f222fc431811705d62d3203cc3b5078200dc222803109e6006418083cf09da13a423e832f08fe09ac13280790da60b3410e827b02f604e4252829f03a101e61da83c1060209dc196828f0b0217dc2d880f300f2231a079c277051e16042fb85b100f209dc42e88bd00960a3c2c085f70b1e0b1c29a80f2806f13ac274828b006e111c2ff4037851600dc02883c1076a09ac132829b11710a7e175886a851700dc02884eb09d20f041df83b505f20a7c00c832d07ce111c25a835905160d041a3428b84ee0a2a1f3c27711e6231c08b8511068f09bc13281e101fd0a2e46288dd10d2045c025828b058d0a7e13b84eb09d222bc45c82e51156045c22384b506b20ddc1e388850b6e01345b040ff81fe13b4274853c806f0f041da826b04ca128414f803705370a6c10e817b02f2065418082cd07820efc138826b05b6062400a82bb00750a7e1da83bf068201441e083b505f20a7c00c832d044a09dc137826503c214c41a380ff118a237408b804b05160b1c1f380f2844b13a440b84d111ba21a4025822487cf10b42c388ea868f21a419a8854865b15041728860853f13b427488b1116e22bc26882e5103e122c11388b485370f041da86d300320c02145c27709f5089613b85ab051e0d64112403780a222dc2688036844b2d54163405189d613a411283cb00a20a2c5ea88d285170a2c0188115044a09dc27683cb09d211fc0e7847d065e0a6a145c051044a0f2c098826f04ca077c5eb88c70b22055c47988810a4a0cd42e74141843605ea028c13100620a7c11283cb006213b4274832d02820a2c5ee837500a10cb623f847d065e073c13b811505370cb414d828e865b09dc08a86e480a30144112428b826200c4145829f89e61284048428b826200c4279828a85370e4c5ec428b8262099413781df07820ed417c84a103da0c142688156844b04c401884f30515022627584e9011100de0178037085a0892145c28b02620f041da8bd705361b4c180850d081e10a214dc13104ca09bc01883cf03be11045eb84ed07820ed417c829b11be231c47988e711e22f6c0ea848b0f910a6e1e083b505f204c45eb8031079e059c2208131060a04c4132826f03be13b427484d1006e055c0ea88c3117a122c3ed428b97ba04c414f8167028305ec0c58277026204541e385b10bee154c0f68b388123234446588d30bae13440174053888612d2028c3bf076a0f2c0a040398b46148a01ac335051d00c6018826f07ce00d413883df002e05ba018c031027a00d2018c05100ce0f041da827104ca0c040cc817b0062150429f86d317b900c6028806704ca09c40cc817b076a0f0418082730072014c369821b167a0244080803081230f74028806704ca09c40cc8035028a13ac27488c5091e22dc46e88f3022e1e743cd81330096128c2ac82c70ae2165a018c26504de0f740ef805100ce09c40cc86a909de13b42748031065a0a2c2338b6e80630144033803080a70994137803907ba077c028806704e206640bd83b507820c045ee88ad116e09dc2bb80ff16ad00e6028806704ca09c40cc817b02ee0ed41e08301006a0f341e484ed09d613a4139826f02d205bc14d8187024a024422c834717ba1b4c01c818f0f3a1e6c2498052868f019c1328271033213bc45888b3116a0d1c216878700d21baa27bc71700d61b8214dc05100ce0a6a247c18f116d0cb639380690ddd0a2e39280690dd905061a0832681ff13b427480ff16ce055a07fc46508d61f22029c32d116100d601a8141006a0f8427b83e511ca05ec07f821b11ce014c24740ff87c20f9c1da83c100a2019c180854304e603fc14544f7806a0f9c1da83c100a2019c18083e50b4e234417584f703a1169e01a83e7076a0f0402880670602169c27181d10a82181417584d111a5169e27b80348b0f0cd42c344f787ce0f841e083bf002a0aea01ac05100ce09c4132819900690fa638c806b0dc50eee245847085271c7403586e683a313bc27b81d107e60fbc3f641d189de13b440c83f10fdd00d6028806709de) (ReplayFast.packedGroup 6 0x1c4417482e3006e0f6c27784ed10b2218c4338433055e17a441e439387260b8c35580368e230e4c17180370e221aae37186aa8e2300f41ed889b05c600dc37984ef09da0f4c1eb88d511b610b421982af108617a60a885e90ed510ce37184328de700dc1ed889f0226022c475871111da00f446b82790d062db4379471181161c52379c3cb09d613a425b82090de51c2e341870796da2cda304c6650c11151627484eb079612d41ac8279083a0afc5c58545168d1aae01984ef09d61aac3cd4705831605da381c0e7013d0f662d785f50b86239420d83d1098223ba17ac11501c32234346403d8e06180427784ed076a099401b808b05ea0404385870707b22204479889301ea00f4070864b0c9a1cac2338465168602c2070c8ed085a02dc473403d8c0200dc045870305ea1c2c1ec88810e0e224c07a88ed076a099408084e9005e00cc3ec841301c21c44164805f0e0a00f21ecc03701160f6438ac8eb09a21df21ecc703006e0bd4383860101161c2c1da8265020213a438a84d1005e00cc20884c107ae038443e888f059203d439483d90e0a1c6a38ac703006e0bd4383860101161c2c1da826502020b8c27784eb10fe224402480f507ae23bc26080330ca61cb432a841f078e1c4e01c80748e0f1c1c384470b90ca21ac43484d1005e00cc21684c110c60f44433470986ea0b3a06ac0e701a91c1e1e5870305920c92382c26b04ca0872381c60104d60994369821d04e209ac1ed86ff0e0306240bc46ff85b60b321f5c031079d07461f5856b03a114760eb851c8dfb111c1e746fb803a00da2b5c27104de005c2b546f785460a0a379c8c10ba221ea2bdc57b08351bc60e187b28ddf053409946ed8246070c45f46eb811600da2e0c5070b81171e0a285c688db122c2364601888e1802373c0f500e91b965cc855c8dc709c4132801b003a0662370c18f02651b7e02485028d5710743d246a983a6162a299c0430a65190e2a38b41026918265cd849d07f5181628081348ac70b0c2b1858e886710cc1c981d08c07180c422814d1081180e0a58151116117fe0788233013906ae0d584388bef0aac14145f5885a15ec20c45ed888e0ddc19245e190f221dc13a45db83aa04d22ecc2d30a2d175e0be8b848ba3075c0df45cf8916114a2e6c1b10871171e0e0812c887704d40a2843a8aeb178c2aa443b8aea04b2162cb8b058906d61ed843b036a06c409545bd838e04b22ddc01d003626da2dcc48908ad16de19783228b630d642bc832f0ad116b615c8bc28b57111c1928323066e16022d4c4bd096a08bc22c45a7846a11622d2c44706451436173850c8a630b4c13f41e7863e0cbc29841e383ce09840f1450d8a1a1572063c0c700e9168e0a781348b3f111c191832504fe0cdc15485808b3b07640ea899a8b2b0d6419785788b23075c28f4587869a0d022c0c36506d60f0a25dc4bb08b2097c1fe457d83b205822bdc5c30b5d15e622383268aef2e64147457583822cda1b0c2c317160d822b9cb6d037d15c621683f88adf075c2a9456d855e0a0a291c14b0a4515a6172828e8acb003c281455b83b22ce22accb55058d0c761a7831c8997132c2b9455383862cda2a1c2a50519150617382c30a7f2d54147452f8a5e00ea29ec317012514ee1ab809c83930724097453985be0a1229ac251020114ce04280568a630a0c297c2a3051914b60e0845c8a4b0544291c00f023d148611c84588a3f070c59b8b810245015621f80548a3b2e6c2ef84708a2f0f6c142450d85860a8c1698280875b14341d6451196be0b1a272c2e7051d13860898532880713b4201449189ca124226ac4e109a9047e089811e851b09dc14641238226048a090c11302410476089811c8173041c05c42c384f20b0a162c27905890b0613c82c0857f09e415f42c784f20b1a286c57d0add002e2b8800a8a0b15c42b444f58ae214ba279c5710a3d13762b8851689b7168c29d44d98b4614b226bc5a30a3913362f6859c8997180c2b644c98c12167a263c5d10bb512962e88538893f17842e3449d8bee16f224dc5f50bb112662fa85ba878f16dc1e343ad8b5a0eb224bc5a90759124e2d283ac84bb15e412e400b8a0a002a247c4f5001511de08b8b76837b045c0de4135822a04d2099c11502650a3e13b828e81ef0e6c07b42ed89d20bb20cfc4eb033d0c2e088830a821713ac5d8409582220252047c111011d0236088808c8127044404940f1821a03c2080c10b020103f608580fc887313bc21c443789de10da21ac4ef0869116627584cc881f13b424f43fd89d21372196c4ed09390c76276849a860b13b424c430389da125a07dc10b01f50bf627484da853f13a426c427389d2135a11bc4eb0995089e27584c8844b13ac26341b9822206e202fc23700bd077e12e85750bda156a0b3c25d0afa15ea0b0c11516b502ee18183b305f90176024831c806f01740188445053600da02ec03700620174044c447053501f60258b8e80bb017446988d109a200cc113807c80bb00dc02e80bb076a0f040b38301059a09c41fe826b04ca1b4c10e808902f102ee137826503c200dc02e83fd0f6209dc1da83c102ce0c0413983bf04ca0d04080832d01fe23cc43488dd10fe089402580bb06b22d9205dc273077e09bc19383050796029c054816101761bda0b3c01900bb01740b3407d88ee)) (q (ReplayFast.packedGroup 6 0x45c1bf8a9b1372073c08a8a8d021e001c1978403051e160c2c28ba70b3614ac05d818b0322064c09c807500e617ac21581a3048a06e45238349015e077c109821b006e2a940ed83c083bf044c08b8a47027e0454546810f03be00dc0ed8aa309a20366552837701b1077e0898117112e225410f826703c211d40a9865d0cca083c0f984ca82a7044c08a802303de077c0a943498226045c50641b9800e045c08989b906fe2a6c1978403051e160c5d380bb03160d2205dc113022e0dfc54d832f08060a3c2c285e3080a06e41d080bb060205ec1868177048e0b3c11683750bf506e608b8113137204fc08a8a8d0c8a19d435a80690c36107c35880150371101619781cf0226045c267847b08e62a8a201c113022e0dfc54d840185d626e20dbc1b70871074605d83a106020c340e843eb89a211ca1f4c34d016d0f6617482c687831344551439381ea192206cc21b01b10dfe08b8113022a0074546435b85b20aac02d434980ea03d4506425186b605ea09fc13f06fe0d241e04101874a040209fc37f04a20d2408083bf027e1a5c1c98359022e044c1d586b509522a9422384bc8787134455243c184a20ea40804393877e0f041c983a90d5d0f061a4837f04a20e7e1cf8100877f044c08b8115151a0d241dac9b905d6007454d437f86fe0e4e09f811702260d2408a8a8d02f6064c080413f8692092c09f810106ff044c08b8115151a0d244dc83a9074a0e7c1d582d1153a0ba435a86ad0d1211ac55183e5088a121a09fc113022e0454546813f0226045c1a489b902ee0dfc1d983a9073e0eac1688a9d05d21ad433a841f0b9a1ac21bfc24b069204021adc177035a08b401b4349822e044c08a834580322a3217fc15f07c2102a153c18302ed0a7614882fa821f0434087809a80f709dc03d4295863210d207dc3a501f50a4e27a858881a3092c1cf80d101f909d613c8b6484e32d045a4828d08d204d2137c11503a61812135c34f06590996102840283e305ec0bb822d035e06220f6c239046d07960a783fb0b8204d20eec357081d07461b982ce82af05dc124817881ff0e0c19240ef876e03bc072c09f013607fc5d5402f805e167a070c02f0b5502fe0178580816f00bc072408b805e02fa02dc02f078500de13a802f80b618040174031841205ea017c03700361bec01b805b011600bc01884ef09da09c4137826b04ca06640bd821d088a1b4c14a8017080a05bc21440a987f2175c20c40a7973612742b84097843605e2045c02f07d501fe08a84fe80b700dc045802f006213bc276801d00b601fc14e8299080a0774458405b8116007400d885b078209c400b8093076a0994080802f006213bc276826f03ca22dc02d829d053210142b588b10dee0744271850908ce0a4a02dc08b003a22dc137826503ca006c42d805b012e0ba407f408b811602dc01b407b822a0cd40ec807a811700dc098805b07820efc1da827104de099400b801b17560404049816f01160a8c14a829900fe079407080a710aa20f4434814f03b21c343a080a50df1029e1378265026201fc0f280a709fa02a40a7884b03b220fa054c70f0eb601ac36e40a784de099409881e5077e2eac13c84ed02ae029c41f887f029e11a430440a783b202a4053884b029e1bd20abc4ef09da0ba43e3873f07de1f22070c26f04ca04c403f81e5076a0404276827104d6218c2f088e501fe07640ab84f708ca0fa2045c08b01c10776138826f002e05bc21940e184e209bc098801702de006c02d826503ca03840f6850881c3045413c827104de09ac13288630bc223940ec80e082ff074c59b405b806e007402d4155841215ca03fc4ed09d209bc13281dd0901016e017803100b61bf446f405b917a22bc137826510ea07740e98157006e022c26888dc807b0124373402f87a600ba019c11300b60482017c3db0dd200bc169827f0de60dfc0178415085a00dc1ed803304f20f4c44e811307ae0abc4718845001e116c2a786ec80671bcc1bf842d007a00ca017c37f0de610b401e802f00670f4c46a402f805e00cc1bf841f0de610b42188393006e0f6c01e83cb006213b427584e909be0f041da827902aa09ec40187950eae202c35382ff052201fc0f8847d100e1c7c2328345072e040c12288a30922179c2f9860702ce13540bf83d882ab00bc019837f083e00dc27684eb02aa1b8c3d3415589de13b4206802f06fe1bcc21683db09d60a9c1eb84010fea055422787ae854f1bcc1bf842d07b62274089883704f200bc019842f072600dc14384df06920a9c2308b470a8a2e2c47382bf09a60d6c24b437f878200f41da84eb09de00bc1c9881b05fe006c01b402f806e0f6c01e84ef09da0f4c1eb8411005e235446d808b11ba122c3b58b5d003a22ba017c411005e0f5c1c9803707b60dfc450811309f623c427484eb079612d41ac84b704f22d1c5c582c70436013444744fb89a2022c477437f87b61bcc01b839307a6104401e84ef07820ed4260837f114a005c00e801b0c060bfc3ae437f87ae0f4c27484eb079612d41ac84b704f209bc135821b0dd61ec40e6859309de13b41bf88870de2220a208c3d707a60e4c37983db007a0f2c27584e9085a104444e88d511c6044c13c84c111ce12d41ac84fb057d0e4e01b86f30e220ba41e98393085a006c4314393806e006c1c983d707a6) (q (ReplayFast.packedGroup 6 0x8c08780a91592001c0c1851705ae10e456682d906de016c06181af085a2b2c15a803a81870d4c01d4087849e2eea02cc023021e00dc2de8117022a2b445668023040a058c0fb8acb17a20bb402bc42d035d000e0118117022a043c0548ac9000e06140be851700a62b4416c82d707b60b240dc800300ae05ec02c8257036d016625c84bd087e116202bc117022a008c0c18185159a043c10c803700ae04b4102816303ee2b2c5e8842d0d761b24234868a80af071c011400787b60362001c117022a02a4564810f0046145c16c800705c60b5c001851b169200ec151855d158e0bcc1ad400783da01cc11b4003800e045c08a80a91592043c011851705b625f4001805900ae0b6416b81b90592014c56888a71152035402d8241071e0bcc17b83a900e22b1c4e486d90cae1b1c35f8331010e0e04061849309920d7a06ac0230a2e014c01d8115022e2b4c01180a91592145c1648acd056a2b2c0da842d0d861b3425184a70da21a6c1d3824d053d014e08b81150046043c0548ac907b60364566818712fa060c0be800700060b5c16c843903b62b2c216841901aa17142e4849d090a135c02c805305a21ac40e883070d760e5406e86cd01be2b4c2608acf087a0f3c1f18ac7051216e41fa40df822e045405483731591037608b81150046061c4be80a91592229c454810f03da12c4250837906de12cc3688a5700b61a6c06f80dd068608fc1d6821080a7045c08a8023021e02a456483db01b22b3421682d9030e25f40c1818508c6229c45482e3059206e45e684250d76062c121819b072e05ec02981ed0942050410c84d514ae00dc30580dd03d2059a029c4cf0d86045c08a86cd0946014c56941db80460f6c1ee819483a30e6402d834d007506e6045803a832b11141e740bb87320fa2054c0bb015102b6056803682e301b4035863e827f061c12d80c9027e04ba06cc17902ee04ac09780d9045605c209fc22b027d02a608b81150046001c01d851705460b4c161858f0b1a2d2424e85c30aba2b1c08a8117055a2b2c151802307b62b3421680a88177045c08a82e905ca02ec4e44171849204fe0d3803681b304bc0fe812a81ab001c0018057083213cc2e540c9830e096c0fe812e8177006c56340ad804606140e483db004502462bf84990ae1020e0af812a80eb06140bc4073845e05e2038c117022a2b4c2688ad080c710b4368402380ea045c0898115151a02ec01183e5003226e4039801d153601c41df828f0afe144c0a18145002a24dc001802b010a25e4018806280eb045c0898115151a00644dc8073003a2a6c0038075153a15041698015126e0a8c152828107a62a7a031c1170226045454680bb00460f9400c89b900e6007454d800700ea2a742a082d300e20efc14785830a6e15fc2898143028a005449b8a0d000600ac041806301b6039c52380f5019101d60898117022a2a3403880bb00460f940a1817701d206b403a8359012101d605d811702260454546802307ca01c40a18177035a05ec104801d15360efc039828f0b0617e45068015003226e409f8445079e01d423f84cf095e2a940a083730726291a03ac20507fe05c2039c0710176045c0898115151a008c1f28143021e0cbc2228487090608140bd824d04a101c60898117022a2a3401183e50176001c0c58193015a01c41978445090e0c9c267839d05fa0d6421583730ba6144454e40718226045c08a8a8d015a062c00a8937003a2a6c5068019137204fc003828f0b062e9c0398075010a03d44bc8a4701aa0a3c2c18b8b0226001c08b8359058e0dd454e4023827e045c0898115151a0f145518023031606544dc80ad00e200745068a9b006a03d42c18a470b36131406c41b7874e0ff20d7c68b0da2119c364413d86a22eaa056c117022604545468195076901c609f80bb0c82045c0898115151a008c0ca89b903162a8c003864500ea00e42e9842b098a11ac5528647003a0742011c0bb022e044c08a8a8d0046050c0db8aa3027e043c0bd8251035e093410c83c30cad008e0898117022a2a345518015126e283400c89b9003a2a6c0dc83bf051e16142958583174e04fc003813d035e01c405680230c7906be08b811301d205dc0bd8115151a2a8c0db8a0d003226e400e8a9b03720efc14785830b36043c07a8a470282085c5528273006e134426281af00d218aa0dbc3bf036d06e608b8113066a28320dbc113022e0454546801d153606dc1f08a9f002a24dc15283cd00320c8c192839906820ef41a683010d3906de0898117022a2a3405d8143040607f404e40bb822e044c08a8a8d003202ea0d8c39b07420c9a05dc117022602ec50640f986e615e2074c17b045a05da05dc0bb06fe03a407c4139832206c40bb40f9827e044c08b8a9b036e191a074c113022e0dfc54d813901f2044c08b89b901ea291c109813f01d2034a09cc1170226100207cc117022602ec1bf8a9b039e03e409c81b7866a2a8c0d0c445064504e61478293015d03e608b8113137203e405d837f1536073c08a8a8d021e0294356828f0b0a178c09c818b00d2187418881b70d76107c35f847304a62a8c0ed8037035e05da09cc113022e0dfc54d828f0b062e9c05d89b9112e225408a8a8d021e001c33b80730322064c09c80370cc207d42f581a102a61a0411182210cda05cc34c40bb8226) (ReplayFast.packedGroup 6 0x74c1b343bf829a047a1b3c2c3029a155408f8b6d06cd02ce0e080b301390ed65d583b701e10ea65b6850707510ece22f84570382122459b87c108e10eb623882a30912102a1d4c1d30875041e25484248207040c08380aa832f2db42f781bd032e12b21d3c507045d0de65a08b7f045d024e0d9809285130de40bc424d851212ba0ddc1c1028a06ea10ec21d16f901d60ea81171676093422d406980ea01a21cbc1d50d190e5653f804b1365047e321811e814305f40c580a0845f05341174393841a17421c7c04901ea0e3c3d640cd809203d406687ac871f14ac058438d8d060e162f183ea870310f424a845c843f045410f424d8a0e087209ac117111a04d2086c24d07f9016602c8187021904d60e981f70b8e04d2135c45f08ae08041354307879e111c5414197897e065a09bc1d3026d044e089814d060d008e02680f505d2008a0a9c1530ae10c1e28086e0837f0c1c0df437f85d209d2011c18f00462f32066c4a501990de60bb82090b310dbe0e9868c86cf0a2c0df435b83ae0faa1abc2e50ac507ee0fd840e869f0b9c2ac84e486930cbc272434387b62ad2198c3d713a50cb609c84368197036c065430181ea0c0218cc043134d0c461ed8a508143053405086ee861705fc5c182c2860f033426d8566860b122c19a81d70be1017613b82eb031e0172180c3350161087e10f845a85ff074c0a5864302410bf613b86de85e705342a68557045f047c11786ee85db000c1e342c3829a074c09a41278a9e141409342a7953e053c54640918122157214fc1d70f990a4e10681ee851314142fe4281856e09fa139c14d02962442119c0e701350196030853d00c904f60e68233013504460ff813c821b0434088806084b708cc118825b04d208cc118809300c103ce5bf820901e6048a138c1230836127c2a44265877a0d0212dc065062e018212bc48b03e5094e4d782e5135906a60d48092849f0484383854a84970e141124205840a103a124c367059d09160a6823e84870134005424183aa0eea11fc1d9026a15d41dd423d866a268a099c14b0a4604cc117c17d0e0904261b98108845b2dfc2af847684530cfc19142238a4e02ba0bfc1c302fd08860a681c30241087e283858b043b00c459c421182f2055c10e420f97562eb41a882a0840f012c28641f7822e1c2a0f9c1170a3907be0898b7a82c7045c0b141ed822615920f5c04b0a8107a6006853283230644153403584ee00d20b6c3d7050505ae0b6826d02d5078615a8bc283bf0f5417f413f84b204fa0eec35304c9076e10381dc83a30e240f641cb87b60a020cfc38d033d072613883fa83730d641978326836f0bac0c785b4836b0cd414641af93d20b944f741ab861e0b320d1cb830269067622285d48337121421341978382117a0b9c1a5031105c629b80ca82cf0e1c07841638092002a0aec38305c1054e24e8546827f0eac14f412d870600ec18981d0824f048c14581bc8213111c192410587120a1206fc3dd053503761c4822481ab2d1c2cd8bcc815b0f7c15683d3081100c60c5803081530f7c5d040a387ba111414d40a18aa2047a043c4c10af5020e0e080a080eb06140e44057869e0c0a029c0e701a5008e38985d28007008c1ed80230006015c0c8810f0326014c03a8069975e00da031c0d505d20bac577405782f6014e001810f00a606440c98173015a008c001815b038e04a2029c0530006008c1ed8bae80a705dc04180030046043c0c28183030e00dc11e82470432092c10b824d003a021c0298143003200541f2808d086e015c03180a306020ebc1d883a1046e03c45d582bb00d1028e031800302860f9400a8019003a0ee41d983bd061e08dc0788bab068201a6054810901ba139c0d180df014601a4320863d0ca618e432383ef045207aa06fc1090cf6196c31d862f0452054a06ec67900d2192a02bc11713ba277c02b89e280a7008c001815d021e06140c18037003a093412581870106006404680dd077a0ec45e8830100a6018e031864502e21842031c0630c2601bc30d406380d205c433a4053822e27744ef805300c50376001802302ba0494061cbab0139028e08b86230c9e1a3c31a80690146266a054c61f0c26185430786170c4e188c30e819d020a08a41f681ea810f000c01181850106021c093812501520f3c061832d087a103a061c023030e06141db835701e20282054c3cd07ca0cb418283b7046e117a043c0030046020c0a183c907ca04b40e583048107000c011810f07aa057c1f080c3080e02a406c808302ee060c043408382e6020a06cc17902f606140c18193006d03564ec82e513b5030e0878023000604e41ea8083030a021c0bd8193006e02a40d5831905fd02a60af83d5040204b2043c18507c2057c1ea81730286091c09681f5006d020e1ea80828007008c2ec800280b3061c02c407187ba2eda02cc17702f2055c09f405380a619e421186b080a7107c20e86748007045c08a80a91592008c08783db0a2e0b5c0298007030a060c00182d100b201c412b824d02f501c608b81150046043c0548ac9000e060c28b82d707b6061416880590872021c0b9821900e21ad436884210cfd021e08b811501522b2401183db021e145c16b82db000e06140c182d100b2021c568817b04aa065c4e4830b018601c435a865700d618aa061c117022a))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc13c844709d60ddc096810f07a62c241e48aa716160e6407e8005009e0604259840303b60d0423f81cf03f20efc00a8ad484930b64124432d850a02ec14141378566016a07ec44701fa133c275827904ee0014197810916162c3458784e307a60f6c5848057154e122c23685dd16fe0c9435b84b10daa114409181210826105c0a686cb0d4a2b5418a813681fb042423c85ed01fa09dc13c85ed14e2118c25a84eb161a2c2c22183cf05360f6c5848aa7085a2bbc1858ad500320cb428d89e682e705cc0bd44ed865613b40b643c386560f0c0b642ef85b213da167c2cd059e0bbc24f455b888e09f61b28324835706ac13e455986762c3a2a8c3db09c515361ed810e8a8f13cc17586e48a071114087438d801e0e320adc09f02b6026a24fc3690a0511ce27f82d087f307642ad857508e50be60a7823e841f053c1fc415b83fe083a0acc15902b600da0d8c3cb03620be424f832483630f2c0d84545809a012c4b3454187960e3c0dc80cc833713440cd407989ce01e42a14155831616140aa817a8a7f09e4025840e878303d41e045238a9a155c099438d871a148a29ec2dd04fd14ee1a884fe88df01240f6422d845a127221cc48b087211ba29bc2e5006908760ea821c8a67074c0eb8a96889b14cc226877f08a21e12226c44f089a1e02299c7790eee112c3ba4527801e004447c451d935201344e6400b80160c4228dc0f50c990a560a882948a270b7c13f451184f2106a0d1c1d50345143e27381ed0a990e9e2a783a68347068c2a9450d87b6071c5d682828a1309b4133818904210b5616a809e8a070d8c02d449d8386139a0e4c2a5029e12740e44501870603141bd429d87420a72273c1510933003c090443384ee10ca0b8c04902e111c613b84e6836701340d9431b84f211c2049c375097101a60c88068807f0c6c01f809287ef0c4c0b6426984d2027a1d1c49907ed04361d1810c8767075c1d944ff87060e6402d44fd86da016a27dc2e50ab215a2257c39906820edc1bd42d5895e0c8a126c24d0ba1031e17480c707b10a5621682a3052a198c053423b888a0c9a09ac3db02690186073806083d3060416a81e882030954080410b82da09fc1c485a70476042a27cc1c30832126c22942c18a7e0b0227bc2d700b513d6181828281ab063c06a44f384ee0bb223dc2ef08f513c61e9810e89df145c01d84ed86260b82275c44709d30f5c087445d87920f3422e44e785da0bac2bb42438486165a178c2f10599138e223810e89bf0a0c26bc3cb064509761ac825c84b7096c0e644d587320dea269c1d707b90f060ec83c089970b9c0258493050913265cc8b5f040d0f6602583d8815f14ac5b680ae87ab0f545d944c5888a0c9419183630672016a25cc32507960b3c14183c3064112b61ba84ad05060a6419041b386ba1022046c1b3011910160ea85a287f7122c2e7840507f5028604b80a1028104f609e809c84e3060413841e583aa0792134c26904da073208ac2e50dca045225aca41067e28ba259c5ff013512be088809a895b0f2c1ba8324894f0d4404d42fb873603dc13f8285061e0f2c17d849f86460d8c045435b806a0cd42c285e306b5096613c82d5010d03f612c80fc847708ec04f4227869a0a4424f407380e6089a1d5c28504730f2c1924219843200da039c23900e503f61d580fc894b0c4c02d44a388a212b224fc30f0575125e1aa8403092b0f2c1414319808a0c6214fc29f0ba10a9e153814b02a22b2a249c2d306c1124613c8098891f0cec02d4481879a0c8a1e0cb390e9e02c20cdc42d03361042087c323021e0f021f4c10f07d10f0e08783c280d3043c03440d9821e036205dc10f017504b6087812c84a3043c1284007821e001a017c10f005d038608780e0817f043c05f40b7821e02da045c10f0115016e087805a806f043c01b400b8096002a23dc2d7059911d61ef829a88e30d74066417181ea05c4211446788860a6a232c3df011111865a08410823b053408e41cb85a6072a22fcb410851116e5a4841088b30f8414d443d88ee003c21e443f855a2f0a21ec40f0acd079624581e488770eec21cc5e3083510ce2ae800b0b1110c6173855c871b103c2a6400380060e32188c00306210e3e001838e869f000c1a7411580060452217c003169d0bf600182fc8487000c12140878006021a04cc0030131035600180d484eb000c13a40a78006029a215c0030be90d8600183608853000c2474427800613c2211c00309f1108600187ac883f000c22d441b80061a0a20cc0030b5d10560018b468823000c5cd440f8006140a005c00300151036001850e8817000c2d9407d800601f2204c00316e906de0ec8335036d033600180cc880f13442124405898e16fa201c351064502560d980948803273417289ca878b061c0ba41f983f22eaa03dc14f054a01ea1c0c3d1016a1104191838107320f141a043ff89a2294a1fac3b706810fa6220832307ae0f021eecb370ac22d240da430386a60c0a1e3c44106450f061e08282878b14ec22e43c381760b6404582d087830a1405d832486ff039c032434f80960dfa188c27908b50976025834e822b09e41e3405d822a0172121c2790485082e1eb8310825b04b428b41bb83fe0732057c0af01662cda09cc7eb04160972095c12f037604aa09bc13917a1045e08b813686cf) (ReplayFast.packedGroup 6 0x134414f410585ae0b64085808b01760b4206ec10b0176037416c808b05a10376085834d02760aec13d85030176013c08280b501ba077209dc10b04f60d342b6829705220cec0b5805a82172f0c085828307960c9419b84fe8217042c14183cb07ae0c940e6833909fd042e08582db05b20b441ba853b0965042e085849501fd042e1d0805b066e0ce410782c902b50096012810b02760b64164808b02b71254192413b8276009413f834d093e0eaa09dc10b061e0c3413f410b809e0094085834d05a2056c37f83d306ea00ec2848189034e04ec0b4418984a205dc07482630311056e012832d05a1042e012810b05ae11ca0a2c6db083a1aca095c3c9079a043a085c2cd0049025619b833b05de025419d833705de0a4413f409588f6127c165406d83c600ae2608692804b009419b8339069a0784085402580da0a0c0cf802b004a0a5c148816b050a01b6012802b033e0f241e58325070e01b4148815a80db00ac1e5803f81fe09fa012c02b07720ebc0cf8145009e09e413b8b111616253c1a0806d088a025428183d707a60c94586803f0576092c26080248057067c0a2802b04f209dc00d8a2f035a07f41ed803b0a2e0b74577806d05760cf42ac815f03ae2b540958125013907f60a28203013a07f409e420387ae0cb405a41ad84f209dc015801b145e2c2c0a2804f131213bc553818104060d04080827904ee262458584ef154e06045888225161a130433981ad031208c404e420384f209dc002833d0732156405a8aef0b222c320edc3db0a05067e009802a828b080c1a8802b00262eaa012c637004a1a8a020c279009e25844ad84c112be015c0ed8958805700ac19d8337002e0104156822705520a5c02d814502d70e2c0ad414580560104156833b066e0aa402d8297002e089c14283cb064a04361c3815a811b0f5c220826b07120caa020c0410055020e5948b2309822c92020c03b002e2f0c00e816a805704340158145009e09e413b8b0f011a16b45848105045a2c340e682a3008207741fd819f010508b61eb832b050608160628586820b09e413b8b0b009e2c4425f84c1161a0f5c220826a811b09e413b802b1312279c585804f1622253c0468085020a18a4260820187d22c32082c04f07d200fc11283cb020907e6042862883bb09e413b8b0d161e0ae4181822c821b09e413b802b067e2624585804f16220ce4222810d0b5a040458682050982140c1ed8325154e092c0c086d50d7219cc22781ad031208c4343410d84f209dc015833f1312279c222804f129e0234042803f02030f5c281403f84f209dc5858b11161a1304314824b064900ae027827904ee00ac19f833d06722c4458589e703ea2c3426081f900da0ee4112803e80db016c29c851307a60aea01fc6b90a7a0ac4113803f03ba1acc314810d00da040433e41f9867e013c19e833904f209dc5858b1103ea2c342608445028a00142d6820503f20f241ed8325154e0d6412586b90daa113c09085490bf212ac267847f039e093c57741f98a7204dc14141f587ae0cac29c84a5050500ae01581f9040207d2116c1db161107d613b8279161e2c2c0278b11041e0d3415c834116120ebc1cc80b5060607d2107c16d17860732100c33706760abc289820e83f309e413b894f053208b2015c021005607e4100822d866e0cec077820f8a7a016a100c02b053207e6010804f04f209dc5888b0b161e2c24085834d05760ee416e832b00ae07d6586822503e9073613b827916122c3c585804f1622015c0e68b0c821709dc13c8b09161e2c2c0278b1102da042c02b8b0d03eb13040edc48b0da900ae0a2827904ee10fc58783d30a722f0c13b827903c2279c027832f05460ac414e805b07320e94517827904ee2c2c588800515de075c05a80af044a2c3428a84c100561acc0358654839b130424586d5044a0e2413f41538b82083a091c1230d961a841f886668247048c32f83ed0cc5048e1f983ef0d3d013e223827d009d0436086806b0c4a112c314410d8ca2112c32a40fd85520a0a061c2010639013e027833b067e111c27580fd021a0ff412f8261018604b40e640c3809e043419d833f07fa098419b8017018504362758447009e0cec19f80fd024612dc23a804f066e0cbc275810d067e04b402b833b00b60aa429e8153002e2eac1bb809d055214f4223822b01e2005c16a415384f209b41338437031207e40a981f503fa007400b822d14762c9c0ed8ae103b219aa116c279045a08bc55c8a9114220be449d422f845e06045968ae3048a28f2117c973132609144c0422d8cde19c41f7865883f3099c1368189086e09e45958b25156e264421681810cdd054e13c844d02a6076c2458b2d157206044c941db96462acc0c0898e82a71adc34284510da9048e027833b066e016c02782a90215043602784eb0492111c19d833f06e603f62d4810d0975013e2ad844701fa13ac2d4827704f20dcc0968aa709d62c342238005021e0f4c584804f02fa05e41048aef038608b40de894f0ac2157c00a8b4116fe08bc56a404f86e609dc13c844709d604b408783d316122a9c58680fd000a013c587805709161adc3388521096e1b5410484510246152c5b6847715dd013e1b9827904ee013c4c48447025a043c1e98b09154e2c2c19c80bf0a7a0a8c159894f0a4a05440a9404f86e6)) (q (ReplayFast.packedGroup 6 0x4ec53e807980f205a600a892e82770f4c09d8a6503ae280a096c38706f501461978a5b02d629f40b48a6500a2292c1ed812d14fe04ec09b8a71077617945cc852e825b0cbc52d816b14fa05a4532805114960f6c09b8a71088204b40f385850b120ea45014051826e29c40a6816100a215541518b6d02da154c53f416982d2296a0b5ca5b014605ac1e684f082d705a41e9816a82df0a8c5e1416982d229920b5c32f15020014001830682d3074c501414587a20d1a09dc503150104de00e812b087e296c09b8a7d002e24bc1f48a7f02760f6c5328145032a2a020a2c1e50546137a09dc43f14fa296c09b8a4b0276299209bc33f1502280c1978a7d028a29fc09b823f1496053c1ed856d125d051619f833b066e0f5c04680fd00b504fe002845f0d1904ee1e38a7f0616280a09bc32f067e09145404133801e0bfa091c445045104361ac834e82170adc09b4105865e0414223801302120c944d3825d1495041600285ad065e04142228339067a0c941768b99051a0a8c13f84ff05ba0bbc2804105949a0cbc529810505060a8c1468a470b0a075408785e308820eec5284105800a294c526832f041610ec0ea8a4681f70b4c151835681ef001417640e3835e0bac1748b0881bb07540e98a40817b052c49140bb800a0d2a05bc94503a6246a056c57709e502a64da82e7150102962228324811f11f40fd84868117141c0994085834e05ba041c445098a0da41924073804a0b32035c20d03790096037808b04fd0016002802500e60b34027c27f050a0c3c0d8402580e609e413b804f129e020c0358aa7000a2f4c037827f1612009414a408380e609e413b8b0a80e70014015c01700de00ac19d827f050a0aa4148829707960c94086805a80df135c142406d80560b3a035c0050a2d015e1b183aa809f09e413b800506562c340718b090a2e09fc1428aa7056e0acc1e58b0b064a0c8c05f80251622092c00a84c115aa0534334402b855609fa013c24513e100261ed8058800b0024002802706260ab406e804e804f009c002802b020a09e426f8025067e04ec16e8315062e02b400b806d13e2264402b806a80db0f5c07e406b964a2574042819e804f00140048041004a009a027c20f06260aac27e8320804f1124002810504f2013c19f813b004e0c4c18a80ad00ae048c0414041841e0c84191836d079603f42fb805a804f11240028105067e04ec1dc8313062a0c5c00b82250d4602b4314802700810016082827904ee2bbc082827704f201ac0128005016a2c34036810504f209dc0e081c317822a9a036c10504ee09e4035804f1622002400280b5161a2c2c26080a9017a0c942228073161e1b1434386b30d720df406183910daa0d7c246816a80d70c84002c10504f209dc577810504f209dc100810504ee09e4004837716220b4c002806b01762c2c085803b09820b745538989038609c2035c06b04ee041413c8323088a2c3c0eb8a2e80d701b40d0806a80db041413c8277000a02ec585810b00760b7455389890302147c0b68b0c80d7041413c8277161e00241bb806b027e137c0048279020a09dc1e38b0d06da00ac05b81e106a62c242458535031101ae13c810504ee00241e38b0d06da00ac07b89e700d6137c05b81e106a60adc1aa8b0900de122c036406b84f2041413b8a2e801300ac082827904ee02944f38a7100d6023c13d8aef0642138c281835916222c3c1068a2f001203d40eb81be811f137c035c10504f200ac13b80a513ce013c0548b0b1622023c08583b905ba0c5c2768225161a130431486b300d603ec32a408f820a09dc0528279009e2c445858a710056279c189834d0176037415c894f016a2c34260814505be0e244c4808f03f1051613b8279009e2c445858b0d0982016c11283a50caa03d451740a5814a051418982ad01b905160158105014a03ec19f8025009e09e408583b9062a02b40b68057044a048c4f78a7d1476020c0b440a980560414186829d0215029608280a506420e0c1cd8bca80db01b435e40a5814a07f2037c02b0c6618b4101806f0c1a06a431840a581520074151831304f60aac157822f020a0f1c107832306422f2c222839d03c613d413c8225086a02945978b33165a13040a240a584f205140d6808316022ba459881e512c101b60528650805700ac26f810504ee006c13c802b062608b415a822f162228bc5778b0b064200641f4832315aa2c34125844503a601b2117c0bf0af108b6082827704f2006c015822d078e2c32116c01b020a09e413b8b0905462bbc015827904ee004c00c8323129e2b5422281e5161d07361e6845d039a115a107c383064100ae015820e844f006c517420f820a09e413b801b15dd00ae00d804f020a09e413b8b0b1622083c085822700320fa41d7833d15aa078c58682250ab20754015420f87ee041413c827707720c4c18b820f0026253a113c0bb069a0c942228340841f09dc13c804f162200945858b0d044a130431486a3004f009c33440d181a20b42101c62d00d618ca0d4c317035107460e88237046a2ef20fec4810541073611a8236820b04140e686d305b20b5c16d8321093e125c25941dd88820c7a0e6c2c9020a0c820d6c4d103121b042348694833f188430c83ed0c49062636b86bd08d61a420b5c329099a16820b4c0f50ca905160a286ce82b7) (q (ReplayFast.packedGroup 6 0x1f4531408b87a6140c044c089011601540168051047600640af810514f226d4054804b01ee09d4264835904710416028808d035206bc0de8b4917162db408282ad03d6012c10383cb055107ae129835b1329057e5298a49134e27ec0eb8335053607ac169832a811302242d680510452057c4da893500960a720afc229011208ec04583d30b5a01440d481af037a2d245c58b6d02be0ab4103827913650ab6500856f14ed08a6044823b07a6014452484cb134d022e02a8051045208ec5378a6d14c6299c0d4848501160b94203429b94a629244fd8a4d14a20cd41184229805a00741e980510112298c26589aa811300640164055805a08a4028823b0032110c06f829b0112015400a80510532070c155804b04d629cc11b892c855726c413889048537298c4d58a6703522d242188015054a24aa13cc9b5132a26b4014890483f70a2c0fd422980a200b4044823b05560064223829b00aa00541148299038609e44da8935009608da13cc1c303be05ac2a781d704f10a661ca829884532a1c1148a728557111c00c89ab04d6298a11dc01d005902260168051011200644d3801d149201f603e8359035208ec5a4834881130154528802d00a2294c5238089149a0074524801913f6269c1738304817f110c1918325067a0ce41b280bf021614f2154c323064a0cbc1ac84fa85430a8c19784de853f0cd4001429d801e026214cc0f703da24ca149c01101310a46206859503c909f6254840884f3127448b4229950a2814533802912610416545856f141100fe13d8536805b00fc082802d04f229642228051064a04b4009835900fa26a2082c03f148a0414016844300a2015452f822914b2295c0d88b7f093a24a400989a904d701f41ac83248453110c1144105807e2974233802c811710b4534403f84f209ac016827d011604b40828291088a00fa148c29114e504165248445020a0c8a096c445064a0c8c16a833d025909c612e849c811709f4016827904d60144045827105260a4414bc445052b0c8c1978195832a06a2149ca8514ce06f45b6817f140909c652481a91692004c4d3807d0b2a1392045c02d04fa09e4135808a84bb153c0ef408b80a209c40458291088a0c8c19781a9037a2d245b6854304b90a465318a7706162802138ca4d04e2292213ec101005909ee5a481a884f3048c0164277831e02ea047c39d011d00fe0d48b49064a0c8c197833d051a0dec151803e800b06040024091854a0b940484271949e0b9408a80d5054a09be4d38013124d07961638b8b03c909ae051802c84c7052c24c425d922e24cc0bf892a84af06a41bc81b0800b00141c6419b800a066a128c0050a81092e002846e8493001421c40d5800a035211fc00508c108de002850e801700140054235800a095a118c005087508be00284f8845b00141494135800a04d2112c0050815088e00282f482e300140b8421f800a10f2066c0050199045e00281168417001410f4203800a1aa2001c0050005044e0028112840300141c741fd800a142a0fdc005085d058e0028162810f001404341f9800a09ba053c005014d07ce00281f283ef001421541ed800a07b20f7c0050851079e002842683cb001421141e3800a10820efc005083d06f6002841a8363001420c41af800a10520d4c0050821069e002840e834300142704145800a162a04cc0050131022e5338a85140a04cc498403387a201c2016c005005a29840198a45083e14140a28a590116297c52b856f13f9022e0458a60828b0fa452f8145002e24a20a2c00514ba107c2a7849d14ad00ce01680330b5a24a2019c02d00662912059c3590641022e2798b9902da0a8c0d3403394c201440198a5909e62e6429b89fc8067003c002805105da026429f801b0a3900b6002802d14a629b401981a9150d00ce536815f1512070c01985ad126900ce002814b001e00ca03ac54f011500b603a802d07d20512016c15f000a00b420f850517860ae449589330ade245a016c0050296003c5e182a3083e13742a7802d016604820b4c1d500fd01d6002807514aa05a45268a4703aa068452883ff087106861eb8346811b0f1c05a808d09a905a600282ed17322f0c21f82a3034229220afc44109e101d603a81ad02be2a1c02a8a8914da0c2c503415f835a01d402a814582d205340a281a302bd05a6542800502d2299a0a2ca85028a29aa0d6c3d309c501d6529800500e906a62088b410586281a0d3c1b513f906860da89fa833f00140f74195969215a20c4c00502d3070c0ea81f680eb01d4523415f94ce27fc0a680c2828b075409dc14d00f104de1c285848267070c09940c383b201e203fc14f00f3001403f405180f229945408051026e29c4501833503ae137c05782a30b0a06d203cc44500a20c8a014c00f0386075c19a856f09a6093c2b0802904450146061805107ca11145d28078818704ec028832f026e29c454083e914fe030c53e83bb0bca2e642a18168818701e41f48a810276014409b8a7102be2f0450181c10186077c15183dd14c901e6028832f026e29c4525814514fa0fa453f8079038629920a2ca4b00a20f8409d8a65028a29fc0e1816b800a07da09dc051002a001409d8051065e04dc538892f02d629f422d854282d7299450181d7150211141ea413b94ca0144197813714e2292c1f48a7f0386) (ReplayFast.packedGroup 6 0x8844cb4071810a01c419f8445087e03f409c81cf0906122400589dd13be26e40d8814d085a0e8a09cc0850016277409d89b881fb10fc04281d301fa02140ef80790a0e005c13989070b4626fa07ec1d3009604fa038c017087e021403881d303b22a8c12b8b0480e3021421f807100160352038c491009601e40ef827300e226e206ac9e313f2245409989c48067005c01580330bee03f42478040819313441244085803a02140ed80d4810b002c4e480d5087e0f6c4ea81df0132141402381390ba225ac1048309078a032400b808481ab03540058491057a05062f6851c81ab03540a083e3067e111400589c9136e275c00b83e91212274c0a881c3093a093c2a481cf0bf2121c0ce89d1099e0d6426084aa828305240a0800b13a905060a0844908820f1c197814701ee075c0f9853f02d61224198852c8293002c4cc41418282051e00589c88283075c0ef80f70a0a14fc4db855313a5009e234802708a504e60258998823f2bac1c98aec822f0af42f68239005900ce1db803282070f240e640f385ae06aa075c38903a1015e16c805681cb011c2a2400582320012063c04b018d03860e181b101e6067a06ac01d087e002c4e740b183ae07f2050c24b01ed025e1ae8242806703ac072402f85d20352002c033000a00bc0d6802100260282019c109004200bc002800f0066025c009891c812f0c2c00984eb12b900ce002800f000200bc0108447003600cc15481028067003c000830b0036004c1f482a912a500160108033035a0424002802f0026138c1eb8a3b03a6025a002c5ed000a022608480e100590016019802f035a008408480050bda00b2002c01b009a069c2b3855703f608740098b15162e0f1c19e8005067207d2019c021021200cc04480b1088e0e9c0098589023e2472058c08900660084084822680ab011c04c403386ce00be0108109005e02c4000800f00aa00ca058c02f0162045c22382f31732047e2db8542822f02c40108109011200ca058c1ad0042042408b8afb0bda00b402681ed0a4500be0d68021023e003c0588017005d047e010801b023e04240448aee823f06b4578801b004102c600989448143003c058891e8113042404480a102370134016411780262522081c013123502c60e9811a812f0a240be851f023e052c4ae40338026251a010c109004200b4098821b0282025c0b981a5033209540294027893606c2010c0b1004e00841438131003d009e0588033088e04240818001002206b41548447121e267c4f7896f021e02fc19183d713e60cbc0134103816200cc08480e10206045c070c04d01c1045e143899f13b6074c0b581c103860e044f84113866a0912085c91303462452070c2e5052102c601981090162038405c8103933e27bc4ed830b07d227c2070c109006602c423289e70173013414e40b1806602c400880b9121a017447a40b98066005c0d68011088e27a44b6810f017e0c8c1eb89ed065e27ac122899c816300cc08480b1121e2434026846504e6240c0fc890a816300cc08481ad002e27644f389e9009a05340fc899c8067111c08480490066041400780b10552111c4a3810f09e20f5c13b40b1820a003c0198447035a043c1eb802f12a2254c0af8944805f111c08783d7005e038416e82990a4d02ae4a788fd00bb00bc16e80e08067012422380330ab60174173832506460d641b5832f0582042c298405d855600cc02e80110ab601242238279064a0c8c1ac836b065e042c00b827f05a602ac07a81d301620b1429440ab946e02fc4b840718a0e141410e405d855600cc0b1831080670aac2238109006600440d6805d00e202ac07a81d301720b0c2ab84d90b6e02c205cc0bf131d02ae05f897280e306b4223807103a602ac0b0830b0aae136418084e9165d02ae0db8b2680e328ec520814d021e0f5c0d18a3e80bb043c1eb8017145e2c241858b0c8067042415580490066044c0f78b410212005c156403380920aac0f18b6d0a560424010814f00ba00cc038823f01ea074c0bc81f9022e05fc08180ab04a20ccc0a48147031a236409c80b880bb01240f78b4100ba0e5c520414f8212053c00b8a2e855b28bc1618b08829f01240a742ab888e0aac1358109088e0ab40088987021e13c405f832307ae2bec57f832f15fa091451342ad82120aac02e8a2685570aac0088017088e261408780bf09e20c8c1eb8af715e20cbc57a824514490aae00b81ad01162bc2121c24307b10a6e104819e8533003c00888ff11ee0c2c480427983aa046a13bc95912ba0c2c48e4113809201740898a3a84a70bf4279423f83f628fa11dc1fb13d508e602680988453036c0b8417983a60802053c2a5014d053e0e9813e814f053c053411b82d6046c03c417382f605e40d2819904be05ca105c099008b01140248968840f2a7c0f58aa083f7069c2b381c303f611da0f5c2eb01a907760a6827682bf0c2c48d400593162c4c00289508257011404c411583a6082a083c23f072d041602480988203075410540a987860772045c0490113069c179407d854a0452016c12b0059015617280f704ea2e642d8402d805a0224045801900aa00742228051015201f40808105002a014414c826b055504160d4848514f629cc53b89ad14ea0d3c0cf842d05d2041a03eca4900fa269a054c02d0112007400c80511356)))) (q (q (ReplayFast.packedGroup 6 0x5416a80db0112003c0b8823a81130d3c48640858006012c02685ed13590206036800a80ff001c553407b8022003c47e406d8022003c47d405d82fa0682022c335075a06d2019c1d300fd00be036809e800f00bc003800100f2042401989bd0083151c15084708067042422380130032138c27880a70685001e01780070057000403c4007800e00cc01580ab009d00ae01580b301ee2e642ae82a1051d00ce0198080800f001c022809300cd00be017807b005e01042f68109005a0174084844701be006455a8013014d0106020807b8bda0222020c5ed021200b4020805d937a017402482a1010901060848ab902122844223801312760064548807b09e22aca017c02f052e0102027c445015a0c8a020c02f00820264172804b011501061728019011a0b941f480bb0a66010405e8289065e0cd40be806f158a2afc0278ac28177285c0808a0a815b0cbc056408d951a2a9455180bb1419010654c835b152d00be0178041010226f422280df15662ad40f5854715220a9400a893a8103004c2228ab501be00640534041805e01040408067850e017a020c02f00670064222828701be00cc22280df00ce0204052801306b20234020820d018600ac06482031425032611282031429030e5498225037a2a541eb8196808309bc4fd8a4d148a0104527408d95822a6450c893d157a01060e9804081030dd4052402f800e00bc022ca9d15762ae4055835b142100be14380930042011404c4007811a001c55d8a9d1572075414f8a10800f001c5528aa309a2283405d833507f20b8c0c586ff02f607c40688080800f00bc0808ac514a6001c50b402f84f600ba046c345011a0064548408d80322a6454b80c3148a08340468a0a81871b4c50582e306b50116022831912e902f6172856902aa16d2020c42d008102ee19a81d9026e00d2053cab31522029c49d40b385c60bac16682d1138e270c169835901662702020c2a5008102ce112828b010d02ae17282eb13790216042840d05ca26f204ac2cd05a20dc4177408d866a056a045c997138e26e41ad89c4810b0bac2064077809a01e2030c44503ca06e4206405380c201dc029407985520f2c14280fb050501b611981ff04b5017e25c805705f60da437f82cd0966125c177402f86ea1b4c171802f051d017617580490865013e16980868083054c2d14033951a2a6c54f82071372004c49b80a7154100ae1eb80f30105008616d804f0dfd006e1098174802f01340eb80848007006c001400783a607f2001c017000600cc0034003800600ac256809500da048c00b82d305b6007407c8139087e0fa4010805d0082167406a89a480bb082c4d3404184e601e2010c9d5004226da015c43f0056000c4de89ef003a2734091814d13e6030c4cf400380060104091805d142e0484551405d80be041c506404180060104256806d02460b6c00b843f011a022c08a805c811729b4293808b16090236002805f020e28ac5168a29031e066a020c003008210fc091802b03ba2c9a020c0030056017c0838a268007000c0208123003a2a5a020c003008212b404a801d01f22a3454c8a451416134410680b304990106001802b003a2a42001c003008212b403682db003a048c530898300920a4a020c0030056048c00e8ae68007000c256809500da0b4c16d80f9003a10fc1f48021837a2db40108acb12fa2b340c081f68043008451189fd045a2882010c4630ade047c52f4003804217b4015801d15922ba40018a1e804310fc016846300560084046801d15922ba41168ae480430124231802b01560074010804081570a1c0078011002e02aa04dc12703bd01760c782230176075405e402f865e0c82001c1d70006088c0b5832f03860f1c572402180ba069c2ab809b005e0cbc010409b953a0dbc5484021834e159c0108ae715920f1c2b78ae480bb273400289bc808328440028a1e805f08040178ae703ae2b22017c005157228440c783c0805700ac0178017088e156c2f683250b4a0b54259833702ce099c5d5402f80ba00ae0918017022e00ac00e843f01fa2662015c0170056045c017843f026a278c064890a805f0074017802b008210fc08b800113ae27544e481d703fa0442020c117005e0074484800d12d500ae00b8117005e0af409c809b0056010421f82d3005a023409d800f04e6042c485413b8366271a04dc09b005d04e609c800f002223d209cc907001a25a204dc01d0b76003c484403387b600ca02fc1d9044500ce28b803300be027c286809a82230af40208a5d011a145c52f814504920b4c13e404180561c0c1198111008104860e98222822f00bc00082e9092600aa072c2e91745021607a820d06ba06fa017c02f03b6124402380e5001600bc04289a512ca266c0c381d5051103f64cd89a5134205a448140e581ca076c01740e581fa002c0728491009a17b44d540e581fa02140e9802f013217b4144818701c903f6042800b005e0fa421f813513ca278c4f089dd09a2076412440c993ba076403f402f822e0fa4042802f07c60f7c06481df0a0e002c4f189dd00e226e2064c02f07c60f7c042800b01fa0c4409089c51386271c0ea80c88243141c2a78085029a04840e185db13f103f64fb89bf031227d2038c57d133500be0428071087e03f45148a2b005e266a07ec08503622dfc00589a11346) (ReplayFast.packedGroup 6 0xc45d6402f803e0f6c01d85170626140c0248003005e00a2021c27f01820314132402989be01bc18980288063099c25980f103fe027a017c0c507ea0b82014c06f02ba0c8200fc01f0046004c018826704da000c017802903522d040038a9b12722abc2028aa88053004c2228323064a0b5419c833d070e016c03c812d01ce033c380401f805e0fa400f80130062098413381a9037a077c5a08b6d00ea01ec12b86ef0052062c04281c480630fa409e8025892e2eaa00fc01f005e01ac1f4800303522d040128031003a2bdc512857d15e100c64f1807113b9009600181bd16da06a42ef8b41004a01f4018808106b20b0c1908a37146a0cbc120402583522d0400e810113ee0b0c4d2401f803e004c017806b07d2025c009800307d2024c021805f004a028202fc1a903be01b403a8949129a044c48c4043836206f40ef811516fe2db403a8921122e010c03b401f805e000c0358131003e000c02081a916822d2402f83cb06460c94257839906820ef414084970466057202fc00307d2017c14182a30aba038c03180dd02c101ae1f4802f00d61114192835906460cbc001819500fa00c60d481bd16822db4040807f15e62bd4018822480ff06f45b680810362126c5bf81a9168206bc2fc80a7058628d40e184c10dde022422a406b888a0c8c19e8339064a0fa4035801305aa0e1c02d809700f30bbc178406b800601041f4802f00be013c0d48b4101c6018c16186ef031e267a02fc08d161100be00183d30a0600bc003806b153500be00183d30a06025403f8bc300be0a8c2d683e9005e06a40ef832f1692177c03a828d016e25541f5807880ff2f0c04a805f000601fc2d683e9012f06f40ef8b6d00ea025c48e405f97a60f4c5c3805e812b16b40988094805f2f4c1698bc30562083c190802f06b20db408d8408812b000c00f405f85b20ae402f80950a122eb4259409587620bdc04a40a794662c4c1858b1a806300c437740a183be01d41d38950812f251c0bf895c80ef290c5168077124902365868aef061628ba044c18b02ee05ec0be820909460472040cb1515e205fc518407d95f22c6458f830b147100a614c802880f7258c4a4817f123d01e657c8b1f147204cc4ab40778386098a036caf516062c1c0e4894a806f05ec0c18217006d00a629380288043000c01040178232005a01cc0190015008e011803880d704045574029805224da033c0071535017e16b82d9005f078402d402387d2000c003805f088e002c5478109154e019c06f8aa9155617b45248023005d019e0018a8f088e2ab45578a9b03aa0c8c278832f04622aa202fc0030082001c0018aa700162a3c02f844515360c8c197802f03a602bc288405f800e000c5588aa7155a002c5478aaf1556077c2838a9b03aa07f459c8a49031605dc074817d010a09644bd405d88820f5c05483cf01e6015c24f810306a605b2020c09300bd00e60018007137500be0018a0e804b000c012806c8017002c00b8006805300344bc402585b61bfc0778024803b132c1e5826a802f005400b801d001600ac017809300f5007600e80390052002c15e828700c6242c0d4807d169227740b7855c803b00e4014801d13b500f6150855c80730fa4014801d001600e40708913032a01f44fa83d30a0608f44fc403981c227c2014c041001500760498017802e0074007892b0016019c03b8946803b0074005806700590076082801700ba08e44ed40178016005c000800f003a019c03c890e803b002c02e802d002e0fa4007807712ba0bac0cf80f7041200e45af83e7018e00f448e401780160a1c00b801d001601741f48077121e267c4f88029038627cc28183d3011627ba02ec0670015010e0e1806a803b002c1438253002f017c016400b802a005c0018939003a002c006802f12f5002e00b8003137601240058aa6803b005c00e8003156201245538a9b13762924106835d141e03d4072831a802f000c00b89d900862bbc02e8015010200bc4c24085846606ec3814081809600544a2800f03ce14640f48af280bb000c00b804315de276400e8015128a003c57c809714c5010e001801713b2024c00a89450142298a00bc01507d2000c00b804913ce010c486800f13d60174017896c80bb011c0fd4043805a010c4f340498126000c02f40438172243200bc015010a000c02180490102005c0078097005e00b200bc003010a010c024801d0102246c017812d005a005c4aa404980860214001801d12ae003c29f85670112263451c802f07d204b458f856f1641010e0428003003a2c444a78043145e012401680e7011a017404cc44105a901760738003129e003c134805d06fd00be07383e9005d02360e087028093003c024820d019a087c1ac80b51619010e4a7898900860a72044c04b001e079c28c81e916390216001808505b61c2402f40858006021400a806d0126023404c408580860a4a00ec085003a2a6c044800f014d022604480a7802a2512044c44708b22bc44ec808900922a6c512823703820c9404f8359045102360248976810b021400e89bb02122a9c223810d0649022e12e84e6810b000c2238085011204241f484f113ce2c345848049038608dc00a894e811317b4084802c810b021415e80030bda00b4044801512360fa400781fb14690226223832507d20d6404284470006)) (q (ReplayFast.packedGroup 5 0x2ba42798b9909820a0c14282a305a6021c0be812f03820a34013816a800300b401884e3143e000422384a100062b541ed8a91001e250c0098325017e002c191802306b20dac07a834109e6129c26d80ca8063138c1ed8a911592010404d402d930200b42f6812b00a100b60088551152100ae06b839f01a5005e17582e915a9001e00b8007151d008e01685ed15d1002e4e480230006272c01589d501ee2e6400583751332130c01a400b8056275400589d7135202c44cc4023807e0fa44e989cd0006272c01589d50a2203dc5b685e3173200240118043079a0f2c4e481c3006200f4484404387d200fc004802313a2274c02181c31391010e00589d7005627541f489d3139a144426384c10b9e13c44e7403f8056000c4e584f31732010c151803e8087000c141827f09be0f2c07f80428063266419a82350ade075c4e7802302ca0112015c3e9088a000c4e5850307a600c414a89cc801700ac2a8800a8057001402680031396111c084802a809b001408481408097064406c8215043101260eb8a1e807f27540da899880570aa44e640178056006400b402b8006009601d8025158e00fc564802b02322b3449f80a315960a9c048402b80760094563803f159200ac17280131392012c030403f804a042401f403b80060094024803b009a2b5422180df15c20fa457285a504e20cbc4a1847100262732026c109009300ec012804915aa00fe22280df007d012601d8025014600fc57080410116250c00989cd05d6013a020c1c307d22b9201fc05d0063111428183250082020c1e48031077a01e201ec00f013500ee012803b007a110c06f8ad715b2046415e85ed005a013407b81ed128200fc1748013080100fe0d4848502320af42f6802d009a10b41b08275084a0b4c1ac84cf065612f414d8ada807b046422182bd0bda00b402682a88077009401e8adf15b211140ef81bd0a0a17bc1f48adb0982154c11781cf091202941ac84ab099e11fc1e4810e804b000c08c8039004a00ec5648ac71436046401c803f15a100ee0018025023200e401d8ae715ba00f617280f7173200f40ca403b804a046401c81df0a0a00ec50e856f07d22b6a01dc1bd007603dc5cc853707d228840e1802b013500ee50f81d70075009608c80030212015c0498021008214242598013004900ee19a80ae806f039c009809880670f2c02c401f803e0272018c3b10732023a017c03702ed007e1da809e800b007c00284e307b6000c033801f000a138c1ed8023088e13c4001801307b6001c5548a0f006624e200fc01f0012007c01780298076145c1ed85030006004c0188205005100c602b80930966) (q (ReplayFast.packedGroup 3 0x840008047004600340088941151e004c28b82d3001e0d82003c003000e009401980290016008400e40238042008a012c02100020b9407b8b9916be06542ae832f05460c9c1ac81cb057d008601080570972024c1b484b3092e0bbc039401b805e061400d4009958e002401d8a8e803b0074000402380aa000200bc00900460fa400b40238e0608cc0ff8037010a2ed41158052802f0214073870304be08ac015400180022b8a007c017001500060018001004a2a42000c00103b62b9a000cac9001e2a441ed8000801f2b24020804902d500060018ad50002003c5728441065603ac50f83350765003e0018ad50002) (ReplayFast.packedGroup 2 0x28003000206440038015030e005c00c806501da00240e3804b042100260018187000204a40ab8158800f000c000800707b601a2003c0010006005412f82610326001c00d801e800f00040c98177000604940018001032605ec1238143079a1532001c0390003000c0038001001225fa000c0070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19980 : (runProg 6 (evenMask 217) (s19980,get4 s19980 0) p19980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h41 h50 h51 h53 h55 h57 h69 h74 h75 h85 h89 h98 h105 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u105 (R u74 (R u65 Z441 65) 74) 105)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u106 := (R u105 (R u98 (R u74 Z2171 74) 98) 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s19980 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5788,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1452 96),(R Z7298 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2670,Z3874⟩,⟨⟨(R Z350 u69 69),(R Z6292 u75 75),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z7466,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,Z3048,Z4445⟩,⟨⟨(R Z775 u75 75),Z6728,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z2028 u119 119),(R Z7711 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3325,Z5072⟩,⟨⟨Z1114,Z6963,Z1114,Z1114⟩,(R u48 Z2364 48),Z3644,(R Z5492 u106 106)⟩⟩,⟨⟨⟨Z141,Z5837,Z141,Z141⟩,⟨(R u32 Z1520 32),(R Z7329 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u55 Z2797 55),Z4035⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u106 106),Z6392,(R (R u74 (R Z511 u66 66) 74) u106 106),(R (R u74 (R Z511 u66 66) 74) u106 106)⟩,⟨(R Z1812 u97 97),(R (R Z7517 u89 89) u118 118),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z3105,Z4579⟩,⟨⟨(R Z907 u50 50),(R Z6776 u75 75),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R u105 (R (R Z2131 u73 73) u97 97) 105) u106 106),Z7796,(R (R u105 (R (R Z2131 u73 73) u97 97) 105) u106 106),(R (R u105 (R (R Z2131 u73 73) u97 97) 105) u106 106)⟩,Z3385,Z5284⟩,⟨⟨(R u32 Z1219 32),(R Z7062 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2432 112),Z3737,Z5576⟩⟩,⟨⟨⟨Z187,Z5980,Z187,Z187⟩,⟨(R u32 Z1577 32),(R Z7375 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u113 (R u105 Z2927 105) 113),Z4205⟩,⟨⟨Z621,(R (R Z6516 u89 89) u118 118),Z621,Z621⟩,⟨Z1893,(R Z7560 u118 118),Z1893,Z1893⟩,Z3163,Z4691⟩,⟨⟨(R u67 Z981 67),Z6809,(R u67 Z981 67),(R u67 Z981 67)⟩,(R Z2240 u75 75),Z3454,Z5357⟩,⟨⟨Z1307,(R Z7090 u118 118),Z1307,Z1307⟩,(R u112 Z2484 112),Z3800,Z5679⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6140,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1644 96),Z7421,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2998 u106 106),Z4289⟩,⟨⟨(R Z692 u10 10),(R Z6656 u118 118),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1974 u118 118),Z7606,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u48 (R u32 Z3274 32) 48),Z4843⟩,⟨⟨Z1025,Z6862,Z1025,Z1025⟩,Z2319,Z3555,Z5395⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z7125 u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u113 Z2605 113),Z3854,Z5724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5813,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1466,(R Z7306 u75 75),Z1466,Z1466⟩,Z2677,Z3881⟩,⟨⟨Z378,Z6316,Z378,Z378⟩,⟨Z1770,Z7486,Z1770,Z1770⟩,Z3052,Z4481⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6735,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2045 48),Z7770,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3331,Z5186⟩,⟨⟨(R Z1147 u118 118),Z7001,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2388 112),Z3651,Z5524⟩⟩,⟨⟨⟨Z161,Z5859,Z161,Z161⟩,⟨(R u32 Z1535 32),(R (R Z7347 u75 75) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z4043⟩,⟨⟨Z531,(R Z6407 u89 89),Z531,Z531⟩,⟨(R u98 Z1845 98),Z7533,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3121,Z4617⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6780,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z2158 u10 10) u34 34) u41 41),Z7807,(R (R (R Z2158 u10 10) u34 34) u41 41),(R (R (R Z2158 u10 10) u34 34) u41 41)⟩,Z3425,Z5306⟩,⟨⟨(R u96 Z1235 96),Z7069,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2436 112),Z3761,Z5585⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6020,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1600 96),Z7402,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2946,Z4233⟩,⟨⟨(R Z639 u9 9),Z6572,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1899,(R Z7580 u89 89),Z1899,Z1899⟩,(R Z3206 u118 118),Z4709⟩,⟨⟨Z991,(R Z6833 u89 89),Z991,Z991⟩,(R u48 Z2259 48),Z3491,Z5363⟩,⟨⟨(R u74 Z1350 74),(R Z7096 u89 89),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u113 Z2506 113),Z3816,Z5684⟩⟩,⟨⟨⟨Z308,Z6164,Z308,Z308⟩,⟨(R u96 Z1649 96),(R (R Z7439 u89 89) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3009,Z4307⟩,⟨⟨(R u74 Z703 74),(R Z6680 u118 118),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u55 Z1993 55),Z7611,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u112 (R u96 Z3300 96) 112),Z4875⟩,⟨⟨Z1037,Z6887,Z1037,Z1037⟩,(R u105 Z2332 105),Z3561,Z5405⟩,⟨⟨Z1413,Z7139,Z1413,Z1413⟩,(R Z2626 u119 119),Z3859,Z5749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1488 u21 21),(R Z7312 u75 75),(R Z1488 u21 21),(R Z1488 u21 21)⟩,Z2748,Z3981⟩,⟨⟨Z403,Z6344,Z403,Z403⟩,⟨Z1796,Z7493,Z1796,Z1796⟩,Z3077,Z4503⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6742,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2065 112),Z7775,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3341,Z5221⟩,⟨⟨(R u85 Z1175 85),Z7013,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u48 Z2403 48),Z3665,Z5547⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5870,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u96 Z1556 96),(R Z7364 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u55 Z2844 55),Z4067⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6428,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u98 Z1856 98),Z7538,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z3134,Z4633⟩,⟨⟨Z936,Z6787,Z936,Z936⟩,⟨Z2197,Z7816,Z2197,Z2197⟩,Z3433,Z5312⟩,⟨⟨(R u96 Z1242 96),Z7076,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2473 112),Z3767,Z5624⟩⟩,⟨⟨⟨Z258,Z6080,Z258,Z258⟩,⟨(R u96 Z1604 96),Z7408,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2965,Z4243⟩,⟨⟨Z660,Z6596,Z660,Z660⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7586 u89 89),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R u55 Z3222 55),Z4717⟩,⟨⟨Z1005,Z6850,Z1005,Z1005⟩,(R u112 Z2275 112),Z3498,Z5374⟩,⟨⟨Z1371,(R Z7102 u118 118),Z1371,Z1371⟩,(R u113 Z2550 113),Z3823,Z5695⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z6252 u75 75) u89 89),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1656 96),Z7453,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z3023 u51 51) u57 57),Z4359⟩,⟨⟨Z721,Z6708,Z721,Z721⟩,⟨Z2007,(R Z7699 u89 89),Z2007,Z2007⟩,Z3317,Z4900⟩,⟨⟨Z1041,(R Z6923 u75 75),Z1041,Z1041⟩,Z2336,Z3613,Z5416⟩,⟨⟨(R u32 Z1431 32),Z7149,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2647,Z3863,Z5766⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5832,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u85 Z1507 85),(R Z7319 u75 75),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R (R Z2757 u50 50) u53 53),Z4011⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6360 u89 89),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u67 Z1800 67),Z7500,(R u67 Z1800 67),(R u67 Z1800 67)⟩,Z3100,Z4529⟩,⟨⟨Z883,(R (R Z6768 u75 75) u89 89),Z883,Z883⟩,⟨(R u112 Z2073 112),Z7786,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3372,Z5255⟩,⟨⟨(R Z1199 u119 119),(R Z7055 u75 75),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u112 Z2428 112),Z3680,Z5563⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5942,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u96 Z1560 96),(R Z7369 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2890 u118 118) u119 119),Z4121⟩,⟨⟨(R Z591 u10 10),Z6448,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u98 Z1860 98),Z7544,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R Z3155 u117 117),(R Z4667 u106 106)⟩,⟨⟨Z967,Z6797,Z967,Z967⟩,(R u105 Z2218 105),Z3446,Z5337⟩,⟨⟨(R Z1275 u9 9),(R Z7084 u89 89),(R Z1275 u9 9),(R Z1275 u9 9)⟩,(R u112 Z2478 112),Z3774,Z5668⟩⟩,⟨⟨⟨Z272,Z6116,Z272,Z272⟩,⟨(R u96 Z1608 96),Z7414,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2994,Z4255⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6619,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u98 Z1955 98),(R Z7600 u118 118),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3260,Z4729⟩,⟨⟨Z1016,Z6857,Z1016,Z1016⟩,Z2295,Z3506,Z5389⟩,⟨⟨Z1380,(R Z7119 u89 89),Z1380,Z1380⟩,(R u113 Z2557 113),Z3842,Z5704⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z6272 u75 75),(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7459,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3042,Z4405⟩,⟨⟨Z741,(R Z6720 u89 89),Z741,Z741⟩,⟨(R Z2024 u119 119),(R Z7704 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3321,Z4940⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z6948 u89 89),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z2341,Z3618,Z5441⟩,⟨⟨(R u96 Z1445 96),Z7170,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2651 u50 50) u51 51),Z3869,Z5776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5794,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z1456 96),(R Z7299 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2674,Z3875⟩,⟨⟨Z353,Z6296,Z353,Z353⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),Z7467,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106)⟩,Z3049,Z4455⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6732 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z2029 u119 119),(R Z7720 u89 89),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3326,Z5132⟩,⟨⟨(R u85 Z1122 85),Z6969,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u112 Z2376 112),Z3645,Z5505⟩⟩,⟨⟨⟨Z158,(R Z5849 u106 106),Z158,Z158⟩,⟨(R u32 Z1530 32),(R Z7331 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u55 Z2807 55),Z4037⟩,⟨⟨Z518,Z6396,Z518,Z518⟩,⟨Z1818,(R Z7520 u89 89),Z1818,Z1818⟩,Z3108,Z4583⟩,⟨⟨(R Z908 u50 50),(R Z6777 u75 75),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u106 106),(R Z7803 u118 118),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u106 106),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u106 106)⟩,Z3388,Z5288⟩,⟨⟨(R u32 Z1221 32),(R Z7065 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2433 112),Z3756,Z5581⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6000,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1581 32),(R Z7396 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2930 113),Z4211⟩,⟨⟨Z622,(R Z6524 u89 89),Z622,Z622⟩,⟨(R Z1894 u53 53),Z7564,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3181,Z4693⟩,⟨⟨(R Z984 u81 81),Z6810,(R Z984 u81 81),(R Z984 u81 81)⟩,Z2242,Z3456,Z5359⟩,⟨⟨Z1316,Z7092,Z1316,Z1316⟩,(R u112 Z2487 112),Z3810,Z5681⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6148,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1645 96),(R Z7435 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2999,Z4299⟩,⟨⟨(R Z694 u10 10),Z6664,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1977,(R Z7607 u118 118),Z1977,Z1977⟩,(R u48 (R u32 Z3280 32) 48),Z4846⟩,⟨⟨Z1030,Z6871,Z1030,Z1030⟩,(R u105 Z2326 105),Z3557,Z5396⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R Z7126 u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u113 Z2615 113),Z3855,Z5729⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z5814,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1472,(R Z7307 u75 75),Z1472,Z1472⟩,Z2678,Z3886⟩,⟨⟨Z379,Z6328,Z379,Z379⟩,⟨(R (R Z1788 u3 3) u51 51),Z7487,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z3054,Z4497⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6737 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2050 48),(R Z7771 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3333,Z5189⟩,⟨⟨Z1148,Z7003,Z1148,Z1148⟩,(R u112 Z2389 112),Z3656,Z5526⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5862,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1546 96),(R (R (R Z7348 u75 75) u89 89) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z4045⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6408 u89 89),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u98 Z1846 98),(R Z7534 u118 118),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R Z3126 u53 53) u57 57),Z4619⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6782 u89 89),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z2159 u10 10) u41 41),(R Z7809 u118 118),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3427,Z5307⟩,⟨⟨(R u96 Z1236 96),(R Z7071 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2437 112),Z3763,Z5586⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6024,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1601 96),Z7403,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2958,Z4237⟩,⟨⟨(R Z640 u9 9),Z6580,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7582 u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R Z3208 u118 118),Z4711⟩,⟨⟨Z992,(R Z6836 u89 89),Z992,Z992⟩,(R u48 Z2261 48),Z3493,Z5365⟩,⟨⟨(R u74 Z1353 74),Z7098,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u113 Z2508 113),Z3817,Z5685⟩⟩,⟨⟨⟨Z309,Z6168,Z309,Z309⟩,⟨(R u96 Z1651 96),(R Z7441 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3018,Z4323⟩,⟨⟨(R u74 Z704 74),(R Z6684 u118 118),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u55 Z1996 55),Z7630,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u112 (R u96 Z3306 96) 112),Z4879⟩,⟨⟨Z1038,Z6888,Z1038,Z1038⟩,(R u105 Z2333 105),Z3564,Z5412⟩,⟨⟨(R u32 Z1420 32),Z7142,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2628,Z3860,Z5760⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5825,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u85 Z1500 85),(R (R Z7315 u75 75) u118 118),(R u85 Z1500 85),(R u85 Z1500 85)⟩,Z2749,Z3993⟩,⟨⟨Z404,Z6348,Z404,Z404⟩,⟨Z1797,(R Z7496 u118 118),Z1797,Z1797⟩,Z3078,Z4507⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6745,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u112 Z2067 112),(R Z7782 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3351,Z5227⟩,⟨⟨(R u85 Z1185 85),Z7014,(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u48 Z2405 48),Z3666,Z5548⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5871,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u96 Z1557 96),(R (R Z7365 u75 75) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2866,Z4091⟩,⟨⟨Z565,(R Z6432 u118 118),Z565,Z565⟩,⟨(R u98 Z1857 98),Z7540,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3141,Z4643⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z6790,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z2198,Z7817,Z2198,Z2198⟩,Z3434,Z5330⟩,⟨⟨(R u96 Z1244 96),Z7079,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2474 112),Z3769,Z5647⟩⟩,⟨⟨⟨Z261,Z6092,Z261,Z261⟩,⟨(R u96 Z1605 96),Z7409,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2968 u50 50) u57 57),Z4245⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6600,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1924,(R Z7587 u89 89),Z1924,Z1924⟩,(R u55 Z3225 55),Z4719⟩,⟨⟨Z1010,Z6853,Z1010,Z1010⟩,(R u112 Z2285 112),Z3500,Z5376⟩,⟨⟨Z1374,Z7104,Z1374,Z1374⟩,(R u113 (R u98 Z2551 98) 113),Z3824,Z5696⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z6260 u75 75),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1657 96),Z7455,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z3025 u51 51) u57 57),Z4363⟩,⟨⟨Z724,Z6712,Z724,Z724⟩,⟨Z2014,(R (R Z7700 u89 89) u118 118),Z2014,Z2014⟩,Z3318,Z4903⟩,⟨⟨(R u85 Z1070 85),(R Z6924 u75 75),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u105 Z2338 105),Z3615,Z5417⟩,⟨⟨(R u32 Z1432 32),Z7150,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2648,Z3864,Z5767⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5833,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u85 Z1512 85),(R (R Z7321 u75 75) u89 89),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R (R Z2759 u50 50) u53 53),Z4017⟩,⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u106 106),Z6372,(R (R u74 (R (R Z507 u66 66) u73 73) 74) u106 106),(R (R u74 (R (R Z507 u66 66) u73 73) 74) u106 106)⟩,⟨Z1808,(R Z7513 u89 89),Z1808,Z1808⟩,Z3101,Z4537⟩,⟨⟨Z897,(R Z6770 u75 75),Z897,Z897⟩,⟨(R u112 Z2074 112),(R Z7788 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3373,Z5267⟩,⟨⟨(R u32 Z1209 32),(R (R Z7057 u75 75) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2429 112),Z3708,Z5564⟩⟩,⟨⟨⟨Z184,Z5956,Z184,Z184⟩,⟨(R u96 Z1561 96),(R Z7371 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2892 u118 118),Z4133⟩,⟨⟨(R Z616 u75 75),(R Z6500 u89 89),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1869,Z7545,Z1869,Z1869⟩,(R Z3156 u117 117),Z4677⟩,⟨⟨(R u67 Z968 67),Z6798,(R u67 Z968 67),(R u67 Z968 67)⟩,(R u105 Z2226 105),Z3447,Z5339⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z7086,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R u112 Z2479 112),Z3793,Z5669⟩⟩,⟨⟨⟨Z287,Z6120,Z287,Z287⟩,⟨(R u32 Z1633 32),Z7415,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R Z2995 u106 106),Z4257⟩,⟨⟨Z671,Z6620,Z671,Z671⟩,⟨(R u98 Z1957 98),Z7602,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z3261 u119 119),Z4731⟩,⟨⟨Z1017,(R Z6858 u118 118),Z1017,Z1017⟩,Z2303,Z3510,Z5391⟩,⟨⟨Z1395,(R Z7120 u89 89),Z1395,Z1395⟩,(R u113 (R u98 Z2558 98) 113),Z3847,Z5706⟩⟩,⟨⟨⟨(R u67 Z344 67),(R (R Z6276 u75 75) u118 118),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u98 Z1750 98),Z7460,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z3044,Z4413⟩,⟨⟨(R Z772 u75 75),Z6722,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z2025,(R Z7706 u89 89),Z2025,Z2025⟩,Z3322,Z5001⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6950,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2345,Z3619,Z5453⟩,⟨⟨(R u96 Z1446 96),(R Z7293 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2652 u50 50) u51 51),Z3870,Z5784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5801 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1457 96),(R Z7301 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2675,Z3876⟩,⟨⟨Z354,Z6300,Z354,Z354⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),Z7476,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106)⟩,Z3050,Z4459⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6733,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2038 48),(R Z7721 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3327,Z5147⟩,⟨⟨(R u85 Z1126 85),(R Z6983 u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2377 112),Z3647,Z5506⟩⟩,⟨⟨⟨Z159,(R Z5852 u106 106),Z159,Z159⟩,⟨(R u32 Z1532 32),(R (R Z7344 u75 75) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z4039⟩,⟨⟨Z519,Z6400,Z519,Z519⟩,⟨Z1828,(R Z7521 u89 89),Z1828,Z1828⟩,Z3109,Z4611⟩,⟨⟨Z920,(R Z6778 u75 75),Z920,Z920⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u106 106),Z7805,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u106 106),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u106 106)⟩,Z3394,Z5289⟩,⟨⟨(R u96 Z1229 96),(R Z7066 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2434 112),Z3758,Z5582⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6008,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1582 32),Z7398,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 (R u105 Z2933 105) 113),Z4221⟩,⟨⟨Z628,(R Z6528 u89 89),Z628,Z628⟩,⟨(R Z1896 u53 53),Z7566,(R Z1896 u53 53),(R Z1896 u53 53)⟩,Z3184,Z4703⟩,⟨⟨Z989,(R Z6830 u89 89),Z989,Z989⟩,(R u48 Z2248 48),Z3488,Z5360⟩,⟨⟨Z1329,Z7093,Z1329,Z1329⟩,(R u49 Z2504 49),Z3811,Z5682⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6152 u118 118),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1647 96),(R Z7436 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3005,Z4301⟩,⟨⟨(R Z697 u10 10),Z6668,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u55 Z1989 55),Z7609,(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R u48 (R u32 Z3283 32) 48),Z4848⟩,⟨⟨Z1031,(R Z6885 u75 75),Z1031,Z1031⟩,(R u105 Z2327 105),Z3559,(R Z5399 u106 106)⟩,⟨⟨(R Z1411 u75 75),(R Z7127 u89 89),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u113 Z2616 113),Z3856,Z5746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5815,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1485,(R (R Z7309 u75 75) u89 89),Z1485,Z1485⟩,Z2679,Z3975⟩,⟨⟨Z400,(R Z6332 u118 118),Z400,Z400⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z7490 u89 89),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z3055,Z4499⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6739,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2058 112),Z7773,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3335,Z5196⟩,⟨⟨Z1165,Z7008,Z1165,Z1165⟩,(R u112 Z2390 112),Z3661,Z5529⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5865,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1547 96),(R (R Z7352 u75 75) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u55 Z2841 55),Z4055⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6416,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u98 Z1847 98),Z7536,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R (R Z3130 u53 53) u57 57),Z4625⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6784,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z7810 u118 118),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3428,Z5308⟩,⟨⟨(R u96 Z1238 96),Z7073,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2471 48),Z3764,Z5597⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6032,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1602 96),Z7405,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2959,Z4239⟩,⟨⟨(R Z644 u9 9),(R Z6584 u118 118),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z7583 u89 89) u118 118),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R Z3210 u118 118),Z4713⟩,⟨⟨Z993,(R Z6837 u89 89),Z993,Z993⟩,(R u112 Z2273 112),Z3495,Z5369⟩,⟨⟨(R Z1355 u89 89),Z7099,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u113 Z2512 113),Z3820,(R Z5692 u106 106)⟩⟩,⟨⟨⟨Z310,(R Z6236 u75 75),Z310,Z310⟩,⟨(R u96 Z1652 96),(R Z7442 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z3020 u51 51) u57 57),Z4345⟩,⟨⟨(R u74 Z714 74),(R Z6688 u118 118),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1999,Z7631,Z1999,Z1999⟩,(R u112 (R u96 Z3309 96) 112),Z4880⟩,⟨⟨Z1039,Z6892,Z1039,Z1039⟩,(R u105 Z2334 105),Z3591,Z5413⟩,⟨⟨(R u32 Z1426 32),Z7143,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2645,Z3861,Z5764⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5826,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u85 Z1501 85),(R Z7317 u75 75),(R u85 Z1501 85),(R u85 Z1501 85)⟩,Z2750,Z4001⟩,⟨⟨Z405,(R Z6357 u89 89),Z405,Z405⟩,⟨(R u67 Z1798 67),Z7498,(R u67 Z1798 67),(R u67 Z1798 67)⟩,Z3080,Z4511⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6746,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u112 Z2070 112),Z7784,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3355,Z5231⟩,⟨⟨(R u85 Z1186 85),(R Z7053 u75 75),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u48 Z2406 48),Z3668,Z5557⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5872,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u96 Z1558 96),(R Z7367 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2887 u118 118) u119 119),Z4109⟩,⟨⟨(R Z588 u10 10),Z6440,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u98 Z1858 98),(R Z7541 u118 118),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R Z3152 u117 117),Z4645⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6791,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,Z2209,Z3437,Z5332⟩,⟨⟨(R u96 Z1245 96),Z7080,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2475 112),Z3771,Z5649⟩⟩,⟨⟨⟨Z262,(R Z6108 u75 75),Z262,Z262⟩,⟨(R u96 Z1606 96),Z7410,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2971 u50 50) u57 57),Z4247⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6608,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1934,Z7597,Z1934,Z1934⟩,Z3234,Z4723⟩,⟨⟨Z1014,Z6854,Z1014,Z1014⟩,(R u112 Z2286 112),Z3503,Z5381⟩,⟨⟨Z1375,Z7105,Z1375,Z1375⟩,(R u113 Z2552 113),Z3829,Z5702⟩⟩,⟨⟨⟨(R Z326 u3 3),(R Z6264 u75 75),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1658 96),(R Z7456 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3035,Z4389⟩,⟨⟨Z735,Z6713,Z735,Z735⟩,⟨Z2016,(R Z7702 u89 89),Z2016,Z2016⟩,Z3319,Z4921⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6932,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u105 Z2339 105),Z3616,(R Z5436 u106 106)⟩,⟨⟨(R u96 Z1440 96),Z7160,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z2649 u50 50) u51 51),Z3866,(R Z5772 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5834,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R Z1515 u89 89),(R Z7323 u75 75),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u55 Z2795 55),Z4025⟩,⟨⟨(R (R u74 (R (R Z509 u66 66) u73 73) 74) u106 106),Z6380,(R (R u74 (R (R Z509 u66 66) u73 73) 74) u106 106),(R (R u74 (R (R Z509 u66 66) u73 73) 74) u106 106)⟩,⟨(R u67 Z1809 67),(R Z7514 u89 89),(R u67 Z1809 67),(R u67 Z1809 67)⟩,Z3103,Z4557⟩,⟨⟨(R Z905 u50 50),(R Z6771 u75 75),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u112 Z2076 112),(R Z7790 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3378,Z5274⟩,⟨⟨(R u32 Z1210 32),(R Z7059 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2430 112),Z3710,Z5565⟩⟩,⟨⟨⟨Z185,Z5960,Z185,Z185⟩,⟨Z1572,(R (R Z7372 u75 75) u118 118),Z1572,Z1572⟩,(R u113 Z2921 113),Z4189⟩,⟨⟨Z618,(R Z6504 u89 89),Z618,Z618⟩,⟨Z1871,Z7556,Z1871,Z1871⟩,(R Z3157 u117 117),Z4683⟩,⟨⟨(R u67 Z972 67),Z6805,(R u67 Z972 67),(R u67 Z972 67)⟩,(R u105 Z2227 105),Z3451,Z5353⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z7087,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R u112 Z2481 112),Z3794,Z5671⟩⟩,⟨⟨⟨Z289,(R Z6128 u89 89),Z289,Z289⟩,⟨(R u32 Z1642 32),Z7417,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2996 u106 106),Z4269⟩,⟨⟨Z679,Z6624,Z679,Z679⟩,⟨(R u98 Z1963 98),Z7603,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R Z3262 u119 119),Z4793⟩,⟨⟨Z1018,Z6860,Z1018,Z1018⟩,Z2315,Z3512,Z5393⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R Z7122 u89 89),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u113 Z2603 113),Z3850,Z5707⟩⟩,⟨⟨⟨(R u67 Z345 67),(R Z6284 u75 75),(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z7462,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,Z3046,Z4415⟩,⟨⟨(R Z773 u75 75),Z6723,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z2026 u119 119),(R Z7709 u89 89),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3323,Z5053⟩,⟨⟨Z1095,(R Z6960 u89 89),Z1095,Z1095⟩,(R u48 Z2349 48),Z3620,Z5480⟩,⟨⟨(R u96 Z1450 96),(R Z7294 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2664,Z3872,Z5785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5805,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1458 96),(R Z7305 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2676,Z3880⟩,⟨⟨Z357,(R Z6308 u89 89),Z357,Z357⟩,⟨Z1765,Z7477,Z1765,Z1765⟩,Z3051,Z4463⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6734,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2039 48),(R Z7730 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3328,Z5164⟩,⟨⟨(R u85 Z1127 85),(R Z6984 u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u112 Z2378 112),Z3649,Z5513⟩⟩,⟨⟨⟨Z160,Z5857,Z160,Z160⟩,⟨(R u32 Z1534 32),(R (R Z7345 u75 75) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z4041⟩,⟨⟨Z522,(R Z6405 u89 89),Z522,Z522⟩,⟨(R Z1839 u34 34),Z7531,(R Z1839 u34 34),(R Z1839 u34 34)⟩,Z3115,Z4613⟩,⟨⟨Z922,Z6779,Z922,Z922⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),Z7806,(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,Z3424,Z5291⟩,⟨⟨(R u96 Z1232 96),Z7068,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2435 112),Z3759,Z5584⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6012 u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1599 96),(R Z7400 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 (R u105 Z2936 105) 113),Z4229⟩,⟨⟨Z634,(R Z6532 u89 89),Z634,Z634⟩,⟨(R Z1897 u53 53),(R Z7579 u89 89),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z3205 u118 118),Z4705⟩,⟨⟨Z990,(R Z6831 u89 89),Z990,Z990⟩,(R u48 Z2254 48),Z3489,Z5362⟩,⟨⟨(R u74 Z1347 74),Z7094,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z3813,Z5683⟩⟩,⟨⟨⟨Z300,Z6160,Z300,Z300⟩,⟨(R u96 Z1648 96),(R Z7438 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3006,Z4303⟩,⟨⟨(R u74 Z702 74),Z6672,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1990,Z7610,Z1990,Z1990⟩,(R u48 (R u32 Z3284 32) 48),Z4865⟩,⟨⟨Z1036,Z6886,Z1036,Z1036⟩,Z2329,Z3560,Z5404⟩,⟨⟨(R (R Z1412 u75 75) u89 89),Z7137,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u113 Z2617 113),Z3858,Z5747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1487 u21 21),(R Z7311 u75 75),(R Z1487 u21 21),(R Z1487 u21 21)⟩,Z2680,Z3977⟩,⟨⟨Z401,Z6340,Z401,Z401⟩,⟨(R (R Z1791 u3 3) u51 51),Z7492,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z3075,Z4501⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6740,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2061 112),Z7774,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3337,Z5202⟩,⟨⟨(R u55 Z1167 55),Z7010,(R u55 Z1167 55),(R u55 Z1167 55)⟩,Z2401,Z3663,Z5543⟩⟩,⟨⟨⟨(R u67 Z172 67),Z5869,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u96 Z1549 96),(R Z7362 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u55 Z2843 55),Z4065⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6420,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u98 Z1848 98),Z7537,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R Z3131 u53 53) u57 57),Z4629⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6785,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z2189,Z7815,Z2189,Z2189⟩,Z3430,Z5309⟩,⟨⟨(R u96 Z1241 96),Z7074,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2472 112),Z3765,Z5615⟩⟩,⟨⟨⟨Z247,(R Z6040 u75 75),Z247,Z247⟩,⟨(R u96 Z1603 96),(R Z7406 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2962,Z4241⟩,⟨⟨Z654,Z6592,Z654,Z654⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7585 u89 89),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3211,Z4715⟩,⟨⟨Z999,Z6848,Z999,Z999⟩,(R u112 Z2274 112),Z3496,Z5370⟩,⟨⟨Z1360,Z7101,Z1360,Z1360⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3821,Z5694⟩⟩,⟨⟨⟨Z320,(R Z6244 u75 75),Z320,Z320⟩,⟨(R u96 Z1654 96),(R Z7443 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z3021 u51 51) u57 57),Z4355⟩,⟨⟨(R u74 Z715 74),Z6704,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z2004,(R Z7697 u89 89),Z2004,Z2004⟩,(R u112 (R u96 Z3310 96) 112),Z4882⟩,⟨⟨Z1040,Z6893,Z1040,Z1040⟩,Z2335,Z3596,Z5414⟩,⟨⟨(R u32 Z1430 32),Z7146,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2646,Z3862,Z5765⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5827,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u85 Z1506 85),(R Z7318 u75 75),(R u85 Z1506 85),(R u85 Z1506 85)⟩,Z2754,Z4009⟩,⟨⟨(R u74 Z497 74),(R Z6359 u89 89),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1799,Z7499,Z1799,Z1799⟩,Z3099,Z4521⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6764 u75 75),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u112 Z2071 112),Z7785,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3359,Z5252⟩,⟨⟨(R u85 Z1188 85),(R Z7054 u75 75),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u48 Z2407 48),Z3670,Z5562⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5930,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u96 Z1559 96),(R Z7368 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z2888 u118 118) u119 119),Z4115⟩,⟨⟨Z590,Z6444,Z590,Z590⟩,⟨(R u98 Z1859 98),Z7543,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z3153 u117 117),(R Z4663 u106 106)⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z6795 u89 89),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u105 Z2217 105),Z3445,Z5336⟩,⟨⟨(R u96 Z1247 96),Z7082,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2477 112),Z3773,Z5659⟩⟩,⟨⟨⟨Z270,Z6112,Z270,Z270⟩,⟨(R u96 Z1607 96),(R Z7412 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2993 u106 106),Z4249⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6612 u118 118),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u98 Z1951 98),Z7599,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R Z3259 u119 119),Z4727⟩,⟨⟨Z1015,Z6855,Z1015,Z1015⟩,(R u112 Z2287 112),Z3505,Z5388⟩,⟨⟨Z1376,Z7106,Z1376,Z1376⟩,(R u113 (R u98 Z2556 98) 113),Z3830,Z5703⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z6270 u75 75),(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7458,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3041,Z4397⟩,⟨⟨Z737,(R Z6715 u75 75),Z737,Z737⟩,⟨Z2018,(R Z7703 u89 89),Z2018,Z2018⟩,Z3320,Z4929⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6937,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u105 Z2340 105),Z3617,Z5440⟩,⟨⟨(R u96 Z1444 96),Z7161,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z2650 u50 50) u51 51),Z3868,Z5775⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),Z5836,(R (R u67 Z139 67) u75 75),(R (R u67 Z139 67) u75 75)⟩,⟨Z1519,(R Z7324 u75 75),Z1519,Z1519⟩,(R u55 Z2796 55),Z4033⟩,⟨⟨(R (R u74 (R (R Z510 u66 66) u73 73) 74) u106 106),(R Z6384 u118 118),(R (R u74 (R (R Z510 u66 66) u73 73) 74) u106 106),(R (R u74 (R (R Z510 u66 66) u73 73) 74) u106 106)⟩,⟨(R u67 Z1811 67),(R Z7516 u89 89),(R u67 Z1811 67),(R u67 Z1811 67)⟩,Z3104,Z4575⟩,⟨⟨(R Z906 u50 50),(R Z6773 u75 75),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u106 106),Z7795,(R (R u105 (R Z2130 u97 97) 105) u106 106),(R (R u105 (R Z2130 u97 97) 105) u106 106)⟩,Z3380,Z5283⟩,⟨⟨(R u32 Z1218 32),(R Z7060 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2431 112),Z3733,Z5574⟩⟩,⟨⟨⟨Z186,(R Z5968 u75 75),Z186,Z186⟩,⟨(R u32 Z1576 32),(R Z7374 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2924 113),Z4197⟩,⟨⟨Z620,(R Z6512 u89 89),Z620,Z620⟩,⟨(R Z1892 u53 53),(R Z7559 u118 118),(R Z1892 u53 53),(R Z1892 u53 53)⟩,Z3158,Z4689⟩,⟨⟨(R u67 Z979 67),(R Z6807 u89 89),(R u67 Z979 67),(R u67 Z979 67)⟩,(R u105 Z2229 105),Z3452,Z5355⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z7089,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u112 Z2482 112),Z3797,Z5674⟩⟩,⟨⟨⟨Z293,Z6136,Z293,Z293⟩,⟨(R u96 Z1643 96),Z7420,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2997 u106 106),Z4275⟩,⟨⟨Z680,Z6628,Z680,Z680⟩,⟨(R u98 Z1968 98),Z7604,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3264,Z4822⟩,⟨⟨Z1019,Z6861,Z1019,Z1019⟩,(R Z2317 u41 41),Z3553,Z5394⟩,⟨⟨(R Z1408 u89 89),(R (R Z7123 u89 89) u118 118),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u113 Z2604 113),Z3852,Z5713⟩⟩,⟨⟨⟨Z346,(R Z6288 u75 75),Z346,Z346⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),Z7465,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106)⟩,Z3047,Z4417⟩,⟨⟨Z774,Z6725,Z774,Z774⟩,⟨(R Z2027 u119 119),(R Z7710 u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3324,Z5056⟩,⟨⟨Z1113,Z6962,Z1113,Z1113⟩,(R u48 Z2360 48),Z3642,(R Z5491 u106 106)⟩,⟨⟨(R u96 Z1451 96),(R (R Z7296 u75 75) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2669,Z3873,Z5787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19980 ok19980)
