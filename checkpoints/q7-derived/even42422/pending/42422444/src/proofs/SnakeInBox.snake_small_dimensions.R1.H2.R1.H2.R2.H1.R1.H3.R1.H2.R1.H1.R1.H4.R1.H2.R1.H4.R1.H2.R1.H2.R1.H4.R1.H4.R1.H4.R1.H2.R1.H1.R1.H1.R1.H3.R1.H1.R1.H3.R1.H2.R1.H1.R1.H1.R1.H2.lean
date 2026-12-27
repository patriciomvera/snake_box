import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s17632 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9298077849736501100602) (lf 1138821) (lf 1138821)) (node (lf 65424633159703) (lf 1157560359734657128) (lf 65424633159703) (lf 65424633159703)) (lf 14967070927) (lf 8043483061248158040088)) (node (node (lf 927837191354310794) (lf 88520081375240) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9445588753034933305504) (lf 76969169698828) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2023669) (lf 7379535384781250838556)) (node (node (lf 87421711769747) (lf 1125988427059118094) (lf 87421711769747) (lf 87421711769747)) (node (lf 114362968211596) (lf 115454224138262) (lf 114362968211596) (lf 114362968211596)) (lf 115457138711704186097745982) (lf 8855401012569777553438)) (node (node (lf 12349472937) (lf 141301337702436) (lf 12349472937) (lf 12349472937)) (node (lf 65426915254355) (lf 1107994367903711268) (lf 65426915254355) (lf 65426915254355)) (lf 3457393) (lf 954857687458938924))) (node (node (node (lf 581671) (lf 8855401035659521736776) (lf 581671) (lf 581671)) (node (lf 16711622839) (lf 78067875823624) (lf 16711622839) (lf 16711622839)) (lf 1153043564894748832) (lf 7379508360984463310872)) (node (node (lf 1220629) (lf 141300800765960) (lf 1220629) (lf 1220629)) (node (lf 118211393167559) (lf 882783596853886990) (lf 118211393167559) (lf 118211393167559)) (lf 139104664330421) (lf 8043708243428550230044)) (node (node (lf 51129237069845) (lf 1157560354097512468) (lf 51129237069845) (lf 51129237069845)) (node (lf 122609439662223) (lf 108856349179926) (lf 122609439662223) (lf 122609439662223)) (lf 3375377) (lf 8855256902879259574312)) (node (node (lf 12617908397) (lf 130849265991713) (lf 12617908397) (lf 12617908397)) (node (lf 8120901719) (lf 1071965570347876390) (lf 8120901719) (lf 8120901719)) (lf 3359103) (lf 9297996778346138517550))) (node (node (node (lf 42334217707533) (lf 1080976069211586636) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094124085) (lf 891797393312530440) (lf 4094124085) (lf 4094124085)) (lf 136355079848104) (lf 6346391615862070296604)) (node (node (lf 117110136316053) (lf 76968230133772) (lf 117110136316053) (lf 117110136316053)) (node (lf 128107668906183) (lf 1098959680723664916) (lf 128107668906183) (lf 128107668906183)) (lf 66528440295481) (lf 8043555122140730982430)) (node (node (lf 52231030431767) (lf 141302814277654) (lf 52231030431767) (lf 52231030431767)) (node (lf 1728595) (lf 1099009158747635734) (lf 1728595) (lf 1728595)) (lf 3424553) (lf 9298239969427482083368)) (node (node (lf 3288719377) (lf 891820489163980868) (lf 3288719377) (lf 3288719377)) (lf 50033349713947) (lf 702640715162943504) (lf 819754096684089396))) (node (node (node (lf 7527046286980976582794) (lf 1080981566769725526) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 516145) (lf 137447141064712) (lf 516145) (lf 516145)) (lf 61580100878382) (lf 7379454319987958022172)) (node (node (lf 5838921751) (lf 88520215789582) (lf 5838921751) (lf 5838921751)) (node (lf 113263389532298) (lf 9224281845351552991252) (lf 113263389532298) (lf 113263389532298)) (lf 2072701) (lf 7896044219945569435678)) (node (node (lf 2953117733) (lf 945844442769276954) (lf 2953117733) (lf 2953117733)) (node (lf 1744981) (lf 108856349081636) (lf 1744981) (lf 1744981)) (lf 3375445) (lf 8855256905078282829868)) (node (node (lf 64324987412517) (lf 1157555959406379078) (lf 64324987412517) (lf 64324987412517)) (lf 6241869909) (lf 8043618164838932889616) (lf 9150485880549023481910)))) (node (node (node (node (lf 10000375941) (lf 8043735281518988918842) (lf 10000375941) (lf 10000375941)) (node (lf 16510288055) (lf 1157560360137310318) (lf 16510288055) (lf 16510288055)) (lf 761945) (lf 6862900447727854010392)) (node (node (lf 44531361898509) (lf 141297176444936) (lf 44531361898509) (lf 44531361898509)) (node (lf 5637734469) (lf 1071933684510408716) (lf 5637734469) (lf 5637734469)) (lf 2023635) (lf 8043618171436002656284)) (node (node (lf 120407060603027) (lf 81366276644884) (lf 120407060603027) (lf 120407060603027)) (node (lf 61028197556295) (lf 135247849357334) (lf 61028197556295) (lf 61028197556295)) (lf 1056893) (lf 9298140884738121613342)) (node (node (lf 3892690988) (lf 141303619682340) (lf 3892690988) (lf 3892690988)) (node (lf 65426781003799) (lf 1108000964973576228) (lf 65426781003799) (lf 65426781003799)) (lf 3408249) (lf 9298140892434703007788))) (node (node (node (lf 40133852274697) (lf 1080973870188331080) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228341787) (lf 891794094777597960) (lf 4228341787) (lf 4228341787)) (lf 62129453998121) (lf 7527109335172172431384)) (node (node (lf 46732801187861) (lf 141302814277640) (lf 46732801187861) (lf 46732801187861)) (node (lf 14362984647) (lf 1125977980355788814) (lf 14362984647) (lf 14362984647)) (lf 69827109511223) (lf 9150566931048665137180)) (node (node (lf 85837127663781805736230924) (lf 10804822038) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8781650092566125297806) (lf 130849266090006) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3490065) (lf 9297996775047603634216)) (node (node (lf 103365905588364) (lf 141304022384678) (lf 103365905588364) (lf 103365905588364)) (node (lf 5973385241) (lf 1071984262045827110) (lf 5973385241) (lf 5973385241)) (lf 3473791) (lf 8855355985369596788782))) (node (node (node (lf 112709673787531) (lf 981897976920883278) (lf 112709673787531) (lf 112709673787531)) (node (lf 8389107765) (lf 108856349065224) (lf 8389107765) (lf 8389107765)) (lf 7583932461) (lf 6862900449926877265948)) (node (node (lf 6641530511650192507012) (lf 1157532865769537548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1044953874766045380) (lf 81366410887188) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 113643749955257345633878072) (lf 8043564129339985739806)) (node (node (lf 999903581619609742) (lf 141303753916438) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 6040485971) (lf 1125984577425539098) (lf 6040485971) (lf 6040485971)) (lf 3359035) (lf 1134999473530830888)) (node (node (lf 7583703081) (lf 1157540566109143108) (lf 7583703081) (lf 7583703081)) (lf 104576584825608357357895706) (lf 7526983229984559317008) (lf 7822338320538517733428))) (node (node (node (lf 2080514063) (lf 9298239996915272777818) (lf 2080514063) (lf 2080514063)) (node (lf 1564857) (lf 1071965570347876360) (lf 1564857) (lf 1564857)) (lf 131957436039342) (lf 9297933718055750565916)) (node (node (lf 84628054252200188107210760) (lf 141296774037518) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5436448843) (lf 882790193923571734) (lf 5436448843) (lf 5436448843)) (lf 8389566557) (lf 9297996769550045495326)) (node (node (lf 3154452519) (lf 1157559254988521498) (lf 3154452519) (lf 3154452519)) (node (lf 46734814781461) (lf 134148203528228) (lf 46734814781461) (lf 46734814781461)) (lf 3359067) (lf 8043618180232095678508)) (node (node (lf 93091568025198314593222676) (lf 1157555959674814538) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8389369941) (lf 8043681215233716191248) (lf 918834387998048310)))) (node (node (node (node (lf 188425) (lf 9298140900131284402234) (lf 188425) (lf 188425)) (node (lf 3825655833) (lf 1157562559563251828) (lf 3825655833) (lf 3825655833)) (lf 1827033) (lf 711652312464211992)) (node (node (lf 82209907429036952849055752) (lf 10804822024) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 117111478853765) (lf 9002677718788222386190) (lf 117111478853765) (lf 117111478853765)) (lf 68727597867093) (lf 837755301054070812)) (node (node (lf 120407194820755) (lf 141297176690708) (lf 120407194820755) (lf 120407194820755)) (node (lf 114912858300615) (lf 108856349081622) (lf 114912858300615) (lf 114912858300615)) (lf 2105593) (lf 8855211866882985787432)) (node (node (lf 1417261) (lf 3355754529) (lf 1417261) (lf 1417261)) (node (lf 122609976631495) (lf 130849266090022) (lf 122609976631495) (lf 122609976631495)) (lf 3539321) (lf 1080958477025542188))) (node (node (node (lf 10403029131) (lf 9298086866831360507980) (lf 10403029131) (lf 10403029131)) (node (lf 8254873627) (lf 2550317064) (lf 8254873627) (lf 8254873627)) (lf 65977744687144) (lf 8855355973274968883224)) (node (node (lf 117108257235091) (lf 141304022384648) (lf 117108257235091) (lf 117108257235091)) (node (lf 57729259986953) (lf 7748515294555805351950) (lf 57729259986953) (lf 57729259986953)) (lf 65978684325942) (lf 1080949680932519964)) (node (node (lf 846764701413179532) (lf 17247387670) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7583965257) (lf 1071964470836232214) (lf 7583965257) (lf 7583965257)) (lf 3490073) (lf 900812292907139112)) (node (node (lf 7449468967) (lf 141301337702450) (lf 7449468967) (lf 7449468967)) (node (lf 14564384981) (lf 1126034055449444390) (lf 14564384981) (lf 14564384981)) (lf 6346364587667236257808) (lf 9298086850338686091310))) (node (node (node (lf 112710479126669) (lf 1117005965742243918) (lf 112710479126669) (lf 112710479126669)) (node (lf 12684992669) (lf 107756703236104) (lf 12684992669) (lf 12684992669)) (lf 7516815404) (lf 7822131141761518780444)) (node (node (lf 7822230220957885309060) (lf 1157559254048997388) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 5235114059) (lf 909808493555662868) (lf 5235114059) (lf 5235114059)) (lf 2056315) (lf 8043600158137004769310)) (node (node (lf 270361) (lf 88521021095962) (lf 270361) (lf 270361)) (node (lf 14698586323) (lf 909811792090546202) (lf 14698586323) (lf 14698586323)) (lf 3440961) (lf 9297942734051098345516)) (node (node (lf 16174686381) (lf 1157559257807093828) (lf 16174686381) (lf 16174686381)) (lf 138003407855819) (lf 7527046280379342618640) (lf 8855392017465150701620))) (node (node (node (lf 5301985295) (lf 1135026961321525338) (lf 5301985295) (lf 5301985295)) (node (lf 1548449) (lf 1071984262045827080) (lf 1548449) (lf 1548449)) (lf 7584211049) (lf 6862999529118679597084)) (node (node (lf 972878685320454292) (lf 909815644944941070) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 5167996941) (lf 1098962979258581014) (lf 5167996941) (lf 5167996941)) (lf 140754468896956) (lf 8855355976573503766558)) (node (node (lf 1384489) (lf 10804838436) (lf 1384489) (lf 1384489)) (node (lf 102762974726248130400518164) (lf 111055640870948) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3408225) (lf 7822338316140471222316)) (node (node (lf 1098981675520925844) (lf 1157552661676752978) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 6376087639) (lf 1134986279391297552) (lf 9150666024534118629430)))) (node (node (node (node (lf 319503) (lf 1080966173606936634) (lf 319503) (lf 319503)) (node (lf 8120639541) (lf 945832893064773640) (lf 8120639541) (lf 8120639541)) (lf 2105561) (lf 7527046284777389129752)) (node (node (lf 10403094675) (lf 107762944606216) (lf 10403094675) (lf 10403094675)) (node (lf 116561924366468) (lf 7231817309306648477710) (lf 116561924366468) (lf 116561924366468)) (lf 68177573347380) (lf 7822338307344378200092)) (node (node (lf 8043618172539944263818) (lf 1157540562887917588) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 131405532717255) (lf 130849265991702) (lf 131405532717255) (lf 131405532717255)) (lf 3482023) (lf 8855220874082240544808)) (node (node (lf 499757) (lf 108862456250406) (lf 499757) (lf 499757)) (node (lf 1108007568621101266) (lf 945863679390810150) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3441021) (lf 9150404811357684154414))) (node (node (node (lf 13624369291) (lf 8855419052257054507084) (lf 13624369291) (lf 13624369291)) (node (lf 1126004373065261210) (lf 134148203397128) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 136904835670185) (lf 9298239960631389061144)) (node (node (lf 86321931657349) (lf 88520081457164) (lf 86321931657349) (lf 86321931657349)) (node (lf 114912455614661) (lf 81367216078868) (lf 114912455614661) (lf 114912455614661)) (lf 136356019486902) (lf 7895963155152276619294)) (node (node (lf 52228882915343) (lf 111061479538710) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027448521) (lf 1071967769371164694) (lf 14027448521) (lf 14027448521)) (lf 3440925) (lf 8855419032465845207080)) (node (node (lf 104465417232526) (lf 141303619682354) (lf 104465417232526) (lf 104465417232526)) (node (lf 1794139) (lf 1044946171204288562) (lf 1794139) (lf 1794139)) (lf 5829873768000938803216) (lf 1080959576537169966))) (node (node (node (lf 112711552835717) (lf 1080980467258097748) (lf 112711552835717) (lf 112711552835717)) (node (lf 8523341879) (lf 127550328455176) (lf 8523341879) (lf 8523341879)) (lf 69826572574767) (lf 9150296715071022415900)) (node (node (lf 47832447000599) (lf 88520215674894) (lf 47832447000599) (lf 47832447000599)) (node (lf 113813212455051) (lf 909808493555761172) (lf 113813212455051) (lf 113813212455051)) (lf 69827243499579) (lf 7379535385880762466334)) (node (node (lf 1319065) (lf 882794047985975322) (lf 1319065) (lf 1319065)) (node (lf 120410953375891) (lf 9076707896060143026202) (lf 120410953375891) (lf 120410953375891)) (lf 3547567) (lf 8855247897879028072492)) (node (node (lf 3892740147) (lf 1157536168196784198) (lf 3892740147) (lf 3892740147)) (lf 1126021967331868874) (lf 7527082309176361648144) (lf 8043618185729653817398))) (node (node (node (lf 783713206245908618) (lf 1135043453995942008) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 2105529) (lf 1125976880844029964) (lf 2105529) (lf 2105529)) (lf 111225898279995991730552880) (lf 8855247889082935050268)) (node (node (lf 50031738724379) (lf 1157552657113350158) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713566560397) (lf 3355738134) (lf 112713566560397) (lf 112713566560397)) (lf 69826975227967) (lf 9298086841542593069086)) (node (node (lf 57727112224777) (lf 8657453092) (lf 57727112224777) (lf 57727112224777)) (node (lf 972894631594852500) (lf 134148203626532) (lf 972894631594852500) (lf 972894631594852500)) (lf 3514795) (lf 9298077842039919706156)) (node (node (lf 30239992635415) (lf 1157560358258262098) (lf 30239992635415) (lf 30239992635415)) (lf 8523604055) (lf 6862891440528599253016) (lf 1135007170112225334))))) (node (node (node (node (node (lf 1204357) (lf 8043708259921224646714) (lf 1204357) (lf 1204357)) (node (lf 12752191671) (lf 1126027460996972648) (lf 12752191671) (lf 12752191671)) (lf 14967038159) (lf 9297861658262689251352)) (node (node (lf 1187857) (lf 141296639508488) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 882782497342275596) (lf 1613893) (lf 1613893)) (lf 2056437) (lf 7527109337371195686940)) (node (node (lf 102815008792731) (lf 1157562552718147598) (lf 102815008792731) (lf 102815008792731)) (node (lf 1695823) (lf 127550328438806) (lf 1695823) (lf 1695823)) (lf 115457138711701987074490430) (lf 9298122870339612098590)) (node (node (lf 127555698294953) (lf 127554154201124) (lf 127555698294953) (lf 127555698294953)) (node (lf 65427317907539) (lf 945866977925742628) (lf 65427317907539) (lf 65427317907539)) (lf 3482023) (lf 963864886713696300))) (node (node (node (lf 1677860873) (lf 9150548940839411433544) (lf 1677860873) (lf 1677860873)) (node (lf 16711622837) (lf 78068681129992) (lf 16711622837) (lf 16711622837)) (lf 1908841) (lf 7896026202248525037592)) (node (node (lf 29139004497941) (lf 115459526115336) (lf 29139004497941) (lf 29139004497941)) (node (lf 117661570236615) (lf 909805195020763150) (lf 117661570236615) (lf 117661570236615)) (lf 1135043461982617780) (lf 8043735265026314502172)) (node (node (lf 51129237069837) (lf 1125988427461771284) (lf 51129237069837) (lf 51129237069837)) (node (lf 131405532684431) (lf 111055640870934) (lf 131405532684431) (lf 131405532684431)) (lf 3408145) (lf 9150404808059149271080)) (node (node (lf 11812577420) (lf 141303216980006) (lf 11812577420) (lf 11812577420)) (node (lf 5973401625) (lf 1098987168514752550) (lf 5973401625) (lf 5973401625)) (lf 3383707) (lf 837765196658720814))) (node (node (node (lf 42334217805837) (lf 9298276018015710412876) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124061) (lf 2550431752) (lf 4094124061) (lf 4094124061)) (lf 1117024664621220008) (lf 6420178592157042720796)) (node (node (lf 99516339626117) (lf 141296639705100) (lf 99516339626117) (lf 99516339626117)) (node (lf 128107132035269) (lf 1107966880112623636) (lf 128107132035269) (lf 128107132035269)) (lf 66528305946681) (lf 774706005782396958)) (node (node (lf 122606218076303) (lf 141303216979990) (lf 122606218076303) (lf 122606218076303)) (node (lf 50033618231379) (lf 1126034055449444374) (lf 50033618231379) (lf 50033618231379)) (lf 3522857) (lf 1080956278002286632)) (node (node (lf 7583703087) (lf 1157533969039278148) (lf 7583703087) (lf 7583703087)) (lf 67626072694811) (lf 6346391609265000529936) (lf 7822257255745224917044))) (node (node (node (lf 7527046286980775231620) (lf 9298276023513268551766) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 466993) (lf 111055640870920) (lf 466993) (lf 466993)) (lf 132507191861423) (lf 8043537106642709839900)) (node (node (lf 13745439023113) (lf 141296773922830) (lf 13745439023113) (lf 13745439023113)) (node (lf 119860459298954) (lf 84664811470870) (lf 119860459298954) (lf 119860459298954)) (lf 8389615733) (lf 8043618172535514284062)) (node (node (lf 3489988645) (lf 1157540563290570778) (lf 3489988645) (lf 3489988645)) (node (lf 48933972369477) (lf 115454224154660) (lf 48933972369477) (lf 48933972369477)) (lf 3391829) (lf 9150404810258172526636)) (node (node (lf 64324987412501) (lf 1126008769299300422) (lf 64324987412501) (lf 64324987412501)) (lf 8389369947) (lf 837748703984304144) (lf 900819989488533558)))) (node (node (node (node (lf 13221601413) (lf 8043744288718243676218) (lf 13221601413) (lf 13221601413)) (node (lf 135252682408119) (lf 1126030759531855982) (lf 135252682408119) (lf 135252682408119)) (lf 1056857) (lf 7379409281792660979736)) (node (node (lf 82209907356971112272592904) (lf 10804707336) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 5637767237) (lf 1107962482066243596) (lf 5637767237) (lf 5637767237)) (lf 2056403) (lf 8855274910680699322396)) (node (node (lf 102814874558603) (lf 88520618442772) (lf 102814874558603) (lf 102814874558603)) (node (lf 61029271330891) (lf 137447141048342) (lf 61029271330891) (lf 61029271330891)) (lf 1056889) (lf 981871588641816606)) (node (node (lf 376876) (lf 141303753916452) (lf 376876) (lf 376876)) (node (lf 103367511432038939215052822) (lf 1126015363751493668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3424633) (lf 981879285223211052))) (node (node (node (lf 40134926016521) (lf 1117002667207360584) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959840795) (lf 945837291111350280) (lf 3959840795) (lf 3959840795)) (lf 66527500509225) (lf 8043618169236979400728)) (node (node (lf 46182978224149) (lf 141303216979976) (lf 46182978224149) (lf 46182978224149)) (node (lf 1646665) (lf 945833992576712718) (lf 1646665) (lf 1646665)) (lf 66528440148023) (lf 9298140883638609985564)) (node (node (lf 86322065875085) (lf 10804838422) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436465229) (lf 134148203626518) (lf 5436465229) (lf 5436465229)) (lf 3522833) (lf 837761898123837480)) (node (node (lf 1433647) (lf 107762944606258) (lf 1433647) (lf 1433647)) (node (lf 8120901705) (lf 1126027458379579430) (lf 8120901705) (lf 8120901705)) (lf 3506559) (lf 8043708253324154880046))) (node (node (node (lf 95118293049483) (lf 9150666037728258162766) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094009373) (lf 115454224138248) (lf 4094009373) (lf 4094009373)) (lf 8389238829) (lf 7379409283991684235292)) (node (node (lf 7822122132367603810436) (lf 1157552656979132428) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1663051) (lf 81367216209940) (lf 1663051) (lf 1663051)) (lf 9445854497302812229816) (lf 6862999530218191224862)) (node (node (lf 1318945) (lf 137449758998550) (lf 1318945) (lf 1318945)) (node (lf 6040502355) (lf 84665751093274) (lf 6040502355) (lf 6040502355)) (lf 3522875) (lf 7527055302971760164908)) (node (node (lf 7583703057) (lf 1157552660737228868) (lf 7583703057) (lf 7583703057)) (lf 104576584816600607743361050) (lf 8043492064049366286352) (lf 8855355988668131672116))) (node (node (node (lf 25840603766799) (lf 1080983765792981082) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564833) (lf 1107994367903711240) (lf 1564833) (lf 1564833)) (lf 131957436039342) (lf 774704906270769180)) (node (node (lf 84628054252200188107194376) (lf 882794047180668942) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5167996997) (lf 891797393312530454) (lf 5167996997) (lf 5167996997)) (lf 8389566525) (lf 837756400565698590)) (node (node (lf 3691323431) (lf 1125988427864424474) (lf 3691323431) (lf 3691323431)) (node (lf 64327135158293) (lf 135247849373732) (lf 64327135158293) (lf 64327135158293)) (lf 3391835) (lf 9297996777246626889772)) (node (node (lf 103366442524820) (lf 1157559258209747018) (lf 103366442524820) (lf 103366442524820)) (lf 6241820701) (lf 8855364976076177129488) (lf 954863185017077814)))) (node (node (node (node (lf 319497) (lf 981886981804605498) (lf 319497) (lf 319497)) (node (lf 8120639543) (lf 1126035157578367094) (lf 8120639543) (lf 8120639543)) (lf 1827025) (lf 6715371531134182948888)) (node (node (lf 7674638256168252850316) (lf 17247272968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 116561924391109) (lf 9076464695083194810382) (lf 116561924391109) (lf 116561924391109)) (lf 68727597867061) (lf 7527172387765978988572)) (node (node (lf 6862900449933387776138) (lf 882794047583322132) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 131405666967751) (lf 111055640772630) (lf 131405666967751) (lf 131405666967751)) (lf 2105585) (lf 9150359772062875484200)) (node (node (lf 401453) (lf 17247387686) (lf 401453) (lf 401453)) (node (lf 135804653068487) (lf 135247849472038) (lf 135804653068487) (lf 135804653068487)) (lf 3375485) (lf 9298276000423524368428))) (node (node (node (lf 13624254603) (lf 7896161338824648720460) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558541550665754) (lf 3355623432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136905372803273) (lf 9298077831044803428376)) (node (node (lf 99516339626131) (lf 725157614727577612) (lf 99516339626131) (lf 99516339626131)) (node (lf 57729259970569) (lf 9224254820455253835790) (lf 57729259970569) (lf 57729259970569)) (lf 69277219209270) (lf 1134992876461064220)) (node (node (lf 17044242358287) (lf 107762944606230) (lf 17044242358287) (lf 17044242358287)) (node (lf 5436416017) (lf 1126007667169984534) (lf 5436416017) (lf 5436416017)) (lf 3522841) (lf 9298077839840896450600)) (node (node (lf 7449600047) (lf 141302814277682) (lf 7449600047) (lf 7449600047)) (node (lf 14564384969) (lf 1126035154961088550) (lf 14564384969) (lf 14564384969)) (lf 7379382255796850196496) (lf 927837189206294574))) (node (node (node (lf 112711552868493) (lf 1135020364251758670) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341807) (lf 108856349081608) (lf 4228341807) (lf 4228341807)) (lf 8322121772) (lf 7895918118056491204636)) (node (node (lf 2080579607) (lf 1157560353560641548) (lf 2080579607) (lf 2080579607)) (node (lf 6040420427) (lf 945837291111497748) (lf 6040420427) (lf 6040420427)) (lf 69827377979483) (lf 8855256897381701435422)) (node (node (lf 270353) (lf 141297579229210) (lf 270353) (lf 270353)) (node (lf 120410819158163) (lf 945840589646381082) (lf 120410819158163) (lf 120410819158163)) (lf 3473729) (lf 783720901618548780)) (node (node (lf 16174686377) (lf 1157560357318737988) (lf 16174686377) (lf 16174686377)) (lf 120410684874907) (lf 8043555114444149587984) (lf 9150666023434607001652))) (node (node (node (lf 43433863667727) (lf 9298276037806919712880) (lf 43433863667727) (lf 43433863667727)) (node (lf 2105533) (lf 639588115316588556) (lf 2105533) (lf 2105533)) (lf 7584211025) (lf 7527082315773431414812)) (node (node (lf 1269787) (lf 1157536164438687758) (lf 1269787) (lf 1269787)) (node (lf 44535388872717) (lf 1107970178647539734) (lf 44535388872717) (lf 44535388872717)) (lf 69827243729007) (lf 9298077834343338311710)) (node (node (lf 22542605918217) (lf 8657354788) (lf 22542605918217) (lf 22542605918217)) (node (lf 117112149942421) (lf 115454224252964) (lf 117112149942421) (lf 117112149942421)) (lf 3440993) (lf 7896125292435443646508)) (node (node (lf 1499191) (lf 1157555960211685458) (lf 1499191) (lf 1499191)) (lf 6376087631) (lf 5829873772398985314328) (lf 1080963974583681078)))) (node (node (node (node (lf 581647) (lf 9298276008120105762874) (lf 581647) (lf 581647)) (node (lf 3825541145) (lf 1071933684510195720) (lf 3825541145) (lf 3825541145)) (lf 1777825) (lf 9297933715856727310360)) (node (node (lf 14161191059) (lf 141300398063624) (lf 14161191059) (lf 14161191059)) (node (lf 1630279) (lf 9002704740385986658318) (lf 1630279) (lf 1630279)) (lf 139104933028053) (lf 8043699236229295472668)) (node (node (lf 8043618171440365453450) (lf 1157552657516003348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113813078204559) (lf 134148203528214) (lf 113813078204559) (lf 113813078204559)) (lf 3514795) (lf 9150368779262130241576)) (node (node (lf 368653) (lf 141300532297766) (lf 368653) (lf 368653)) (node (lf 1108004270019068102) (lf 1071964470836232230) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3473789) (lf 819750798149206062))) (node (node (node (lf 1155085) (lf 9298140910026889052236) (lf 1155085) (lf 1155085)) (node (lf 1126004373065261210) (lf 135247849242632) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 136355549880520) (lf 1080947481909264408)) (node (node (lf 99516339658901) (lf 141296639590412) (lf 99516339658901) (lf 99516339658901)) (node (lf 119310502125765) (lf 891794094777614356) (lf 119310502125765) (lf 119310502125765)) (lf 2039929) (lf 8043537107742221467678)) (node (node (lf 52231030431771) (lf 141300800765974) (lf 52231030431771) (lf 52231030431771)) (node (lf 16174948559) (lf 1107996566926999574) (lf 16174948559) (lf 16174948559)) (lf 3473693) (lf 9150566937645734903848)) (node (node (lf 130854635831471) (lf 141303753916466) (lf 130854635831471) (lf 130854635831471)) (node (lf 51133398278219) (lf 1044950569250865202) (lf 51133398278219) (lf 51133398278219)) (lf 6862891436130552741904) (lf 9298276001523035996206))) (node (node (node (lf 112711552966797) (lf 1135023662786642004) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341871) (lf 130849265991688) (lf 8523341871) (lf 8523341871)) (lf 62129856700463) (lf 9297870667660967264284)) (node (node (lf 3691241495) (lf 141296773808142) (lf 3691241495) (lf 3691241495)) (node (lf 120410282221707) (lf 9002902902068126203924) (lf 120410282221707) (lf 120410282221707)) (lf 68177976049722) (lf 7527109338470707314718)) (node (node (lf 1319057) (lf 891801247240732698) (lf 1319057) (lf 1319057)) (node (lf 14430134419) (lf 9224281848650087874586) (lf 14430134419) (lf 14430134419)) (lf 3457353) (lf 9150395803058917769260)) (node (node (lf 3892756531) (lf 945864784204152902) (lf 3892756531) (lf 3892756531)) (lf 999919527894007962) (lf 819734305474789392) (lf 9297996782744185028662))) (node (node (node (lf 927828394321764490) (lf 88521021857818) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1450145) (lf 7748326142271943819276) (lf 1450145) (lf 1450145)) (lf 1153054011731804368) (lf 9297969746852769595420)) (node (node (lf 50031738740763) (lf 1157555955648282638) (lf 50031738740763) (lf 50031738740763)) (node (lf 114362968260804) (lf 107756703219734) (lf 114362968260804) (lf 114362968260804)) (lf 115457138711704186634747998) (lf 927828393113272350)) (node (node (lf 57728185999369) (lf 17247387684) (lf 57728185999369) (lf 57728185999369)) (node (lf 1098997070630109332) (lf 945863679390810148) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3539297) (lf 918828890439909420)) (node (node (lf 65424633258023) (lf 1126015366369067090) (lf 65424633258023) (lf 65424633258023)) (lf 8523604047) (lf 7379400274593406222360) (lf 8043681238323460374586))))) (node (node (node (node (node (lf 1204363) (lf 9298086856935755857978) (lf 1204363) (lf 1204363)) (node (lf 135252682408119) (lf 1157562558757945448) (lf 135252682408119) (lf 135252682408119)) (lf 778329) (lf 702645113209454616)) (node (node (lf 9346855575561) (lf 88520215609352) (lf 9346855575561) (lf 9346855575561)) (node (lf 46184589230149) (lf 891789696731234316) (lf 46184589230149) (lf 46184589230149)) (lf 2007251) (lf 7600896313666168111132)) (node (node (lf 120407194837147) (lf 88520618328084) (lf 120407194837147) (lf 120407194837147)) (node (lf 44535523139655) (lf 130849265975318) (lf 44535523139655) (lf 44535523139655)) (lf 2105473) (lf 8855419026968287068190)) (node (node (lf 127555698294953) (lf 141302814277668) (lf 127555698294953) (lf 127555698294953)) (node (lf 65426781003847) (lf 1044946171204288548) (lf 65426781003847) (lf 65426781003847)) (lf 3506545) (lf 8855419034664868462636))) (node (node (node (lf 4899151881) (lf 8855419050058031251528) (lf 4899151881) (lf 4899151881)) (node (lf 16711622825) (lf 81365337014280) (lf 16711622825) (lf 16711622825)) (lf 66528037642313) (lf 9297978751853001097240)) (node (node (lf 46731190542357) (lf 141301337702408) (lf 46731190542357) (lf 46731190542357)) (node (lf 13826064583) (lf 78068681326606) (lf 13826064583) (lf 13826064583)) (lf 2023543) (lf 954848891365916700)) (node (node (lf 85837127663781805736280084) (lf 1157562553120800788) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8781650092566125297862) (lf 115454224252950) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3440913) (lf 819747499614322728)) (node (node (lf 103365905588364) (lf 141303619682342) (lf 103365905588364) (lf 103365905588364)) (node (lf 5973385289) (lf 1107996566926999590) (lf 5973385289) (lf 5973385289)) (lf 3408255) (lf 8855337970971087274030))) (node (node (node (lf 41784394776589) (lf 1135019264740130892) (lf 41784394776589) (lf 41784394776589)) (node (lf 8389107771) (lf 3355738120) (lf 8389107771) (lf 8389107771)) (lf 8389533773) (lf 6641539521041959993372)) (node (node (lf 117108525670533) (lf 88520081686540) (lf 117108525670533) (lf 117108525670533)) (node (lf 972891882211819716) (lf 1125981278890541076) (lf 972891882211819716) (lf 972891882211819716)) (lf 113643749955258445950812216) (lf 6862972508620426952734)) (node (node (lf 999903581619609754) (lf 134151224066070) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 49483795300435) (lf 84664945770522) (lf 49483795300435) (lf 49483795300435)) (lf 3359023) (lf 9298275998224501112872)) (node (node (lf 3288702993) (lf 1157536168062566468) (lf 3288702993) (lf 3288702993)) (lf 67626072629275) (lf 6862900443329807499280) (lf 7896044232040197341236))) (node (node (node (lf 7527046286980976582788) (lf 1135024762298269782) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 96718788214909369626001440) (lf 1071964470836232200) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16108085454) (lf 7527046286976412385308)) (node (node (lf 48932092846101) (lf 141296773939214) (lf 48932092846101) (lf 48932092846101)) (node (lf 119860593516682) (lf 84664945688598) (lf 119860593516682) (lf 119860593516682)) (lf 8389615709) (lf 8855274911780210950174)) (node (node (lf 3490021413) (lf 1157555956453589018) (lf 3490021413) (lf 3490021413)) (node (lf 48933972369429) (lf 127550328455204) (lf 48933972369429) (lf 48933972369429)) (lf 3424597) (lf 819749698637578284)) (node (node (lf 31339638464533) (lf 1157562556476244038) (lf 31339638464533) (lf 31339638464533)) (lf 6241869853) (lf 7822320286348798918672) (lf 7822338321638029361206)))) (node (node (node (node (lf 13221666949) (lf 8855419042361449857082) (lf 13221666949) (lf 13221666949)) (node (lf 16510337207) (lf 1157562559160598638) (lf 16510337207) (lf 16510337207)) (lf 729121) (lf 8043492068447412797464)) (node (node (lf 82209907429036952849072140) (lf 88521021014024) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 117111747322053) (lf 9224317869750525509644) (lf 117111747322053) (lf 117111747322053)) (lf 137455464251602) (lf 9150422815860589019164)) (node (node (lf 120407060603019) (lf 141297176576020) (lf 120407060603019) (lf 120407060603019)) (node (lf 61028197556239) (lf 3355754518) (lf 61028197556239) (lf 61028197556239)) (lf 1056881) (lf 1080950780444147742)) (node (node (lf 475180) (lf 137449758998564) (lf 475180) (lf 475180)) (node (lf 119311441748167) (lf 108856349179942) (lf 119311441748167) (lf 119311441748167)) (lf 3449251) (lf 9150666019036560490540))) (node (node (node (lf 40134926082057) (lf 1135017065716875336) (lf 40134926082057) (lf 40134926082057)) (node (lf 8254873651) (lf 84664140349448) (lf 8254873651) (lf 8254873651)) (lf 65978214719560) (lf 7822320290746845429784)) (node (node (lf 46182978256917) (lf 141303619682312) (lf 46182978256917) (lf 46182978256917)) (node (lf 57729259987013) (lf 1098956382189010958) (lf 57729259987013) (lf 57729259987013)) (lf 69826975031351) (lf 981870489130188828)) (node (node (lf 846764701413228692) (lf 17247289366) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7583965263) (lf 135247849472022) (lf 7583965263) (lf 7583965263)) (lf 3408153) (lf 7896107275837910876200)) (node (node (lf 7449485359) (lf 141300532297778) (lf 7449485359) (lf 7449485359)) (node (lf 5973286937) (lf 1099009158747635750) (lf 5973286937) (lf 5973286937)) (lf 3539327) (lf 8855364992568851546158))) (node (node (node (lf 112710479093899) (lf 9298239990318203011150) (lf 112710479093899) (lf 112710479093899)) (node (lf 8389107757) (lf 127550328438792) (lf 8389107757) (lf 8389107757)) (lf 8322416716) (lf 7526983236581629083676)) (node (node (lf 7822230220957885309074) (lf 1157555955514064908) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 50033081294923) (lf 882786895388786708) (lf 50033081294923) (lf 50033081294923)) (lf 9445854497302006923448) (lf 8043591150937750011934)) (node (node (lf 270367) (lf 141304022384662) (lf 270367) (lf 270367)) (node (lf 120410953392339) (lf 882790193923670042) (lf 120410953392339) (lf 120410953392339)) (lf 3375425) (lf 7600842279266732589100)) (node (node (lf 11879702673) (lf 1157555959272161348) (lf 11879702673) (lf 11879702673)) (lf 122610245066955) (lf 711647914417700880) (lf 9298077846437966217268))) (node (node (node (lf 43432789811215) (lf 9298276025712291807322) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105535) (lf 1126008766681628680) (lf 2105535) (lf 2105535)) (lf 16040706222) (lf 6862972507520915324956)) (node (node (lf 972878685320454292) (lf 1157532865903755278) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 42336231399437) (lf 909811792090447894) (lf 42336231399437) (lf 42336231399437)) (lf 114852675792889672658288700) (lf 8043681222930297585694)) (node (node (lf 3691372583) (lf 1157562553523453978) (lf 3691372583) (lf 3691372583)) (node (lf 64327135043605) (lf 137447141064740) (lf 64327135043605) (lf 64327135043605)) (lf 3539291) (lf 837764097147093036)) (node (node (lf 134153036562613) (lf 1157560357721391178) (lf 134153036562613) (lf 134153036562613)) (lf 8389369933) (lf 954842294296150032) (lf 9298122883533751631926)))) (node (node (node (node (lf 581641) (lf 9150666026733141884986) (lf 581641) (lf 581641)) (node (lf 3825639465) (lf 1157562559697469558) (lf 3825639465) (lf 3825639465)) (lf 2105567) (lf 7895963151853741735960)) (node (node (lf 936845490254913678) (lf 10804838408) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 112163609419908) (lf 78067875889166) (lf 112163609419908) (lf 112163609419908)) (lf 66528305913909) (lf 8043681221830785957916)) (node (node (lf 8043492070650799079562) (lf 1157532866306408468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 114912858267791) (lf 115454224154646) (lf 114912858267791) (lf 114912858267791)) (lf 3416479) (lf 9297933724652820332584)) (node (node (lf 3020201997) (lf 107756703236129) (lf 3020201997) (lf 3020201997)) (node (lf 9076798002144061571270) (lf 137447141163046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391869) (lf 1116987274044571692))) (node (node (node (lf 10403045515) (lf 8855392030659290234956) (lf 10403045515) (lf 10403045515)) (node (lf 104466222637210) (lf 108856348950536) (lf 104466222637210) (lf 104466222637210)) (lf 136905372803241) (lf 9298122867041077215256)) (node (node (lf 117108525670547) (lf 1157503178955145228) (lf 117108525670547) (lf 117108525670547)) (node (lf 99135164195684672269221896) (lf 81366276554772) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136905775308983) (lf 6715371534432717832222)) (node (node (lf 34636696870935) (lf 108862456250390) (lf 34636696870935) (lf 34636696870935)) (node (lf 7583965201) (lf 909835981346619414) (lf 7583965201) (lf 7583965201)) (lf 3375389) (lf 8855401018067335692328)) (node (node (lf 7449468943) (lf 141303216980018) (lf 7449468943) (lf 7449468943)) (node (lf 16711885015) (lf 1098987168514752562) (lf 16711885015) (lf 16711885015)) (lf 7526956208386795044880) (lf 9150666020136072118318))) (node (node (node (lf 95118293049477) (lf 981901275455766612) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228341791) (lf 111055640772616) (lf 4228341791) (lf 4228341791)) (lf 1957999) (lf 8043492070646436053020)) (node (node (lf 30238650343447) (lf 1125988426924900364) (lf 30238650343447) (lf 30238650343447)) (node (lf 6040436811) (lf 1107966880112754708) (lf 6040436811) (lf 6040436811)) (lf 69827377979451) (lf 9297978755151535980574)) (node (node (lf 1319071) (lf 88521021210650) (lf 1319071) (lf 1319071)) (node (lf 14295916691) (lf 9002902905366661087258) (lf 14295916691) (lf 14295916691)) (lf 3506497) (lf 7527082324569524437036)) (node (node (lf 32439284441139) (lf 1126007669787672644) (lf 32439284441139) (lf 32439284441139)) (lf 138003407855771) (lf 9297933711458680799248) (lf 1080962875072053300))) (node (node (node (lf 113810124972175) (lf 1117024657439916144) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515697) (lf 76968364261388) (lf 1515697) (lf 1515697)) (lf 7584210993) (lf 7822230220953321111580)) (node (node (lf 32437673631771) (lf 945844441963970574) (lf 32437673631771) (lf 32437673631771)) (node (lf 5167947789) (lf 1125984577425457174) (lf 5167947789) (lf 5167947789)) (lf 69827243663455) (lf 8043708244528061857822)) (node (node (lf 57727112241189) (lf 17247289380) (lf 57727112241189) (lf 57727112241189)) (node (lf 134704470204565) (lf 127550328553508) (lf 134704470204565) (lf 134704470204565)) (lf 3473761) (lf 8043699245025388494892)) (node (node (lf 65424767508519) (lf 1098993768604794962) (lf 65424767508519) (lf 65424767508519)) (lf 8523604059) (lf 6346382606463792283672) (lf 9298276005921082507318)))) (node (node (node (node (lf 319511) (lf 1116994970625966138) (lf 319511) (lf 319511)) (node (lf 8120639529) (lf 78066802081800) (lf 8120639529) (lf 8120639529)) (lf 2105553) (lf 774702707247513624)) (node (node (lf 14161240211) (lf 141300532297736) (lf 14161240211) (lf 14161240211)) (node (lf 5839069255) (lf 9076491716680959082510) (lf 5839069255) (lf 5839069255)) (lf 139104933028021) (lf 8855355975473992138780)) (node (node (lf 1286173) (lf 1098966829697499156) (lf 1286173) (lf 1286173)) (node (lf 131406606491851) (lf 135247849373718) (lf 131406606491851) (lf 131406606491851)) (lf 3547567) (lf 7379517376979811090472)) (node (node (lf 3020201997) (lf 141300800765990) (lf 3020201997) (lf 3020201997)) (node (lf 1108007568553951430) (lf 945864778902454310) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3506557) (lf 7600896323561772761134))) (node (node (node (lf 24740957921293) (lf 9150666036628746534988) (lf 24740957921293) (lf 24740957921293)) (node (lf 137451571470490) (lf 137447140933640) (lf 137451571470490) (lf 137451571470490)) (lf 136355549880488) (lf 1134990677437808664)) (node (node (lf 117108525703317) (lf 725164211797442572) (lf 117108525703317) (lf 117108525703317)) (node (lf 128106595147973) (lf 909808493555531796) (lf 128106595147973) (lf 128106595147973)) (lf 66528440393833) (lf 6862963501421172195358)) (node (node (lf 34636696838159) (lf 115459526115350) (lf 34636696838159) (lf 34636696838159)) (node (lf 14027432137) (lf 1126010965704917014) (lf 14027432137) (lf 14027432137)) (lf 3490077) (lf 9298140890235679752232)) (node (node (lf 1071961176731410574) (lf 137449758998578) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232909905995) (lf 9076707920249398837318) (lf 52232909905995) (lf 52232909905995)) (lf 7379400270195359711248) (lf 1116988373556199470))) (node (node (node (lf 6346382602072256233604) (lf 8855419057754612645974) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8523341855) (lf 134148203528200) (lf 8523341855) (lf 8523341855)) (lf 69826438094895) (lf 711654511487467548)) (node (node (lf 5838725143) (lf 725164211931660302) (lf 5838725143) (lf 5838725143)) (node (lf 119860593524939) (lf 9002920916466635718676) (lf 119860593524939) (lf 119860593524939)) (lf 69277487677498) (lf 7600896314765679738910)) (node (node (lf 29140078370853) (lf 909815645750247450) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698569875) (lf 3355754532) (lf 14698569875) (lf 14698569875)) (lf 3539273) (lf 810742499382820908)) (node (node (lf 1482805) (lf 1157540566243360838) (lf 1482805) (lf 1482805)) (lf 1126021967331868826) (lf 7527109330774125920272) (lf 837769594705231926))) (node (node (node (lf 927837190414786698) (lf 141303753916449) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 2105521) (lf 945832893064970252) (lf 2105521) (lf 2105521)) (lf 1153054011731607728) (lf 7896026204447548293148)) (node (node (lf 49481915793435) (lf 1157559254183215118) (lf 49481915793435) (lf 49481915793435)) (node (lf 936861435992506508) (lf 108856349065238) (lf 936861435992506508) (lf 936861435992506508)) (lf 115457138711704186634747966) (lf 8043735266125826129950)) (node (node (lf 89464347826477860678582280) (lf 107756703219745) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1098997070629994644) (lf 909835981346619428) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3375473) (lf 8855364991469339918380)) (node (node (lf 65424633258007) (lf 1157562557281550418) (lf 65424633258007) (lf 65424633258007)) (lf 8523603999) (lf 7526974227183351070744) (lf 7822338323837052616762))))) (node (node (node (node (node (lf 9799024772) (lf 927843786276061242) (lf 9799024772) (lf 9799024772)) (node (lf 135252682408119) (lf 1157559260625666158) (lf 135252682408119) (lf 135252682408119)) (lf 778321) (lf 6198817661073102192664)) (node (node (lf 26939175854093) (lf 88520618311688) (lf 26939175854093) (lf 26939175854093)) (node (lf 5100863557) (lf 945832893064986636) (lf 5100863557) (lf 5100863557)) (lf 2056439) (lf 7822257242551085383708)) (node (node (lf 102814874558611) (lf 725164212334313492) (lf 102814874558611) (lf 102814874558611)) (node (lf 61028331806795) (lf 134148203511830) (lf 61028331806795) (lf 61028331806795)) (lf 1056895) (lf 9150566932148176764958)) (node (node (lf 3959808045) (lf 141303216980004) (lf 3959808045) (lf 3959808045)) (node (lf 47834326425623) (lf 1071967769371164708) (lf 47834326425623) (lf 47834326425623)) (lf 3539313) (lf 9150566939844758159404))) (node (node (node (lf 22541666230281) (lf 9298239987019668127816) (lf 22541666230281) (lf 22541666230281)) (node (lf 1531963) (lf 81366410756104) (lf 1531963) (lf 1531963)) (lf 66528037642281) (lf 819738703521300504)) (node (node (lf 46732801155093) (lf 127554154201096) (lf 46732801155093) (lf 46732801155093)) (node (lf 14362935495) (lf 1107963581577871374) (lf 14362935495) (lf 14362935495)) (lf 69827109511255) (lf 8855419025868775440412)) (node (node (lf 85837127663781805736280076) (lf 88521021014038) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8191291231262545068174) (lf 127550328553494) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3457297) (lf 8043618178033072422952)) (node (node (lf 12617883788) (lf 141303753916454) (lf 12617883788) (lf 12617883788)) (node (lf 8120901717) (lf 1044950569250865190) (lf 8120901717) (lf 8120901717)) (lf 3441023) (lf 9150485876150976970798))) (node (node (node (lf 95117487743115) (lf 9298140911126400680014) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094074909) (lf 107756703219720) (lf 4094074909) (lf 4094074909)) (lf 8389533741) (lf 6715326497336932417564)) (node (node (lf 117110136348821) (lf 882794047046451212) (lf 117110136348821) (lf 117110136348821)) (node (lf 1044953874766045382) (lf 693635709025861652) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 113643749955258445145505848) (lf 7600842271570151194654)) (node (node (lf 8191210140627843104910) (lf 141303619682326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5772050515) (lf 1107970178647621658) (lf 5772050515) (lf 5772050515)) (lf 3506485) (lf 1116985075021316136)) (node (node (lf 3288670225) (lf 945863684692525124) (lf 3288670225) (lf 3288670225)) (lf 104576584825608357357961242) (lf 7379409277394614468624) (lf 8043618184630142189620))) (node (node (node (lf 1171471) (lf 9150666044325327929434) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 909835981346619400) (lf 1564861) (lf 1564861)) (lf 16108085422) (lf 8855211860285916020764)) (node (node (lf 84628054252200188107210772) (lf 88520215904270) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1679437) (lf 84665750994966) (lf 1679437) (lf 1679437)) (lf 8389615677) (lf 9150422816960100646942)) (node (node (lf 30239724216359) (lf 1098966830100152346) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327135158341) (lf 130849265991716) (lf 64327135158341) (lf 64327135158341)) (lf 3490135) (lf 7527109346167288709164)) (node (node (lf 64324987297813) (lf 1157540566511796298) (lf 64324987297813) (lf 64324987297813)) (lf 6241820749) (lf 7896107262643771342864) (lf 7896125297933001785398)))) (node (node (node (node (lf 122889) (lf 9150566947541339553850) (lf 122889) (lf 122889)) (node (lf 3825655861) (lf 1157560360539963508) (lf 3825655861) (lf 3825655861)) (lf 106390194915959185433296928) (lf 9297870665461944008728)) (node (node (lf 82209907429036952849072136) (lf 2416189448) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 112713432342661) (lf 666610813532012558) (lf 112713432342661) (lf 112713432342661)) (lf 2007157) (lf 9297996768450533867548)) (node (node (lf 102815008776339) (lf 88520618557460) (lf 102815008776339) (lf 102815008776339)) (node (lf 100949364644900102929432590) (lf 107756703236118) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105597) (lf 1134993975972691998)) (node (node (lf 475182) (lf 141304022384676) (lf 475182) (lf 475182)) (node (lf 135804250415303) (lf 115454224252966) (lf 135804250415303) (lf 135804250415303)) (lf 3506553) (lf 9298239971626505338924))) (node (node (node (lf 9597722763) (lf 8855365009061525962828) (lf 9597722763) (lf 9597722763)) (node (lf 67623924949019) (lf 2416099336) (lf 67623924949019) (lf 67623924949019)) (lf 65978214719528) (lf 8043681219631762702360)) (node (node (lf 99516071190675) (lf 137449758998536) (lf 99516071190675) (lf 99516071190675)) (node (lf 40136939708425) (lf 1125977980355887118) (lf 40136939708425) (lf 40136939708425)) (lf 69277286588502) (lf 9298239962830412316700)) (node (node (lf 846764701413228684) (lf 10804936726) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5436465169) (lf 945863679390810134) (lf 5436465169) (lf 5436465169)) (lf 3424537) (lf 8043681228427855724584)) (node (node (lf 3154436111) (lf 115459526115378) (lf 3154436111) (lf 3154436111)) (node (lf 8120901657) (lf 1108016358136594470) (lf 8120901657) (lf 8120901657)) (lf 5756068777307456864272) (lf 9150512897748741242926))) (node (node (node (lf 112711552835723) (lf 1080977168723214414) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107741) (lf 3355754504) (lf 8389107741) (lf 8389107741)) (lf 8322416684) (lf 7600770212876601507868)) (node (node (lf 7822230218758660702340) (lf 1098966829160628236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 49483258363979) (lf 891794094777745428) (lf 49483258363979) (lf 49483258363979)) (lf 9445854496202495295672) (lf 6863008537417445982238)) (node (node (lf 270365) (lf 84664811528218) (lf 270365) (lf 270365)) (node (lf 118211795902611) (lf 891797393312628762) (lf 118211795902611) (lf 118211795902611)) (lf 3408193) (lf 8855220876281263800364)) (node (node (lf 16174686383) (lf 1098986072023400516) (lf 16174686383) (lf 16174686383)) (lf 138003676356811) (lf 6862963493724590800912) (lf 7822347327737772490804))) (node (node (node (lf 43433863553039) (lf 1117012562812010586) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548465) (lf 1126010965704917000) (lf 1548465) (lf 1548465)) (lf 1974385) (lf 8043564128240474112028)) (node (node (lf 118759605141657) (lf 1157533965415399438) (lf 118759605141657) (lf 118759605141657)) (node (lf 6241755211) (lf 1071941381091704854) (lf 6241755211) (lf 6241755211)) (lf 140754468946108) (lf 7822338308443889827870)) (node (node (lf 29689901285415) (lf 2550431777) (lf 29689901285415) (lf 29689901285415)) (node (lf 102762974726248130400632852) (lf 108856349179940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3375457) (lf 7600977387255553949740)) (node (node (lf 1098981675520925844) (lf 1157562556744679498) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 8389369885) (lf 1080943083862753296) (lf 9298140897932261146678)))) (node (node (node (node (lf 188431) (lf 9298239979323086733370) (lf 188431) (lf 188431)) (node (lf 3825639449) (lf 76968364179464) (lf 3825639449) (lf 3825639449)) (lf 1826977) (lf 9297915701458217795608)) (node (node (lf 936845490254913676) (lf 10804936712) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 116561655931012) (lf 78068681195534) (lf 116561655931012) (lf 116561655931012)) (lf 68727329169461) (lf 900805695837372444)) (node (node (lf 8043618172539944263826) (lf 945844442366623764) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 122609439695047) (lf 127550328455190) (lf 122609439695047) (lf 122609439695047)) (lf 3449251) (lf 7379481348182792060968)) (node (node (lf 368677) (lf 141300398063654) (lf 368677) (lf 368677)) (node (lf 999917878962176198) (lf 891820483057057830) (lf 999917878962176198) (lf 999917878962176198)) (lf 3416479) (lf 1135001672554086444))) (node (node (node (lf 13624270987) (lf 9298113888429124780108) (lf 13624270987) (lf 13624270987)) (node (lf 137451705696443) (lf 130849265860616) (lf 137451705696443) (lf 137451705696443)) (lf 132506789159081) (lf 981868290106933272)) (node (node (lf 117110136283283) (lf 725160913262510092) (lf 117110136283283) (lf 117110136283283)) (node (lf 99135754527527676485861384) (lf 81366410772500) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16577650871) (lf 6862945487022662680606)) (node (node (lf 52228882915351) (lf 141300532297750) (lf 52228882915351) (lf 52228882915351)) (node (lf 14027448525) (lf 1126008766681628694) (lf 14027448525) (lf 14027448525)) (lf 3391773) (lf 9150548923247225389096)) (node (node (lf 91277957943850287122137102) (lf 134151224066098) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564368585) (lf 945866977925742642) (lf 14564368585) (lf 14564368585)) (lf 684626316653428752) (lf 9298239972726016966702))) (node (node (node (lf 112710479093893) (lf 9150666041026793046100) (lf 112710479093893) (lf 112710479093893)) (node (lf 8523341883) (lf 115454224154632) (lf 8523341883) (lf 8523341883)) (lf 69826572574799) (lf 8855148809891132719132)) (node (node (lf 47830836387863) (lf 1157562552583929868) (lf 47830836387863) (lf 47830836387863)) (node (lf 120410416455883) (lf 1125981278890672148) (lf 120410416455883) (lf 120410416455883)) (lf 68727731871803) (lf 819742002056183838)) (node (node (lf 1319069) (lf 141297579343898) (lf 1319069) (lf 1319069)) (node (lf 14698602707) (lf 9002920919765170602010) (lf 14698602707) (lf 14698602707)) (lf 3522881) (lf 7822230229749414133804)) (node (node (lf 3624304691) (lf 1157562556342026308) (lf 3624304691) (lf 3624304691)) (lf 138003407790235) (lf 774698309201002512) (lf 1135006070600597556))) (node (node (node (lf 113811198828687) (lf 1135039055949430896) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515681) (lf 1071933684510277644) (lf 1515681) (lf 1515681)) (lf 7584161841) (lf 8043591149838238384156)) (node (node (lf 50029859676187) (lf 1157540562485264398) (lf 50029859676187) (lf 50029859676187)) (node (lf 114912724082829) (lf 2550431766) (lf 114912724082829) (lf 114912724082829)) (lf 69826975227999) (lf 8855364983772758523934)) (node (node (lf 57727112241161) (lf 3355738145) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098997070630109380) (lf 130849266090020) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3490145) (lf 9150503889449974857772)) (node (node (lf 65424767508503) (lf 1157559258746617938) (lf 65424767508503) (lf 65424767508503)) (lf 6376087583) (lf 6715317487938654404632) (lf 1116992771602710582)))) (node (node (node (node (lf 581655) (lf 1135009369135480890) (lf 581655) (lf 581655)) (node (lf 8120639513) (lf 78067741605896) (lf 8120639513) (lf 8120639513)) (lf 1712289) (lf 6862999526919656341528)) (node (node (lf 115459056894099) (lf 111061479538696) (lf 115459056894099) (lf 115459056894099)) (node (lf 47284235075655) (lf 78068681310222) (lf 47284235075655) (lf 47284235075655)) (lf 136905641074869) (lf 9298077833243826683932)) (node (node (lf 15944730714125) (lf 1157559254585868308) (lf 15944730714125) (lf 15944730714125)) (node (lf 131405532717199) (lf 137447141064726) (lf 131405532717199) (lf 131405532717199)) (lf 3383707) (lf 7896026211044618059816)) (node (node (lf 103365905588364) (lf 127554154201126) (lf 103365905588364) (lf 103365905588364)) (node (lf 5973401685) (lf 1044943972181000230) (lf 5973401685) (lf 5973401685)) (lf 3539325) (lf 8043618181331607306286))) (node (node (node (lf 42333143965709) (lf 9298239989218691383372) (lf 42333143965709) (lf 42333143965709)) (node (lf 137451705688218) (lf 84664945688584) (lf 137451705688218) (lf 137451705688218)) (lf 131957033337000) (lf 6198817663272125448220)) (node (node (lf 117108257235077) (lf 1157509776025010188) (lf 117108257235077) (lf 117108257235077)) (node (lf 128107132035271) (lf 1071938082556788756) (lf 128107132035271) (lf 128107132035271)) (lf 66528440295513) (lf 7527046288075924013086)) (node (node (lf 52228882882575) (lf 141301337702422) (lf 52228882882575) (lf 52228882882575)) (node (lf 16174948553) (lf 1071984262045827094) (lf 16174948553) (lf 16174948553)) (lf 3522845) (lf 981877086199955496)) (node (node (lf 3288719401) (lf 141304022384690) (lf 3288719401) (lf 3288719401)) (lf 67626072694859) (lf 8043483056850111528976) (lf 1135002772065714222))) (node (node (node (lf 7526974222789667537028) (lf 9150666042126304673878) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 516153) (lf 135247849373704) (lf 516153) (lf 516153)) (lf 69276749652014) (lf 6862945485923151052828)) (node (node (lf 47832447049751) (lf 1157509776159227918) (lf 47832447049751) (lf 47832447049751)) (node (lf 981897982156300426) (lf 9076707892761608142868) (lf 981897982156300426) (lf 981897982156300426)) (lf 138555311210682) (lf 7822257243650597011486)) (node (node (lf 28590255439909) (lf 1157536165243994138) (lf 28590255439909) (lf 28590255439909)) (node (lf 981902380739747986) (lf 107756703236132) (lf 981902380739747986) (lf 981902380739747986)) (lf 3359055) (lf 7527091331768779194412)) (node (node (lf 29140480991253) (lf 1157552660871446598) (lf 29140480991253) (lf 29140480991253)) (lf 1126021967331803290) (lf 7822257235954015617040) (lf 8855337975369133785142))) (node (node (node (lf 927837191354318991) (lf 141304022384673) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 2105505) (lf 1071933684510392332) (lf 2105505) (lf 2105505)) (lf 1153054011328954544) (lf 819740902544556060)) (node (node (lf 49481915809819) (lf 1157560353694859278) (lf 49481915809819) (lf 49481915809819)) (node (lf 114362968260748) (lf 111055640756246) (lf 114362968260748) (lf 114362968260748)) (lf 115457138711704186634616894) (lf 8043744273325080887326)) (node (node (lf 89464347826477860678565896) (lf 107760797122596) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1761367) (lf 1071965570347876388) (lf 1761367) (lf 1761367)) (lf 3408241) (lf 927836089694666796)) (node (node (lf 65425170161703) (lf 1157559260223012968) (lf 65425170161703) (lf 65425170161703)) (lf 14967070935) (lf 7895909108658213191704) (lf 8855355991966666555450))))))
set_option maxRecDepth 524288 in
private def p17632 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2f405d84a28f8300ac45447b78a22143c43c84ab10c91e4622487968e4b144c392477b855e277a221c5130a22110c43a863b0e8620a4215802d805a22a23b2c9bb17a2269a392c44508961e4205ac5110a1e02d405984a28cff0dd45f1462784f209b410345db84f209cc60481ea8a3b14742954581875616022c5c0271151160e288850f0832128c24283788b03144c420850f108a111c3bd455b84e609f428988410a1e211422381a50ef5148e28c8580875709f413981a0855b227444d82ad115103a62c1855a815f144c28787f90fe61edc28987f30a1e1fe461885110fee02bc313821f02a21c943f183ab0a261fcc198858b0dae00ec02d80530cfe176c0e58c2d0a46149429385150a2e146429b852f0aa615d45f380e88daf09f413981a88a8714742a1458b815e189c39287e30052308c2ed40af815e14443fb827d04e61d943f486d7018202f43e0867f0432162c0d447e9815e14443fb850f0ff2124c3e080c10dad1d9628987f30a1e1edc3fc458b8076144c3f985110fee1c943f184250756143c3fc858b088a176c02987e88daf106413f827901d902be28987f30e4a143c3fc80af052e2fcc3db40af8fd6107428787f90a261fcc39287e3088a1fa4180803b05f600cc28887f7084a106413f8279088e1d94029805900b6176c33f86d7043e086431387c1000e02bc0764c038a26144421d47258a261fcc28787f90e4a30c25f1c5110a1e09e413984a3053200340f547258a261fcc5f18725185e143c3fc841904f2111c3b28c230bb6009c6014be38a221fdc28987f30a1e1fe420e8419088e30ec3b28c230bb630a417d8301059200cc01d805900b6108c33f86d70fd630dc2c5848f09260df45f187c0986f14443fb841904fe09e41d7862701e202c4003458b8a1e1fe412783ef0a261fcc19a81cb02a614443fb850504fe162a36bc50f0ff2093c1f785130fe60cd40e581530a221fdc282827f09220e9c2c5c4c90b12162c28a85170a6e14942b98127011a103c079813900ce051c36b4c298a261fcc28787f9088e1d9461d85110fee141420c827f04f209cc141828d0fd612441d383e9186a108c26485890a2a158c1b880a101e2189c0528c28986b09f413c8184985f14443fb85130fe609f413c8c2f0846109c0c28724986704bc01c800697cf143c3fc8505082a09fc13683ef049e103c0938265028203cc5f34c2f8a221fdc28987f30a1e1fe420e8447088a1d943f48c3b186e30cc180803b00a6016c2ed867f02a6072c1f7824f185a148c28a8537024e04a461783af186a189a61dc5110fee106413c821f1807300c3134c39809e001a61bc5110fee1fac1d3850f0ff2124428987f3088a1fa422387650a0a09f413984c90b16145c2928c230bb6072c0d48c2d8076014c2ed8153185930d628987f30a1e1fe420e841904fe09e407880bf0162111c22280070eca1fa402783009867144c3f9850f0ff20a34618c4450fd130be07985110fee144c3f9850f0ff2141420e841904fe09cc050837d025a123c33f84c9023e162c22384450a2e1d943f485250602014c2ed81cb185b0cd40484c2b89020e62614c67f00b604c2613c589184b165c2ca4c23883a09fc13e8053012d14ce28e85329843135c4b64c1f942208b44dc4c1d84fe09cc0988099025d305604e80069193107420c800b059115be01a800683cf079c0b24401821a04ba0a3c26d082a051a1dbc40f09fe16842b743398432142c12084d9182904661db837a822f04640028116864f0ce4200832708420b5c1db82988503231c46482809837121c103447f8a2611fa486c90d12160a0260cc0990191153e2a78264982f11c4230432786720c9c2104c1589fe30366068264864f0aec1934c138a3a15ea608c5170b15303e0ab805b025d15de28d8577081d30362a685a18b461682605c3a706e130261ba81ec980f10e4267498d931a263c1404c0582b2300c20c82808c0f05540ac8606980705640774c018b461522281c5070a052ffe28483ef04ca04a42a78bfd8b2e14da5fdc50d08f209942c085830aa52fe6284850d089d157e2d1855e97ef144c287885308b221325fac41504fe09b4088814497e709f4139800b035123be18182d490bf144c288885e8f331e64289846504da143c1398beb0f322fcc18f831911dd2fce20a8bf189160f6a5f7c5130a2210a421587f090bf10a4215885e97db144c23247998a1e09cc136879917d708d426f4be983c20592498c20112612f9e0a286d68f6f111c3b2479b85ce0a2a3ccc79b09160ee413e826d136206ec4da851104f209b424389bb040a06c43cc87b706952f961b3834897c702dc0034be1823e03f249fc37f06951e6e2458483090e1e6c49f4bdf857a10ea3cdc79b12d2283c5ecc22b179d1e6e5ec826d04f208143cd4bd386ce0a2a3cdc3b90a22143c0eb8bd306911e6628881b10f361e645eec4a706952f6e507836713a524fe00e893e97b307ec5e84bd7804227625eac00b000d2f4e24a84970fe923be00c802111dd2f460fc8948979f07ec0ed4bcd83c207623dbc4ab095a1ef23a8c5130a1e1edc3a84bc780162f1a5e5c22b03b51ede289850f0892112c3db47518ea211143a74bc984e609b411a4bc7805e001a5e2c449089621a249bc01d004224da5e1c1b112852f060d8818e977f0cc40e4842908f1) (q (ReplayFast.packedGroup 6 0x32c17f40c38a22143c06180c509450dbe05f8513083a09f413f8743012e17bc060827300ee1ac409888ad010a23f41b7800d06010dbe289827f0e8609cc03b86b1025e00d460e8006818309cc3a1827f0a2601dc35881310a1e21dc28888750922124c4ef40bf8e4a1d0c36b40778e8630f403b8743083a0bfa058c95f05e222fa03bc51300ee21ac46d827d04f209cc1368c050c7602c45fa89ec8163144c13e826d04e609e460285110162110c21d81848163144c05880f3018201dc43583d3017e144c05880f301822164288887504fa09b4139827911b6301431d821f075e01dc43583d307ae00e42878877049e0fbc0a7850501c6049429b85150b120dbc21184c9098e123c252848c86df107420c82c90522001a060c5110a2621d413e826d04e609e4602863b043e0ebc20e827f0e86025c2f7850f10ee093c1f7814f0a0a106424880a50ac6049428a85390a5a162428b80eb09921594014842306e220a414182c8817f0d2445240778a2602fc1f88861083210541f9884f04da09fc1fb870d02920c6c1cb83410a1e21dc1f780b101e60b2c203806700ea17bc03b87b90382030428f8569079613441dc809d0072047408d8273046d030646d850f0a2621dc12783ef029e09f413c827304da148429a808f024a038c602863a817f143c2898877017e206426b80c0817f02fc179c27304da08da060c0b101e60b2c287851310ee093c1f7814f0a2221d4282827904e60f242b4851f0a6a164c09284ed0142123c24981ef0fa902fe05880f30596236c287851310ee093c1f7814f0832105413f827904da13441e48569090e122c28f8207073214d40578861024a03640508c3081630b2c46d8513082a09fc13c826d028a1c34058886b01ee030431d80d5015e02fc60d896c817f143c289887704e609b405f40c18a2609b420a827f028a1c341fb80f70a1e21dc12783ef029e106413c827301da028409285350a3e15a41e480bf89a2135c47240b18a1e144c43b824f07de053c20c827f04f202c405f863b01da0284060812512d214f428d859d132d02fe46d851304da105413f81450e1a035c2888875075e02c41dc850f10ee093c1f7814f074e216424880a5024a14e428b834b0aca0dba058c51304da105446d827f028a1c34139813701ea206405888590fd618ec05282f309a208ea058c51304fe106413c83a70c7603b4289826d082a236c13f81450e1a0e9c31d8133018202fc058803705b600b447e40b18162001a1d3c51304da105446d827f028a1c3428788770a2221d42828419075e087c06b8861069a0e641ee84a509a20864247849306ee176c3ea4219849e0fbc2768c27098902c6289826d082a236c13f81450e1a03d440c81370a1e21dc12783ef0a2221d4282841904e608e426883d1013e02841798859016e02c43ea863b092608641d780d709da21842ca83990a2a12942c484c485e7143c2898877049e0fbc0a787430a2221d4282841d04fe09f424883a709da16542cc859d0a2a145c28d85710aca14f420783710b160bcc2ad82d7109e0cbc3f44c3f869a0de261ec27304fa30ee0cf8724932f093c1f78505082a123c2428996986f107413e8273007230ce0d28c2f85fe1c9639285808ac7144c20e827d04fe1d0c04b85ef0ac614dc287887707de053c288887509220e9c619858b06e200fc1418c2e9867144c20c827f04f202840528c3181e218ea617c3010ab50bf61ba82fd000d30b60a883ef0146162a610c0f7184114be2c6852e9853262448f81df137130260048bd18132001a5e1c55104c927364a388ad01c6247a422c27f005e21124d2c27f04e6040409648e5847220623a1c7eb11b6144c31d8bc311ca2f440038c091846143c28988770a2221d43ea84930c7609f413c81810e8626942898419082a09e41368481090a082c1cc89cc984709e413981ea9813144c20a827f04f209b404c814513d92f9e13c827303d926964d2898902e622b25e8c5130fd6144413e82790302110c21e88c891cb143c2898877082a09cc136802f006200cc472879904760f7c481881909ae21aa5e1c8db0a261fac31d841504fe09e41368067029227b638680d5040602ba46dc9ed125a144c5e888db17ce1ee45e1832308d52f9e4968bd111b6144c13e826d03760c8c2324bd18a2609f41368067035e06e43dc49ed926e24b24efc859018e1f524e6c86101b202ba060c50f0a2621dc28888750922124c42c80c10fa9270e20c827f04f20024078499787ba134427642fd8a26107413f827d04e60bf416d803700720b644358093025e051c42785ef0d621c3403680f711bd1f8e2c785318af214c23e0c9cd0362265a3bdc4290f8115be04c856e8b17093c09442ad8ef60ab44e182b1139502f628980bd084a1f8a05ec513017a20a2293c4270b15032e13f82731866032a28cc5190a4d274e0068298913b0dfc1a348458062051a33fc27904da080a016c67f00591dee15682b30ef5210620c841d058a300a016c02d0a2614443c8c7f708791c96289850f0e4a1e4443b47f784f209f40c047f3877e0d2a3f5c27d04da09cc13c8c048fd3025c2f7402d8b0209f413c827304da301401647e388561d0a016c27d04f2061420e8419059214442878443088a21e4416863d0e921094016473193a60bac4f640bd884e1cc205dc5110a1e) (ReplayFast.packedGroup 6 0x147e28880bd0e8d146e0fc81da8a2f109439b4515941e12144fc44c7895a137223cc8730e8210ac413445d8a1e02bc3ec84d30fb50d5626c84d700590bf616d884909aa211a16dc50f1006201c269880485b31d3c22b874c828f1dfc20e82cb05fe144c3b7877d0e9a11641e2407384fa019c13681bd05961054139823b07be0b64039879d100606d41aa4073859610541ef827f00ce051c18683550dc601cc3cf42d9859610541ef827f00ce051c28782db036a0c3416c87b30f621eac26a82fc88871ffc223880087e72f5c4ce43f1833623321e2c2f111990e9e3b484d50f110e5e17888d686eb117422d807686ab25941e28a0c85b725941188a0c85b3144c37d86f708b21b1a156c83b1072111c3ba42918b02144c287882f08ae1dbc2238830808f2114289850f0f5a1bdc426806b0bd60124023882f08961df2078c14f014a086c07540ef867a1082068c50d08f1033e2878223093a132a066c157026102160688003019900b6148802d055a0214017850f04fe1054139826d1812001c04d80ee805b00b413c82730a1e1064067837d10b6144443c83970a1e09fc13c841901e218f401689cc855b033c0048374852309f41398c3b083a0c04067c0850522033c0178037083a09f41398c32852300b4287851110f209fc20e841904fa09e4139800b001a04c404b81f101e21acc2f887d70c7a028c48f8889092a00a442d82911059033e003850f04fe1054139826d019e026c04c80ef828a1c3c1f984870472031c40f40cf819e00b4287851110f209e4139891f01de110a067c50f04fe106413c82730142033c078863d01de216c05286b3074e04c2077c02d08320d541bd40cf9806143c288887900ee09f413c81850e92109c28b40cb8a2614445ef408585b609fc20c827901de032c28a82d9057a00b420c827904e6033c1bb81ed0109033e287863d0a1e107413e827f0196145404a85f1082a09e413681490e1e01b442982a109120ab2042c50f0fae18f4065851505b20af41ba80a1083a09f413f80950be2108c016851110f2141420a826d10b6125445683f1010a23440a480090e1e033c099809912d10dd6016850f04fe106413c827303e203c41ba837d0fae18f448f80a710b50b66287827f083209e416c84c68a2f00b44ff89850a1e09e413981ed136607843eb42d98a1e144443c807704fe107413e8279012a061416c45158a2a01dc287851110f220b42128c0311511456287882d04fe107420c827d04f202542f88029098f03bc31e44ab91fa23e425e88fe82ff08740bf444390b60e5e24a83968197143c20e827d04fe02542f880cb0a26144413c818108790ade1d783350396054c212802901220adc29585590ab90e9e016850f04fe106413c8273014203c4096863d0062001c04e811903de216c05387d6872f07c43eb4375805a143c2888879083209e413981f106fa1f5c24a885a85b7238c28783ab032e1e5a163c5790a5102360e5833501190a3e147829117c500b616d82c706ea0af40168c230b050dd6287827f04f200b420c80f10c7a121420c8415072e1204287827904da0ab216dc511058e144c21d42d98be2149c3a442c78a1e00b4288887900ee09fc20c827901e218f461a8749084e246c45480e312810ab610382d8818b00c460a402d87560314287841d083200b4163882d055a0dd40068296805b0eac062850f0f2e00b420c8415108212141ba800d10b6120c240839510ca0b6c4388343074d0b6e1ec83dd05b62f4216cc4430ff1032e03b850f083a106413e8279030a0b1c3a4877b1059031601680c50076143c16c8033009a032c3cb84c70956065c4c244c7805a144c288841d08760af417d44ab8a1e144443c807704fa09e421381850e91032e03b80cb005a028424780770a2210740a783ef049e04a429c84470a2e0bec3ca856505060dd4605878085b3123c062819f0012028401d850f0a0a105413f827304da001c05a809b028a12ac3cb866b049e053c1f781290a7a146c2ce84ed09a208e41ee82d8895709b420a827f028a01dc28784470e1e12041f9c50f0a2221e420c841504f209b41cc820710ca02bc25580df12910e9e0cb8980833f00c460440c5818a067c1d3802d01320fcc246c00d000d0e9e1d3867f015d0e9e24283a687e7107418043a7890209fc13c841901da1b5c03b841507320fcc22184470a221e543c184ab074d110e28787b7074e21921f9c0770a1e1874223863c87e3054410f83af01ce1f8c26443cb8af214f21d3c0d91291067e5e4819e817f02fc356869101f6197205fc0bf0dd603dc409419f8906031c139827d033e01dc287881f088e1db21b7c28d0601031e0638231045626fa062c27d04e6069406242fd81f625b2063c96d045a255a062c0c5018d0b6628787970d861e2c610876c818b00dc06240c7986e09f413686d7018a1c9416d82d917da06f4139827f025e01dc28780c70d66032e223866a818f09fc0a3841d04fa024c03b850f018e111c2f887bf10a600f403788b4818f01dc3bf87530d861e2c22d80f712c9031620e8c2e818301dc288881d084e1caa05fc0f901ea1c2a05dc231031901de060874300ee0dbc4684077817e1d0c28980770d623074139827f0262143c28880c301760bf425140bb8a2601dc35882730e8609fc09880c3017602fc60e841d018e))) (q (q (ReplayFast.packedGroup 6 0x7fc0fa82331802152c10ec97f12fa1c8a0bfc16f096612c4009850704ae08740bf888f0a811f562c5838506fe00643ea8afc835f0074010858b035e06ac57e87bf08d911a600e858b08d20bac57d47d585521efe18183230e4a2a823d6c7ab070600743d6858b0f73008457e47ad8b160af406587af054a100c18183130646006447087ad0b1a29ca3dbc01314911ebe15e82a687070e0c3d787b396c2007c57b46d78e4a1b5a3d8c2cd06951ebe0cb84830f5e00540b28a4f03c229721c1c3830f56162c3d882a506061c945af87b10edf0a94181876e8f630aac15e854b16bd162e0cb818d0316089c0d5858a8f5b002c14b83b108410ed61da84ca8edf0b44173876f052515fe2a884ed184a15fa1c1c7ab070a0e041c187ad16c2065c24187af971a2fa45d147ad86fe0a9c15482bd06870c0c3d6819705aa0b441a1818d03162fe40b2816107760ba44ca824104a606fc10a832a8f5b1c945af47ab88aa01c422a82cb06821e9e26883708f4b0ee4169479d832e05923cbc2eb0f2b0b4418182a50556152a3bdc2eb17a51dbe1b083468ecb0bac1e082d28e9f078c0eb4741832e1d023a6c1dd03b11d261c2838915f91d1e2cb82a48e870bac1b4828a8e8305e40b0434385d60d0c145473f82e2058239dc5790d8f0b541bf86c68e730f0447782a48e6f0a9415582868e6b0c8c152446983160b4422881ab08d11cbe1b583468e5b0c0c152472b86d20d1a392c2eb05a11c760188bd48e370d9c1a346f78aee16aa36bcb97003e2c3a237c42d08de1192363c30305510d0e1a182d28d630bac145454d83360bc4229407180e20d042a645a38552165e18182d0825707f458b411b80620264095811a8b1b0bc4168454b85d60a1a038c19700e2062c0c681ab044e152c3588b908b171b5c23683b911dd152e1c2838916220e0c1c0837f032e062c0c6825317f2059426882410a9515ee18183c105a9152e4c882a906060b5416883c107760ba4119854b081d15e61e0834a80e301c40cb818d03aa0592038c19700e2062a19cc257067108662848218829f053c5ff40f1875203c22bac14f0b1515662888c068993142c2644127829e049a092c14f024904a60a7812889ff141c27f45018a0e140227dc50709f513f628384fc8117054c04544c58a161312048c153012103ae0a880ea81cf054407344ed8a1213b22a5c5590a9514fe2ac853e8acf15e42b3456b8b2e15aa2b4c5a30ad1103e2bd840e8ae715d420745718ae6103a2aac571081d09962aa82648aa7154c132408f82a6023a046c153011910060ab84008aaf0dd45fb409782b6025a096c1570259024e0ad8092825f055c097414982aa05220a2c155028911f6289847c88f7144c23d45518a1a2efa076c15901d913c628784f0899f144426744cd8a221332265c511099513be28784ee84a30944607454184ca15442c6854080e3076c0eb81e103be01c42418bac80e3089c0d581970dee01c2234c46f060611a2195c265081e304c2ab407185aa01c4195454d96ca2d8c5ae83e70a9a12c425e848316d115360fe8af687cf0e2457b437187ce0dc45dc863b16e10dc60fd83710e360dc40fd8b87170a05bc010817700321b1a1b8c371035e06ac5c38b8315462f3c11381870a9a1ac637b834a8a9b0dfc1c286b316f90f9e35883e7177618ec5b943e78e3a0f9c2a4c19703150f9e5ba8b7712ee25e40c5818f0326066439281ff03ea09942a685570b4615642a4857b04660f041a5834905a60e0c1c083e705d2103a392c0210032004c363c01d0d8d1c7638e8371832e0dc238ec1af16ea2ddc54f871d0e4a080457c4725896212f42418b788e471534132471d86fe0e143598b6e8e3705bc0c5815d03ad1c5e13285590aad1ac638b86b08e330074580471783f618f401080190026007458286c78d8e12c425e870d89062c1a37dc01d16091bde1dc86d789be1384227846f08cd1b1e1bf8a1f15fa1ace19182a88d6318f433fc01d160518f60cb856183160dc60b4816086570b4c1a582d506e20cac1c18385061e157c2b0437185a60d2c1a482ef05d60e041b8463b82ea15f60cb8160898f076c263834a8a8b0efc16a4291883a0bec47988ed05d60a4228bc57d0b461512256c22f03b50bf600d88e885b70b6c1aa850f05f9057e0f0815e84ff12b405e409584fe107413e8094895b145c25685208be312b40ed455b892630a2295c5110a5514b6288855a8a5714ac296871b084a1c5a2adc55b0e76109439745ef8a26143c3d684470f61145e28885170bdd147e0cb818c8a2f144428f885f0a2d17be28f8823084e1cb22f5c51100ee21bc213873e8bb710541ef809d07b116662ed89a888bb11741aa85988bb700744a645998a1e02bc22e84d50fdd1656289850f00ee21a426a880c8b130ee41a5456589c6136a2b1c4f309b902e64e1827f04e602e22aec3c30695156e2898511104a219c21587388a57144c288852a8a5314a425c453d90a21ebc22c884a8a3f144c28f45378356063a235c303035611aa293c527125a1d940fe899288f3144c288850f08f1147e39a885f104102f62888077017a147c214882a8a5b109c21487a68a571ed438c842b0f4904c600f892c817302e4098452983e6076a290c5130a2214845f787df084e1f82293c76503f624c2290c5130a221c8439184250e39) (ReplayFast.packedGroup 6 0x11be2798a0688d3108c155807105ce02f4225842b08d2144c14a8bf3186a1c42234c4d1082a0aac0388077017a134c215846907b2138c23782eb090a27aa237c41507b212144e84469884630d429642b397fa049a05ec07105560acc23c407180e213042128471088e138c23484d3017a1344139826d046e134420a846f08d712141ec446989a21054139826d017a121411b83d908d102f605e8a06870713cc25742b3884630d205ec3830a26062c23582d480e301c44e282b3114101c621282ab084613040388c35017913062118c35098101c62688511082a134c22384e313d612144f383d90f0e2fcc038829689f308b40c744c1855614442878479085210943a241e7832a079a25bc8a9002225021c0c38113920dac48a40c1896e03041aa85ea897f144c2878715084e1e3a25bc5130a22143c25b835509a6205c40d84270e5112de287859508de109c39e84d50e4d11be288850f10da135440744698a2221bc1aa881c88c309f413681ba88bf106420a8398889f144c18c8464889b0b9c1434431984a15521f6c01111610f860658c3486270c4c28985110a790eee49d801d13390e0e1aa818c87030d9c1b6891886e326e4115896886cb12dc313434393f213cc4fe407380e6240a16cc51305b10cee0d8818a86630ee411384de86270dd428985110f6a115c3de430b88ae1ea216cc30b05b21d4a185c3750a261df422c877e84c708b40ed4153836214aa047c1530ae615c428c852f011e098c07543098de603d434f430788e211420e6c08100f6073404b422180260882182c2ab054d0bbe0088a5685d313b4612854e859b0e241a342b58336063214fcb29003a2e42134c2a507660e62129c4bd086109060cd818a84670bc41758a8283a3074423e4221803a28d210ec01314690836606850084130f0439d420186fe0aa20ffcb4f01322b3a0dbca5300222c420d6c19b008903a61a382ab06fe0a9a00dc48b01d2006c5b180e900361c620bfc1b3161d03a624580e9032e062c0d8801b036e03a40cb818b08b60bac17882e70362006c0d6817e80cb0194000806083ef088426541f58626070e15f82a483270834134820881d3070c01081c301d2064c3db41e583fa2f2a074c7970386064c245801b16f60b2c26880e905a20c0c15282bd06e103a600d82e705e229f400580e9057a0a520e1c1930036122c5b141bf897a11ba0c9c4d1032e064c17582d308a61144143828b02ca05841f08249092e15fa0c9c01b0326122c31e81b7973a005452b4193832e064c2c581b70c7a2e6a0dbc2bd054a0c0c16881c3036e15020d9c01114a106b65cc8a87057a066600582948327162c0c98197036e18ec538419397521d0452d417f974e1d0452b417b83fa076a08dc33b08f901c61b08348803706b400d807102f613440bf86fb036206cc2bc82d305a2062c0c783b90326066c0cc82270706143422b84b303f607fc0fa823318020874391872b129e230408d890883670dfc2d1844e835b01c400d817b05d6004c523417b832e0634113817b05a6114c1dc830482f7065c038818b036206dc00d817f05d62992038c01b02fe13440388b6712de25cc5af82eb0e4a0c2c18382d315ee0eec1c4834706c60d9c2b88577182216740bd847108ae12cc25781f7099105ee228844d033213b2038c01b02fe065c038818b08b60bac0bd8b9706121b5a0bdc19703160bac4ca82f115060ba4177818d044e06b40d98bf9056a05ec2bc8b4d037e2b342c4811a837f0d1c0b2836503ca0904195417b856a0dfc1c08343055101c60cb807113422e6c21182eb0a3e062c129816502c20a1c2288241042a06fc1988bfa803705fc00d817b053e08041f682cd089f0b4418487b687db08043a443e788e20b4c0c7844d0772089c18242a385720a92100c2a30362063c11382cd05a20b4c18183b9070611c422b84b304022c0c1d2c2bd05490e0e226830589c2137a166c1b1031611243d8846085470dfc0d887af054611c433f42a386fe118422f8303094e0a8c00982ab085a293214fc17b053e00845bf429f82f60d0407482bd054a0c0c16882e705e20a540058a7e82f7065c0c581b102f606dc0108a6883870b9c17882950016286a0dbc17302c105ee0cb818b03620d040bd82bd054a0c0c16882e705e20a54005816102e6286a0bdc197031606c4074c2cb0f4d006e0bf801b0f6605fc00d83e705360a0c074854b16c903a60bf8b67056a25cc4b7847103860a7c0db817b0326066416882d3060e0eec07442b5877a0c2c16a429f897e10b41d2834682f711c40db81c303260664177817a838706cc27c845e836f11c40c6818b089e114412981ad07da09140bdc2e901d30cac2b984c101d210b4217817b0569006e2348197070606340c582530f56108c00d845b05ce0bc41a3836105320a4c00582ab0ede2a1200dcba106960a7c168845100360c140e180d10a2e06da14fc541059a0aac14f47ab8f561eb600f801514611eae5cf874114a51dbe184829e870711a41c1854b857a1dba1c1c197031601c41c1845b85a2116c228438385ce0bc41c1834706c2004450b800b0531150617382f1052a002c544446987120e14588838906fe1ebc1c1cb17035f1d04518417f8f560e0c3d6801d0faa06bc23481990326162c268818f00321ee42bc84230f7e0a94155817f03f6)) (q (ReplayFast.packedGroup 6 0xeec1788989033a30a43aa40758a2609e4139848f092607c403a875908961f2a03ac445088e1d52031c41d05fe0fbc08e80f301820eec13e8273014204940d4853b079614642ce84ed091e124c5f38c19001a025c14085d90a961d5401e808c80c30fbc08e841504da05140798049018209e4139803b024e14d41e5855f0b3a13b424784910926018400481ed1831018620a826d028a052401a81310536144c20e827904e60eac03082fb0016017403a82a5051a07bc2c487d080c3019c289841904f209cc0318061001601d41be81f10f9e1f441fd832d08ae0c3a028c0e31161012620a826d005a1fac0288149028a02cc1278048816710742c082ff0252019c17d8283001600ec03b802d088e03041dd850f0a0a04f402d8605016605040a883af0222043c04e8335056e023435684df026a14744fe83bd081d04f633589a5178d012620e858105fe04a4079806705f6002c01d802d00ee0304098811d07de049c29d83cb0a32167404684ed091e124409e805300ea0804024413d883217b4062837a825310742c0819f05fd02ce61c866a815f0fbc0944051883a160417f803b00ee00b422380c10a0a014405980af0c22181430e814d049e0fbc09380530a760f2c5fe85b70a3216740e58335011a13b409e813f04ca130c2aa40af802e02ba0a0c66b00a6170209ac3ef07d21a5c14686a4815f02cc028841d0b020bfc01d8077005a111c05786c30cba014c12783ef0b9a02de093808d0a3214ea057c3af043e054420e858105fe00ec03b802d0a0a035406b80af0092014c05b81cb066a02342928519182204d425984c4826b13ac2748553028215ca05bc3af043e10742c082ff007600b42e0824f07de049c3138539094a122460884c50dd612441a34049883a160417d82ff001600ec03b802d088e030420c866b0f06093c1f781270a760f2c28c859d011a13b42eb848f0922124c02487810eba001c1a780b706f502ce20e858105fe01dc016844700b61b0c30e80d501ae02bc1b2878280a310742c082fb05fe002c01d8077005a111c282827301e61094096804d04a20144361861d0bae001c0a68133026a087c0e5808d01660b1c3ae824904c9109603b8131084a12142d18637097a11c42158a068c6f168c09883bb083a160417d80cb0182006c50245a3826212241a0841d0b020bec0658077140211c421582b0884b03cc016841507b6109431b84910dd60eec20e858105f604c439c83c1051a2152212c3bb084a04c420c8415094a0e642d1463781e610541ed802d01820eec31b83c10dd518de35686370de7087c1d782188dd704c420e858105f6032c03b89f108561b5e23889f28b0310942c042ad8a26143c15687750f1211143c242ad8322144c2878bc50559030628885130f220302167c6d7059d1ad617589c8818309f413c8185096e1ad41dc84d105e6030235ac3bb09a204c420a86b507b20b54181835705511b5e181893f05511ad625b84d104fa09e41798181018119fe0c6844b09b504c649b81308c770eec17582f113962f1c46541318262266a2bec5130a2210f40b880150afa224a309c6b50e3e035c30945eb887a05c42be42038a2209e413682030971165620e827d1192025a02bc41d00ae0bfa2c5c81101ea1aaa29bc53708cd15c62b8883c8b13111c3ab42ad8a26143c156428184fa09e4139826d05e20bac140457f883a105413e826d065206f416c45718a22143c42184470eed152e28985110a1e20fc41e84930f9515061e083488a7b112c0b2452d8a261444287883f0e66109c421452b83421e3228ac5130a22143c13e8273108620f422381a10eed12be0cb898a884b01dc222802c87e706843b643f1834201921f3c4d30dd50d1601982f905c10cc60d0805c828f09f413981a5028e17bc0cd81b511990c9613e8273034a0c341f885d100de1d2a158ca09091227ca0ccc8bb0022220a0a9c385068d01c6289807102a60664233846503560c0c19883f2833301c4212841d082a0c94158815303320c4c0d585130a22143c238887307ce112c0c542b180e2278415888aa8333276415888a082a70d14038c2ab00e2054c0cc874713dd06664f782e7017a06641cb41538556054c2898467054e0dfc5f683030356122c19884af13cd054e0a9852b084a0aac13e826d0376145439682d10e4a0b9c1e281990f81054e21282ab02a5059e0cb878c82a711c43968167182e10bc29681710356054a296c487134d14ae15589e90e5a305c0d8899c82cf11c439682a7182e10bc1bf84b102ce006c4ce45178362269a28ac5130a22143c3dd87b5088a1d1a198c50f031e0cc416a44c183fa12c2257c50f031e0cc41a5442b8a2612bc2324425884a10ac0388599090e108c289827d04f209b4102852703061c82257c51304fa09b419181b908cd11e613e827904e609b40cb898c88d3065c0cd88c2825f09cc0178035025d0d1603889e5056222c205ec9ef05d6275a038c2ab0a26107420a84d100e201dc05e84d309c611a423c834505f6130441c43458526145c2578361090a14541bf834505a6279a28ac0770a26217425384810692145228bc4d1082a13061ec8485095d0a4e20e82970526002c17f44af85a627aa23cc5130a22107420a8867107a176c1ef82ff0e3a0bea234c0bd00e201dc26a84d10a26144423482f31029) (ReplayFast.packedGroup 6 0xec060850f082a09b41cc8093040e21f449080ad04b2084c05880b5016618d406a8702816b194c06a85fe816703042898505049e0fbc09385350796168413284ff09fa0ff423a8700816309641fc80df01b213fc30785f30b4a093c1f782b2815b01cc01d804700a20124060850f015a0e841fc80b301621b5406b86248167191c06b85f6816303042898505049e0fbc093853517fa16842aa84ff09f6097423986d2815b1fb433e86230e5e1bca033c04900a2011c0258067012b030400382f30bb6045c4b68095018227f41dd813101620dfc05640b18af20eea056c57b055102560608489142a12a4060809d018e076c4df4073808e012c0038051012a176c179811700e5025602580070916019c04c8095083a0bfc1dd82f105020a6414a801b023212044694095808e012c20e82ff000e01442458067013209f413981a5018211a420c827901da143c20a82730cca1de435f8619043e0ebc06b87730732129410c848f0922124c1bd81ef0ead019e139850f082a09b40334057813a0f5408a404b808e01440258057016200d404a8049077602b4059859717d902ce13e8273034a107420a826d065206f405988b511f6066c2bf40b3883a0bfc1dd8325028d02b613e8273034a107417f81310776105413682f1116a10ac19481bd028e02b41e240b184fa09cc0d2841d05fe143c5e484df077202c405985130a1e02d422185130a1e0c2422386f101ea1a7205ac7670cca03d435f40b1877602c416940b387760bc40cc40938776006c4fc405780ae01ce06088d707760e5c20a83df12da107417f827d04e609b40d2823b055a066c03180fb0ecd012e026804a80c7190436080f90d7901362158130809700bc01883bb009a018c02580b280c7013420a850f04e609b41a08066809b107420a8329018201cc1dd404b890600bc02483ab04fa09b40de841d082a0ca409883bb05b2012c056830d05f623dc06584890955012e13e826d037a107420a8329077617bc2ab844b05a1011e02880490262107420a827d04e609b40318093025e02d4200810d009a012c09683db068210ac19481bd012e0aa41a689d301720b640568047052102b61ba8751015902e605983ba816b143c139826d09be042c11a40b380360ac2056c51306ea0c2a023c50f0266011c22386f8812f09f413681bd083a105419483bb11be259418681b50bde0b62049c0630a1e01c404984df000e089c1398107025a02d44ab8969179a254a049c41504e6001c084812d01360f6a038c50f082a03cc0388bf109bd01c60798bc880cf0f6c5f5406381820fb2030c6bf01a6186202bc0c10776107413e8273006200d40d282ff01260e5c46b890303361afc2e8805580da0b42028c50f082a09b40a48145006a015402881010206041426f80070182143c02b80b900c202f4038809680c309cc006800b0199014602a841504da05140a4803502620184065805100c6001c5e38bf3186a11a408e850f0ef212fc31d405180c210541368145029200d402880990919014603080550182106413c80ed124a014409880cb01822814289850f04fa09e431c84270306185a030c06100aa10541368145029200d4060850f083a106413c82fb00ce001c04c809d00c603b44928379017a18cc0528836812f2494028863280e3030428780090186235c4c7819d0ef1019e20e82fb00aa0eec28780670012030c14084690ef1019e20c827901da107417d80550a1e019c319850f04fa09e4139826d00e2243461185830f9a24440f0891e80e3143c13c8273014607ac3e64067883209e407683bb0a26143c13e827305d6245444d80e30c7211240d0861a80c3015420a826d028a0eec287841d083209e403082fb0d3e0bac140819f01da245430180e31135018602a85130a1e1abc20a826d028a052401a8049018204c413c827301960184088810f0132027403186ab0d1e025c43f8a0507ea12942408477067207bc33d40618a26143c3578007023a2fcc34f84490cd1015620a826d028a052401a80c10a260184126824f00ce02b40038055023a01c45f98665088a199a038c0c104fa09cc24180bd03421992030c41504da05140a48035009203040308067000e047405680550906123c0608131077602cc09480cb00160a3c502839700e21a4a094c0f30182144c20c80bd13ae1a7434d844707ea0f8c33284ed0b2615a41e38341018624941bc83690d31030e13e8273001206a2059c41508d5015620a826d0292051401a8007023a0304289850f04e602e40618103020a033426f8bc700aa249405e88b101c618c42238618815b105413681450a1e02b40598103020a137a059c41504da05240608067028a00d4003811d0776144c13e827301660024006828103521a7422386648167156c059411d883a0bfc5e382fa8167144c13c827303e219e42228672815b03045088493092210541368145029200d4033800701820eec05686b1124a00344eb4067882a09b40a2827904e60264080809d00c6025c24081ef00cd025e4df89fd0832105413c826d040e0e6450a81fd071219f2033c41906f6284424884930ce90186136827d04f209cc602806080c7143c088810f09bd018620a826d028a0524033806100c6107417f83ef01e6030413e827904e606a403a84ed0b3a0f2c09381eb0182025c24183ec812f)))) (q (q (q (ReplayFast.packedGroup 6 0x2c601b831b05c1013602684de815b119423681cf08fd025615282a9000f0ffc0034081886213b2003c3b3000d01de15d804680e708dc089406787a20b8a02dc03705c50166204840b081a135412b82e880a708942ac404f89de013624184f0800f001c077404b800e0c9a023c007084100b611e8267047d001e2888513000e120c0168989032e011c02989fe808f001c241804d005a281c023850f04e609b418382e70096137c17180390469012e0258047000e121c241804d005a281c23880771372283c1dc83d706960dc42f8402d809a001c24180470916144c288850f083209f413c8273034207b4027802d097a01644c384710f1a1f4c43984690896125c033885705f20dda02cc059009e00b425e8279000e120c13981ed04fa0684288819703c21d6a02cc04f005a12f4139827d034201342898511136a25ec2388166805b144c288802d12f617ac4d940538e7e10f2016c047000e144c288850f096e10f40b8802d00a6076c113822b09be0f5c4a940538a22144c21e8171005a013c0fd8974809f09e4003848304e607b413e81a1090e01342898511141226ec257898b02be07840b88759087a11c4500404b800e011c24585130a1e26c402584670356063c113822b09be0f5c4b1404b800e122c02784150832121c1ca848313ee27e402589f1097a09e413686d7085e10b40b882ab040a09fa027c047000e122c24189f7090e27e402589f1097a10ac4f986d7085a0aac152872d0636305c0da88f680971444289843d02e2001c245848313ee26c44c0802d832e057a003c02d0b3208b4023800717da0c7c22782fd135900b62898537000f166413e827304da012c03b802d046e001c4da8447009d001e025802d00ee1664023827d04e602042c08447000e06843bf82d700e5001e2cc8007009600b403b805909ca139c223858104e609b411b827d0eda13740d2805300b60f0c0da803b0bc602dc348408186ea0166025802d00ee111c0c5404b800e012c240859900b2138c4dc84d309aa14441a5837f0a510166040837f00b216641aa834b000d0206101804a80b30164139826d046e144c287827d102e11640dd87a080b309cc136804b046e120400385990a22143c50389b509c608b440d851103b607cc25c81d906fe12541a3404b80b2282404084a9009616640ed80ac8103012c288850f04e609b411b80811035012e2cc80591412001c1aa84d517ba001c1a085110a1e117c431804b1285020602c80070b32134c04a40598b3213cc28b859909e612bc2cc80ad045a0622003c599000e01642428489010211bc5074081800e01642448599015a08b42718080815b02c44da408184e609b402c8237000e12242cc850f04fa06843b58197095e13cc4c34059800e166402385130a1e09f4139826d13e602b424089f7046e26c4271822d0aca205c1dc845908ae1b5c16d87a113e206f418d857d13b9001e2cc802d000e120424484e313ed001e01680770b3209f4139826d000e111c11b89b1009f08b41f9400784e609b411b8485005a01dc2cc827d0b02111c2718c1f141e1db404081a5009e016400340b189e626ea056c34313e5025e2c58708812b282426389b4812703dc34740818b3209e4139826d090a0d7404e89b9128e081c11c81fd08b901665f9841d00b20c0203ac7a10f46134c3cf407386aa13543c5407185ce114a024c3b9127d011e060804700922532033c5130a2215c2024c0470776006c2438948808f144c288850f04fa09cc023804900ce21cc22481a10f25019e28880470a260124222827d04e6112c295405187fa09741db404b93e60e245044049808e03040988511083a09f413c827300a20bec06581a1009211e40c2804b0e2501260238049083a014417d81310832105403382a7054a0a4c038834f010101c620e841500e5019e098841d00a20bec13e8273008e01240d0800b0832105403382a100ea01c40628081890e0e62038c00517da1054136814500e21184040407180e2025a03acbed04fa09b45e3871d037a1e6418989a280e72f1c026832880cf011c13c826d0406082c29385130a22143c3f887f5088e1d8a028c0470a29012e50288b102f2263a024c5130a22107413e827305fe06a42b84047808e0124060841d0832105413c826d0096014403982fb0902120c1cc8207142a02f403340738262106420a828f18560a9a028c04b008e00040288131083a106420a8075073201cc15482a7019610ac194859508c201e203ac0470096121c06085130a1e107420c827904e628444fe807505f60ddc4eb80bd06ce20dc41a8493088e1f243b880c303dd01d6060813107761074065800d17e6002c1f08a0505fe0e5c03a852c80e709b413c82070096011c02880490776107417d807305d60a0439886b513a200242538381068d01ce20c8377082a0e6403389f917b61bbc41980df0fc9019e25384a90fcd012e24284890a4e012c023826d04f2081c1a080c100ce26fc492874f1421019e1dd81310a26144421580b90fee10f4033801b1401019e2888513087a09cc13e81a10a4211c446484690ec1012e1368279040e011c1dd841d04fa09cc006800905f606a414084690ebd011e0288049008e012c04a848b00920144023804b00e602541dd806701e6067c00d8487083209e4076804900a2011c0258073012a) (ReplayFast.packedGroup 6 0x1d40ac862b02ae1a240ad85e102aa1b8c036841b04ee052c13880cf0116086c10b87270f8e042c40680bf066a0ff404084f10996014c2c584a50ff60fbc1d680508103056431581570d120554371814b091e127c24e88090b160fac1d48080817305540ab8507017d022e03a8119019e022c0ac862b02ae1a240ad85e102aa1b8c036841b04ee052c138827b04ca153c163853101da30943fd80f50e4e009c0788809017213c4267858b0866203419a844701221da408ec03b035103d603a8119019e022c0ad85e100da042c07a8335101904660aa86e302ae043e12e80be819f055c03a868902aa1b8c1388247049e1f1c067858a81eb056431581570d12056c2f081550dc6106c0a582650a9e14c461280ed0ff6014c05c880907d60ea4052832b026e039a076c531058e0eb409440b9891e126c2c583ef09d9022e0ad85e1038e072c393810b101901d6036815b02aa052c0ab8075021e03d412185cb01161014205840907520eb41d786fd0dda1c1c05c80bf01da046438b81c703961aec09687048233106c0aa821b042e1aec366849f00a503b620d827702aa16b42cf84ff094a132c247849b026102e60aa815704ae02fa045c155021e03d4036815701161aec05f80750436056c0aa80f50b96071c01382430296107c13d850704ae03b438b8265023e16b41638091080e0cd4280870508aa11f2045c155021e03d40ad85cb00ea01b40a5815704e2047408c825f0422087c10b86d10e0e1b340858705066a02fc05c84a5096a1bfc1fc84ff0b5615dc04580cf893a13c205cc15502ae03d405f815b0b960cd4121841b04ee052c06784cd03ee022c38484df0846123c50984ed0b361674291857709ee02e208cc229021e03d408e815b02aa172c036814b02ae09c420f827b023207040e586c90e0a11f4096845508c61bb437a80bf009a0ccc1fd84ef0a02022c37b413189da1c2208cc10f01ea055408c86cd00ea056c2e5814b023a090c5e1852f04ca0b1c09486ed025a1c14138813109e2128409a86fc8233052c08780f5023a090c5e1852f00ea028c08c80ea826b029401180ea8263043c07a815502ae09c413d8709025f111c0d08062825b107c13d843708fd04a60148333024f03ac08f8090823b0554286850b0e0a042c3834119821e055407a807502b6008c2e540ed804e071c07680ea821f055c08786ab022309c4027410f82aa055c32a825500ea091408786a9043e0ebc284815702b616fc0aa865500da052c20f827b017e0ff4088842308fe1a9c0e58471041904460aa81570caa0ff4284815b0b7e052c08886a703960cd438b832b0b2213a4264411182aa055c32a83fd0a12056c2df814b083e09ec23e84550a02169c2d585ad18221c5c26481c109d219bc2bb8463065e1a82087c2450a1213840aa81570caa09540ad85bf00ea01b420d82770296107c13d84df017e043c23f84cd099e280c35384a5091e11c40e584fd0b4a16b4612871709da085c1f48677093e1a8a087c06d02ae056c2df88af0052009c34a84390cc5043601388ae8213056c0aa85c503961b92083c15502ae1b9c07b868c812705540ab8092812f05540ab81590bf203dc304408f811a047c073408b81ea0fbc384407582aa055c0ac860d01ea1802036c27109a213bc0ad81550296055c20f827b02b202fc2838097020e1b8c2f088110d1218ac1fe83ef021204340e281cb038e07041d3880d0e4e01d40e8847f086a10dc231880f0ff6200c1d78029066601b42b9808f0a32047c045410d82ae1a2413884d109de20441f7824f02aa1b8c1fe825d02b218ac0ad85e10a0e052c20f827b021a1c5c2d685910a061294087880d08fe108c088880f08661fec19983ad0655044613884d109de20440ac862b075e138c264410f82961c5c2c381590c56056c2f0841b04ee0cd405c832b08460ebc266880e821b055437183fd04ba0564315815b0bc2141c20d82770296086c108821f042e1c9c3ec880f0f8e042c4068335021a133408084a5096a2024281880b073e1bda086c423087203443fd8585075a15da085c41f04f610d423f410984e21344277815502ae02fc04b8107083e09ec22a847d101a116403a827b04d606ea04bc15502ae136426a8096820f05540ab84d30127024c374410592ba0bc445e404b85f2002c1a282e30162012c14a410384f609c40ab815b06610406111849f099d03be15e843e81c7000c02f40c582b6055403d40c382b60554060c31b00f502ae4ad82af111902a6004805e8003056c0aa815702b2000400180c10156002405485bd0b66171c07180a50bca03bc06181150bd203dc062895881df056c0aa85c702b216cc0ab85bd0bce035c062893281c702ac00480e3120903b62978bc281c702a40ad81550b8e056406985b2815302ac00480a9110e004448240c7849e13b2054c0ab0182031c0008003001205640aa860b02ae17ec05481150c5e03dc065c88d0022249a054c15902ae17ec20d80cb015218b41a88378819b221400888d8819709dc138815903d61882063c0c1018e008c44c40c7818a031c013815502ae192c069888a818f09dc0ab827b018a060433040c5814a0a22061c41b187d030600580ab9102004445c40258156009414440bd834609bc0d340b983960cd406840b7873a10441cd40b587860d22059c3910551)) (q (ReplayFast.packedGroup 6 0x2ab204bc22b0a3d025617b804681270c5c05940918f8a1b2c06b861e811f05640ab80c8811b0e3416082a680db0784036408b84560762044c0890026007450e4089952a0044510408789c608bc26d408186320aa203fc89d00dd01de04a82e480eb007454b406f860a0a22036c28b0a7a1262035c22d0a3d01a61168bcc80c70f74011405b845e0762003c319054a0aa4170800705c901661b38369152101361a4828b07720132025c0330095015615c807680a700dc060404f806e030a01dc19502c900a600f895a804f00f4341402382aa055c08b8023009e09c413d81a1004e008c0aa8157022e056c2e785d30116056c13884ef12d6135c2ea4027804605540ab81170076009c014895d009a00dc02c404d85ce0b8a014c2e702b6055c16582eb020a2564032800b0322017c017805311b9009e0aa8157022e008c027802302aa055c08b803b083e009c014895d05fe015402688dc80b301a446e400192b2106c20f80ab058a0002014c15502ae045c011805911ba062c01b815b02aa00a202cc03b00a701ac0c54027804605540ab8117007621ec0a5827104f6056402988bd034a199430c87750ece0f941fb82550486009c4ae805909a2016c1e488dd0ada15ac04380890a7e1c5c2aa80e50249016613884ef12d6135c3bc402785a2009c0c5405382b6055c138827b07e101461df82d2809f065c4a8404d805e165c06240278356056c0aa8303004d00ee011815502ae045c138808b09de25ac01d87090dd21364387403b82aa022c0118157022e25ac01d83e70dc500ee0aa84d709aa1c2a013c07f004d00a60d58078804f01bc46e40238052055c028802301f6055407c827109e2196c013865704f604ba014c02902ae014401180fb02b6055407c85b9004e195c19a81cb0a1a05642f9806d0296123c01d865b07c60914276859d0aee0ea41d786510cb2127c32280bf042e016201dc271009900a6028815702aa0232013c05102aa055c0468051004603ec07c804f007605540ab81110cb609141f1850902b616e40ac85f300da052c2bb840f0b3a14cc27680270c9600a426f88ae804f123c027815502ae044432d815b0b7205642f9827704e201d409686590c7e087c24980270c8a023c075404f82aa05640ab85f3075a0ebc32580750cb100ee011815500a203ec07c8157083e09ec23e81110cb60914284845502b616e40ac85f300da052c203832f0666193c325846300ea02fc321865904ae070410f820c80470144036815b02aa052c0ab8271083e09ec04b80530c92171405c803b020e087c0118407066a0cbc37286dd08fa118c0278455017e1b14049825b0382093c106402380a2025c01d8107075e087c05c815502ae014c32483e502b61714036814b083e09ec05f83f50aee103c2d5851d0a66008c23e84550a02098409480630db2009c09686b68047014404b803b020e0ebc0a5815502ae014c32483e5017202fc1fa840f043e056c2e281090046018e299851d024d00ee05c815500a601440ab80810076018c046c3f5017d00ee0aa805302ae19240288097083609dc1d483a3075a1b7c37086d9017e01d4084803b011a13342678101096a126c36586cf01260924051821704b2053a046c07502120554372808102b6171413d826b084610e435b802701220b1c2c280d108aa11640dd86c4807705540ad85c502ae192420f803b007e0dbc36d4075883e09ec03a408182aa056c2e2841f04f60cd419986e50db201d6219847e80c701440aa815700a619241f2815b0b8a025c0a5841f04f615dc2aa840f0b3a2ff428e853300c61b9423f810b08661adc36c81c7043604a2031c05102aa055c029864907ca056c2e2809700da09c420f81cb00ea123c2788093088a111c36d806301021b7c04686cb042e30b4094803b06de1b62046c15502ae1924127827704e2023401d80af011f02840f8408d84e209ec0d4408182aa055c324827104f6029408e857480eb05540ad85c502ae192413880c70dd213c424d849d0dbe1b2c10b813480a709c4029804d809a13ba029c08102b6055c02880f70b7601d434583350396055405f850700a60fdc04b806d0296024c26f83e3141611c4501808d020e087c1d7832b0aee13ac2c784c8811b056c0ab85bb115e00a401386810872197a040c15b02ae014407b85bb00ea1a2c19a81cb02aa02fc283805307ee025c036841b04ee052c13884550a0216a42d5852301a2108c04584ef01260f8c2bb83af020e0204267408b84e20132040c48f0b4a30942d5814b02ae0f8c276857704920ea4338849f0d0d01d60aa8157017e141c029815b00a203dc2dd83f7012e01b420f827b08fa11fc22a84230222140404984df0b4e16ac2d683e3182201d4083810b021a197a03ac15b02ae16ec0a5821f075e13242bb84eb065e1c5c34281c108c619b2029c15702aa043a028c15502ae01d4371810f02ae01d434481550dc6107c13d8053101a11f4088858b049e0fbc22a81590c56014440783af043e02e40ad85e100da052c05f83fd0a0216ac2d685770e2e0cbc0e0880308c61e7a029c15900ea18ac028880f075e087c05c81570d12056c2f081550dc6052c138827b0232014c12581a10ed1014e029833503960cac132812102460b1c298808d0266039a029c1cb027604e409b8265058e14c404740518172) (ReplayFast.packedGroup 6 0x294a043c0370636021c152838f036a0b2202dc01f0156016c09e8483003a0e242ae806a815702ac084836700b6150405881e5027502c61b382cd06ce007414582e7016202d2057c01114bd02ae02d81e50165016e3b2805a80ef004400e8a5280d70044530405b890e016c0d280af00d6005c00e8aa880d70c6c0278125054a03e415f804680b70414117851b09020d9c0834059806e01da026c0cf009a016c02c80ab06d21d0c0a98b3a80b30164035804d01ea016c3a18b3480b7016c067c06b009a016408880f480d7033c02c804d00d62c82067c06b009a035a035c0cf01c2025c026806b01ba1c32070c097009a01ac2438b0881bb0e1438d40cf80b204dc026c01f019e013402c87430201033e02c80cf01f5013602d806b019e0164026836709060372067c01f019e01ac02c80e106ce120c5da40e180d6121c16680590a8201345de40cf812e016405581e5170102ae243806b80d602ac02c80e9166d02ae00f80f100d7038403580ab0e86016c591406b80d6033c055406b81c201640358afc81c3007c070805902190386055836901c20d1a055c10b0156043c088c0150305043e00f810b80b202ac07a80fb8022290404c8a2881ef11040e9847c81c3038413140f595d6026455d40dd96aa026456d40ab81ba01640558b37003e02ac078c059015d037600f80e90157037405580d7070e1572055c0dd0156007c078822f0786131c2408b1c81570f0c5f280aa81e3008406e40ab81560372075c1910175037602c80eb01ba2c82075c059025e028458840e980422c7a073c011149d03961ed8022814b05c44b040a3826603fa050c0a50ab9027e1df86c70fe5018e13582710472018a02dc3690099016605180a100b6027c02c848b02be0a7c0728197031a00741188b9481cb03a4586409f81461e5c09c40598142027c02c40a18142027405183410221028605080a3025203d2051c05b01860162050c0b900b30164050809b000a028c1a080f1002e2a3c18d82a505520aac1ac819881470164050834101cd028602c80a101ee047402c80e501d603ec0268019014503ee08e810e81ef03ac072876500b2042a075c0e50eca01645868b2300b6016414180fb165203a60cb833a81cf1e5c07b40a381ba028c2418aae81bb0f0c118855d01ba03fa072c05902f606a202cc1a300b2016c04b80ea810f0c6c15440598246016400e805b00b21e5c072819706760602038c0851209016602d800500e21e5c074806d00b20132038c05b032e021c002848301da07f41c481d703ba1e5c09f82cd098204c41b084bb0696128c1dc8070810f048c04340b5802e2a9a043c1190f2e021c073800500ee005c05a411980b6025c02d8481090e1e5c08c804d090200141b3805980ee016400b8134823304c403481188347016c04b817b8f2e05ec02d8197067600740c0417b803a0392091c09700b503a6568809916a101661b380e900b1039e5798099158502d654980991539016e02d8b5d15ee048c11580b502f62daa05ac05b0246039c252848716da02d40d1412380b6039c05c81228373003c51841b588260cf41ee82de83532b2c04c8b4a8183064406041a78022227a0d2c01114dd068e5b5848116d106060028189030102d61b380b48333113416f41898632001c135827b009e06e42364183944a02645164181957e0264577413196b60264570411996ae026456e408796b2026456f405b8302060c00e808700b604c2043c005160a24a4003405b8302007457c80e703060a6c08c8b0b0786021c11780b500b612b42ae84c709ba136c1b1820f09ea139c0f4838b0ace151a08cc00509062c1c1b3811883070604073801d15fe0bac16783c10261060605c80e682e3026448b40e782e2039c580417d802e23d20b8c0e70259059e51b80131631057e18c835b05510536008814c827700745d240e781ce04ea0a8cb0d029f004c519414d803a293a073c48b0912039a088c11101e905260a48ae50297004c5164149803a004451f41478022007452a4145963a05060098a3a827b004400e8a5e814304a4078409f81e6028404f413b95f20044522413982162c8a073c13b027a039c09c813f83fa098a09ec22b02f62f3c57b413b827604bc5b5413b971202745a34139969202745c54137812e2bf209acaf101322b02098cab501322b8a097c22b03b605b40c7412d8022292a094c01d171d049e1908315008d04961c983210551048e5a28099159104861eb82e2823b001403b4119868e0d241bf83b9054e0b8c15582e70509044600e8b4a821f005c552410d803a2e32044c0170111042e0088a6282130074083c01114b904160528346820300445334077809e01da074c099153502e61b480e901710136002804c81f7000c0028319000e0b8420f8103060103e6160838f054d01de058831b00ed03de5db809b15b103d6592809d15cd03c6592809b157103b655b809915c903ae075809b01322d4a075cad3013a2b1a073cae3013a2c02072cabd01322bb206bc0211619034617a8286819f0da4144829d068d021e1e18086819315440be85430b0d01c617184e100e1031e0ef8162818b065c05d40c383be1e72060c22b031901b61b3806c817f0054010801f146102e61b482888167004453540af802229b2055c01f002a28e2052c22b01c2076a051caab06ce))) (q (q (ReplayFast.packedGroup 6 0xc0004053806e0622027c4290191012e209804a80030af4000404b863a02b2017c3110545000615382a5005e100c0004047832a062a021c03d001101065ef80ef044a0ed43d7403f8336153426b818c807b0cfc232403583fa07e452f403181ce2c32017c33705860a52000c0010161009e00081268047000404a40078002001a00ac0010095002e0008054801300040234005806a050c0e640018002055c0ad8009000a00c400580d700b900260028023002a0b9c004815b02aa0044074807b0606009c0298104804f0b4444f4023806a03a200ac0090022225c0048011000a05540ab8015022e089c06b8881010e009a00ac3b9020a00540748005006a00240ad8155002201ec18182d5113d001608280050002106c20b827104d608d4011802f007a1eba017c27704f60614138826b046a008c00282070836105c01f802f007b0d5c1cc402f807a00bc004403f81e2229c4488175112900f6004815502b2184a017c02f01be0364303402f801205540ac861501aa1ae2014c1e102f2058a002c009003e001400480e9009e042a002c48900e500060028000802b013c074400181ea0004004815b02ae056406b8065002a231c069803d005200fc02185b08053056c0ab8159007a17d402085ae802b00040ad815700ca009c46340018012005c00080150142002401788dd009e00a2017c015005e00dc066402f8012000400a8067005e23d402780da805f0054004805b020a013c4734027805e009a01ec15702b217f40ad81590c3200f42da402f82b605540ab802f0c9a00f42e4402f82b605540ab8043008216e200ac10102b6055c06b80650012004444082ed03360052013c15b02aa055c35f8641007e170a00ac00902aa0564030400581d2013c0824001883609dc138826b046e0304045806303de0df40028001004e055c0ac8071002a259c48e811f0d0e17e40538670802b01c400a80e1120d00560ab80151246047c1b68686804f055c4e789591226078c038811f0ce10006002808b02b6055c00088c7011e2562000c00501c6030420d806306fa09c413b81ef011609ac11b802f004e00dc027800100f2233a000c15b02ae019402f8191000202ec06e402f82b6055c48388b7124603ac03240278012056c0ab80a300ca064400880dd01762232002c0c10836018c1be827104ee07bc0458005021e09ac11b8023082e05540ab8113005e015c05a8027116e233c463807981ca2352031c08b000a043c138826b046e008c20b815502ae018c089802f00ae02d401380a280c7022c138826b046e038c031808511aa22f41168079004502160ad8157006602a2031c08b01c609c41358237001201c40658017002a24040278084802b002401183b902b202ec07e80ff01a6010c3144005818209c41358237004609dc0028063013602741ac835303de026404889b7137a23144aa890f06da08c400a87fc812300240aa815900e20294048891d03c2242a052c023077200240aa815900e202440f1896717c2233a04cc27104ee018c04d81ef04d608dc0118359013a00240aa81591356273c489807103c60242031c27104d608dc20d827700c60ddc05b80f3013207bc05289cf13aa271c489822d06d6033a052c04d13ea27ec05280e5845a03861b680cf83c61f0a060c485021e039400480c1009e033c00f89c081b7007c4ed40c18012030400b88ea81830024026817c816f04644d5402781ae002401380171201009e0ad8157045a038447588f105da1d9c01385dc8147002400b88b2811f03040324079831e06ac1dc800902b6055405188b3006e01e2045c0f90011021600f89e280e308ac116896a802b056c0ab85df007e1a1a004c10d11b2005449c800905ce056c0ab80d700ca0bc445c400981f6002400a8938801300244a2848304e209ac3d280da801300240ee892f00e2022c493407180e2002408688d9125e026404782270e990056027801480e3123c13b800904e207ba017c15502ae00e40888114801300bc4998071051600bc49982f5001101c6017893302ae05641b0836d00e1002645c848f005e0024482893306da056c0ab80d70f360192017c10d11b2021445c800b005e040a047c15502ae023a042c085120a079c494408f806a044a042c15704e209ac0ac800d010a30641b08373127a0d241dc80b68013106c0ab8159010a00241bb809b011d04160828108823301344d740f1823203c44cf411982e605dc4c1411187a60f5c0874057806a015a087c06302aa055c138826b01ca08dc01c811280c7105c03140159116005449a410d801e222a085c01d133104264cc801f12550416010801d1269038e20b827104d6038a072c41704e209ac11b83d9004501ce20b827104d6039202bc15502ae09c4135809d00ae01ca071c23b07be008a002c15b02ae00140714101834e24e2072c23501c903ee445800f11b103e6008889681eb107c17d40f182f205dc4b840e9819a038600780171115037645780111295033e02680ce81b708dc01140d784e209ec0d040cf93b6005445140b7846a008a05ac03100660f7a059c269016d02c614b83b1008d028601c812080b7007c02d40078066001a02dc05b0eca051a043c0db03b5016e02d801d03ca02ba03bc01114b1016e00e8077090e016c00b80a11551016e02d80f306820a0c04340ab8022) (ReplayFast.packedGroup 6 0x17c0168197033e0014011800f0006002a002c019063612040024017809600360cb801700c2003400f818c801b00b40068a81002a067c05c8aca802f00b400a848300be1dec0118059002d0056004800d171e002400a400d8336003417a8165050e11440b08215009e00ac0d6400d85ea066c016800d0046116c2a4400d803200dc18d8241035601f4041800c802b030c04b8014804308840db401185360044018401f845a08c45a540098042007c0048a530022009200fc01f004b02fc0188009043900761788a168003000438e4015802a2d4a001c00300e10056543819f15a5001e0008bc6800712041458165092e017a000c01d007a013401f81b3004a00d4001803f000200cc020819316d6002c0118007002a00bc5d7847b151602f40cb847100760ad40ea8760808300fc240805f008200cc01f8069008a121c5304041807e019401e4025807e000c02080250045010601e8033094a000c01f800b00c900d601f800100ee00f2001c03f008200cc5b08097018607fa000c041007a00fc0018035000202aa01ac03f003a01340d9803c806700fc073803c803b00f400e8047007a00cc00f800916c100ce0238033006a00f2019c047013a002401e80970065011e01e803f05dd0116008803c8083007c01e403f803a00f6039803c806300c4586403d95ee2c3404b80c301d9001600480048073289c0088ab6806b002400f8b8c80632c4401a8031162e06bc57b4035961e2c440048b1515ee0094589800b05d612045e98b1a8063006402a83a506362c4c5e3805314e900b63d681b680530bc40144021804200241104029807e0b4a012c0590031003e1418232801b067417a8044800b0aa400280b2801718f402e8025001a0e94181801b0052004c2a2800a801b00a400681df018e075c0bc812a801b006c012800f0026027c5548ad7001a15bc02b400f801e00a600d8013013e2982012c63d02fe004c0128209029201fc1b48029005a1e5400882ed14e900b60cf8ad7045a0efc33f80508053289c033819f142d00960bf8029002608240a48025005a08cc3ca402d833e006c56a40298036297a012c1df06d20092009c00900262c04004812d002700b40188013005100c60048a57007228640cf8048805b00240258b6300121c62014c00900222c52004c4890011008e52a80111625002e0088b1e801300240a8801d01ce002601480090032008c35940098062002401a8140801300c4014800903f600d4245802d090a002c01e8b3901022cf201ec03d03622cc45a0874f157e067c03d403d84c602140cf8046805b00c401a848b032600b403781fb17b22bd411684f30fb900c602e803109162c7c11680888063122c035400b8032023403a800b074900a600c80290e6a0aac018803d161a2cb459384851656094c0bb8a32807b0534018c029091600c40208019064611b40d5803c80830074018c48b090a006401486b306fe1cd41558323006202bc0fe84b104c62eac25e8bb0807b004c27c8a3c80632c7458b81bf163500a60148031029e0534014c04100f200f404e871d09161214043801d0051021e00e81b1010d00f603c863d0292007401e40798916121403c806b015d01e603c8b16808301040a8801d01ce010601a804102cd01be5ec8aee808300d40a28035008206c400984f9091628f2020c08b013a00d45878b17090a2c6c25e848b163e08b4020838307720dfc1af836100dd022e01a808b15e604bc58e408b81162f640a5408b95ca08ac044c48516362f3457b40358916022400e8bb304c6004401a4089803a01ae0fe826300d500a659f8b41146e00a4582408789f2011e585804714f100260468008810b2d0c3a78ac4801302140498008810b0c440e14081845a2f0203dc06714ed01e657b8b1b005228c2027c1c9009d01860358b1e8083158c58e4023871a008a005c0410016046c13a84ca802f01845118017146501d618a82a280e718f402dc013003a28ba02bc2090291008e1c8802280930124515405386061632025c0970291010e02181d68093077c063816b03ad00e60ca8038808705ac0b1403d97b22c2201cc16102d20902011c009057e008a019c01f169d008e01182a6804f061c0b74023854a0e34013400b857a015a003c00b000e0c64029802300660b9401c808106fe012c02180490aba00f2024c0171565010e599855d15d100ce0198080807b2ba400b8a9880670124005402380160c64011808100920b72011c3190079002e00381890072002c0118319054a0aac019804301a2016a021c043050d016e54680c514f5010e17a8a7c807b0b9c39b402386320aa4152838d055600f4021844d05b9002e011800a807b0c6401e4043879a0022005c0430632002c59740438086008e011804b8632002e00582a480470c6401182e100660a9404083b3007a01e2011c08106320a941c8838d004601d2021c31900a60a9402d800b80e6012c00540078632001c040804300e60a941d981f500f3002418083ff05b9010e18c82a500860b7419e80ac80870c64152808107660f3c0214075867a0c02039c319074901c6175845280cf0bb43ca40658022290a030c00f00c100660448019152a004c50e40198032005c0dc4063803a053a030c0751549017e0838b1a80bb02bc58e405b802e2ac202bc0f708750016209800480ab)) (q (ReplayFast.packedGroup 2 0x42b08002800b018c000c0010007016c0328af680030004001817e800300643d68021001200040028023000e121c030805100220072004c0090f5a00840098b8e80030004011800580321eb402c802080031eb4010819700162e4c00d8061031a00a400f80011501000e00680c30072005c006801500da) (ReplayFast.packedGroup 1 0x3000a000400380430012057401381da8013000c0008005008605b40ea818e800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17632 : (runProg 6 (evenMask 217) (s17632,get4 s17632 0) p17632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h82 h83 h85 h89 h110 h115 h118 h121 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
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
  have good : Claims4 f s17632 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5723,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1380,Z6668,Z1380,Z1380⟩,(R u112 Z2429 112),Z4916⟩,⟨⟨(R Z352 u67 67),(R Z5954 u68 68),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1658 96),(R (R Z6960 u83 83) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u121 (R u113 Z2921 113) 121),Z5138⟩,⟨⟨Z645,Z6166,Z645,Z645⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7313 u75 75) u82 82),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3235,Z5299⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),(R Z6376 u82 82),(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨Z2192,(R Z7537 u82 82),Z2192,Z2192⟩,Z3829,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5775,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1446 96),(R (R Z6735 u68 68) u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 (R Z2487 u110 110) 112),Z4981⟩,⟨⟨Z459,(R Z6000 u68 68),Z459,Z459⟩,⟨Z1796,(R Z7085 u82 82),Z1796,Z1796⟩,Z2991,Z5167⟩,⟨⟨Z678,Z6228,Z678,Z678⟩,⟨Z2021,(R (R Z7344 u75 75) u89 89),Z2021,Z2021⟩,Z3392,Z5359⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z6433 u83 83),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2248 48),(R Z7601 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3880,Z5540⟩⟩,⟨⟨⟨Z263,(R Z5813 u127 127),Z263,Z263⟩,⟨(R u32 Z1520 32),(R Z6784 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2678 u114 114) u115 115),Z5058⟩,⟨⟨Z501,(R Z6045 u82 82),Z501,Z501⟩,⟨Z1852,(R Z7185 u75 75),Z1852,Z1852⟩,Z3061,Z5217⟩,⟨⟨Z743,(R Z6272 u75 75),Z743,Z743⟩,⟨Z2083,(R Z7392 u75 75),Z2083,Z2083⟩,Z3510,Z5413⟩,⟨⟨(R u32 Z1209 32),Z6534,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2313,(R Z4767 u127 127),(R Z5597 u127 127)⟩⟩,⟨⟨⟨Z297,(R Z5859 u127 127),Z297,Z297⟩,⟨(R u32 Z1629 32),(R (R Z6817 u68 68) u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5078⟩,⟨⟨(R u3 Z532 3),(R Z6114 u82 82),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R (R Z1920 u97 97) u117 117),Z7271,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3158,Z5262⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6322,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z2136,(R (R Z7492 u82 82) u83 83),Z2136,Z2136⟩,Z3707,Z5450⟩,⟨⟨Z1316,Z6588,Z1316,Z1316⟩,(R u48 Z2349 48),Z4854,Z5669⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z6696,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,(R u48 Z2461 48),Z4926⟩,⟨⟨Z357,(R Z5964 u68 68),Z357,Z357⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6967 u83 83),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u121 (R u113 Z2933 113) 121),Z5143⟩,⟨⟨Z651,(R Z6177 u82 82),Z651,Z651⟩,⟨Z1989,(R (R Z7318 u75 75) u82 82),Z1989,Z1989⟩,(R u48 (R u32 Z3280 32) 48),Z5305⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R Z6392 u82 82),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z2205,(R Z7550 u82 82),Z2205,Z2205⟩,Z3859,Z5501⟩⟩,⟨⟨⟨Z159,(R Z5785 u127 127),Z159,Z159⟩,⟨(R u21 Z1480 21),(R Z6755 u68 68),(R u21 Z1480 21),(R u21 Z1480 21)⟩,Z2647,Z5003⟩,⟨⟨Z478,(R Z6008 u68 68),Z478,Z478⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7106 u83 83),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3006,Z5184⟩,⟨⟨Z697,(R (R Z6238 u75 75) u82 82),Z697,Z697⟩,⟨Z2027,(R (R Z7349 u75 75) u89 89),Z2027,Z2027⟩,Z3397,Z5371⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z6448 u83 83),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u48 Z2255 48),(R Z7619 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3884,Z5555⟩⟩,⟨⟨⟨Z277,(R Z5831 u127 127),Z277,Z277⟩,⟨(R u32 Z1532 32),(R (R Z6797 u68 68) u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u54 Z2750 54),Z5062⟩,⟨⟨Z506,Z6064,Z506,Z506⟩,⟨(R Z1870 u68 68),(R (R Z7202 u82 82) u83 83),(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z3078,Z5230⟩,⟨⟨(R Z775 u75 75),(R Z6288 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7410 u82 82),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3589,(R Z5417 u127 127)⟩,⟨⟨(R u32 Z1219 32),Z6544,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2319,Z4775,Z5618⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5864,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1644 96),(R Z6852 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2836 u115 115) u117 117),Z5100⟩,⟨⟨Z590,(R Z6128 u89 89),Z590,Z590⟩,⟨(R u54 Z1927 54),(R Z7297 u75 75),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u54 Z3175 54),Z5266⟩,⟨⟨(R u3 Z942 3),Z6340,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z2145,(R (R Z7498 u82 82) u83 83),Z2145,Z2145⟩,Z3733,Z5459⟩,⟨⟨Z1333,Z6616,Z1333,Z1333⟩,(R u48 Z2360 48),Z4863,(R Z5679 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5745,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u32 Z1419 32),Z6708,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2473 112),(R Z4936 u127 127)⟩,⟨⟨Z379,(R (R Z5974 u68 68) u82 82),Z379,Z379⟩,⟨Z1753,Z7050,Z1753,Z1753⟩,Z2958,(R Z5147 u127 127)⟩,⟨⟨Z657,(R Z6192 u89 89),Z657,Z657⟩,⟨Z2004,(R (R Z7323 u75 75) u83 83),Z2004,Z2004⟩,(R u112 (R u96 Z3309 96) 112),Z5323⟩,⟨⟨Z1095,(R (R Z6405 u83 83) u89 89),Z1095,Z1095⟩,⟨Z2226,(R (R Z7584 u83 83) u89 89),Z2226,Z2226⟩,Z3864,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u21 Z1486 21),(R (R (R Z6766 u68 68) u75 75) u83 83),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5025⟩,⟨⟨Z489,(R Z6028 u68 68),Z489,Z489⟩,⟨Z1828,Z7130,Z1828,Z1828⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z5189 u127 127)⟩,⟨⟨(R Z723 u110 110),(R (R Z6252 u75 75) u89 89),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u48 Z2047 48),(R Z7358 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3437,(R Z5381 u127 127)⟩,⟨⟨(R u21 Z1161 21),(R Z6508 u89 89),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2269 112),(R Z7631 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z4736,Z5564⟩⟩,⟨⟨⟨Z288,(R Z5836 u127 127),Z288,Z288⟩,⟨(R u96 Z1559 96),(R (R Z6808 u68 68) u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z5066⟩,⟨⟨Z511,Z6092,Z511,Z511⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7219 u83 83),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z3105,Z5253⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6294 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u121 Z2115 121),(R Z7415 u83 83),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3616,Z5429⟩,⟨⟨(R u96 Z1242 96),Z6560,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2338,Z4804,Z5634⟩⟩,⟨⟨⟨(R u3 Z319 3),(R Z5868 u127 127),(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1650 96),(R Z6870 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u54 Z2841 54),Z5116⟩,⟨⟨(R Z617 u68 68),Z6138,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u54 Z1934 54),(R Z7304 u75 75),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R Z3210 u110 110) u118 118),Z5281⟩,⟨⟨Z989,(R (R Z6350 u82 82) u83 83),Z989,Z989⟩,⟨Z2162,(R (R Z7514 u82 82) u89 89),Z2162,Z2162⟩,Z3759,Z5474⟩,⟨⟨(R Z1359 u82 82),Z6632,(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u48 Z2402 48),(R Z4903 u127 127),Z5702⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z5749 u127 127),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1426 32),(R Z6724 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2482 112),Z4957⟩,⟨⟨(R u65 Z437 65),(R Z5990 u68 68),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1763 u97 97) u114 114),Z7072,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5158⟩,⟨⟨Z668,Z6208,Z668,Z668⟩,⟨Z2015,(R (R Z7328 u75 75) u83 83),Z2015,Z2015⟩,Z3335,Z5336⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),(R Z6414 u83 83),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R Z2238 u75 75),(R Z7590 u83 83),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3876,Z5529⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5807,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1515 u89 89),(R (R Z6776 u68 68) u75 75),(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z2674,Z5052⟩,⟨⟨Z496,(R Z6038 u75 75),Z496,Z496⟩,⟨Z1845,(R (R Z7177 u75 75) u89 89),Z1845,Z1845⟩,(R (R Z3050 u115 115) u127 127),Z5202⟩,⟨⟨Z739,(R Z6262 u75 75),Z739,Z739⟩,⟨(R u112 Z2061 112),(R Z7373 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3454,Z5408⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6524 u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2295,(R Z7706 u89 89),Z2295,Z2295⟩,Z4751,(R Z5583 u127 127)⟩⟩,⟨⟨⟨Z292,(R Z5849 u127 127),Z292,Z292⟩,⟨(R u32 Z1579 32),(R (R Z6812 u68 68) u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2796,Z5070⟩,⟨⟨Z522,(R Z6106 u75 75),Z522,Z522⟩,⟨Z1901,(R Z7240 u89 89),Z1901,Z1901⟩,Z3121,Z5258⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6310,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2122,Z7466,Z2122,Z2122⟩,Z3620,Z5439⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6572,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,(R Z2342 u110 110),Z4829,Z5658⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z5872 u127 127),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1654 96),(R Z6931 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2865,Z5123⟩,⟨⟨Z628,Z6148,Z628,Z628⟩,⟨Z1957,(R (R (R Z7309 u75 75) u82 82) u89 89),Z1957,Z1957⟩,Z3229,Z5290⟩,⟨⟨Z1005,(R (R Z6359 u82 82) u89 89),Z1005,Z1005⟩,⟨(R Z2184 u110 110),(R (R Z7519 u82 82) u89 89),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3763,Z5479⟩,⟨⟨Z1374,Z6648,Z1374,Z1374⟩,(R u48 Z2407 48),Z4910,(R Z5707 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5727,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z6670,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R u112 Z2432 112),Z4919⟩,⟨⟨Z353,(R Z5956 u68 68),Z353,Z353⟩,⟨Z1712,(R Z6961 u83 83),Z1712,Z1712⟩,(R u121 (R u113 Z2924 113) 121),Z5139⟩,⟨⟨Z647,Z6168,Z647,Z647⟩,⟨Z1977,(R (R Z7314 u75 75) u82 82),Z1977,Z1977⟩,Z3236,Z5301⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R Z6378 u82 82),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z2201,(R Z7539 u82 82),Z2201,Z2201⟩,Z3830,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5776,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u96 Z1452 96),(R (R Z6737 u68 68) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2628,Z4996⟩,⟨⟨Z471,(R Z6002 u68 68),Z471,Z471⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7087 u82 82),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z2998 u114 114),Z5173⟩,⟨⟨Z680,Z6230,Z680,Z680⟩,⟨Z2022,(R (R Z7345 u75 75) u89 89),Z2022,Z2022⟩,Z3393,Z5360⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z6436 u83 83),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2249 48),(R Z7602 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3881,(R Z5541 u127 127)⟩⟩,⟨⟨⟨Z267,Z5814,Z267,Z267⟩,⟨(R u32 Z1522 32),(R (R (R Z6793 u68 68) u82 82) u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R Z2679 u115 115),Z5059⟩,⟨⟨Z502,(R Z6048 u82 82),Z502,Z502⟩,⟨Z1856,(R Z7186 u75 75),Z1856,Z1856⟩,Z3068,(R Z5221 u127 127)⟩,⟨⟨Z765,(R Z6280 u75 75),Z765,Z765⟩,⟨Z2084,(R Z7396 u75 75),Z2084,Z2084⟩,Z3515,(R Z5414 u127 127)⟩,⟨⟨(R u32 Z1210 32),Z6536,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2314,Z4769,Z5601⟩⟩,⟨⟨⟨Z298,Z5860,Z298,Z298⟩,⟨(R u32 Z1636 32),(R (R Z6831 u68 68) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2823,Z5083⟩,⟨⟨Z567,(R Z6116 u82 82),Z567,Z567⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7293 u75 75) u82 82),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u54 Z3163 54),Z5263⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6324,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z2138,(R (R Z7494 u82 82) u83 83),Z2138,Z2138⟩,Z3708,Z5451⟩,⟨⟨Z1317,Z6598,Z1317,Z1317⟩,(R u48 Z2351 48),(R Z4858 u127 127),(R Z5671 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5738,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1411 u75 75) u83 83),Z6698,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,(R u48 Z2466 48),Z4927⟩,⟨⟨Z375,(R (R Z5966 u68 68) u75 75),Z375,Z375⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6969 u83 83),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u121 (R u113 Z2936 113) 121),Z5144⟩,⟨⟨Z652,(R Z6178 u82 82),Z652,Z652⟩,⟨Z1991,(R (R Z7319 u75 75) u82 82),Z1991,Z1991⟩,(R u48 (R u32 Z3283 32) 48),(R Z5306 u127 127)⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z6396 u82 82),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2214,(R Z7551 u82 82),Z2214,Z2214⟩,Z3860,(R Z5502 u127 127)⟩⟩,⟨⟨⟨Z160,(R Z5787 u127 127),Z160,Z160⟩,⟨(R u21 Z1483 21),(R Z6757 u68 68),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2648,Z5007⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z6016 u68 68),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1818,(R Z7121 u89 89),Z1818,Z1818⟩,Z3009,Z5185⟩,⟨⟨Z702,(R (R Z6242 u75 75) u83 83),Z702,Z702⟩,⟨(R u48 Z2032 48),(R (R Z7350 u75 75) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3399,(R Z5372 u127 127)⟩,⟨⟨Z1148,(R Z6494 u89 89),Z1148,Z1148⟩,⟨(R u48 Z2259 48),(R Z7622 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3885,Z5561⟩⟩,⟨⟨⟨Z281,Z5832,Z281,Z281⟩,⟨(R u32 Z1533 32),(R (R Z6799 u68 68) u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u54 Z2754 54),Z5063⟩,⟨⟨Z507,Z6080,Z507,Z507⟩,⟨Z1871,(R (R Z7216 u83 83) u89 89),Z1871,Z1871⟩,Z3101,Z5236⟩,⟨⟨Z777,(R Z6290 u75 75),Z777,Z777⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7412 u83 83) u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3596,Z5422⟩,⟨⟨(R u32 Z1221 32),Z6548,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2320,Z4779,Z5621⟩⟩,⟨⟨⟨Z308,(R Z5865 u127 127),Z308,Z308⟩,⟨(R u96 Z1646 96),(R Z6854 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2838 u115 115) u127 127),(R Z5101 u127 127)⟩,⟨⟨Z591,Z6130,Z591,Z591⟩,⟨(R u54 Z1930 54),(R Z7298 u75 75),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u54 Z3176 54),(R Z5267 u127 127)⟩,⟨⟨(R u3 Z944 3),Z6346,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z2146,(R (R Z7499 u82 82) u83 83),Z2146,Z2146⟩,Z3735,Z5462⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z6620,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u48 Z2361 48),Z4879,(R Z5692 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z5746 u127 127),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1420 32),Z6710,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2474 112),Z4940⟩,⟨⟨Z403,(R (R Z5976 u68 68) u82 82),Z403,Z403⟩,⟨(R (R Z1759 u97 97) u114 114),Z7051,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2959,Z5148⟩,⟨⟨Z665,Z6194,Z665,Z665⟩,⟨Z2009,(R (R Z7324 u75 75) u83 83),Z2009,Z2009⟩,(R u112 (R u96 Z3310 96) 112),Z5324⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),(R (R Z6408 u83 83) u89 89),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z2232,(R (R Z7586 u83 83) u89 89),Z2232,Z2232⟩,Z3873,Z5506⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5796,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1489,(R (R (R Z6768 u68 68) u75 75) u89 89),Z1489,Z1489⟩,Z2671,Z5027⟩,⟨⟨Z491,Z6030,Z491,Z491⟩,⟨Z1834,Z7136,Z1834,Z1834⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z5192 u127 127)⟩,⟨⟨Z735,(R Z6254 u75 75),Z735,Z735⟩,⟨(R u48 Z2048 48),(R Z7361 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3439,Z5388⟩,⟨⟨(R u21 Z1163 21),(R Z6512 u89 89),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2273 112),(R Z7632 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z4741,(R Z5565 u127 127)⟩⟩,⟨⟨⟨Z289,(R Z5837 u127 127),Z289,Z289⟩,⟨(R u32 Z1574 32),(R (R Z6809 u68 68) u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z5067⟩,⟨⟨(R u3 Z517 3),Z6096,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7220 u83 83),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z3108,Z5254⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6296 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2116,(R Z7416 u83 83),Z2116,Z2116⟩,Z3617,(R Z5430 u127 127)⟩,⟨⟨(R u96 Z1245 96),Z6564,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2339,Z4808,Z5647⟩⟩,⟨⟨⟨Z320,Z5869,Z320,Z320⟩,⟨(R u96 Z1651 96),(R Z6887 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u54 Z2843 54),Z5118⟩,⟨⟨Z618,Z6140,Z618,Z618⟩,⟨Z1937,(R Z7305 u75 75),Z1937,Z1937⟩,Z3222,Z5283⟩,⟨⟨Z992,(R (R Z6351 u82 82) u83 83),Z992,Z992⟩,⟨Z2171,(R (R Z7515 u82 82) u89 89),Z2171,Z2171⟩,Z3760,Z5475⟩,⟨⟨Z1360,Z6640,Z1360,Z1360⟩,(R u48 Z2403 48),Z4904,(R Z5704 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5750,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1430 32),(R Z6727 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2483 112),Z4964⟩,⟨⟨(R u65 Z441 65),(R Z5992 u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1765,Z7079,Z1765,Z1765⟩,Z2984,Z5160⟩,⟨⟨Z669,Z6212,Z669,Z669⟩,⟨Z2016,(R (R Z7329 u75 75) u83 83),Z2016,Z2016⟩,Z3337,Z5337⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),(R Z6416 u83 83),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R Z2239 u75 75),(R Z7593 u83 83),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3877,(R Z5531 u127 127)⟩⟩,⟨⟨⟨Z247,Z5809,Z247,Z247⟩,⟨(R Z1516 u85 85),(R (R Z6777 u68 68) u75 75),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R (R Z2675 u114 114) u115 115),(R Z5053 u127 127)⟩,⟨⟨Z497,(R Z6040 u75 75),Z497,Z497⟩,⟨Z1846,(R Z7179 u75 75),Z1846,Z1846⟩,Z3052,Z5203⟩,⟨⟨Z740,(R Z6264 u75 75),Z740,Z740⟩,⟨(R u112 Z2064 112),(R Z7375 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3455,Z5409⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6528 u89 89),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2300,(R Z7712 u89 89),Z2300,Z2300⟩,Z4757,Z5584⟩⟩,⟨⟨⟨Z293,(R Z5852 u127 127),Z293,Z293⟩,⟨(R u32 Z1581 32),(R (R Z6814 u68 68) u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2797,Z5071⟩,⟨⟨(R u3 Z529 3),(R Z6108 u75 75),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1906,Z7262,Z1906,Z1906⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5259⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6314,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u121 Z2125 121),Z7467,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3656,Z5440⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6574,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,(R Z2343 u110 110),(R Z4848 u127 127),Z5661⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5895,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1655 96),Z6939,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2887 u118 118),Z5125⟩,⟨⟨Z634,Z6156,Z634,Z634⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z7310 u75 75) u82 82),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3232,(R Z5291 u127 127)⟩,⟨⟨Z1009,(R (R Z6360 u82 82) u89 89),Z1009,Z1009⟩,⟨(R Z2185 u110 110),(R Z7524 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3764,(R Z5480 u127 127)⟩,⟨⟨Z1375,Z6650,Z1375,Z1375⟩,(R u48 Z2409 48),Z4911,Z5712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1408 u83 83) u89 89),Z6672,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2457 48),(R Z4920 u127 127)⟩,⟨⟨Z354,(R Z5958 u68 68),Z354,Z354⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6962 u83 83),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,(R u121 (R u113 Z2927 113) 121),Z5140⟩,⟨⟨Z648,(R Z6170 u75 75),Z648,Z648⟩,⟨Z1978,(R (R Z7316 u75 75) u82 82),Z1978,Z1978⟩,Z3264,Z5303⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R Z6380 u82 82),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z2203,(R Z7540 u82 82),Z2203,Z2203⟩,Z3831,Z5499⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5779,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u96 Z1457 96),(R (R Z6748 u68 68) u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2645,Z5000⟩,⟨⟨Z472,(R Z6004 u68 68),Z472,Z472⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7096 u83 83) u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2999,(R Z5177 u127 127)⟩,⟨⟨Z694,Z6232,Z694,Z694⟩,⟨Z2024,(R (R Z7346 u75 75) u89 89),Z2024,Z2024⟩,Z3394,(R Z5362 u127 127)⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6440 u83 83),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2253 48),(R Z7610 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3882,Z5547⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z5816 u127 127),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1523 32),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u54 Z2748 54),Z5060⟩,⟨⟨Z503,(R Z6058 u89 89),Z503,Z503⟩,⟨(R Z1866 u68 68),(R Z7187 u75 75),(R Z1866 u68 68),(R Z1866 u68 68)⟩,Z3075,Z5224⟩,⟨⟨(R Z773 u75 75),(R Z6282 u75 75),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z7398 u82 82) u83 83),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3536,Z5415⟩,⟨⟨(R u32 Z1215 32),Z6540,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2315,Z4773,Z5602⟩⟩,⟨⟨⟨Z299,(R Z5862 u127 127),Z299,Z299⟩,⟨(R u32 Z1642 32),(R Z6844 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R (R Z2834 u115 115) u117 117) u127 127),Z5093⟩,⟨⟨Z581,(R Z6120 u83 83),Z581,Z581⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7294 u75 75) u83 83),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u54 Z3166 54),Z5264⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6336,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z2140,(R (R Z7495 u82 82) u83 83),Z2140,Z2140⟩,Z3710,(R Z5453 u127 127)⟩,⟨⟨Z1321,Z6600,Z1321,Z1321⟩,(R u48 Z2352 48),Z4861,Z5673⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5743,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z6700,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,(R u48 Z2467 48),Z4932⟩,⟨⟨Z377,(R Z5970 u68 68),Z377,Z377⟩,⟨Z1749,Z7021,Z1749,Z1749⟩,(R u121 (R Z2942 u89 89) 121),Z5145⟩,⟨⟨Z653,(R Z6180 u82 82),Z653,Z653⟩,⟨Z1993,(R (R (R Z7321 u75 75) u83 83) u89 89),Z1993,Z1993⟩,(R u48 (R u32 Z3284 32) 48),(R Z5309 u127 127)⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z6398 u82 82),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2217,(R (R Z7579 u83 83) u89 89),Z2217,Z2217⟩,Z3861,Z5503⟩⟩,⟨⟨⟨Z161,(R Z5788 u127 127),Z161,Z161⟩,⟨(R u21 Z1484 21),(R (R Z6764 u68 68) u75 75),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5014⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z6020 u68 68),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1821,(R Z7125 u89 89),Z1821,Z1821⟩,Z3018,(R Z5186 u127 127)⟩,⟨⟨(R Z720 u110 110),(R (R Z6244 u75 75) u83 83),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u48 Z2038 48),(R (R Z7351 u75 75) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3433,Z5376⟩,⟨⟨(R u21 Z1152 21),(R Z6500 u89 89),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2260 48),(R Z7627 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3886,Z5562⟩⟩,⟨⟨⟨Z282,Z5833,Z282,Z282⟩,⟨(R u32 Z1534 32),(R (R Z6800 u68 68) u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z5064⟩,⟨⟨Z508,Z6088,Z508,Z508⟩,⟨Z1873,(R Z7217 u83 83),Z1873,Z1873⟩,Z3103,Z5242⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6292 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2110,(R Z7413 u83 83),Z2110,Z2110⟩,Z3614,Z5423⟩,⟨⟨(R u96 Z1235 96),Z6556,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2332,(R Z4783 u127 127),Z5623⟩⟩,⟨⟨⟨Z309,Z5866,Z309,Z309⟩,⟨(R u96 Z1647 96),(R Z6855 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R (R Z2839 u115 115) u117 117) u127 127),Z5104⟩,⟨⟨(R Z614 u75 75),Z6132,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1931,(R Z7299 u75 75),Z1931,Z1931⟩,Z3181,Z5272⟩,⟨⟨(R u3 Z953 3),Z6348,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z2156,(R (R Z7500 u82 82) u83 83),Z2156,Z2156⟩,Z3741,(R Z5463 u127 127)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6624,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2362 48),(R Z4888 u127 127),Z5696⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5747,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1424 32),Z6712,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2475 112),Z4946⟩,⟨⟨(R Z404 u68 68),(R (R Z5978 u68 68) u83 83),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z7055 u75 75) u83 83),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z2962,Z5152⟩,⟨⟨Z666,Z6196,Z666,Z666⟩,⟨Z2010,(R (R Z7325 u75 75) u83 83),Z2010,Z2010⟩,Z3331,Z5325⟩,⟨⟨(R u21 Z1101 21),(R Z6409 u83 83),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2236,(R (R Z7587 u83 83) u89 89),Z2236,Z2236⟩,Z3874,(R Z5507 u127 127)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5798,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6770 u68 68) u75 75),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2672,Z5045⟩,⟨⟨Z492,Z6032,Z492,Z492⟩,⟨Z1840,(R (R Z7174 u75 75) u82 82),Z1840,Z1840⟩,Z3035,Z5196⟩,⟨⟨Z736,(R Z6258 u75 75),Z736,Z736⟩,⟨(R u48 Z2050 48),(R Z7362 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3451,Z5404⟩,⟨⟨(R u21 Z1164 21),(R Z6520 u89 89),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2274 112),(R Z7702 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z4742,Z5581⟩⟩,⟨⟨⟨Z290,(R Z5846 u127 127),Z290,Z290⟩,⟨(R u32 Z1575 32),(R (R Z6810 u68 68) u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2787,Z5068⟩,⟨⟨Z518,Z6098,Z518,Z518⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7225 u83 83),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z3109,Z5256⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6306 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u121 Z2119 121),Z7458,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3618,Z5434⟩,⟨⟨Z1255,Z6566,Z1255,Z1255⟩,Z2340,Z4811,(R Z5649 u127 127)⟩⟩,⟨⟨⟨Z335,(R Z5870 u127 127),Z335,Z335⟩,⟨(R u96 Z1652 96),(R (R Z6919 u75 75) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u54 Z2844 54),Z5120⟩,⟨⟨Z621,Z6142,Z621,Z621⟩,⟨(R u54 Z1943 54),(R Z7306 u75 75),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3225,Z5287⟩,⟨⟨Z993,(R (R Z6352 u82 82) u83 83),Z993,Z993⟩,⟨Z2182,(R (R Z7516 u82 82) u89 89),Z2182,Z2182⟩,Z3761,Z5476⟩,⟨⟨Z1369,Z6642,Z1369,Z1369⟩,(R u48 Z2404 48),Z4906,Z5705⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z5751 u127 127),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1431 32),(R (R Z6732 u68 68) u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2484 112),(R Z4965 u127 127)⟩,⟨⟨(R u65 Z450 65),(R Z5996 u68 68),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u3 Z1774 3),Z7080,(R u3 Z1774 3),(R u3 Z1774 3)⟩,Z2985,Z5161⟩,⟨⟨Z671,Z6222,Z671,Z671⟩,⟨Z2017,(R (R Z7330 u75 75) u83 83),Z2017,Z2017⟩,Z3339,Z5353⟩,⟨⟨(R u54 Z1114 54),(R Z6420 u83 83),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z2241 u75 75),(R Z7598 u83 83),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3878,Z5534⟩⟩,⟨⟨⟨Z261,Z5811,Z261,Z261⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6778 u68 68) u75 75),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R (R Z2676 u114 114) u115 115),(R Z5056 u127 127)⟩,⟨⟨Z498,Z6042,Z498,Z498⟩,⟨Z1847,(R Z7180 u75 75),Z1847,Z1847⟩,Z3054,Z5211⟩,⟨⟨Z741,(R Z6266 u75 75),Z741,Z741⟩,⟨(R u112 Z2067 112),(R Z7376 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3456,Z5410⟩,⟨⟨(R Z1198 u85 85),(R Z6530 u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2306,Z7774,Z2306,Z2306⟩,Z4758,(R Z5585 u127 127)⟩⟩,⟨⟨⟨Z294,Z5853,Z294,Z294⟩,⟨(R u32 Z1582 32),(R (R Z6815 u68 68) u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2807,(R Z5072 u127 127)⟩,⟨⟨(R u3 Z530 3),Z6110,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7269,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5260⟩,⟨⟨Z894,Z6318,Z894,Z894⟩,⟨(R u121 Z2128 121),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3660,(R Z5442 u127 127)⟩,⟨⟨Z1307,Z6576,Z1307,Z1307⟩,(R Z2344 u110 110),Z4850,(R Z5662 u127 127)⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5946,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1656 96),(R Z6952 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2890 u118 118),Z5132⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z6160,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R Z1972 u110 110),(R (R Z7311 u75 75) u82 82),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3233,Z5293⟩,⟨⟨Z1014,(R Z6361 u82 82),Z1014,Z1014⟩,⟨(R Z2188 u110 110),(R Z7531 u82 82),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3826,Z5484⟩,⟨⟨Z1376,Z6652,Z1376,Z1376⟩,(R u48 Z2411 48),Z4912,Z5718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R Z5731 u127 127),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R Z1409 u75 75) u89 89),Z6692,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u48 Z2458 48),Z4921⟩,⟨⟨Z356,(R Z5962 u68 68),Z356,Z356⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6964 u83 83),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u121 (R u113 Z2930 113) 121),Z5141⟩,⟨⟨Z650,Z6174,Z650,Z650⟩,⟨Z1980,(R (R Z7317 u75 75) u82 82),Z1980,Z1980⟩,(R u48 (R u32 Z3274 32) 48),Z5304⟩,⟨⟨(R u21 Z1044 21),(R Z6388 u82 82),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2204,(R Z7542 u82 82),Z2204,Z2204⟩,Z3832,Z5500⟩⟩,⟨⟨⟨Z158,Z5784,Z158,Z158⟩,⟨Z1466,(R (R Z6751 u68 68) u83 83),Z1466,Z1466⟩,Z2646,(R Z5001 u127 127)⟩,⟨⟨Z475,(R Z6006 u68 68),Z475,Z475⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7105 u83 83),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3005,Z5183⟩,⟨⟨Z695,(R Z6234 u75 75),Z695,Z695⟩,⟨Z2025,(R (R Z7347 u75 75) u89 89),Z2025,Z2025⟩,Z3395,Z5368⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z6444 u83 83),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2254 48),(R Z7612 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3883,Z5548⟩⟩,⟨⟨⟨Z276,Z5830,Z276,Z276⟩,⟨(R u32 Z1531 32),(R (R Z6796 u68 68) u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u54 Z2749 54),Z5061⟩,⟨⟨Z504,Z6062,Z504,Z504⟩,⟨(R Z1869 u68 68),(R Z7189 u83 83),(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z3077,Z5227⟩,⟨⟨Z774,(R Z6284 u75 75),Z774,Z774⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7409 u82 82),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3569,(R Z5416 u127 127)⟩,⟨⟨(R u32 Z1218 32),Z6542,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2318,Z4774,Z5603⟩⟩,⟨⟨⟨Z300,Z5863,Z300,Z300⟩,⟨(R u96 Z1643 96),(R Z6848 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R Z2835 u115 115) u117 117) u127 127),Z5098⟩,⟨⟨Z588,(R Z6126 u89 89),Z588,Z588⟩,⟨Z1924,(R (R Z7296 u75 75) u89 89),Z1924,Z1924⟩,(R u54 Z3167 54),Z5265⟩,⟨⟨Z941,Z6338,Z941,Z941⟩,⟨Z2144,(R (R Z7497 u82 82) u83 83),Z2144,Z2144⟩,Z3722,Z5455⟩,⟨⟨Z1327,Z6604,Z1327,Z1327⟩,(R u48 Z2359 48),Z4862,Z5674⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5744,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1414 32),Z6704,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2471 48),Z4935⟩,⟨⟨Z378,(R (R Z5973 u68 68) u82 82),Z378,Z378⟩,⟨Z1751,(R Z7042 u89 89),Z1751,Z1751⟩,Z2946,Z5146⟩,⟨⟨Z656,(R Z6190 u89 89),Z656,Z656⟩,⟨Z2002,(R (R Z7322 u75 75) u83 83),Z2002,Z2002⟩,(R u112 (R u96 Z3306 96) 112),(R Z5312 u127 127)⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z6400 u82 82),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2223,(R (R Z7581 u83 83) u89 89),Z2223,Z2223⟩,Z3863,Z5504⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5792,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1485,(R (R (R Z6765 u68 68) u75 75) u82 82),Z1485,Z1485⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5016⟩,⟨⟨Z488,(R Z6026 u68 68),Z488,Z488⟩,⟨Z1822,(R Z7127 u89 89),Z1822,Z1822⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5188⟩,⟨⟨(R Z721 u110 110),(R (R Z6250 u75 75) u89 89),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u48 Z2039 48),(R Z7355 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3434,Z5377⟩,⟨⟨(R u21 Z1160 21),(R Z6506 u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2261 48),(R Z7628 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z4733,Z5563⟩⟩,⟨⟨⟨Z283,(R Z5834 u127 127),Z283,Z283⟩,⟨(R u32 Z1535 32),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z5065⟩,⟨⟨Z509,Z6090,Z509,Z509⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7218 u83 83),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z3104,Z5247⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6293 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2113,(R Z7414 u83 83),Z2113,Z2113⟩,Z3615,Z5427⟩,⟨⟨(R u96 Z1236 96),Z6558,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2335,Z4802,Z5625⟩⟩,⟨⟨⟨Z310,(R Z5867 u127 127),Z310,Z310⟩,⟨(R u96 Z1649 96),(R Z6862 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2840,Z5110⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z6136,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u54 Z1932 54),(R Z7303 u75 75),(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R (R Z3208 u110 110) u118 118),Z5278⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R (R Z6349 u82 82) u83 83),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z2159,(R (R Z7513 u82 82) u89 89),Z2159,Z2159⟩,Z3758,Z5473⟩,⟨⟨(R Z1356 u89 89),Z6628,(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u48 Z2364 48),(R Z4900 u127 127),Z5700⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5748,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1425 32),(R (R Z6718 u68 68) u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2476 112),Z4950⟩,⟨⟨(R Z405 u68 68),(R (R Z5986 u68 68) u89 89),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z7057 u75 75) u89 89),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z2965,(R Z5156 u127 127)⟩,⟨⟨Z667,Z6206,Z667,Z667⟩,⟨Z2014,(R (R Z7326 u75 75) u83 83),Z2014,Z2014⟩,Z3333,Z5330⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),(R Z6412 u83 83),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R Z2237 u75 75),(R Z7588 u83 83),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3875,(R Z5508 u127 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6775 u68 68) u75 75),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2673,(R Z5050 u127 127)⟩,⟨⟨Z495,Z6034,Z495,Z495⟩,⟨Z1844,(R (R Z7175 u75 75) u83 83),Z1844,Z1844⟩,(R u121 Z3041 121),Z5197⟩,⟨⟨Z737,(R Z6260 u75 75),Z737,Z737⟩,⟨(R u112 Z2058 112),(R Z7369 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3452,Z5405⟩,⟨⟨Z1173,(R Z6522 u89 89),Z1173,Z1173⟩,⟨(R u112 Z2279 112),(R Z7705 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z4750 u127 127),Z5582⟩⟩,⟨⟨⟨Z291,Z5847,Z291,Z291⟩,⟨(R u32 Z1576 32),(R (R Z6811 u68 68) u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2795,Z5069⟩,⟨⟨Z519,Z6100,Z519,Z519⟩,⟨Z1899,(R Z7226 u83 83),Z1899,Z1899⟩,Z3115,(R Z5257 u127 127)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6308 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u121 Z2121 121),Z7465,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3619,Z5436⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6568,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2341,(R Z4812 u127 127),(R Z5652 u127 127)⟩⟩,⟨⟨⟨Z346,(R Z5871 u127 127),Z346,Z346⟩,⟨(R u96 Z1653 96),(R Z6928 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u54 Z2853 54),Z5122⟩,⟨⟨Z622,Z6144,Z622,Z622⟩,⟨Z1954,(R (R (R Z7307 u75 75) u82 82) u83 83),Z1954,Z1954⟩,Z3228,Z5288⟩,⟨⟨Z999,(R (R Z6357 u82 82) u89 89),Z999,Z999⟩,⟨(R Z2183 u110 110),(R (R Z7518 u82 82) u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3762,Z5478⟩,⟨⟨Z1370,Z6644,Z1370,Z1370⟩,(R u48 Z2405 48),Z4909,(R Z5706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z5752 u127 127),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1432 32),(R (R Z6734 u68 68) u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2485 112),Z4980⟩,⟨⟨(R (R Z455 u75 75) u89 89),(R Z5998 u68 68),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z7084 u82 82) u89 89),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,Z2988,Z5163⟩,⟨⟨Z676,Z6224,Z676,Z676⟩,⟨Z2019,(R (R Z7331 u75 75) u83 83),Z2019,Z2019⟩,Z3341,Z5357⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6426 u83 83),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2243 48),(R Z7599 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3879,Z5537⟩⟩,⟨⟨⟨Z262,Z5812,Z262,Z262⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z6780 u68 68) u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R (R Z2677 u114 114) u115 115),Z5057⟩,⟨⟨Z500,Z6044,Z500,Z500⟩,⟨Z1850,(R Z7184 u75 75),Z1850,Z1850⟩,Z3060,Z5213⟩,⟨⟨Z742,(R Z6268 u75 75),Z742,Z742⟩,⟨(R u112 Z2073 112),(R Z7384 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3458,(R Z5411 u127 127)⟩,⟨⟨(R u32 Z1206 32),(R Z6532 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2312,Z4763,(R Z5586 u127 127)⟩⟩,⟨⟨⟨Z295,Z5857,Z295,Z295⟩,⟨(R u32 Z1628 32),(R (R Z6816 u68 68) u83 83),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5077⟩,⟨⟨Z531,Z6112,Z531,Z531⟩,⟨(R Z1919 u97 97),Z7270,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R (R Z3155 u117 117) u127 127),Z5261⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z6320,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R Z2131 u97 97),(R (R Z7491 u82 82) u83 83),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3680,Z5445⟩,⟨⟨Z1315,Z6580,Z1315,Z1315⟩,(R Z2345 u110 110),Z4852,Z5668⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5950,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1657 96),(R Z6955 u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2892 u118 118),(R Z5137 u127 127)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z6164,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7312 u75 75) u82 82),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3234,Z5298⟩,⟨⟨Z1015,(R Z6363 u82 82),Z1015,Z1015⟩,⟨Z2189,(R Z7535 u82 82),Z2189,Z2189⟩,Z3827,(R Z5487 u127 127)⟩,⟨⟨Z1378,Z6664,Z1378,Z1378⟩,(R u112 Z2428 112),Z4915,Z5721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17632 ok17632)
