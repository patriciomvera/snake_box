import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s17578 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 108862456250394) (lf 90117) (lf 90117)) (node (lf 11953868501719538221060) (lf 137447141425188) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9445818464107210014928) (lf 711647910458277904)) (node (node (lf 82209907429036952849072136) (lf 1157559260491448428) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 114912858267791) (lf 114852675792889672658419804) (lf 138550948364355)) (node (node (lf 12215238824) (lf 1098955282677383180) (lf 12215238824) (lf 12215238824)) (lf 14564384969) (lf 3277083) (lf 1116994972639232028)) (node (node (lf 8120639513) (lf 130849265975318) (lf 8120639513) (lf 8120639513)) (lf 2105567) (lf 3424599) (lf 8855392028460266979400))) (node (node (node (lf 9740205152083120300036) (lf 141302814277668) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 14362935495) (lf 135247849734194) (lf 14362935495) (lf 14362935495)) (lf 136905641074869) (lf 1116976278525206552)) (node (node (lf 10330573028833030774806) (lf 639585917232857096) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 14027448525) (lf 9445881521099733975230) (lf 1080981565829988419)) (node (node (lf 7315234853) (lf 78068681195534) (lf 7315234853) (lf 7315234853)) (lf 16846151899) (lf 3162411) (lf 981886983952089118)) (node (node (lf 8389107757) (lf 130849266352150) (lf 8389107757) (lf 8389107757)) (lf 1621361844068098120) (lf 3195235) (lf 141296371384328))) (node (node (node (lf 24740152582149) (lf 141303753916466) (lf 24740152582149) (lf 24740152582149)) (node (lf 128107668906181) (lf 8781695121958818873412) (lf 128107668906181) (lf 128107668906181)) (lf 136905775308983) (lf 918821190502998046)) (node (node (lf 10478164998020239958042) (lf 9076680864566774104072) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 64327135158341) (lf 3252619) (lf 7895918111459421437968)) (node (node (lf 1071961176731410574) (lf 1107963581577854990) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14832804045) (lf 3408193) (lf 9150548925446248644652)) (node (node (lf 12819292319) (lf 137447141163034) (lf 12819292319) (lf 12819292319)) (lf 68726792233005) (lf 3482023) (lf 88520081948684))) (node (node (node (lf 43433863553039) (lf 1157562556476244038) (lf 43433863553039) (lf 43433863553039)) (node (lf 15906513101) (lf 1099005860212703314) (lf 15906513101) (lf 15906513101)) (lf 9445854497302812229816) (lf 981879282807103532)) (node (node (lf 999903581619609742) (lf 76969169567756) (lf 999903581619609742) (lf 999903581619609742)) (lf 135804250415303) (lf 3211535) (lf 1144016570135068696)) (node (node (lf 20535738419) (lf 1071934784022396942) (lf 20535738419) (lf 20535738419)) (lf 14967070927) (lf 3408201) (lf 1135020368278290510)) (node (node (lf 2105535) (lf 1126035154961088538) (lf 2105535) (lf 2105535)) (lf 69826438094895) (lf 3342715) (lf 1107974028549603342)))) (node (node (node (node (lf 872488965) (lf 129753177489434) (lf 872488965) (lf 872488965)) (node (lf 13691846853) (lf 1062957271447273522) (lf 13691846853) (lf 13691846853)) (lf 2023669) (lf 810727102260609040)) (node (node (lf 7674638256168252850316) (lf 1157562559026380908) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040845519) (lf 9445872513900345131228) (lf 1080976068271767619)) (node (node (lf 1384489) (lf 882782498282045452) (lf 1384489) (lf 1384489)) (lf 16711885013) (lf 3440925) (lf 837761900271173662)) (node (node (lf 12416622761) (lf 107756703334422) (lf 12416622761) (lf 12416622761)) (lf 1810593) (lf 3440987) (lf 9372026965513663807564))) (node (node (node (lf 109962438246537) (lf 141303619682340) (lf 109962438246537) (lf 109962438246537)) (node (lf 40136939708425) (lf 891820483862380612) (lf 40136939708425) (lf 40136939708425)) (lf 69827109511255) (lf 819740898585133084)) (node (node (lf 972878685320454280) (lf 882780298318921736) (lf 972878685320454280) (lf 972878685320454280)) (lf 14027432137) (lf 1056893) (lf 1144034160575987779)) (node (node (lf 130304812884109) (lf 78068681228302) (lf 130304812884109) (lf 130304812884109)) (lf 6241869901) (lf 3309867) (lf 1144016570537721886)) (node (node (lf 16980091067) (lf 3355738138) (lf 16980091067) (lf 16980091067)) (lf 136905372803273) (lf 3342691) (lf 1157559253780561928))) (node (node (node (lf 42334217805837) (lf 107762944720964) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560262142083443769480) (lf 9224471022924181962820) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140204310192311) (lf 1080950779504255006)) (node (node (lf 990895282853224588) (lf 1107960283043348488) (lf 990895282853224588) (lf 990895282853224588)) (lf 14832804037) (lf 3318163) (lf 954865385248292880)) (node (node (lf 7583703057) (lf 1044913185855258638) (lf 7583703057) (lf 7583703057)) (lf 16980353181) (lf 3522881) (lf 981886985025830958)) (node (node (lf 17114325151) (lf 1126007667169984538) (lf 17114325151) (lf 17114325151)) (lf 139104396091597) (lf 3252619) (lf 1107974028415385612))) (node (node (node (lf 9961593105864873598986) (lf 141303216980050) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 13758931085) (lf 1099008059235991634) (lf 13758931085) (lf 13758931085)) (lf 69827377979483) (lf 1144008871808360492)) (node (node (lf 270361) (lf 891789696731136012) (lf 270361) (lf 270361)) (lf 135254830153943) (lf 3440913) (lf 837761900136955932)) (node (node (lf 33538661834789) (lf 3355656214) (lf 33538661834789) (lf 33538661834789)) (lf 14967038111) (lf 3359055) (lf 1135024766324801622)) (node (node (lf 1515681) (lf 130849266090020) (lf 1515681) (lf 1515681)) (lf 140203907735727) (lf 3441021) (lf 10804822038)))) (node (node (node (node (lf 4630618117) (lf 134151224066074) (lf 4630618117) (lf 4630618117)) (node (lf 47834058006599) (lf 108857154650162) (lf 47834058006599) (lf 47834058006599)) (lf 68727597867093) (lf 963849490866397200)) (node (node (lf 116560313417880) (lf 1157562559160598638) (lf 116560313417880) (lf 116560313417880)) (lf 8781650092566125265038) (lf 2089087) (lf 981897974504865859)) (node (node (lf 15637749897) (lf 1044912086343893004) (lf 15637749897) (lf 15637749897)) (lf 1794139) (lf 3359007) (lf 837765198806106142)) (node (node (lf 137451705696443) (lf 891820483057057814) (lf 137451705696443) (lf 137451705696443)) (lf 2105553) (lf 3375457) (lf 9150666041026793046100))) (node (node (node (lf 1812045835) (lf 141304022384676) (lf 1812045835) (lf 1812045835)) (node (lf 114912455614661) (lf 9076689904751377694788) (lf 114912455614661) (lf 114912455614661)) (lf 1684415537923154006) (lf 1080949679992627228)) (node (node (lf 50029859659787) (lf 891787497708077064) (lf 50029859659787) (lf 50029859659787)) (lf 14027399313) (lf 2105597) (lf 1144050653250650179)) (node (node (lf 1062952877965025420) (lf 1062927584632979470) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 8389369941) (lf 3162419) (lf 7527082324569524437036)) (node (node (lf 16980091053) (lf 129749620129818) (lf 16980091053) (lf 16980091053)) (lf 136355549880520) (lf 3342701) (lf 725157614727577612))) (node (node (node (lf 94568470151309) (lf 1157559257807093828) (lf 94568470151309) (lf 94568470151309)) (node (lf 14631420108) (lf 1071965570347974726) (lf 14631420108) (lf 14631420108)) (lf 66528440393817) (lf 774711499381112872)) (node (node (lf 34636696870927) (lf 639588116256112652) (lf 34636696870927) (lf 34636696870927)) (lf 65426781003847) (lf 3449251) (lf 1144016569598197776)) (node (node (lf 16174686383) (lf 1107963581577969678) (lf 16174686383) (lf 16174686383)) (lf 6376087631) (lf 3260741) (lf 1144016571611463726)) (node (node (lf 499769) (lf 1126008766681628698) (lf 499769) (lf 499769)) (lf 138554573168844) (lf 3449251) (lf 882794047180668942))) (node (node (node (lf 113260302041231) (lf 137449758998610) (lf 113260302041231) (lf 113260302041231)) (node (lf 8707854109071898083468) (lf 1108016358136594514) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980599003) (lf 981880382318731310)) (node (node (lf 1319065) (lf 76971317166092) (lf 1319065) (lf 1319065)) (lf 5973401673) (lf 3211543) (lf 837769596718465052)) (node (node (lf 65424767508503) (lf 130849265893398) (lf 65424767508503) (lf 65424767508503)) (lf 778321) (lf 3227987) (lf 1144034164602814554)) (node (node (lf 9445588753034933305504) (lf 1126007667169984548) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139654084812974) (lf 3359103) (lf 141302814277654)))) (node (node (node (node (lf 22541666230281) (lf 17247387684) (lf 22541666230281) (lf 22541666230281)) (node (lf 1468220762757849154) (lf 1126008766681628722) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 16980549845) (lf 1134986279256612880)) (node (node (lf 47832447049751) (lf 630578717978099720) (lf 47832447049751) (lf 47832447049751)) (lf 5436448785) (lf 115457138711704186097745982) (lf 1080980466318344259)) (node (node (lf 19998801930) (lf 1125976880844521484) (lf 19998801930) (lf 19998801930)) (lf 67626072694811) (lf 3227941) (lf 918836589168787486)) (node (node (lf 16778772667) (lf 1107993268392067094) (lf 16778772667) (lf 16778772667)) (lf 1908841) (lf 3490145) (lf 134151224172660))) (node (node (node (lf 221195) (lf 141302814277682) (lf 221195) (lf 221195)) (node (lf 128107668906183) (lf 1071964470836346948) (lf 128107668906183) (lf 128107668906183)) (lf 16712130775) (lf 810734798842003486)) (node (node (lf 1286173) (lf 7305793433487435923464) (lf 1286173) (lf 1286173)) (lf 1522266157846519874) (lf 3187075) (lf 837755302261784592)) (node (node (lf 7449468943) (lf 78068681310222) (lf 7449468943) (lf 7449468943)) (lf 14832853205) (lf 3309875) (lf 981886984891613228)) (node (node (lf 4228243487) (lf 137447141048346) (lf 4228243487) (lf 4228243487)) (lf 1941613) (lf 3285391) (lf 141296639705100))) (node (node (node (lf 918828892453732493) (lf 1157552660871446598) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1679437) (lf 9224434995226674561094) (lf 1679437) (lf 1679437)) (lf 113643749955257345633878072) (lf 783720897659125804)) (node (node (lf 86441664369572614550798350) (lf 8781289767206029213708) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 103367511432038939215151174) (lf 3178761) (lf 7895918115857467949080)) (node (node (lf 11879653521) (lf 891790797048430606) (lf 11879653521) (lf 11879653521)) (lf 6376054815) (lf 3227975) (lf 981886985562701878)) (node (node (lf 96718788214909369626001440) (lf 135247849734170) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1957999) (lf 3187075) (lf 141296774299662))) (node (node (node (lf 1187857) (lf 1157560359734657128) (lf 1187857) (lf 1187857)) (lf 100949364644900102929432590) (lf 68727732084797) (lf 112162668904515)) (node (node (lf 1315075283132653572) (lf 76971317280780) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 5973385241) (lf 3473689) (lf 954865386053599260)) (node (node (lf 135252682408119) (lf 3355738134) (lf 135252682408119) (lf 135252682408119)) (lf 106390194915959185433296928) (lf 3391829) (lf 1135043458022473848)) (node (node (lf 1613893) (lf 1107994367903711268) (lf 1613893) (lf 1613893)) (lf 111225898279995991998988336) (lf 3473791) (lf 137449758998550))))) (node (node (node (node (node (lf 548869) (lf 10805198874) (lf 548869) (lf 548869)) (node (lf 11953868503918561476612) (lf 1108016358136594468) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9445818464107209818288) (lf 756683906732064784)) (node (node (lf 82209907429036952849055752) (lf 1108015261510713452) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 14966972615) (lf 114852675792889672658288700) (lf 139650460008515)) (node (node (lf 1425576) (lf 1107962482066341900) (lf 1425576) (lf 1425576)) (lf 16711885015) (lf 3293467) (lf 1135009371148746780)) (node (node (lf 12416639145) (lf 134148203511830) (lf 12416639145) (lf 12416639145)) (lf 1826977) (lf 3490135) (lf 9298113886230101524552))) (node (node (node (lf 110512261177481) (lf 141303082745892) (lf 110512261177481) (lf 110512261177481)) (node (lf 14362984647) (lf 137447141425202) (lf 14362984647) (lf 14362984647)) (lf 139104664330421) (lf 711654507528044572)) (node (node (lf 84628054252200188107210760) (lf 7231763262812585050120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14027448521) (lf 9445881521099197104318) (lf 1135024762163740739)) (node (node (lf 7315234829) (lf 891790796242731022) (lf 7315234829) (lf 7315234829)) (lf 137453853442267) (lf 3195179) (lf 1080966175754420254)) (node (node (lf 8389107741) (lf 137447141425174) (lf 8389107741) (lf 8389107741)) (lf 1621361844068098088) (lf 3228003) (lf 88519813513224))) (node (node (node (lf 24740957921293) (lf 141304022384690) (lf 24740957921293) (lf 24740957921293)) (node (lf 119310502109321) (lf 9224434994127162933316) (lf 119310502109321) (lf 119310502109321)) (lf 17114783959) (lf 954849988058832926)) (node (node (lf 85837127663781805736280076) (lf 891787498513547272) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12544200349672429731908) (lf 3260675) (lf 837764098354937872)) (node (node (lf 3288719377) (lf 882783596854001678) (lf 3288719377) (lf 3288719377)) (lf 16980353237) (lf 3440961) (lf 9371909854331165917228)) (node (node (lf 17114325175) (lf 891820483057057818) (lf 17114325175) (lf 17114325175)) (lf 1639378441600868428) (lf 3506545) (lf 141296640081932))) (node (node (node (lf 43432789794827) (lf 127554154201170) (lf 43432789794827) (lf 43432789794827)) (node (lf 14027432077) (lf 1108013059601662034) (lf 14027432077) (lf 14027432077)) (lf 9445854497302006923448) (lf 1080958476085649452)) (node (node (lf 1318945) (lf 76968230076428) (lf 1318945) (lf 1318945)) (lf 135804653068487) (lf 3244303) (lf 6346391615862070296604)) (node (node (lf 20535754803) (lf 1107963581578231822) (lf 20535754803) (lf 20535754803)) (lf 14967070879) (lf 3490121) (lf 1144027567533047886)) (node (node (lf 1548465) (lf 107756703334436) (lf 1548465) (lf 1548465)) (lf 1648379043718479918) (lf 3375485) (lf 1157560353694859278)))) (node (node (node (node (lf 2483101701) (lf 141303082745882) (lf 2483101701) (lf 2483101701)) (node (lf 14228717765) (lf 1071964470836232242) (lf 14228717765) (lf 14228717765)) (lf 2056437) (lf 102264245608464)) (node (node (lf 7674638256168252850312) (lf 1157559260625666158) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 14966972559) (lf 9445872513900345000124) (lf 1117004865827602499)) (node (node (lf 57727112224777) (lf 9224254819355742208012) (lf 57727112224777) (lf 57727112224777)) (lf 14564368537) (lf 3473693) (lf 837764099294461982)) (node (node (lf 16711622837) (lf 108856349179926) (lf 16711622837) (lf 16711622837)) (lf 1777873) (lf 3490139) (lf 9298276018015710412876))) (node (node (node (lf 109962438312073) (lf 135250735710244) (lf 109962438312073) (lf 109962438312073)) (node (lf 99135754527527676485877828) (lf 8560181070686570725444) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 69827109511223) (lf 102265050914844)) (node (node (lf 17044376608779) (lf 74770146426888) (lf 17044376608779) (lf 17044376608779)) (lf 16174948557) (lf 1056889) (lf 1117024657037197379)) (node (node (lf 103365905588364) (lf 882783596853805070) (lf 103365905588364) (lf 103365905588364)) (lf 8389369947) (lf 3326251) (lf 7896125284738862252062)) (node (node (lf 12685058221) (lf 107756703219738) (lf 12685058221) (lf 12685058221)) (lf 136905372803241) (lf 3211625) (lf 1107974028146950152))) (node (node (node (lf 81000834017446539126980612) (lf 107760797237316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8560262142083443753096) (lf 9224480030123436720196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1144050661371592886) (lf 1116979577060089886)) (node (node (lf 17044242358287) (lf 1125974681821265928) (lf 17044242358287) (lf 17044242358287)) (lf 16443416773) (lf 3326211) (lf 981886983012565008)) (node (node (lf 11879702701) (lf 1062927584633176078) (lf 11879702701) (lf 11879702701)) (lf 9298154428528259072156) (lf 3547567) (lf 1080966176828162094)) (node (node (lf 516153) (lf 108857154650138) (lf 516153) (lf 516153)) (lf 139104396091565) (lf 3375481) (lf 1157562552583929868))) (node (node (node (lf 113810124972175) (lf 141303619682386) (lf 113810124972175) (lf 113810124972175)) (node (lf 15906611405) (lf 1108015258624950354) (lf 15906611405) (lf 15906611405)) (lf 207816020156506) (lf 900815587818102830)) (node (node (lf 270353) (lf 1125976880844062732) (lf 270353) (lf 270353)) (lf 1108007568621101254) (lf 3457297) (lf 837764099160244252)) (node (node (lf 64324987412517) (lf 108856348983318) (lf 64324987412517) (lf 64324987412517)) (lf 17114587343) (lf 3457359) (lf 1080983769819512922)) (node (node (lf 2105529) (lf 891820483057057828) (lf 2105529) (lf 2105529)) (lf 132507191861423) (lf 3473789) (lf 10804936726)))) (node (node (node (node (lf 4630814725) (lf 141303753916442) (lf 4630814725) (lf 4630814725)) (node (lf 12027664488512367419458) (lf 1062958370958917682) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 68727597867061) (lf 981863889644314640)) (node (node (lf 30238650343447) (lf 1157560360539963508) (lf 30238650343447) (lf 30238650343447)) (lf 5436465225) (lf 69827243729007) (lf 1080977167783411779)) (node (node (lf 1044936280432255112) (lf 1062926485121810444) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 51133398278171) (lf 3490079) (lf 837768497341038622)) (node (node (lf 137451705696443) (lf 107757643005974) (lf 137451705696443) (lf 137451705696443)) (lf 1712289) (lf 3408225) (lf 9150666042126304673878))) (node (node (node (lf 106507) (lf 141300398063666) (lf 106507) (lf 106507)) (node (lf 119310502125765) (lf 9224263857341322543172) (lf 119310502125765) (lf 119310502125765)) (lf 1684412239320891446) (lf 1116978477548462108)) (node (node (lf 1270031589472165898) (lf 74772294025224) (lf 1270031589472165898) (lf 1270031589472165898)) (lf 16174948497) (lf 2105593) (lf 1144052852273938499)) (node (node (lf 129754989961356) (lf 1098956382188814350) (lf 129754989961356) (lf 129754989961356)) (lf 6241820701) (lf 3195187) (lf 8855247897879028072492)) (node (node (lf 16980091037) (lf 130849265975322) (lf 16980091037) (lf 16980091037)) (lf 136355549880488) (lf 3162479) (lf 88520081457164))) (node (node (node (lf 112160656195725) (lf 1157562556342026308) (lf 112160656195725) (lf 112160656195725)) (node (lf 1687756) (lf 1098987168514850886) (lf 1687756) (lf 1687756)) (lf 66528440393785) (lf 783718698635870248)) (node (node (lf 52228882915343) (lf 7231763265011608305676) (lf 52228882915343) (lf 52228882915343)) (lf 47834326425623) (lf 3482023) (lf 8043744265628499492880)) (node (node (lf 11879686313) (lf 7305793436785970806798) (lf 11879686313) (lf 11879686313)) (lf 8523604059) (lf 3293509) (lf 981886985428484148)) (node (node (lf 499761) (lf 129749620506650) (lf 499761) (lf 499761)) (lf 138554573168812) (lf 3473785) (lf 891801246435426318))) (node (node (node (lf 113261375783055) (lf 141304022384722) (lf 113261375783055) (lf 113261375783055)) (node (lf 1695823) (lf 1126030756914511954) (lf 1695823) (lf 1695823)) (lf 1144052860663316666) (lf 1080959575597277230)) (node (node (lf 1319057) (lf 1098955282677268492) (lf 1319057) (lf 1319057)) (lf 5973401625) (lf 3277079) (lf 900822190525055004)) (node (node (lf 65424633258007) (lf 134148203429910) (lf 65424633258007) (lf 65424633258007)) (lf 761945) (lf 3277139) (lf 1117024661466447984)) (node (node (lf 565315) (lf 108857154650148) (lf 565315) (lf 565315)) (lf 139654017433774) (lf 3383707) (lf 129753177489430)))) (node (node (node (node (lf 40133852274697) (lf 107762944606244) (lf 40133852274697) (lf 40133852274697)) (node (lf 118211393167559) (lf 127550328815666) (lf 118211393167559) (lf 118211393167559)) (lf 16980549813) (lf 1143993478645571600)) (node (node (lf 1252047977422454807) (lf 630578720125583368) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 7583965257) (lf 115457138711701987074490430) (lf 1117009263874179139)) (node (node (lf 19998818314) (lf 9003074034455920082956) (lf 19998818314) (lf 19998818314)) (lf 12765696389844770185298) (lf 3309861) (lf 927843788423544862)) (node (node (lf 4094074909) (lf 108857154650134) (lf 4094074909) (lf 4094074909)) (lf 66528037642313) (lf 3514795) (lf 137449759055994))) (node (node (node (lf 1155085) (lf 141303082745906) (lf 1155085) (lf 1155085)) (node (lf 119310502125705) (lf 1098986069003223108) (lf 119310502125705) (lf 119310502125705)) (lf 16712130743) (lf 819741998096760862)) (node (node (lf 33537051025421) (lf 882780299258789896) (lf 33537051025421) (lf 33537051025421)) (lf 1744981) (lf 3195139) (lf 6346391609265000529936)) (node (node (lf 11142328850567662002190) (lf 882783596853886990) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 14832853197) (lf 3326259) (lf 1144016571477245996)) (node (node (lf 8523341871) (lf 107756703334426) (lf 8523341871) (lf 8523341871)) (lf 68727060930637) (lf 3309935) (lf 88520081686540))) (node (node (node (lf 1171471) (lf 1062958374515998790) (lf 1171471) (lf 1171471)) (node (lf 12249124504285802504260) (lf 9224471024023693590598) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 136905775554793) (lf 102266124656684)) (node (node (lf 86441664369572614550765582) (lf 9002650696090946486284) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 103367511432038939215151126) (lf 3178765) (lf 837765198403452952)) (node (node (lf 16174686377) (lf 8707754993589701623822) (lf 16174686377) (lf 16174686377)) (lf 6375989279) (lf 3293511) (lf 981894682412531784)) (node (node (lf 1564861) (lf 137447141425178) (lf 1564861) (lf 1564861)) (lf 69826572574799) (lf 3219847) (lf 1062938032275816462))) (node (node (node (lf 9346855575561) (lf 1126027460996972648) (lf 9346855575561) (lf 9346855575561)) (lf 14027448519) (lf 68727732019293) (lf 113262180548675)) (node (node (lf 1315079681179164676) (lf 1044912086343630860) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 5973286937) (lf 3490073) (lf 963872585308356636)) (node (node (lf 3825655833) (lf 107756703219734) (lf 3825655833) (lf 3825655833)) (lf 1827037) (lf 3424597) (lf 1144050657277231224)) (node (node (lf 46734143692805) (lf 1126008766681628708) (lf 46734143692805) (lf 46734143692805)) (lf 111225898279995991730552880) (lf 3506559) (lf 10804822042))))) (node (node (node (node (node (lf 548875) (lf 17247649818) (lf 548875) (lf 548875)) (node (lf 117111747322053) (lf 891820483057057842) (lf 117111747322053) (lf 117111747322053)) (lf 9445818464106941382832) (lf 774698305241579536)) (node (node (lf 79724190736521) (lf 1157560360003092588) (lf 79724190736521) (lf 79724190736521)) (lf 16040714439) (lf 114852675792889672121417788) (lf 1135017065582231619)) (node (node (lf 1491112) (lf 1125976880844259340) (lf 1491112) (lf 1491112)) (lf 14564384921) (lf 3375389) (lf 1144016570403504156)) (node (node (lf 12416639129) (lf 135247849357334) (lf 12416639129) (lf 12416639129)) (lf 1810649) (lf 3539287) (lf 9371900864724097204300))) (node (node (node (lf 92369178460297) (lf 141303216980004) (lf 92369178460297) (lf 92369178460297)) (node (lf 1646665) (lf 1071984262045827122) (lf 1646665) (lf 1646665)) (lf 1135043461982617780) (lf 774704902311346204)) (node (node (lf 10330573028833030774792) (lf 639585919380340744) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 16174948559) (lf 9445881518900173848766) (lf 1080983764853276739)) (node (node (lf 59926403915789) (lf 1098956382188781582) (lf 59926403915789) (lf 59926403915789)) (lf 1810525) (lf 3244331) (lf 1116994972773449758)) (node (node (lf 12685107373) (lf 1099009158747635734) (lf 12685107373) (lf 12685107373)) (lf 1621357445551554600) (lf 3260771) (lf 1071945231127920648))) (node (node (node (lf 42333143965709) (lf 891820489163980868) (lf 42333143965709) (lf 42333143965709)) (node (lf 128106595131529) (lf 9003083072441500418116) (lf 128106595131529) (lf 128106595131529)) (lf 17114783927) (lf 963857187447791646)) (node (node (lf 10478164998020239958028) (lf 1044909887320637448) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 12544308438262711230532) (lf 3285391) (lf 837768496401514512)) (node (node (lf 3288702993) (lf 891790796242960398) (lf 3288702993) (lf 3288702993)) (lf 16980353229) (lf 3473729) (lf 9150666019036560490540)) (node (node (lf 12819226783) (lf 107757643005978) (lf 12819226783) (lf 12819226783)) (lf 1639371844329504812) (lf 3539313) (lf 1157554856002420748))) (node (node (node (lf 9961593097067841052682) (lf 141302814277714) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 14832738501) (lf 1126027458379579474) (lf 14832738501) (lf 14832738501)) (lf 9445854496202495295672) (lf 1116987273641484332)) (node (node (lf 270367) (lf 76969169600524) (lf 270367) (lf 270367)) (lf 1108007568621101254) (lf 3260687) (lf 837756402578735132)) (node (node (lf 1482805) (lf 1125977980356149262) (lf 1482805) (lf 1482805)) (lf 14967038159) (lf 3391821) (lf 981901279482298452)) (node (node (lf 1548449) (lf 108856349179940) (lf 1548449) (lf 1548449)) (lf 1648386740299874350) (lf 3391869) (lf 1125988427059118094)))) (node (node (node (node (lf 4630585349) (lf 130852689133594) (lf 4630585349) (lf 4630585349)) (node (lf 14228750533) (lf 1107993268392067122) (lf 14228750533) (lf 14228750533)) (lf 2056439) (lf 918813493921603600)) (node (node (lf 7674638256168252833928) (lf 1157560360137310318) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040714383) (lf 9445872513899808129212) (lf 1135019264605519939)) (node (node (lf 10920940896786848227336) (lf 891789697536802828) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 16711885001) (lf 3490077) (lf 7527046288075924013086)) (node (node (lf 16711622825) (lf 5503336470) (lf 16711622825) (lf 16711622825)) (lf 2105561) (lf 3539291) (lf 9372062994310682837068))) (node (node (node (lf 900812294652559497) (lf 141303753916452) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 99135754491495030974873608) (lf 8707755023276515573828) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 66528440148023) (lf 918820090991370268)) (node (node (lf 50029859676187) (lf 74772293910536) (lf 50029859676187) (lf 50029859676187)) (lf 14027432081) (lf 1056881) (lf 1135039055815114819)) (node (node (lf 129754989985965) (lf 891790796242763790) (lf 129754989985965) (lf 129754989985965)) (lf 6241869853) (lf 3457327) (lf 981886984623177768)) (node (node (lf 16980091061) (lf 108856349065242) (lf 16980091061) (lf 16980091061)) (lf 132506789159081) (lf 3178861) (lf 1125988426656464904))) (node (node (node (lf 112711552868493) (lf 141300398178372) (lf 112711552868493) (lf 112711552868493)) (node (lf 14698537165) (lf 1044943972181098566) (lf 14698537165) (lf 14698537165)) (lf 2039929) (lf 1134993975838007326)) (node (node (lf 34636696870935) (lf 639588114645499916) (lf 34636696870935) (lf 34636696870935)) (lf 1098999269854716100) (lf 3350935) (lf 1080966174814896144)) (node (node (lf 11879702697) (lf 1071934784022134798) (lf 11879702697) (lf 11879702697)) (lf 1826911) (lf 3178821) (lf 1116994973847191598)) (node (node (lf 516145) (lf 1098987168514752538) (lf 516145) (lf 516145)) (lf 132507057627309) (lf 3408249) (lf 88520215707662))) (node (node (node (lf 113811198713999) (lf 135250735710290) (lf 113811198713999) (lf 113811198713999)) (node (lf 14832738445) (lf 1126029657402867794) (lf 14832738445) (lf 14832738445)) (lf 207816154374234) (lf 918829986596020270)) (node (node (lf 1319071) (lf 76969169682444) (lf 1319071) (lf 1319071)) (lf 1777753) (lf 3490065) (lf 837765198671888412)) (node (node (lf 134153036562613) (lf 5503139862) (lf 134153036562613) (lf 134153036562613)) (lf 14966972575) (lf 3162451) (lf 1117012566838542426)) (node (node (lf 1450145) (lf 107757643005988) (lf 1450145) (lf 1450145)) (lf 140203773255855) (lf 3506557) (lf 107762944606230)))) (node (node (node (node (lf 1122313) (lf 137449758998554) (lf 1122313) (lf 1122313)) (node (lf 1468216364308684866) (lf 1071965570347876402) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 66528305913909) (lf 1080943082922860560)) (node (node (lf 47830836387863) (lf 1157562559563251828) (lf 47830836387863) (lf 47830836387863)) (lf 5436465169) (lf 69827243663455) (lf 1117005965339246659)) (node (node (lf 19998818348) (lf 1071933684510769164) (lf 19998818348) (lf 19998818348)) (lf 67626206978075) (lf 3522847) (lf 837769596852682782)) (node (node (lf 137451705696443) (lf 1071964470836232214) (lf 137451705696443) (lf 137451705696443)) (lf 9445732885817342951584) (lf 3440993) (lf 9298276037806919712880))) (node (node (node (lf 1812062219) (lf 108862456250418) (lf 1812062219) (lf 1812062219)) (node (lf 128106595147973) (lf 1044942872669470788) (lf 128106595147973) (lf 128106595147973)) (lf 1684415537855774774) (lf 1144000075715338268)) (node (node (lf 1270064574820999178) (lf 1071931485487251464) (lf 1270064574820999178) (lf 1270064574820999178)) (lf 1522263958689046594) (lf 2105585) (lf 837753103238496272)) (node (node (lf 1062952877965025420) (lf 1107963581577773070) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 6241755165) (lf 3227955) (lf 9150395803058917769260)) (node (node (lf 4228309023) (lf 134148203511834) (lf 4228309023) (lf 4228309023)) (lf 131957033337000) (lf 3211631) (lf 88520081489932))) (node (node (node (lf 112161729937549) (lf 108862456348742) (lf 112161729937549) (lf 112161729937549)) (node (lf 1786060) (lf 1107994367903809606) (lf 1786060) (lf 1786060)) (lf 113643749955258445950812216) (lf 102265856221224)) (node (node (lf 52231030431771) (lf 639588118403596300) (lf 52231030431771) (lf 52231030431771)) (lf 65426781003799) (lf 3514795) (lf 837755302798655512)) (node (node (lf 11879686289) (lf 882783597793673230) (lf 11879686289) (lf 11879686289)) (lf 6376087583) (lf 3342661) (lf 9371864822732938641460)) (node (node (lf 466993) (lf 130849266352154) (lf 466993) (lf 466993)) (lf 131957301805228) (lf 3506553) (lf 1157533965415399438))) (node (node (node (lf 927837191354318991) (lf 1157554862176436328) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 61028197523471) (lf 1126034055449444434) (lf 61028197523471) (lf 61028197523471)) (lf 2072701) (lf 1135002771931029550)) (node (node (lf 29140078338053) (lf 882782497342373900) (lf 29140078338053) (lf 29140078338053)) (lf 5973385289) (lf 3408153) (lf 918836589034569756)) (node (node (lf 16577405111) (lf 135247849275414) (lf 16577405111) (lf 16577405111)) (lf 761937) (lf 3293523) (lf 1135039059975962736)) (node (node (lf 581699) (lf 1062958370958917668) (lf 581699) (lf 581699)) (lf 1974385) (lf 3408255) (lf 130852689133590)))) (node (node (node (node (lf 40134926016521) (lf 141300532297764) (lf 40134926016521) (lf 40134926016521)) (node (lf 117661570236615) (lf 129749620506674) (lf 117661570236615) (lf 117661570236615)) (lf 139104933028053) (lf 783709902542848024)) (node (node (lf 1252047979033116695) (lf 639585915622244360) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 5436416017) (lf 140204578889967) (lf 1144030862041055299)) (node (node (lf 1417261) (lf 9224434963340837355532) (lf 1417261) (lf 1417261)) (lf 12765696389844770185242) (lf 3326245) (lf 954865386187816990)) (node (node (lf 8389107765) (lf 1098987168514752534) (lf 8389107765) (lf 8389107765)) (lf 66528037642281) (lf 3539297) (lf 725157614459142152))) (node (node (node (lf 15944059559947) (lf 141303216980018) (lf 15944059559947) (lf 15944059559947)) (node (lf 128106595147913) (lf 1107993268392181828) (lf 128106595147913) (lf 128106595147913)) (lf 140204444672215) (lf 102265185132574)) (node (node (lf 51129237069837) (lf 8781532959386884407304) (lf 51129237069837) (lf 51129237069837)) (lf 48933972369477) (lf 3219847) (lf 837756401773428752)) (node (node (lf 16040583343) (lf 891790796242845710) (lf 16040583343) (lf 16040583343)) (lf 16980353243) (lf 3350935) (lf 9150503889449974857772)) (node (node (lf 8523341855) (lf 108856349179930) (lf 8523341855) (lf 8523341855)) (lf 68727060930605) (lf 3408241) (lf 882794047046451212))) (node (node (node (lf 25840603766799) (lf 1157554859894734918) (lf 25840603766799) (lf 25840603766799)) (node (lf 12249124504285802504204) (lf 1062977062656868434) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 136905641238745) (lf 918828887084392492)) (node (node (lf 122056529404046) (lf 9076437672385918910476) (lf 122056529404046) (lf 122056529404046)) (lf 103367511432038939215052822) (lf 3293453) (lf 981886983549435928)) (node (node (lf 16174686353) (lf 9076689875064563744782) (lf 16174686353) (lf 16174686353)) (lf 8523603999) (lf 3342663) (lf 981896881435787340)) (node (node (lf 1564857) (lf 1108016358136594458) (lf 1564857) (lf 1564857)) (lf 69826572574767) (lf 3244411) (lf 1157554856136638478))) (node (node (node (lf 44533509398537) (lf 1157562558757945448) (lf 44533509398537) (lf 44533509398537)) (lf 16040730831) (lf 68727732019261) (lf 119859250413635)) (node (node (lf 1315079681447600132) (lf 1062926485121548300) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 8120901657) (lf 3522841) (lf 981886983817871388)) (node (node (lf 3825639449) (lf 108856349065238) (lf 3825639449) (lf 3825639449)) (lf 1827033) (lf 3539285) (lf 1144052856300486780)) (node (node (lf 11953868503918762827842) (lf 129749620506660) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 111225898279994892218925104) (lf 3539327) (lf 10804936730))))) (node (node (node (node (node (lf 141841429250052) (lf 127554154201114) (lf 141841429250052) (lf 141841429250052)) (node (lf 116561924391109) (lf 107757643006002) (lf 116561924391109) (lf 116561924391109)) (lf 9445818463007429755056) (lf 783705504496336912)) (node (node (lf 7674566190327676371080) (lf 1126029660020228204) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 13893165199) (lf 114852675792886373586534460) (lf 1144024264971190339)) (node (node (lf 1491118) (lf 7305793435686459179020) (lf 1491118) (lf 1491118)) (lf 14564368585) (lf 3391773) (lf 8043744272225569259548)) (node (node (lf 16711622839) (lf 137447141048342) (lf 16711622839) (lf 16711622839)) (lf 2105565) (lf 3359067) (lf 9150666036628746534988))) (node (node (node (lf 109961364504713) (lf 134151224066084) (lf 109961364504713) (lf 109961364504713)) (node (lf 57729259987013) (lf 1071986461069115442) (lf 57729259987013) (lf 57729259987013)) (lf 2023543) (lf 783712101566103580)) (node (node (lf 14563877001) (lf 882780298318888968) (lf 14563877001) (lf 14563877001)) (lf 14027448465) (lf 1056895) (lf 1135026961187029059)) (node (node (lf 130304007577741) (lf 78067741704206) (lf 130304007577741) (lf 130304007577741)) (lf 6241869909) (lf 3260715) (lf 1135009371282964510)) (node (node (lf 12685107357) (lf 1126034055449444374) (lf 12685107357) (lf 12685107357)) (lf 1621361843598065704) (lf 3309923) (lf 1098966828892192776))) (node (node (node (lf 42334217707533) (lf 107757643005985) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560262142083443769540) (lf 9076870048736472842308) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577650871) (lf 981871586225709086)) (node (node (lf 14832345229) (lf 1071931485487513608) (lf 14832345229) (lf 14832345229)) (lf 14564368581) (lf 3293443) (lf 918836588229263376)) (node (node (lf 3288670225) (lf 78070828908558) (lf 3288670225) (lf 3288670225)) (lf 14832738461) (lf 3506497) (lf 927843789497286702)) (node (node (lf 17114325167) (lf 1062957271447273498) (lf 17114325167) (lf 17114325167)) (lf 1639378441399271468) (lf 3211639) (lf 1098966829160628236))) (node (node (node (lf 9961593105863934074890) (lf 141303082745938) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 15906480325) (lf 1071986461069115474) (lf 15906480325) (lf 15906480325)) (lf 2056315) (lf 1135001672419401772)) (node (node (lf 270365) (lf 882782497342177292) (lf 270365) (lf 270365)) (lf 122060287959238) (lf 3293455) (lf 7526983236581629083676)) (node (node (lf 31339638579237) (lf 2416132118) (lf 31339638579237) (lf 31339638579237)) (lf 17114587351) (lf 3457357) (lf 981902378993926230)) (node (node (lf 2105533) (lf 5503336484) (lf 2105533) (lf 2105533)) (lf 140203907735759) (lf 3416479) (lf 10804740118)))) (node (node (node (node (lf 2483134469) (lf 141303216979994) (lf 2483134469) (lf 2483134469)) (node (lf 1630279) (lf 1126007667169984562) (lf 1630279) (lf 1630279)) (lf 2007157) (lf 954842291477438480)) (node (node (lf 1745049) (lf 1126030759531855982) (lf 1745049) (lf 1745049)) (lf 122609439662223) (lf 9445872510601273245884) (lf 1144026463994478659)) (node (node (lf 11879653513) (lf 8707754992490189996044) (lf 11879653513) (lf 11879653513)) (lf 14564270233) (lf 3522845) (lf 7895981169550786134046)) (node (node (lf 12752224443) (lf 137447141163030) (lf 12752224443) (lf 12752224443)) (lf 1777825) (lf 3318163) (lf 9372081008709192351820))) (node (node (node (lf 1006739467) (lf 137449758998564) (lf 1006739467) (lf 1006739467)) (node (lf 99135754527527676485861384) (lf 9002902928456405270596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 69826975031351) (lf 963856087936163868)) (node (node (lf 50029725442059) (lf 882780298319118344) (lf 50029725442059) (lf 50029725442059)) (lf 16174948553) (lf 2105599) (lf 1144046255204073539)) (node (node (lf 129754184654988) (lf 78070828711950) (lf 129754184654988) (lf 129754184654988)) (lf 6241820749) (lf 3506479) (lf 9371864816135868874792)) (node (node (lf 12684992669) (lf 5503221786) (lf 12684992669) (lf 12684992669)) (lf 136904835670185) (lf 3244397) (lf 1157562552315494408))) (node (node (node (lf 112711552966797) (lf 1157554859760517188) (lf 112711552966797) (lf 112711552966797)) (node (lf 14631420108) (lf 1062958370959016006) (lf 14631420108) (lf 14631420108)) (lf 66528440393833) (lf 1144001175226966046)) (node (node (lf 52228882915351) (lf 639588115316588556) (lf 52228882915351) (lf 52228882915351)) (lf 1761367) (lf 3416479) (lf 1135009370343440400)) (node (node (lf 11879702673) (lf 1098956382189010958) (lf 11879702673) (lf 11879702673)) (lf 6376087639) (lf 3227973) (lf 1135009372356706350)) (node (node (lf 1056831) (lf 1107994367903711258) (lf 1056831) (lf 1056831)) (lf 139104127393965) (lf 3424633) (lf 141296773922830))) (node (node (node (lf 95668115996815) (lf 141303753916498) (lf 95668115996815) (lf 95668115996815)) (node (lf 15906480269) (lf 1099009158747635794) (lf 15906480269) (lf 15906480269)) (lf 17114833147) (lf 963865983540813870)) (node (node (lf 1319069) (lf 891789696731217932) (lf 1319069) (lf 1319069)) (lf 5973401685) (lf 3522833) (lf 837768497206820892)) (node (node (lf 1499191) (lf 129749620047894) (lf 1499191) (lf 1499191)) (lf 17114587295) (lf 3195219) (lf 1135026965348057178)) (node (node (lf 2105521) (lf 1071964470836232228) (lf 2105521) (lf 2105521)) (lf 139654084813006) (lf 3539325) (lf 127554154201110)))) (node (node (node (node (lf 13745036271621) (lf 10804936740) (lf 13745036271621) (lf 13745036271621)) (node (lf 1468220762355195970) (lf 1098987168514752562) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 68727329169461) (lf 1116971880478695440)) (node (node (lf 47832447000599) (lf 1157562559697469558) (lf 47832447000599) (lf 47832447000599)) (lf 7583965261) (lf 115457138711704186634616894) (lf 1135020364117164099)) (node (node (lf 163830319906826) (lf 1107962482066604044) (lf 163830319906826) (lf 163830319906826)) (lf 67626341195803) (lf 3178789) (lf 900822190659272734)) (node (node (lf 16778756283) (lf 1098986069003108374) (lf 16778756283) (lf 16778756283)) (lf 2900034) (lf 3473761) (lf 10805583898))) (node (node (node (lf 122891) (lf 17247649842) (lf 122891) (lf 122891)) (node (lf 110514274869385) (lf 1062957271447388228) (lf 110514274869385) (lf 110514274869385)) (lf 17114800375) (lf 783713201077731358)) (node (node (lf 1270064574955216906) (lf 1098953083654127624) (lf 1270064574955216906) (lf 1270064574955216906)) (lf 1522266157712302146) (lf 3162371) (lf 5829873768000938803216)) (node (node (lf 1433647) (lf 1125977980355690510) (lf 1433647) (lf 1433647)) (lf 8389369885) (lf 3277107) (lf 9297969755648862617644)) (node (node (lf 8523341879) (lf 135247849357338) (lf 8523341879) (lf 8523341879)) (lf 136355079848104) (lf 3244399) (lf 88520081571852))) (node (node (node (lf 112161730035853) (lf 141300532396102) (lf 112161730035853) (lf 112161730035853)) (node (lf 1786062) (lf 1126008766681727046) (lf 1786062) (lf 1786062)) (lf 113643749955258445145505848) (lf 1144006672785104936)) (node (node (lf 86441664369572614550798358) (lf 8707502790911056789516) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 65426780905495) (lf 3547567) (lf 837756402310299672)) (node (node (lf 16174686381) (lf 9002893891570336563214) (lf 16174686381) (lf 16174686381)) (lf 8523604055) (lf 3211591) (lf 9150666023434607001652)) (node (node (lf 1056825) (lf 134148203888666) (lf 1056825) (lf 1056825)) (lf 138554371571884) (lf 3539321) (lf 88520216166414))) (node (node (node (lf 113261375897743) (lf 1157559260223012968) (lf 113261375897743) (lf 113261375897743)) (node (lf 12322848423588720590862) (lf 1126035154961088594) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 68727732084845) (lf 1144009971319988270)) (node (node (lf 1315079681447624741) (lf 891789696731332620) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 8120901717) (lf 3424537) (lf 927843788289327132)) (node (node (lf 16577454263) (lf 137447140966422) (lf 16577454263) (lf 16577454263)) (lf 1056857) (lf 3342675) (lf 1144046259230720112)) (node (node (lf 680003) (lf 1098987168514752548) (lf 680003) (lf 680003)) (lf 62129856946281) (lf 3441023) (lf 134151224066070)))) (node (node (node (node (lf 40134926082057) (lf 17247649828) (lf 40134926082057) (lf 40134926082057)) (node (lf 13826064583) (lf 130849266352178) (lf 13826064583) (lf 13826064583)) (lf 139104933028021) (lf 1080947480969371672)) (node (node (lf 10330428900450345598984) (lf 639585916293333000) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 7583965201) (lf 9445881521099734106334) (lf 981902372551442499)) (node (node (lf 3020201997) (lf 78067070582798) (lf 3020201997) (lf 3020201997)) (lf 16846135515) (lf 3424553) (lf 963872585442574366)) (node (node (lf 4094009373) (lf 129749620506646) (lf 4094009373) (lf 4094009373)) (lf 62129453998121) (lf 3162467) (lf 88519813021704))) (node (node (node (lf 15944059559941) (lf 141303619682354) (lf 15944059559941) (lf 15944059559941)) (node (lf 128107132035269) (lf 1126007667170099268) (lf 128107132035269) (lf 128107132035269)) (lf 140204444672183) (lf 900806791725080606)) (node (node (lf 10478164982626875817996) (lf 9002893888271801679880) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 51132995625029) (lf 3227907) (lf 7526983229984559317008)) (node (node (lf 16040452239) (lf 78070828793870) (lf 16040452239) (lf 16040452239)) (lf 14832853149) (lf 3375425) (lf 9371864818334892130348)) (node (node (lf 12819292335) (lf 5503336474) (lf 12819292335) (lf 12819292335)) (lf 62129722466349) (lf 3457393) (lf 891801246301208588))) (node (node (node (lf 43432789811215) (lf 1107994370789785670) (lf 43432789811215) (lf 43432789811215)) (node (lf 14027432133) (lf 1071984262045827154) (lf 14027432133) (lf 14027432133)) (lf 9445854497302812360920) (lf 927836086473351212)) (node (node (lf 122058542678175) (lf 76967558955020) (lf 122058542678175) (lf 122058542678175)) (lf 103367511432038389123694614) (lf 3162383) (lf 1135009370880311320)) (node (node (lf 168228903354419) (lf 1044913185855520782) (lf 168228903354419) (lf 168228903354419)) (lf 14967070935) (lf 3375433) (lf 981897980947415118)) (node (node (lf 1564833) (lf 1126034055449444378) (lf 1564833) (lf 1564833)) (lf 62129856700463) (lf 3277179) (lf 1098966829294845966))) (node (node (node (lf 82209907429036952849072140) (lf 1157555961956515948) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 14027448463) (lf 68727329366077) (lf 131953878499395)) (node (node (lf 12282355881) (lf 1071933684510507020) (lf 12282355881) (lf 12282355881)) (lf 14564384981) (lf 3244315) (lf 1080966175620202524)) (node (node (lf 3825541145) (lf 5503221782) (lf 3825541145) (lf 3825541145)) (lf 1827025) (lf 3359063) (lf 9371864833728054919240)) (node (node (lf 11953832472922519257092) (lf 130849266352164) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 132507192107241) (lf 702640711203520528) (lf 107762944606234))))))
set_option maxRecDepth 524288 in
private def p17578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a25dc4bb000d162e254835308d20cac2c542b583ee0ad215cc1f70571035e07280d681b3039406c408181d6020210cc1f50431036e07280da884712c42114aef89622bba573c0f315e52b6e0d28ada866306741984ac981d62b220d5c4ad15cd06260c481aa811b03cc046408781e6021a045c0f3011502260798088819303bc06440df81da037a202c4b50809100e25a8402880312d4200448f8962123a232c4b308c9129625784a488c712cc23144618966118222fc4b308bd038607680e0894712bc25144a1895e128224fc4af093d1236258848c891712c4245448989621222567c0f315e116660d785988a3f174428f4ac382c614dc08c454983b20de456785488a7f14fc0ec45dd83b2152c2a445a382c6046c29bcac30a6d15d61cb87370b4e168c2c785c90aea177457c82b8951300d45444b1784d204d258ac16f02c52c4e0fa85e68a672a042994b1182d603da273c58f09cd2c3e16b8218961b07d40fb885689c71724065803509c601a22efc5b90bbd2c2e430889705a221ca10ac1f5042912e625c80fc96130c643b84b07896a1daa2c5c31b092e162c2cd85fa8bb311dc1cb846b156e168a2dbc5c90b6d145e2ec851701f12c1618c8afe898f0e5c00384c70b4d2c0e1698556960305bc39b455783ea086400385570bb612ea57fc4c505712bf624983e495f72ad408d45b58bb616d257cc42f08d91d8e25884af0ebe1d8c234876094f700e453d4a89819601a40038a8909c52bde073817f01492bd600d814500861e12579c15501112bc6159815d01152bbe0d9848c95db0aa419d839487f712b41fd442388460d0c2454aeb83461212574c30106ca0a8c1ca473f86f21cfc06d40c581d6011419a80c495cb039c0cf804301890cc62548331082e121a275c18105fa0de427580a095c712c425781e703c2063c3be44d181d6060417e84d10101159611a85648b5316a41cb4ae184d2014a276c59b09d92b260a4829f00fd216642c87f105a62192541c26f02591d5619b87551506121a55dc23704112a0e2f6850d8b361432427c7050e5202b43b84515840a09c226bc4d70a291e3e55d83fc805308dc014478d866e1e2607380c489eb03a427a4777895e12d40f381e10eed13de2e884f68a87150c0ec478581d22ba23bfc4f70ba213a23bbc18f0eed13ee2cd84fa8eab068c062473f8a221642397c37909d713dc2e8859489a7134c27545118be6144225cc4b90a2d13d605284f501891a3e21a85c78a6615b62ed85c6897312e428344c38986001a298c517097214c40b0454d86322a6202ac4af09621e3c57684b50f1201541de8aeb0e7d01562a6810915ca01522a6caed10460154257868f09661e34258878f0a9a1e142088881084a08342b28165109e0894009872f03fd1536576883b104612bc34784b30f1a12c43c782bb0eaa213c00982030efe153420984b9110214c42b6840910ce221415a842d02c51d5657684b3095e1e34258878f15061d5420982cb11012a0e0f581e7159121d612282088eff080c397cae301f513be26b84ee80ab01545768aea80ab2bb425784b30f1a12c43c784b50f1207bc0f5873f077a21d41cd839d0efe1cbc089802300aa1f12109c2130bcf2a0c1cb459f95c2080a283c59f072d13d628385e709e916fe26985be95db12c425a83d095d707bc0f3812c8acb12d425983b0899f133c2b2825c95d3020c268c4e909a213dc0524ae782920a7c1fe45cd83460cdc22c84870b9a17962f385e495cb12cc25a83b295c7146c2a9c58f0aa513f626b84fc95c30e5c2a685d90b3d1f163e2811f104515ce15c80070ae616e426144d98bb2136256fc3ab08c9068637581a10e052b3656680c495bb0de424b85f10b212b6e0a5813095b30a8c1b08ad5072a0934183820c95af05cc39b4407896a101a56ac339067608322a0c54103b12b4e1b0825495a30fdc1f14acb9596076206ec0ed01b92b3e26b859c8b9f13442e74acd86f2141c2f385928b3303bc1a3804f019115e62f3857889ab13542cc8378959714fc2f8c5f30be113c62ed84f089ff02dc2b885c909fd2b26165816c958f0ebc232482f905e20c40f841ab835605b2562c501158716e429340a981e20c3c0544ac181e202a224dc4a709352afe254833703b203142a08abd8bce141a55dc1d90b7e17042a24ab98ae22ade2e485dc8aff17cc2bf45698be615a22d6c5210b4317642d6455b8b420e5a279c5b909e514ae2c7855a897f12fc00344cd899a14aa55ac5290993001c263c4c9098d12f625e81f50aae0862558c1f7156113862ed84e0956712d425783ee9563086415c8aaf8aae176c2b74aad840614962a684b9096f12dc00344c18a4a03e42608518955707dc1608a9a8a3b133428e4aa984d2083215bc1f7056d2a9e54a8520954b2a1c2b64aa383ee104c2088161151a0ada550c58f0ae92a7e2dc8572953b099c1e84a9b856e13162b984c50b492a660fb82b902c62a362ba858f0a711cde1cb8a8d02c516962d283968e6305ac398873307761cda54bc531152b176428b4a9395222a341cb4a9182d6058226dc5d909b52a3e1cb8161151b1694545c5b90a6d2a262e484be94f729ec08c4a878bb21532039c08500e52a1601c811a95071684540c5db0aad29e61cb8a79023529fe2e4852494fb168c1cb4a7b872e29e629285c90b45) (ReplayFast.packedGroup 6 0xf4c40581fd095e0e1c1c0886706462c22398c74f0ea211a43a445d98632203a1c8c259168d091e23b84b10d0217620fec4b509661dcc43081f50b5214740fe824710fa0ecc1d8824502121ebc4188ba11631091e0f781eb03ce0784417824707a622243a08895096a12c40f781eb03ce0484096884302da1cc2123c1fd0ee621840fa83d3111216a426684b5095e096413487cb0066048c08b8b79026e0fc444841fd87a622243b9886103ea1d0444a83970aa616a428e84b509620e441c6838710a61d0c1238b8b10e60b3416081fd0f060eec3c0474390a612d425983b3021220c45d08b928e83079c0f783d3025a2e843b9886103ea0e5c55085a90a76210c43984b3095e0e341c08b0b08122c1c17288970e8210ac3a14b0b88122c2a3b9c4b5096612c40f781eb03ce07843b9887d07660ec42b2823d0212089442987af03e600342d483970a3a154c10082bb174a2254212816501f620ba5d2c56510a60b04439477383de07ac0f381e110861dcc43981f7081216a444a853b174a05844214bbf850e095a5d2c16b105d1dce42183d311122cdc44883f70eee225c3b98ba5085210ac43981f70b520e5c29d8aa1160f12cc25882b5160e057a5d2c3d311122cdc44883f7096a12cc0f781e10d56156c2ca83a1044a087c5d2828702de2ef60a081068ee7225c0f381e103220f4c4448b3711220fdc25a84b3112a113c3b94b9f84ae088c1888b9e8e7b12d4259873c9777048c5c34add86ba06f456e43a58ab616541d240c381862b24269850a97730fdc4344b41826e2c5202acb4100a92ede25a84b30762089410a4b4387a62d0a5dac4cd02312e6622783f70d551e2e01a8b988f0f00dc53c473d8f0e12cc258878b077a1cf25d9c01303fd2ec62e78590975f1694545815e96872214090882c96831ddc1dd8ae2960f059415d842488630f4c0fb84b30962124c2ad85a90b4a2b8c2b6853b153e10c415a8411057622045a181608ee300e40fb84af070e0e040f381e108ce0c6419181950ee22c1c1ee8a7880d32d0403440978e3e1c5404b86d6975b11a43944bab84d2094a5d4c12d00a12e9e23f8548842710a41094ba58e6e210a5d1c1210e892afe0b98abe97430f4c0f781eb03ce07844448121105d1f1620682e88f731f1409081230f712e7e16782b8968f2d1c1e34b9d8026080a546ca8d02c12e6e259876c9733032c0344b37896a12bc14283ee8bbf177c2934551966e15425cbc5e50a8d2e560c78472964300bc5904b93802603e25c8c86f092621ca5c7c03315852a3654682b6874f113c2ad8595074d2e3627b80a497172184429822710f92e261378252970f00cc08b43d383ce12d425883d303de0f44137812a970b0fb42524b83830e118a5c0c0eb0b26164426984f7010207540524b7f82a2100a5bec141029a04125bdc1c501c1087618382ff04392de61fb8b4707892dde03b807116eb053c0464af9826e2be25b9c37f05d12da609b8b6896e30b4410c47f1844a08823f7c7f10fde07c25b7c5e50a812db60b7810496d704dc0b785a296d32c040834b6784e608623e1c17302c51f063e187c103e12016402880303e12ad655a811696cb055c201489d925608a444e4b6388fe0cac2a44b6185a2085a5afc2a5043d2d761b482e895972b2c24c4b5b858224ca573c2ad15cd012e091804a96b30ad45abc225059e088258acb15020d2d56122820a96a72a2c26141ad835a123a5a8c18708c12d3e53f8118969b04645a5c53702c12d2611b8220968f168428345258a4a07fa5a2c2a508052d0e0b28424874b0fdc1d24b4189ce14a2594c17316512cfe118821e967b08d410f4b3b8272045a59cc00b09912cde54f82b8966b144c0ec4b33846a08820fdc55b072e2a0455082b5099207ec10b4b318bce085a597c16b01f92cb6105820905fe0d041ca4b2b86220ae2594c16b02bd2c9e15d820a8bb7176c1cb4b25801a1322591c4c90a72057a0c1c18302f12c8603d804a963f08a410b4b1d854a056c2034b1b82162c6600580f895f305bc08345f3859e17ca57bc16f15e3041c082813702122bc257ac22515e709cc10f4af18982045a575c15f152f2a5c07e4adf822e0424566c13702052b1e2278abf8ab615b42194aa5834a04c23aac4d50bf517ce13982228bb72a8415a45d189762a0410b45cd856a2a9410145c987f217062df85928b730cec19140e781ce2b322d7c29d15e913ae07484ea8b57039c3aa45a7895217322cec0e7157d166e17c8af68b1f12a4575458389662b7a2a5c4b3158d07f60f981fc840707cc10144598956116222bc4ab08ad030e07380c28183039c06040bf81ce02fa24bc4a7092d12662538498840307cc10041ff83e607fa22ac4ab08a9085e0fa8216810703ac041407f81d601fa1fec4ad07f9029607480a4814303a4050409f81d2027a051c0e90145120e2548482890f12a4243448189521202242c4a909090fe625683f88a1f152c28745638b36160a29ec59b0ac5144e2cd8512800f14f4003453b8a7a14ea281c58f0a0513762c784dc8ad717042b545678b82159a296c5c10a5916062e885808af717442bd45878be6161a280c5b90a01165e2e485ae8b2b176c2d543978b4e0e5a1bcc59d06f1164e2cb83788b2316541bc45478b260de22a2c59106f107662a381d8899715140ec40078996)) (q (ReplayFast.packedGroup 6 0x15be0fb8a9a876b08d41da44bd897a15ba3dcc13715f91ebe07980ef00a51ea607980f1004d1e8616a8a988f2b03cc07680708f2703cc076828700e1141607980ed01de00dc282803900661ed4029824d00e1141601c87cc82c3000454b816081af030406b85110a09150e05084f70a851e461ae81bd01b11e1e0d184828e7b09cc03842a7854e1cf23c1c319057104ce11e821e825f04bc0f181328f03052414f83fa8eff060417e80a30efe02023bbc319056d1dce18382ff04411dc614382528e0b086c38282090682082a3b4c4c516be10123b1c1510766131410f4761851a094a22fc30308bd1d5e16982b48ea30aac5bf4741854a1002125c24b04411cf60a7806d01110c261868309041512be0e384ae8e7707ac23943f386d6070c25043ef87de0fcc0a884068e6b0d7c0b1873386020bfc105470583320d9410582ff02c51766106825504120c1c1b083390546058a2cac21f044607861af81e08acb0fdc1e2454b972e120a262c2af080912d609f810689670dac25144b184ce2c5a257c36b1709078618081e088f709941198162889307041b480e0888f0db41b783f2886300dc003442d85a62ac21e9c0f301e200921d9c2a507d6054420243a386d203721d0c36502c50e561f883f3163a040a1c6c43b16a10e1e2208b5087030c0c231418d831a152a123c36703861124250421184ce094a0fec1b1079e12320f8c15d011907be24681eb8816123a0f3c0a70486009a027c04f165907860278aec8333013c5744197809e2b620b1c04f0729030e02781f080ab065c0ed8198809f12cc25a804f0816030c0fb81fd00aa20a4090850702c62a5443b83b30762042407c8b930016214412287a882c7013c25884af03ce07845ca80c303ee013c20681fd072e2a84205816300aa222c1fb8777107e224c18882b9085e1cda02ac1fd02c6013c20583d3096a12cc258838d070e07bc0f581e7025a05b41238055089e084441283f70e8a1d5c3ca87b90782105c39e879104d20b32108c211048e015422781eb009e102c0f3816d03de0f4c09681fd096604840b587348423091c02a844f03ce07bc1e9812d03fa058c25a84b3107a20641fb8ba280ab030c0fb81fd0a0e2a5425a84b300aa206441c812107660ec40848b9301f220cc00582450f41015606181f707021cdc0fe80c303ee141c54a84b3096a0ecc08480550762089412383971542156c540816f04222d8440e4381818607dc2d28a8b15222082123c1eb009e102c0f3816d03de0f4c09680c303ee10340fe8507152a058c25a84b3111a21045a1882d162205ac084873307660fdc43c421182c6030c0f781e1020e05041438b9e83fb0f4c41180c307a620ec027840b110207dc5494163809e2acc139828d166e030c0fb840d0ab62a040b187d516e21f8a0b1c0c303ee29f453f84b5095e0fc409b8194818712d4257816314fa29fc0618ab307e20a3409b87d9032b00dc08d40c3809e065442b8381071a1034172840b10d60f4c43381630ab616d42ca886f0186219422784b5096621a43c083a307421e4c0848211159a2b420cac04f081621ac1e98867081a058c2ad85b50b2a21bc0618865089e2cdc43487810742089410f8af3050e2b4409c87d882c7013c206886f081621ac0618865089e12d42598b0d0d562cdc3c040c3818607cc58685651099030e25984b5076604241e9804f10ce102c43588370b52147440f805582422c42027c055096a12bc02783f1026e2acc14680c314fa29fc08a811b024200dc3e740c383ce07bc1e9812d009e2cdc0f081f5103a04840c8865a80ab12d4257804f07e204dc559828d166e0f4c42e87dd03ea1e1a027c3d3095e07bc0f381e1088e1ddc5718191009e176443f404f83fa0f4c12381f7088e2b8c3bb816314fa2adc216847b08fa0ef402a81e703c2064425781ef0e7611b4098804d009e0c6409c803b0da2030c3824163832a102412381f707a622142d4853b02c510b60ca8409048e07dc1e98a7d0b5229fc29d842d02c62212216c44715c61ddc1de811482c7079c0f08191088e091c0fe83d3096612bc41d843102c610b43bd419583ce07840ca844715c61ddc1e984af03de079c26288810bb30ef43c144c5888e2b8c0fe84770e81111e12383d3096612c40f381e10bb210240c88447107622043a883d3088e07f42ec883b048e102444081e703c206441c3838108d22a8c1918b9a888f091c0fb84c5048e176420481fd088e11dc41f846903ee12cc25782b9059e2c04225474f84b209cc12944478ec6079c0f085d9032212d425984b103de1dd41ee83db07ee1d3c3b08141050e1dc422380ff0ed20ecc42c4771896612bc1c6838105ce112a3b1c1e703c217640c88409048e07f41e984b3096221fc445883d08ee1d463bc81f7096612bc39b85a902de14ec2258161059e10542ed45d9848e07f43b1888d0ea217643b84751896612c40f381e103221d443bc477183ee10a457f47518ec6091c0fe84690ea11d8e0fe8493048e1dc440942478f5e07f41e984b5096207bc0f381e110ce21a43b9840910d6064423b8681048e1dd41cb831107ba0f6c3c0852b0ec61d3c4328141050e2edc42b47af95c61ddc1e984af03de079c0f08867077a06443c1c12d0e751e061e98bb910cd1dce5c888688ea307dc446857510791d0e05687028e83) (ReplayFast.packedGroup 6 0x1c841c981ed04261dac20185430ede068c19b83d901e21b7406d876d05fa06040f580f30d9601f4071835b109e0d7424c85fb0bfa13542ee829502861d7c1f5874886b70e4c0f6840301e61b2c076872101c614fc1f387490ebe050c1ad82950a91150e0f2838903dd084e07886dd01b61db417e818103d603bc37e80f30d9603b439080e303ca0e240f685410ede123c10980d5033e04b439c421381da1c8407781bd0426213a06ac0d5053e05242a481d9017a13b427d8ac90196028206ac14901a915060a482fd0302068c2a080d581aa033c2a1454183460cdc14f814905fa06042a480cd09d5036e0f580f10dba03bc37e80f30d9603b4390807d071e07a407181e507121d9c06d817f02f605f439687590ea620b421f876b109e0a7c1ae8541091e11840c6876f084e1d6c19b82fb15b9150607886dd01de1bf4071840f0842107c3b2876f06660be42a541eb80fa07941c484a90f3607ac3b740db90721d9c41880f10dba03bc37e80f30d9601f41c781e901c607941c481ed03b2150427684fb106e17943ad80db0e5a00642cd87651066123c232876f07520cdc2c7876b053e0ef40418739007604d206dc8390ece20c407986cb00fa20b406d829f0ed520e6076872101de06f40da884f087e1d623b3c0ef0dfa07941c4819b03461d4c3b3876e81b703c436e80ef0dfa03cc36580ed0e420e3c07181d90a8213ec2f288370eb60634419876506660be406d8548906f13ec17d84569067103c20e876f066e120a418c0f30d96051c0a4872d105a1daa21ec38f070607a40ef843d1033206423047a9887e213a3b3c41f091d10fe1c7838303be10fc40c8b508ba7084c247453f872607b41f4840288fb029406282c5002e149222bc01b0149024620f841d01210d6600a824884270e0c0ef84091031036e06780a0804b03cc07887a9075e009204cc02d00321eb203ec38303be119c06d84a1042610fc21e807d01da03c41c481e508ce123407980e301de0e4c0f687210d961dbc37e86dd0ece1d64254833703460264179835902f606d43f984770fee116c203876b02920a7c2a4407d88ce0e0c0ef84a1084e128c1c481e5091a03b407180f1062a0c6418b86d50e8612a403e80ad0eaa025c38f82f305b716442c082da80fb12a407680f301c603bc37286b90de21bec049817b036a0bcc16d87f30b0a15fc23e84fd0a7e151403e80a28427036c10984670706077c2508427094603cc077882f0ba6115c3aa80ad0d720a7c14a86ff07ce1bda22bc6d505fa06041c481e508ce12343a184a9062e0c5407980e301de0e4c0f6845709aa0e642ea840708aa11e42a48781015a1ae40a486fe8f0303cc07686bd02921c8a2e9c38903ca119c24687430daa0e0c0ef84a307b2128421387810ba520be07680ef0e4a02b4380474381da03bc3a1478181e603bc3aa80ad03721ae4376829f07d21bfa3aac0f301da1af414f82950e460f9c38d46d581da03bc07886d5015a1b5a2e9c1cd0396073c18b831501da038c077839303da0bf422b84d5073217542e1840708aa11dc1fc8723015a1bfa109c4670706077c06d84a307b21284213838903ca123407980ed01c60e4c0f680f10426101c3aa87210d961dbc36e876d0ed612a40d1818105fa052414f85d309fa177406680a08eab03bc37e45d38bae171422a847707f1084e233838303be036c250842709460e240f2848d0732084a22bc4ab03020bf45d8845684270f6407980ed01c603bc07887210d961dbc37e86dd0eda12a419b818105fa115c2e985d50b7e1e043b583e70ebe0d6c14a84d481b70e240f28467091a03cc07680ef072607b4078884f094e20a439086cb0ede1bf436e835d066e036c10981450292051c0a187390ed61cb43988b65080e0eac1d683eb0eda1d6c3af82fd00360a7402f8b80842703bc37e838903ca119c246876f066e068c076872106ba06f407886dd01e61b2c25380e3072607b43aa81d90bba17f42eb849b084e20bc3b584070732084c3b683a90eb60a7417d8548842703bc37e838903ca119c246876f066e03b4390835d01e21b7407986cb0cfa129c071842905fa1d9c26a8459053a0a5423b875b04261d7c10d885a905f038c2ee85c501e21b7407986cb071e07a414f87810a920e6417e84630ed91d56076872106ba06f407886dd01e61b2c253838f03d2038c0bf817b030205f439687590eda1d4c416876b053e20bc231818b084e11043b2849b0ece0bbc3aa482f87320ebc1fd875b0b860bec26a482d872607b41d5840681b70e240f28467091a03b4077884f10521bf43b781a30e420d740de80f30d96129c1c981ed07b2100c3b583dd02920a7c39880f10dba03cc36580ed0e42038c0f681df0282016c06d875901fe1cb400c817f0102134c26540db812605ec59a80da905303b407784690e871d0c39345d984d217645d548258ee6058a411c1ed03ca03bc0798ba8904307dc0f988ba849707dc0f98a3481d3202c12540e581d20394169809a903f07d41138b30903b04e41f14819881612820c5c18b08421192046c1550119204e133825482c304840b08118901f00e4003480b84420a8c11140fd954e03f23f1c1b1029604aa034c06902351f763c1831909fd1f6612a82a104ad1cd619d820b05521cd23eac2b7157211aa3e7cad304211f2e53e85b715a1))) (q (q (ReplayFast.packedGroup 6 0x36423c81811669035e0768811071e07a4248835308d21cc439381bb00ba036428985fb0936109c23080d684bb0e0c0ef84a3007d084e146825681af03bc4068797004a0ee407180f10ede1c0c36f8779065a113c17e880701ae0ffc3ba41ef807e04dc1c181df094207bc3e680370236149c545840910221ff454887fa83df0e0c0ef84a307da1e520dac14907f104b63a5874d05fa035e0a4829f0b9103062498434807f00fc0608033023229fc01d81e503da04ac32d8a7c81830094049c7b500a309bc12a403f807e024c02880248127047407980ef00b21ed402380430de9014613787b5023e1fea01fc815036a00fc02887fd01e607bc01283b901da03bc07886bd0d861ad435c86d10d8a0d541e783cb065a06f40cd86c70d9a035c06082970126142c5c780bf8ace0972028c1e501da03bc40a80f3036a07bc01f8797004a038c0f680f108461af436186b50d721b241aa83cf07960cb417c86c70d9a0a5c2a3812b157a00ec05f403f823a03bc01280f30ff6047c3da826f00b10096077802501e600fc08e8050807f07940f6812d007d07be36784690da106d607986ca807f00fc0da4025804a00fc0f681e5026220243da8123036b03cc361403f81de009440480f3007e047409180510f6900fe0f681e5025a03bc01281350f6a00cc32d81190dd614a401f84c8826b03cc077805080df03cc076806e821b116c1d840db975a1c8204cc13701e603b41398075013101be09b806e813301843e6407d971a1642012c0db00fa03cc07680e301de07941c9838903da1b5401286e50d7a04d404c882f030206d41b8829f052a1c8c38d8403021a0fac0f783d9109e1c443a181bb0286068c56541b581da03cc01286bd01b61b5407786e5013220bc0c082fd026a0cb407181b5109e0d4c1bc81b7002e02bc31e84c6836b04d406d86d5013220bc17e80ed01de0094372832d01c606d41bc8181015e03cc35e863d036e07ae00b84c6836f13f405241b581b603b4012838303be0d3c1a8871f0e3606d414281b7088612820dbc49d071e0e0c17241b58706077c0cec443094904361c981ed07ce100a04cc13501da009406d80ef036a043404c834f06a61c7c21e884e826b03b401280ef03ca0e2425384a9109e174c393410d81da009407786e501b61b541c781e905f20bcc17d871d0e3e1c5c21e884f026a1e040f5810d08c611940c58441083a1c4c38a8743033a05f40db859c821b04d43c080ed036a03cc35e8399075e1c2400c817f010613a428f810c83d703b407986bd01de1b941c983890076011428a8718826b0e4c0f68134836b03b407986bd072607b414f829d0e461c5c09ac3a9080d026606d80ed01de0094372832d01e61af436a80e3072607b426a854706f217b455e857909fa02643918407105a0ea4384871702fe115a04cc0db01da03bc01286e5015e0cb436a807d03ca0e2404c840f091e1d0c2c783bd0e1603b407786e5034604d401d878c826b07940f68134813303b407986bd01de1b9431e81e507121e1c393848f083a107c38e871302fa066c22b847c804b0e240f28025091a07ac39d4025842603cc07780db015a1ae404c86ff053e052407681eb109e129c0da83550daa01f4071874308e60cac443888f07ee21ec012882f03020bf42a484d508fe175422c402581e603bc35c80250f5a006c00c86f3075e1ba2109c0f301de036c05686b901321bfc14f814901da07ac42784a7036a0d5436a807d071e07a407181e507120f6424c85f90bf616fc1fd839906b612343a1832b09aa0bf4417821308c90d6e0f283890e75084e20785f50bca17ec07180ef0656120c26a819d05f21bbc21086f8813303b407781eb109e129c0da80f301b602b435c83550daa01f41c981ed01e2100c20383d90732150c24c874308e617dc2fd85fd0656221c2e78213105e20b41d480990dd1084e07980ef0d72038c0c082fd08b2135423f82950bba1bdc0a183eb0dd907ae0da80f301de036c05686b906aa01f41c781e901da038c1c981ed03d61bfc201853f07ce150c37686f700ea084c3a1814300ba0a543ed87e50952127420587e108c21f7c417845108a62e9a0f5c1b501de036c05686d500fa0e3c1c181e903be07ac1ad839b105e10fc37880930ff2127440c439b87b203cc07780ad0d721bb402e829f029212b41aa86d501c60bf410984d50a5e04ea1adc0db015a06d41c181df06b507ae0da80db015a0e0c0ef81eb06b71294213835b105e084c06d86d505fa060407980ef015a1ae414f8149095a06d41aa80e303ca0e240f6854909aa175422a840f091e04b40d0435b8706077c25280f301de02b435c829f029212b41aa86d503d2038c0f2838903da10fc21e86f10df6024c0bd87f305e61fd41fb87ef08b6123c3fb8b630e8507ae07980ef015a1ae414f84ad06aa1b5407183d907da1bdc02f821303d620bc21f843d0de21bec04982f30e7d07ae17e81ea842703bc0f2838906560c9c38186f90832123a0f5c0f301de1ae414f8149095a0e3c071839309aa15141bc85c30ad213bc1fd827901020e641cd820f002a092437941b581e603bc06d80ad0d721b5407681cd037a034406681b9036a213c37686f10a7e10fc37f882f053e1dfc00c80ff0dd1036e07680ef0e42084c3b580db037a06e4427853f0e91036e07786fd01da) (ReplayFast.packedGroup 6 0x1b5c07986bd0032051c392802507720e3c0f4846108ca027c0508083008601143858719079e1d0c21b843b0872103406d80970ff1028607680f30d7a07a41c78465013e0e6407886d70032051c0bf84e909da13dc2e183fd0e460ea40558716813f0a7c14e872307521c5a048c059007e00941dc838f03d203cc077882f0122119405086d50d72027c05f829f053a1bfc1d486f2817f03cc07786b90dd200640a380bf0101027e07980ef0d721ba400c817f01da1b940f4838f08ca0e641dc80cb018a1bfc0d585c309f6027a062c0f301e20ea4016879e817f03cc07786b90dd200640a3817f03d20e3c232839909d213b427b85c307fa1bfc1d486f301570bec05240a1807e016441781e9071e02442328399004a0ee4050818d01e603b407180ef0daa1ae431586e50dfe1bcc0588355095a052414f81ab05f6006c2e184ed0a7a1354041822f06520c9c0088aac814301641c781e901de1c04048858280b303bc02c86fc80ff032c069872f0145017642783e70945016601f802501e603b407180ef072607b407887210dba1b2c05580a1018a033c3b684ab05fa01642058093109e06f406a876b01ae0e6420283d900fe1d7c1d9874902860174265852d027501fe071803f01da1c8407986cb01e21b74067876d09560bf406280ab01de009402c840b0126213c0de80d50ed60d7405083b9052a017c03f81450e720f2c3b7833709aa17b4243407f8996152426980bd00fd016607886dd019e1db417e84ab018a02ac07986cb01da1c8401f80e301de07941c480590ed6150406a876f037a122c237884e80b303b4390803f070603bc0ef8059037a06e4427874907d202ee251840d0949016607886dd019e1db417e84ab018a028405580f30d9600941dc80e301de0e4c0f680d70732101405d85dd017e17bc39c80430f8e01641e4876f066e121a05dc0f10dba033c3b682fd0956028405580f30d9603b4390803f004a0ee407180ef028a050c39c874901760f341f4876f0eba213c19b848705320d745cb40d789560ee42d384590ede175c1e585dd028a1ce2067c0c5014202ac07986cb01e21b7401f802507720e3c0f480e31072033c3cc846507320b943b5858307521cb401680190f4d033e01f8839018a028405580f30d9603c436e80ed0e4200941dc80e301de102c049884f094e033c3b5814901aa17741b982f90bde1d94243841d0edd033e07680ef007e102c04980d7109d031605080ab01e61b2c07886dd01da1c8401f80250772038c07781d702f606040be806f0eda1d4c21f884f06ba031420f84210ede1d9419b82f9090e16ac2f68043008a135439c875d053e0f343b540c581e21b740c0876d02f601bc1c7838c814303c436e838f081e02840bd818100de0e343b640a181e61b2c0628739028a02ac07886dd007e038c050837706e60bf4572876d0a1a20e40ec40a18712103c07986cb018a1ce407886dd071e16bc3ad80a1066a0ccc3ae8765040a0b32050c0f30d9603c436e80c50e7216bc3ad8043028a103c05580ed0e4200fc1c780e315ca13d4284850d003213dc39680a1031a03343b684ab03b1031620780ab01e61b2c07886dd01da1c8401f8025071e07a405d876f09520cdc05f81d5028e0524396876b0b060f343b6875d05fa0a64022878901ce142406784f7014102fe05d876f066e03cc3658025077204b43b583cd0eba0a6402280bf01e61b2c01280bb0ede04b43b583cd0eba02ac28580c4825b0cdc25480ab01e61b2c07886dd01da1c8401f802507720e3c0f480e301de150414f876d08ca20e41cc81ab0b8617142df84ed0bba04b40bd872d00de063421f875b109e0bec1ae8592817702ac07986cb004a0f2c1e7876b0eba011419a80bb0a161e2205dc0f30d960a7c01283b9017d02ae01f80ed0e4202ac07986cb01e21b7401281d103a6067c05d819b03461ce43a9876f07961dac0c5801907361cb42078188831703cc365829f01e21b7401283b9071e020c3c284ed05f20bf42e187650eda0ff41cc818a87371d4c07986cb01e21b7433e8019002e132428d80f70836209a1adc48705322e5a172c149053e1e3a12ec3c9105107be14f85c10355026614c8045099e151a048c03f004a102c20783b901da03bc0788093109e024407680ef0dca06f41aa80f30d721b541c781e901e21d0c414832b0902178c2f585f10b7e125c24c842707b2118c1cc81ab0dfe0eac1d480990dd105b607880ef0121035e20480d6825b00640bf80830176177206bc38f03d2118c07986cb01e21b7401283ff07560ea43968099805a00643d687ab09261e92049c38303be035a037c03f01da03bc3ac8715015a1bc201fc02501260954012803f0816204412c82670ffe07cc008859f03d207940f681df0582201201fc25d007e07bc3a480ed01e61c84365805d01321f34146875e807f07941c4803f091601ba01fc38303be00fc06bc409094101be03787fd102207a407981e50ff605b40b586c480df09740f780ed102a00941c180f303be035c250806f025a1f341468074825b1e5c1dc843707b203b407180ef01e21c4436d86ed06aa017c196874707ce04b2037c0ed01e2110c22287e7012e01bc02e87cc81af0f6406b8811004a1e5c1c781e90e620b9423283ff07e10b960a180ed01c603c439486e10efa1dec1aa805d0372)) (q (ReplayFast.packedGroup 6 0x4b60b580e681fb146c29c80e781f604245b6815e81c7044401540db8122080a06bc3390682095206ac2850445034e14280cf84ae165412940cd843203161398b2b04ad02ee0f983970aa602ec1678080817f08f411040bb8fe20802030c0610b5102c609080fd02c102be136816281570c8c00a40a382d60c6454640a183c2095a04fc039125d026610e82cc812f0b0404040938aee1dda048c31104b20952041c259044a01fa040c1f70bb501fe0f9852480d300dc034407d846211ea025c033009501be17d85ae80c307d4003405d84ce1f3a02cc009164101060fa8b0e807f0c0c1c34025856607c200dc34503f9005e1a48aee802b016407680ef007e009400a840b002e02b4049884f06a603cc35e832d00de1b5417e84ab0772038c04c8059007e005c05680ed01de009400a840b0126213c1a980f30d7a02bc196806f0daa060417e84ab0e32006c04f80ed01e61af40718723053e01f200dc0ed0c7a03cc0f586bc802f016401f80ed01de1b9407986b90daa006c00b80b10c56131a00dc0ed01de00fc01280150816024c42780590dca0d5407986b9081e01bc36a818105fa12ac1dc80e30036010437f805d03a6051437583cd07961bd41ad874280bb03bc07186d501e61ae407686e506aa010437f81bd012e0a64048825d0de901060a4829f012d006e01f80150816016418a831310e10056037803f00b21b540c082fd0956009407980e301de01841aa80ad0d72005437f8149053e006c3758041012e0cac1948743079e1bd2020c0ef00b200fc03080ad01e61ae431580b103d61b5200dc0ef00b200fc03080ad01621b5402e8329064e0c4c37c801b007e016403080ad01de03cc35c80150dfe0a7c0a4862b016201bc36a818105fa01fc06580a309f2134c0418041098d006e07786f50c5603cc35c801b002e1bcc2928205109101fe07980ef0d720a7c0a484d080bb03cc0778059007e018405686b9002a1bfc14f81490c560d54058806f0daa060417e84ab01c60de427781eb00fe020200ac0ef00b200fc03080ad06aa01bc36a82fd0956009407180bb00ba1ba4050837909fa03cc07786b90daa060417e81e903da029400a801b02260eb437940a180b200fc03080ad01de017437480f30d7201bc36a8181095600940768299052a0a7437a86f70de60f341d686eb0142051442781bd018a024202ec025007e016405680bb01e603bc35c835500de1b540c082fd09560e0c07680e303be02ac14c82950dea1bdc1e48743017e119c234805c817f02b407780f30d72038c36a8355017602ac14c86f507921d0c1e681a10032051c1dc8091090a03342f484f7014502ee077832b06521d0c1e486f4815700640a3809780fe0de42778080812303cc07786b90772038c1ba82990dea0f341e481a10e8617742f7848480c301bc01f80590daa060417e802501e603b407786bd0dca0cb403087090032024404b8299053e1c64391809f879a1c2c0cf804309e9024607680610e1201bc02c803f004a0e0c0ef80910eaa02ea048c6d501da03cc35e801901de1b94196818105fa12ac1dc80e303ca0e240db85ef06f20c5c048406181da03cc35e8025072607b40308781028a050c3858711079a1c6414c809701560fa4202406180b203b407786e5065a03cc35e806f007e1b540c082fd095600941dc80e300c2213c1a9809f0e2e02fc062809705320a7c14a87190e461c6c1e683c907661c2c3a18711033e12140dd8b6e812f00fc02c80ed01de213c06283530dca0cb403786d505fa12ac01283b9071e0e0c0f480e303ca0e240ef80f109aa17b42c7874309161034275817905d2025a062c1e50712119c2458828817f03b407986bd01c60e641d680be813f006c14e807c80c3016407680ef0dca0cb407986bd00de00fc36a818105fa12ac01283b901c6027c0308399015602fe0f7872281570e0c0ef83ff0175018607680f30d7a0e3c071839303da02ac391840501420f643aa83e90e3615141bc87110ad213f40db806104f2115c00a820f04921c5a055c1e901c607b414f8379036e0054089409f81da00fc02c86d500de00941dc838303be0dc41a8834f0e361c7c04f80a10e46067407680f30d7a060417e838f07260f6414281b50b86171441b81b706b21c5a050c39303da0f9c202409f81da0d3c38f837107720e0c0ef8399013e0ff439183ff0339027e076831701de1b9419683b903ca0e242de85e50123163c3a1846f091501be02c803f004a0ee41c781e901e603b407180ef01e20244056832d0d7a1b5c39280a10156063423285830e2e0e6404f872305f612b40d585c3106e13540bd83530f5201ba055c0a100b200fc04880ad01da1c941968025077203bc1c981ed081e102c049816d109e1d0c1a988290346121c2f185f1015607343c0849907560f6420240ab881e024401f8059015a03b4392816d0e86068c19680250772121c2f585bf0bc617c4077840b0126213c4148353014203cc35e838f03d202ac0e58497084e118c1cc83ab013e0ff439140ab881e024401f8059015a03b4392816d0e86068c19680250772121c2f680a101da03c436b80f30d7a0e3c0f488370e2e0ebc20484628143016401f8091015a03b439280f10dae03cc35e80ef0e120064050840b012605b4427882907a61eb2050c03f00b2024407880ed015a) (ReplayFast.packedGroup 6 0x10d42e580630a221e420c1c0130306064e049816100c227420b0c06102c2004c4b3816100260184049817b135905860f9806102c206e41cb852b12d2064c204897505a2083c2ba428f86ce04ea0dcc16105a607cc0dc8396832701840c9420f86222d9c12b4161812601840b089ac840325ac4de8313139d0586030816083470edc0cdc15b0805058604989bd12d607cc0b08ad7139d0586049840901ce2732030c19b02c201840098986833701840bd819a80c301840cdc16101260be450c418385a617343a7819a82c3058417c818300c2004c4bc4061807207cc030418383e6068a0b0c2f901260ca44f24101821204020acc1730f41024e04180d3012605641ad801302c204e401c81f314f105860508083127105661ad801313d1024e04180928117056404540c186ce127a049c1f3014224a42d48431002626a2041c2f90106024c4ec8313010607cc4b6897f00260582041c083018200e400981f305390306041818301a6024c1898a031056033c050827303a22502041c18301260304041801303e6028456b89dd126a04e401b8afa8107004c04141f996a61f0a060c9b702e60b5410089b303f2102c4dc80c10b8e1f0a100c3d90741060e17c818303e625c40508a7d123e06d653f8195827206520c1c3d9050a0de412b825306220964147412d80260b04096831481270bec1008183081a0d8c141827b04e6015404980d30072028410781b506620d6418b8111021e0b7420285b906460cf41e8435983e622b446388a500260dc2198c1f31649060e050820103e624bc4d780370026020c26489d50a52060a17dc14304020be44e940b7819602da100c2f904010b7612a801504d6058a14ec4c9041f14e4294838c8403083c009801108120804471805106222aac4da420f82da028420480db006e2d6a100c1431361028e16082008127028c00980928147028c0f9816112d9028e14e8409081a024c213814303e6083c17d8319014602840698925134a00d40b283590aee17843c1877708d611b415e8331092a178c2bf82dc86b307cc00340a38582028a17dc9a701cf0b040b580e70aee155417d429d8812064e14e8972812710344b3897f130e102404940ab83be0e240f281930155024e4c1839b0582024a0bec17d01f10cd60c38380859b006444d416581ce16a20a1c2cd02ca050a14ec2c101b5050e0a1829d014224a20b2c2cd02ca050c14e80a1125d0c4e0f98ad684f305cc13c41ff806a032c0ff84c284f3048401c8ac282cb0b340b241d584e61ee20b2c143002607cc0b285a901b610c40508b5a82cb050c0908279002607cc19a817305aa2bac0b28313072e2afc15d8aa1089a0ae4212831103a90cd60a181f3014216a428e84cd06b200dc48f4279828607cc0e282790286028414e893485fb08e422e83b084f3050c0f981c50286048413c82fd0a3614a45c98109020604dc08a42798812028413c8b5a85cb00d4065833509850b361728142851f087c1118225059e15445d9410d88b604341db815b1689036e0f980da83ff13cc04e41f986260b044da414383f202840a181f303fe29f453f8039030624e20fcc14303f20ee416681f3049227a20ffc2f90287050c4938037135207cc1c885a8828726a44b3837503e60a1c3c9821f04460894167830115ae26dc1478aff0622094412c80af11c600440918033028607fa0c1c1390235034e14280d30446060c1c1838f0f890d8e0c1822281070a141b1821f0106094a1bac1f306e902ee16080ba838f071c1f684b287431fec06989b2873700e41c8c4cd0a760e365a0811a870f09cc1f143798fd2034c4c0437586ea279a1bbc5ad07890dd612489ae86e7048408b412d8a3a14ec096437182722a221b1c0d3050a141412b435d8f12143c2be428f85c60a3c111435b807205b21acc12103990ca601c801302d90216042805283130ca4190831f03110cde09c8ab4866b140405b432984ae060412a431785c208ec110420389fe0ada048c091040502863c980a0862b15dc2aa820196b20802189c2d501010bf62a98aa105f72e74048c091056d0be60f9824885cb07cc0e242cd850a034c12983890726208c138429d824209e600981f3006e12dc25f8a9514fe0732131c24d0b2909761708220837707cc0dd40a18ee20a1c10f80a1044509262d484cd16d22a12117c5670b250876090821983fa14dc54841fd807204620fdc03903a507c6295818a83df00cc01c88e483d700cc26341e1820604dc5dd41d983162abc3ab41d783ea0e5a0eac25508ea0e42039c07304ad074e0fa84c683a304e40658068839b2b7c5c941bb802606ea0e5c26d00ad07160908a7a837700dc26341b98a562a84062819c836f2c4c0ce417b800205ea0dac10516d6040a0bdc2d303ea07ea052c035098d026e04d809d02f602920bec17d078906ae0b9868e83470b4c58241a18bce0672039c08500e60d8c038419f863215ba0cec2d30431066e16984bd0ead036e1cb856f0aa6036a039c08500e601c40e280de83170b4c10b4189815e058c13d82528307095c129835f0b71060614180ae82ff11dc235417d8b2e1462063c1f315fd015e063805682db07cc26341618072131a057c263015d057e0838183020505260888104828f05cc5d7414584ae1f641d04143969e153a09dc1c70945039e28e853b01cd)))) (q (q (q (ReplayFast.packedGroup 6 0x6262c085f68303082410582a1000d05e64f9816b14a504ce0e4813282e30e2c1818221052105b60ed81e30281053e0a7808882c70904105415185460822099c36f01bd04c607d89f5024623ba07dc121023e243a07bc2111026015c17c40f383ea179c5b040f183561f0a077c2e3044503b607680d701de0c7c1a540ef868e0cfc12a40ed867a0d1412a40e7847e0822027c36504120a8402740e389820462003c00705250366003815081ab001c09940cf800e039a063c0070341030e00382628167001c06740ab800e0622047c0070301020600385d880ff001c063407d800e1c1203ac00700f9013e003804e80df001c0cc4057800e065a01ec00702c500c600380c2805b001c141828502c60d0c016402f84ce0832016c3d107ae055c2624015811e038a008cb270101001e00a80ab005e200407b81f5000e03bc0798ae10062004440180570986089454f8b270ead005600380ef01e62b8401880ab005e004407b802d007a21b442f82d3002a14a410c800701de03cc57087c901da01d410881371776220a01ec0ab005a03dc00380ef01e62b84018801101da00f4160873d0aad00f6017800701de03cc5708031007900b6055838f070600bc175800701de03cc570803100fe02cc016803d81ee004401e402d81ee032c00380ef01e62b8400881f505ae00b42ab82fb03fe09cc0b8821101da03cc36080f10db207940f6806f02621c3a059c0f700fe032c00380ef01e62b8401880ab071e0e0c01782eb002203b442f87c903ea00b416086c1008a010c39582b30e1d00f642a803d106901fe07b800701de03cc5708031015600bc00887d30fc207d416b84bb09860bec5408a9f044a1f5c15a82bb01ee0b5c07980f1004e085a018c0390061015e00880f705820bea01ec1f703f100be1c1838f01560ba406a80ab0f26077c0f4817903da2ef200ac011099208040fa88548023001c07d8011001e000c3da82490f75004600187fb0492205a003c007053a0e3c1c183930712004402b82708023001c1378015002205b40174011805e004c00887b6802b00e400a803180661ed2017c2bf1092001c017838f070603cc076807f0f262114173803100e203dc16980f301de093406c8707007a1b4a03fc02f006207dc172402f8f7a0056003826f1045001e00380150f5e1ef200ac1e503be0054003802f03ee2122017c007005e00c6007881a805f001c172800701ee1e4c3ca8255108a09cc188842d109100b607b84c30a0202ca003c0070022004c3d787b6800f03dc0f281ed031e00ec003802d019604ac18a402d800e063c01781e903ca07b40ef880500620afc016403183e600bc07b84bb09c20b3c169880101aa0884111880d044a09cc09c833700fe011c033402d83be07940f481ed01b22012003c18f01ee07a40f281ed03be001c3e6879304aa00cc4008311062e2012003c18f006207cc07980f104a609cc03087d70f262154003855d042a089411482270f46218c088802c831f1ebc3da80f703d207940f681df0072063c3d887930f2a1efc1398b030f81063e0f9818f06220a9218ac31d062902ce06580b2863b03cc07680ef063a1b9c02186be863b03cc07680ef0092011c35b431785a6036218ac0f301da03bc38686e3008a1aea16ec13915f508661398556826b047c10c40f781ee0b743fb40158622005207dc0f301de2b8207bc7eb0fd205ac18a853101ee03ec08e800f026a1eca18ac1e903be042408280ab02f10b963ff87d105ca1fb2189c31101b1085e3ce8217163e089410587d085f707d42e842f984ce0822055c40d01550b7620580ab870602aa160c2d305ae21b215fc311031d0af60b98b8e856707940f684b0854b1ecc17287b4853b0a740f681e502550a760f281ed1505063e0f281df002b063c00a4293858e0b240b1423d86ca0ba20a6c105029a041a0dcc14f028105560aa812a830b06bc095415d85660572057c1850371015e09a8163015e015a107cb4b03f908060fb84c8839f0ddc08b41b9860a2b0205bc035016d068641282908267035c0994193854a0fac5bf418b879a2d920c1c5b515f905ee180821e82c30d24064415d82ba02220a8c1bf02a2030a0a2c3d507a206c41a1848a82670bfc0a240e786720bfc1af816281cb09a410440db86320b92048c2c1012103660fb8572818f1cd4106409b847a0eda04bc273049d024e09980bf047a04441b283b706060ba2048c5770aaa0242031c287044501860308063012625a2030c09300c6259c030809300c6004c073840b12e5024e04b809300c6262c04d8097818e0ca40318061012e102c4c1409785a2025a063c06100c60ca420689848137024c031897d0126018c03081f31526102c4ce406380c605ec06d406381b60b4c063806108ce07cc04085a5072e131c15f82bd09e62a7c29580e5057206740c58351052608a418e858d0b0e13f426b85450136073c03180d881b70184063840d01260802063c0db03e6031c188825704e60682063c0db05a6031a06dc09302c227940b080610126036c160840b142d036e00980da82c305841ad8013012607cc56b89f882cf171c2194161881a0186030816112ee01840b089c102c201844dc816100c2004c0c982d303e6060c16082bd13be102440f89e102e60b4c2ad84c7175e2afc54084f10ada059c22c819d013a) (ReplayFast.packedGroup 6 0x7d40018a4f1186243404b89cb03fa14a426e804b00b201e4038895881c7033c180825900aa07dc0fa80e304d201a404b81a90b62133415441a983ea07dc02a8a4f149a0d9c2b281ed14a1038e067830101c60b8c03440e3819e0c0402f805503ee09a403480d306ce038c4888a6514ba298c52f8123092606b2071c0e300aa07dc069840104d201f404b812f0131038e067830100fa2e0c08240cf84d2038c105834105fe00f41b380cf00be01540fb81f514ae293c4868123025e198433484690cce196c0d4848c832b1acc1ed8696818311a41ed8690816f0eec331407d816e020403e4097812e244c08f89fc812f048c10c407d83ee042402f805500fa29b40ca8a0080ff017c1ed83df0cd20a3c32c407d80fa03041af82e5016e01fc17f80cf00d2025a03fc07f016d01f617280b704f601f2060c0c104a1054e065807b0c0103060fb82e501a602dc084805f00aa0b3c12c826504be08a40cd80c105ce054c1748295032a048c478429594ce29ac4cf829501e22872174c005023216b40fb86630cd2198432f846907b60f1c53342e783ee19f433f867b0d060f6c2348a67122a1a04091801b0cb5054e0a98aa485cb07d40fb8055149e04240ca89f285ab033c10642a983fa272a14aca6b092629b213bc64f0c6a02b4354427180be07cc0fb8a3e846f07cc0fb8a38816f07cc0fb8055146e04240028003016e27b20f4c5a3140d070e13d82a9043d06b60978668832b001400180b6826b15842bc82c281c701f410f40b78242038a04cc6630cca0e74328405f826a02dc069840b00aa02640f18195035a100411480a105ca09c4055803d069a0d7c1b2836905aa070c25581f703ea08dc11f820503d20b9c34c86150d4a1a4c32482f701d60c9c14a805f0b2615ac13b41e983ee29844af8911118a01ec0f442e784b60b9c1fb844f14d10b9e537844f14bd0b9620580b7026a02640ca805503ee034c0f181ad08021aac138803d06ca0d9c1b486950d62192c1ed89611342032c4ea42718e660262114c2e30451096e5358a7107ee298a0d6c235034506560f18303007a0d941718b3d08bd02660fb81f30132103451e4099816e028404c842703ee07cc0ca89c5026a02dc02a895513260e8c065864b060602ac5b98270813307dc0f98195138a102c51d8135016e028404c89551326015406583a30c8610542088639035a19320cac1f7081607cc51d80b701a6015409a836504f6086c01e830305c228f40d1819483d3183c20a84110c1206b430c419583ee07cc51c8a370e822e6451a413586f60e143e240ed83e607dc4c940b783ea07dc4f981f503ee015452780b7121a102c5298195142102de0fa81f703e628a45d5826901da01bc104409d9316251406589bc812f08c4104406984ca07a202ac05508160b9404e805505ce07cc0fb89c503e607dc51d80ab1212281c09a89ec80ab0b9c0f981f7147e0b940698a3900d2124c21380c100aa1a0a034c1f705ce07cc17280d31472027412d82270ee2264c4aa8139138a032c05b80690622025a05bca85158a02da12dc2e705ca07cc0fb82e3147908be117825a85cf0b9c172404385d2010c022865c85d318b4023862485cf00bc13381e3019e093c10d82f885cb07d40fb81f301ee28a216ac35f06ca093a0bdc6790c160114315409d86020bfc105809d02f60b0417f830306fa0e1419182d501420e8a16ac1f703e6102c51d86430c961044238864c813b05ec0fb81f30582034c51c899305c228f4181837d059e095c5df895505aa192c4e2813904e61e2c31b84e5095e13cc327842b01390b565bd8449020d053e0f981f704aa2efc4aa8a390272053a0bdc1f703e60b044c9817b050e255406589c482f705ec160c1f303ee09ae0fa8a28839b202c0e68220844f09ac1134271807a09c41af824e857f00dc01c892a813f00dc04f41cd847200f20d5c11f0066147426681cc830f00fc0c381ab04410ad61d38b57158d0ace4798121123503d607a8a8e836706cc0b042b1848e0fcc11142ad82d602c2152c01303e610c2026c04d15cd0a7655480e51756035c183828b007903be12e821f01de01d401e8ad504a109fe0828107021204dc13f4293851200f2142c00b001e226212ec23304b909fe3e58af507490726065864882cf113c16a817302ce2ca2058c121039202c2131c57f05b106d60da85348383139c29c41a383460ec206fc1c101bd00ae1c5802a82e30c340b840db83ee036a045c0371675008e1588023011509862d484cd1675085e3b1810283bf01dc03881df042e2dd211fc2b1010d077e0ef8b76847b04dc542422985c200f2113c2610079086609088f0842f0ab4104421582ae1012100c33b06be00f20cac16b024a2a440078a96806305dc0ba8030829f19c430982ad029d062e155818a8307065409c81830a4507fe2a98aa10145013e11b804e83f3136c02541ed86fe07b20f3c2b10411043e01b8372814f0a0c13d8089800e060403a820c8057090c0f380a70112043c01541ed85120fba0f4c25f0079079612780cf0445078e13d8b3e83bf0a8c158807083b709fc12941c3844208f410f404f9692013c10f413d827a0e540e18106839300045a641ab861a118200ac245002a2d520d0cb33167a08d40274199808214cc3e14197806a032c16987dc831f05ac007811f15d5)) (q (ReplayFast.packedGroup 6 0x6a02fc0650212000c0fb80990c421a2c02f861680cb042400181f7089a0e7404c86150d12187c02fc0470599001600b800503ee168c50d405d80be01f402e810480bf07cc0fb805b147e25540698a39044609cc141805f030628f202fc22100ba041c08281c7089610240b8818c80bb005c0f9800503ee05bc0f4405b80be088c02d8003041a0a0c139805b00be07dc0f980d3147207cc0fb89c512aa212c42380170006001406e899301961e2c32086450c861384273832f05de148c2dd811707c60f9414b83bf06ae08ba02dc0d30006094c06b827b0506031a02cc24f04fa0a4a026c2af05f101260018049009a0ef41e08688809b000c34683bf0d59005e00b804c8093000c33380b70cb9010e021860d0bfe0124302404d80b201340f981f70272255202cc00303e607dc0fa87711451013600b81f303ee28e40f981f701a609aa00bc0170006083407b82cb03ee07d452981f703ea293c50882ad13e5012e0018007040d005e00b801b814e088a00bc01b002e086c00182508037005c001823105a9005e104800383e6005c0fb8003003607d41118a2880430fdc53240178036000c1118016803b25844b2849312c5005e133826903ee07d4527890d0246005c0fa81f704ce293c12f82591422008429085a1078e0074529847714ae0c8403489cb041e105c2098309000e1a6a010c1f703ea0aa200ec1f503ee28444e581f703ea07f42938a8b081229543e1899a802f095c001c1f703ea00744e5801704d2000c02e837b003a07d401085990192069c098865a804300740fb81f500060a2c126801712b20174527826906da0a241bd82a104e609640108a57009601344cd82cb0196122404b8a52809b07dc0fa8a51149e2d54526874107ee07244cd404b83ee07d44ac890d1186021c02d807b0bfd0086126800306d60db413b828b003a07dc0fa895908ce005c134800306da0dac1be834d003a093400d804b009a188c31780cb01a20082026c1f703ea01343238645065a0c6c2c4858105b20bc4177863f040a190a026c0cb01a202b4010869e8097012c0268645015a1a7a026c04b084e07dc0fa8429085e01644cd80cb009a192a02dc1f503ee2434461808700ca01ec056861280b3119c0fb81f50596243405e806f1335012e213862f00e210bc314840b16a100860fb81f505be062424b4017803a0b02001c01d03e607dc0fa8a29003a09640fb81f504d2099c0348a4f121a012c526801713e6000c4618243004201ac185820a8043007415082670096005c148813d01c1005e00e801b05420934134826700d207dc0fa804b149a008452782ed04b201d4184805900b6084c528874107ee1a9435086af0c921aac1a981bd08520b642c585850ac61ab426b85fb0f22125c0568467002e18c202cc1f703ea230c48682730522256404383d900f6019430986110c36185c1aa81bd0852126c0c482d8800707dc0fa8003024a042c58d817d0a360fdc26e8a5100b20a344ac407580ea01a2025c04b00d101ae035802680cb0014001807b00ca07e426f407584860602025c2410301008600e826900360a84126826700d20b1c0fa81f7149e058c1058a4d04860c3c4cd89cb0266008403a821314a20fdc025861e80eb07dc0fa88c3121a021c0a9895880971a8404a864880430f9c200401d80960a1c14181f703e6034c126801b04b2088403a8a3912aa04e4047824b003a08ec113807f146d0076141801b044201d4047824b03ee07cc0698a39050e255409c8225009609341508273000a000c074882102e200741378909010e01ec30380670c2e0ecc26f861509b20e74010408f83ee07cc06982830036088403a8a39050e255409c804b08ce093415080bf039a208413683451212021c03d814f0c0e186409d84690c3500760f981f714720a8412c8a3700fe28d405f82391042023c0cd8751159e181c335801d0ca5023e0f981f7146a08e451b8a3905da0e1423381f505fa28ec24484770d4e19d435186850d5a04ec1a7829b0d6608ac24982630abd01fe233827307322b441fb87410b661a9433985a102760f0c23486ae8097006c025828300ea0882038c62f0c6a10a4319404b83e607dc1438955009628fa037c1f303ee032c32386450c860d3c177831b058615ec2c4404b83e607dc0698a39081a281c51e80ed036a1f0a00dc04b003609c2026cb510c75006e025806f019e07dc0f980d301aa006c141824d046e086c026807100aa124c51e82e10452030c047834500fe11a423b86a514760fdc0868a3480ff199c35683dd0cea2b6c340401b819e034c025823701aa07dc0f980cf01a6013424880710096017c07183f500fe28fc2498a3d05c2006c10080c10329038e06780d3009a01c407183e10cbe062c34940e380e201bc12c8005039d03560e180cf80960b0203fc66300fe197a060c46901821a92061c2ab0316080401e8661068a11a4333404d809a017c123807d02090136038804b03e607dc0fa8669009a1abc0c580d31451013602581f303ee07d451480c300be01c4334801b0d6601f432b81f303ee07d45df86a9009a0cac30d829f04ae086c34380d5003a0e7c34e822d05ea04d204bc4770c9901c60fb81f3009601bc09089ec80df07dc0f9804b00aa28da025c25f019e0c04034836904ca01bc0718235048a09a402a825903ee) (ReplayFast.packedGroup 6 0x1c605380f70266005c05e807111c904ce07b80a701fa04cc47480fb00e104ce008806f11bd037e053806101be02f448540df814e03dc05e88eb00d6247203bc13f096a0a3403b844701bd029e030811b13d627944fd897d135a03dc01c831913ea05644fc80a715520aec16587d508ee27da053c9f513f604c4053840913ed04be4f189ab025e27c2088c1110099040608d89f2811b023447d40fd801e03f207cc05700422a540b7810101f104be3c1854d0ae205bc53f823d020d0446019805c821700cc08840bf944e22d4512810b019102c60588a2c81370a1c027808103bd00fe04d80bf081600fc0a4412b815224e2092c21702b61da2033c4e700cd03c60b982d701e206641f085a28237046c03089e700de26ba08dc12513c601bc09289aa82070b5c08140f5806e00cc46740e384ea03d202dc5290236038c02d4125824a01bc4b38011135d02560198094824b04944f340c5809a2a8416980c5036d0496008897881eb067407a8558822f234c08f8116824705ac45f410980520324266810903c1045e0078af7031d044e08f807c8223047c08c410d817e0524220809a820b29144ca8a4702ce290207ec03301f9040e24980f081ff00dc03d4035806a02b207ec11f15e205bc5c74019829a006408240f58272138a076c9390026250a006c0ed0026003445540ed93c6002c45740eb9286003445040e981d2227c00988a281d3002c006893a8007041c081816f0212000a073c37d02e100b6151802c80fb00dc03e40e3826e2a2c58a4049823e0122021c281167d004616980110085038616882d3133103760008086817b00cc05e40d9801e239a003c037000d035e01988cc812b048c04a40d583ae0336550852b05a20332068c06113c5033e01c80868097012c28d40cb84d2076c14e404982d60122064c1210a2e015a063c039008d030e0098a06818305cc01040bd801e011a05bc16b0016017407e40af835600a2043c029008e1334043811880f7008457c807a815b04e403d402582d60092054c05f0051026e088809a80eb05cc03a40a78232177c0bf40a582de008a04cc00b008d025e0908095976a00a2047c4cd0051000e00182b4811b000c0f54087800603d203fc00304fd01f6001826080f7000c53c407580062c8a038c00314f501be001824880d7000c0e2406980060292032c003101d017e001843080bb000c59c405b8006130a02bc0030a0d01560018a7c809b000c1cb404b80061322024c0030971011e00184c6808b000c5494011844a0042021c1f103ad00f61fa83d48053000c2d4402580060592011c003175d00860018736803f000c0b58146803b000c1688ac68037000c2d240178242047c47e400780060b72002c0610286020c50e400383ea07dc002801b003a052c08e8007121a005c5c385230b6a000c011812a800707cc0fa81f7000a28a400f8021153a0fd400b80030ec229441c38210804700740d781a503ee07d4002802103e628a400f8a9d000e2434001815d02f5008600e8007025d007e00e801b000e1f8a00ec00503ea07dc003890d003a007c0d9800503ea07dc00d800307ae293c024819304a5007e0018042803b000c00d8007054e094a00dc00503ea07dc003890d03e628a400b80030cda006c43a801d0cb2011c3038123004a0f54527401d83e607d40fb80051452000c00d8875002e001c00e860701ee000c0f981f503ee001451480070036005c486866d008a189c0d780e710ea230c03d89590ec2293c5b286730776058433a401d83ce023200dc1f303ea07dc0028a290036293c001801d07aa2a740d880170cda001c486816102aa181c0228626803b00140fa81f7000e24344f9811f000a07dc0fa801b149e07cc514804d0006005c3368007121a196410a81570ec205743038045030a189a00dc00503ea07dc003890d002e0ee44f98125025e1962003c00503ea07dc0f98a29000e000c0a88baa800f000c12a81f303ea07dc0028a291756015c0f981f503ee00145148bab06c2012a002c0030ee2001c002807d0445001600281048033044c0ee8b7c800f0174141800303c6001c106400580ba0204001805d1576016c0fb8005119625940f180171232021c03d860701fe000c02e8abb00b607dc00288cb12ca246403d81e3010e034c00c860300aa2ccc532810b140100660fb88cb12ca246403d8a6d14e6005c043860716fe0ed40108614800b001402e805b01a6078c04082b1010e006407f801f00aa2dfc1da801b066a007200dc1f70036185430d860304b6124c52f810b13fd007e07f82b103ee08841118b3304660ecc5c1801d0036184430b86150c36180c1ce842914c500760fb8023118a195c357839d0d61006e0fb801f00f6257c00e801b127d007e0fb8917122a244447884930037042c32b40198036001402e805b03ee034c00b807d0102091c05786530cee18740118019003e181c11f866a8047231c24988c88037006c02e400581a605dc00280230372040a011c07d00460882002c05d04ba05d40bb842700b607dc069801700060014014807d01fe08845a48223101619b4337860701520a0c25980eb05321874070803d0cee0bcc31b832506ae025425382da8053040c0b681910ca9001602e825d010205d40bb816f01a60424081802902da050456080d902960ed4002805f0882))) (q (q (ReplayFast.packedGroup 6 0x2040698083007600642f98042800f001407a807a800b00140038a11000a001c0048061140900260018005000e28644de8319128a00dc004800f11ee09a404e820d0576080a004c9bd128a036c4c54007800a001c037892c800f00dc0434005804200140018007010201aa003c8d1000e02bc4a1400791a2003c06981a1024a0424004894a800b0014010800b000e01c4459400780420014030800b0342003406981a1000e282a002c021002e034c04081250036281c50f800504de0f5408e807c8037018404080d3006e02b45054017800600840dd80d3002e23d40898a0a802f034c0928009002e013c0118285006e010400d402181fe0084013808101062552013c0bd11a9008600180ff005a00bc0058021010203a40418081057e020400580271145008605e81a100e6034c46c8055004216dc0b78409020e02cc0ea88dc805f01ec0418039006600bc040892a805f034c09288d30012000446b402d81fe000c0378936804f017402d400b821a024a004c267005e2a7420c81448007002c001800901a2279a004c0030016279402788ab010223b4004812a8007002c0018027140a004c4a280691379009e0058003004e00544588081022223da013c00300162514013806c80530adc164831100b1009e09083b900fa285409e840d00aa29fc087813702bd008e03e88b48007102c001401b850a0232001c00b0006251c0698a1f027200a402a84cd0b6e043c0458a1d023a047c47c8b8904de09cc01e881c8007034c0058023129e000c01380ed004e02ec4a1400392961034090894f00ae2a1c00d8a9f000600fc0d080eb0146250a001c951129a253c4a48125089e0fdc03f8003030e06fc0a0814b0e89008e011800b004e00b401f800d008a00dc04c88ae805b009c09280610059011601b8044805b282c089807d11ea047413783d4804f078c0d08267005e08243b9802c8047002c01b8023007e06840068027008b01340ff805d116d009e0478026804701540148a7f00460a94013ca0b141204840454023809e02041428017011602fa005c00b004624f4206895d009603dc4ad892304f224b2011c00b004627cc03089eb010223bc07b809513e9008e205800b004610340408027006e01240098a28804f00dc0308a2f146205ac0138a2b016e22e40528148804f01840b389908047002c0138045004600dc024c40d02f2018c52a4045804601845178049120d009e07b840d001603ec03b40238026003c483400b81060194005801f80de24aa005c40b081a02cc139806501a6020c00c800b147a01bc00f401993de25ec0e889aa801700dc205840d01660a0c13d827300ca034c041805f0156039c005803f04760884182802700f2041409c80670099002e01b840b01a601d409c801901560e14205840d01a6073411c81a3059e0114028800b0625006600c816f004501d645e80b71489008e026802300ba048a02fc065010601bc01480d900bd01ce03a88d3006601ca03ac12d015e236a039c11712ad01c600580a880330064083406b928e01844a1406583c602cc141808880c701d44cd404b92b201844a94045918222fc45388a90f160704594402d805a0792018c0a1006101060258b1a806300c4206804500c6284451089e70052013429589bf131a00e402e804100ca22cc139800f00e623e2031c0450202018c206803080c7018c06789d9003f25b400f89d680c7102c0184045808a01840358a0500c601b607b8a1280c7018c0908061140a032c47b800f006600a406484cd15bd01ae022806300c200c4206806b01aa2832035c011019602f4470404580da0184018806b00e203dc2058045145d01c60358031081a01b40308097145a0484038840b0109025e0358031081a01b40658131081601de03b808580aa00a453f853b03fa273c59489cc80ef04c4038c05514fe07f44b5406b806201b4035803101ee102c03080c5008a265a035c40d00d60184062804d019a2662035c0cb081601ac062805514fe25bc0fe810b008a0aca035c12100d600a406288df0a3a25cc0078b2e80db018408d89eb12fa00c407b840d019627e447781310579018e08d89e480630284018403b93ce020c4f6403180ee00c40808071007600e44ea89bf00da018c4b6403b806200ec080807b1422030c0e9407194ae276c5118a730072011453a89a301e2102453b406d808a10244eb406380c6040c4ec40638182295201dc03b006203dc0808053137e01ac50e4053800201bc4e94031814200c2021c061025d00ee021828700c6026c10f80ef06022d72018c071014e018406f80e5006228144dd8319007200ec5c48273085a262201dc097141100c601d80610062270c18c8039009a067c2818aa1016a1e0c05c82ef00a609bc042805d1171014e1998a2d01620ab40b4835d058900c603080f900a22e24137831105160c8c0e5833f024e04a4029806d020e05bc01880e1153103e600080cf138d00060908029099a046408a8001026e03e2072c0cb00e1037e03880a700c2037c5078a33139201140268a49154201ac52180510622102415c82d11495037e06f8a190022263a06fc07101ee2aa405380df14b2274410e82cb14b5037e03880e5044a2aa415d81d900de25da038c0a700c2037c03880fd140a26ec47a81ef0632003c18b898881fb018407e806f11cd) (ReplayFast.packedGroup 3 0x13453f8aa1001a23fc2058005081a240447e8903021e2be400e400d91ca038c470400b81ba001e00380a900160d6c494400b800e018404f8086800f02a4003801f128500260088920800f02a4003800303f624a2003c0a90006001c00480f700a50026134820d004a00441658924800f02a4023803901ad0016133820d057600a2000c001000a00340408284800b00040638929006e074c001400181ba000c05480c7125e00144998001126203dc204889d01e624d2002c2ad152224c429d80f7012224aa001c0050006279407f893c80070014001893901a627a401a89a88007001c002800300120204041893a8013)) (q (ReplayFast.packedGroup 1 0x60038013001600045038003000e004c0058001018a2622000c0010016001c0078003010223e44728005120a065c47040058056005447d88f900aa) (ReplayFast.packedGroup 0 0xc4000811b00050006001800b0002001c0768009128d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17578 : (runProg 6 (evenMask 217) (s17578,get4 s17578 0) p17578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h50 h51 h53 h57 h66 h67 h69 h74 h77 h82 h83 h85 h89 h101 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have good : Claims4 f s17578 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6314 u77 77),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1736 u50 50),(R (R Z7551 u82 82) u105 105),(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2887,Z3983⟩,⟨⟨Z378,Z6680,Z378,Z378⟩,Z2010,Z3179,(R Z4547 u29 29)⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R Z6989 u89 89),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,(R u112 Z2273 112),Z3446,(R Z5145 u29 29)⟩,⟨⟨(R u32 Z1432 32),(R (R Z7316 u75 75) u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2475 112),Z3719,Z5770⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z6380 u82 82),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7716 u89 89) u105 105),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2988,Z4111⟩,⟨⟨(R Z588 u10 10),(R Z6737 u89 89),(R Z588 u10 10),(R Z588 u10 10)⟩,(R u112 Z2058 112),Z3260,Z4679⟩,⟨⟨(R u21 Z1102 21),(R (R Z7057 u75 75) u89 89),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u101 Z2335 101),Z3517,(R Z5263 u29 29)⟩,⟨⟨(R u32 Z1534 32),(R (R Z7379 u75 75) u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2649 u50 50) u51 51),Z3767,(R Z5988 u89 89)⟩⟩,⟨⟨⟨Z259,(R Z6528 u89 89),Z259,Z259⟩,⟨Z1858,Z7755,Z1858,Z1858⟩,Z3035,Z4219⟩,⟨⟨(R Z694 u10 10),Z6846,(R Z694 u10 10),(R Z694 u10 10)⟩,Z2144,Z3322,Z4778⟩,⟨⟨(R Z1198 u85 85),(R Z7093 u82 82),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u112 Z2385 112),Z3615,Z5496⟩,⟨⟨(R u96 Z1604 96),(R (R Z7443 u77 77) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2754,Z3830,(R Z6074 u105 105)⟩⟩,⟨⟨⟨Z310,Z6600,Z310,Z310⟩,⟨(R u101 Z1953 101),(R Z7820 u105 105),(R u101 Z1953 101),(R u101 Z1953 101)⟩,Z3101,Z4351⟩,⟨⟨(R Z774 u77 77),(R (R Z6921 u75 75) u89 89),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2223,Z3384,(R Z5011 u29 29)⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R Z7154 u105 105),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,(R u112 Z2429 112),Z3653,(R Z5730 u29 29)⟩,⟨⟨(R u96 Z1647 96),(R Z7488 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2807,Z3872,Z6162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6330 u77 77),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7692 u89 89),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R u121 (R u113 Z2921 113) 121),Z3999⟩,⟨⟨Z403,Z6688,Z403,Z403⟩,(R u101 Z2017 101),Z3205,Z4607⟩,⟨⟨Z989,(R Z6994 u105 105),Z989,Z989⟩,(R u112 Z2280 112),Z3454,(R Z5197 u29 29)⟩,⟨⟨(R u96 Z1450 96),(R (R Z7343 u75 75) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2480 112),Z3737,Z5813⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6392 u82 82),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1822,(R Z7734 u105 105),Z1822,Z1822⟩,Z3005,Z4143⟩,⟨⟨(R Z616 u75 75),(R Z6783 u77 77),(R Z616 u75 75),(R Z616 u75 75)⟩,(R u112 Z2067 112),(R u48 (R u32 Z3280 32) 48),Z4707⟩,⟨⟨Z1141,(R (R Z7071 u77 77) u89 89),Z1141,Z1141⟩,(R u48 Z2350 48),Z3524,(R Z5267 u29 29)⟩,⟨⟨(R u96 Z1549 96),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2671,Z3774,Z6020⟩⟩,⟨⟨⟨Z267,(R Z6542 u105 105),Z267,Z267⟩,⟨Z1869,Z7767,Z1869,Z1869⟩,Z3044,Z4239⟩,⟨⟨(R Z721 u77 77),(R Z6867 u105 105),(R Z721 u77 77),(R Z721 u77 77)⟩,(R u74 Z2180 74),Z3326,(R Z4852 u29 29)⟩,⟨⟨(R u32 Z1221 32),(R Z7122 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2390 112),Z3619,(R Z5537 u29 29)⟩,⟨⟨(R u96 Z1608 96),(R Z7452 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2774,Z3854,Z6094⟩⟩,⟨⟨⟨(R Z326 u3 3),(R Z6640 u105 105),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u101 Z1957 101),(R Z7824 u105 105),(R u101 Z1957 101),(R u101 Z1957 101)⟩,Z3108,Z4367⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6937 u77 77),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2238 u75 75) u105 105),Z3394,(R Z5077 u29 29)⟩,⟨⟨Z1312,(R (R (R Z7296 u75 75) u77 77) u89 89),Z1312,Z1312⟩,(R u112 Z2434 112),Z3680,(R Z5741 u29 29)⟩,⟨⟨(R u96 Z1653 96),(R (R Z7518 u82 82) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2822,Z3876,(R (R Z6238 u75 75) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6338 u77 77),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1770,(R (R Z7698 u89 89) u105 105),Z1770,Z1770⟩,Z2958,Z4027⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z6700,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,Z2028,Z3211,Z4631⟩,⟨⟨(R u83 Z1025 83),(R Z7016 u105 105),(R u83 Z1025 83),(R u83 Z1025 83)⟩,Z2295,Z3460,(R Z5224 u29 29)⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z7353 u75 75),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2484 112),Z3758,Z5847⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6400 u82 82),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1845,Z7739,Z1845,Z1845⟩,(R (R Z3020 u51 51) u57 57),Z4175⟩,⟨⟨Z633,(R Z6830 u89 89),Z633,Z633⟩,(R u112 Z2074 112),(R u112 (R u96 Z3306 96) 112),Z4727⟩,⟨⟨(R Z1145 u85 85),(R Z7077 u77 77),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u48 Z2360 48),Z3553,Z5434⟩,⟨⟨(R u96 Z1560 96),(R (R Z7406 u77 77) u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2675 u114 114) u115 115),Z3817,Z6030⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6560,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R Z7778 u105 105),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,Z3055,Z4255⟩,⟨⟨Z738,(R Z6890 u89 89),Z738,Z738⟩,Z2203,Z3333,(R Z4858 u29 29)⟩,⟨⟨(R u96 Z1236 96),(R Z7126 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2403 48),Z3637,(R Z5541 u29 29)⟩,⟨⟨(R u32 Z1632 32),(R Z7460 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R Z2781 u114 114) u117 117),Z3861,Z6130⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6650 u105 105),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1976,(R Z7828 u105 105),Z1976,Z1976⟩,(R u121 Z3137 121),Z4403⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6952 u82 82) u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2247 48),Z3424,(R Z5127 u29 29)⟩,⟨⟨Z1370,(R (R Z7303 u75 75) u77 77),Z1370,Z1370⟩,(R u48 Z2458 48),Z3701,(R Z5746 u29 29)⟩,⟨⟨(R u96 Z1658 96),(R Z7530 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2835 u115 115) u117 117),Z3880,(R Z6272 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6360 u82 82) u89 89),Z158,Z158⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7704 u89 89),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u121 Z2978 121),Z4043⟩,⟨⟨Z531,(R Z6720 u89 89),Z531,Z531⟩,(R u48 Z2045 48),Z3235,Z4659⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R Z7021 u105 105),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53)⟩,Z2314,Z3491,(R Z5259 u29 29)⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z7360 u75 75),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,Z2628,Z3762,Z5943⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z6512 u89 89),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1852,(R Z7750 u105 105),Z1852,Z1852⟩,(R u121 Z3028 121),Z4203⟩,⟨⟨Z671,Z6839,Z671,Z671⟩,(R (R Z2109 u9 9) u57 57),Z3318,(R Z4757 u29 29)⟩,⟨⟨(R u21 Z1164 21),(R (R Z7084 u82 82) u89 89),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u112 Z2375 112),Z3560,(R Z5459 u29 29)⟩,⟨⟨(R u32 Z1580 32),(R (R Z7410 u77 77) u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2734,Z3823,(R Z6048 u82 82)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6580,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1924,Z7790,Z1924,Z1924⟩,Z3078,Z4315⟩,⟨⟨Z748,Z6897,Z748,Z748⟩,Z2210,Z3351,Z4931⟩,⟨⟨(R u96 Z1244 96),(R Z7138 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2408 48),Z3645,(R Z5658 u29 29)⟩,⟨⟨(R u32 Z1642 32),(R (R Z7472 u77 77) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2787,Z3866,(R Z6144 u105 105)⟩⟩,⟨⟨⟨Z353,Z6668,Z353,Z353⟩,Z2002,Z3165,(R Z4519 u29 29)⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6985 u89 89) u105 105),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u48 Z2255 48),Z3436,(R Z5141 u29 29)⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R (R (R Z7309 u75 75) u82 82) u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u48 Z2471 48),Z3708,(R Z5750 u29 29)⟩,⟨⟨Z1712,(R Z7537 u82 82),Z1712,Z1712⟩,Z2864,Z3884,(R Z6290 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6322 u77 77) u105 105),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1737 u50 50),(R Z7562 u82 82),(R Z1737 u50 50),(R Z1737 u50 50)⟩,Z2890,Z3987⟩,⟨⟨Z379,Z6682,Z379,Z379⟩,(R u101 Z2014 101),Z3181,(R Z4551 u29 29)⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z6990 u89 89),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,(R u112 Z2274 112),Z3447,(R Z5146 u29 29)⟩,⟨⟨(R u96 Z1444 96),(R (R Z7317 u75 75) u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2476 112),Z3722,Z5772⟩⟩,⟨⟨⟨Z186,(R Z6384 u82 82),Z186,Z186⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7717 u89 89) u105 105),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2991,Z4123⟩,⟨⟨Z590,Z6738,Z590,Z590⟩,(R u112 Z2061 112),Z3261,Z4687⟩,⟨⟨(R u21 Z1105 21),(R Z7059 u75 75),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R (R Z2344 u77 77) u105 105),Z3519,(R Z5264 u29 29)⟩,⟨⟨(R u32 Z1535 32),(R (R Z7382 u75 75) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2650 u50 50) u51 51),Z3769,(R Z6002 u105 105)⟩⟩,⟨⟨⟨Z261,(R Z6532 u89 89),Z261,Z261⟩,⟨Z1859,Z7762,Z1859,Z1859⟩,(R u121 Z3037 121),Z4227⟩,⟨⟨Z695,(R Z6849 u105 105),Z695,Z695⟩,(R Z2158 u10 10),Z3323,(R Z4802 u29 29)⟩,⟨⟨(R u32 Z1209 32),(R Z7118 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2386 112),Z3616,Z5498⟩,⟨⟨(R u96 Z1605 96),(R Z7444 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2755 u50 50) u53 53),Z3831,(R Z6076 u105 105)⟩⟩,⟨⟨⟨Z315,(R Z6630 u105 105),Z315,Z315⟩,⟨(R u101 Z1954 101),(R Z7821 u105 105),(R u101 Z1954 101),(R u101 Z1954 101)⟩,Z3103,Z4355⟩,⟨⟨Z777,(R (R Z6932 u77 77) u82 82),Z777,Z777⟩,Z2232,Z3385,Z5058⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R Z7156 u105 105),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,(R u112 Z2431 112),Z3658,(R Z5731 u29 29)⟩,⟨⟨(R u96 Z1649 96),(R (R Z7512 u82 82) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2810 u51 51) u53 53),Z3873,Z6164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6332 u77 77),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7693 u89 89),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u121 (R u113 Z2924 113) 121),(R Z4007 u29 29)⟩,⟨⟨Z404,Z6692,Z404,Z404⟩,(R u101 Z2018 101),Z3207,Z4611⟩,⟨⟨Z1005,Z7000,Z1005,Z1005⟩,(R u112 Z2281 112),Z3455,(R Z5211 u29 29)⟩,⟨⟨(R u96 Z1452 96),(R (R Z7344 u75 75) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2481 112),Z3739,Z5814⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6394 u82 82),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1839,Z7735,Z1839,Z1839⟩,Z3006,(R Z4147 u29 29)⟩,⟨⟨Z620,(R (R Z6795 u82 82) u89 89),Z620,Z620⟩,(R u112 Z2070 112),(R u48 (R u32 Z3283 32) 48),Z4711⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7072 u77 77),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u48 Z2351 48),Z3525,Z5279⟩,⟨⟨(R u96 Z1556 96),(R (R Z7401 u77 77) u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2672,Z3794,Z6022⟩⟩,⟨⟨⟨Z270,(R Z6543 u105 105),Z270,Z270⟩,⟨Z1870,Z7768,Z1870,Z1870⟩,(R Z3050 u115 115),Z4243⟩,⟨⟨Z735,(R Z6868 u105 105),Z735,Z735⟩,(R u74 Z2182 74),Z3327,(R Z4854 u29 29)⟩,⟨⟨(R u96 Z1229 96),(R Z7123 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2399,Z3620,(R Z5538 u29 29)⟩,⟨⟨(R u32 Z1628 32),(R (R Z7454 u77 77) u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2775,Z3858,Z6100⟩⟩,⟨⟨⟨Z335,(R Z6644 u105 105),Z335,Z335⟩,⟨(R u101 Z1958 101),(R Z7825 u105 105),(R u101 Z1958 101),(R u101 Z1958 101)⟩,(R (R (R Z3130 u29 29) u53 53) u57 57),Z4383⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6945 u77 77),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2240 u75 75),Z3395,(R Z5091 u29 29)⟩,⟨⟨Z1316,(R (R Z7298 u75 75) u77 77),Z1316,Z1316⟩,(R u112 Z2435 112),Z3684,(R Z5743 u29 29)⟩,⟨⟨(R u96 Z1654 96),(R Z7522 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2823,Z3877,(R (R Z6250 u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6344 u77 77),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1786 u51 51),(R Z7700 u89 89),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z2959,Z4031⟩,⟨⟨Z518,Z6704,Z518,Z518⟩,(R u48 Z2035 48),Z3222,Z4635⟩,⟨⟨(R Z1041 u82 82),(R Z7017 u105 105),(R Z1041 u82 82),(R Z1041 u82 82)⟩,Z2302,Z3465,(R Z5236 u29 29)⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R (R Z7355 u75 75) u105 105),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u112 Z2485 112),Z3759,Z5857⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6496 u89 89),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1846,Z7740,Z1846,Z1846⟩,(R (R Z3023 u51 51) u57 57),Z4179⟩,⟨⟨(R (R Z639 u9 9) u29 29),(R (R Z6832 u89 89) u105 105),(R (R Z639 u9 9) u29 29),(R (R Z639 u9 9) u29 29)⟩,(R u112 Z2076 112),(R u112 (R u96 Z3309 96) 112),Z4731⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7079 u77 77),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R u48 Z2361 48),Z3555,Z5439⟩,⟨⟨(R u96 Z1561 96),(R (R Z7407 u77 77) u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2676 u114 114) u115 115),Z3818,(R Z6038 u75 75)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6568,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R Z7779 u105 105),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,Z3056,Z4259⟩,⟨⟨Z739,Z6891,Z739,Z739⟩,Z2204,Z3335,Z4889⟩,⟨⟨(R u96 Z1238 96),Z7128,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2404 48),Z3639,(R Z5603 u29 29)⟩,⟨⟨(R u32 Z1633 32),(R (R Z7469 u77 77) u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R Z2782 u114 114) u117 117),Z3862,Z6134⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6652 u105 105),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1977,(R Z7829 u105 105),Z1977,Z1977⟩,(R Z3155 u117 117),Z4407⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6956 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2249 48),Z3427,(R Z5138 u29 29)⟩,⟨⟨Z1376,(R (R Z7304 u75 75) u77 77),Z1376,Z1376⟩,(R u48 Z2461 48),Z3703,(R Z5747 u29 29)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7532 u82 82) u105 105),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2839 u115 115) u117 117),Z3881,(R Z6274 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6362 u82 82),Z159,Z159⟩,⟨Z1796,(R (R Z7712 u89 89) u105 105),Z1796,Z1796⟩,(R u121 Z2979 121),Z4047⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6724 u105 105),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u48 Z2047 48),Z3236,Z4663⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),Z7028,(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53)⟩,(R Z2316 u37 37),Z3495,(R Z5260 u29 29)⟩,⟨⟨(R u32 Z1531 32),(R (R Z7363 u75 75) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2645,Z3763,Z5951⟩⟩,⟨⟨⟨Z247,(R Z6516 u89 89),Z247,Z247⟩,⟨Z1853,(R Z7751 u105 105),Z1853,Z1853⟩,(R u121 Z3029 121),Z4207⟩,⟨⟨Z679,(R Z6841 u105 105),Z679,Z679⟩,Z2136,Z3319,Z4769⟩,⟨⟨(R Z1173 u19 19),(R Z7085 u82 82),(R Z1173 u19 19),(R Z1173 u19 19)⟩,(R u112 Z2376 112),Z3561,(R Z5463 u29 29)⟩,⟨⟨(R u32 Z1581 32),(R (R Z7434 u77 77) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2748,Z3824,(R Z6058 u89 89)⟩⟩,⟨⟨⟨Z300,Z6582,Z300,Z300⟩,⟨(R Z1945 u37 37),Z7795,(R Z1945 u37 37),(R Z1945 u37 37)⟩,Z3080,(R Z4327 u29 29)⟩,⟨⟨Z749,Z6898,Z749,Z749⟩,Z2212,Z3372,(R Z4968 u29 29)⟩,⟨⟨(R u96 Z1245 96),Z7140,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2410 48),Z3649,(R Z5712 u29 29)⟩,⟨⟨(R u96 Z1643 96),(R (R Z7473 u77 77) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2795,Z3868,Z6150⟩⟩,⟨⟨⟨Z354,Z6670,Z354,Z354⟩,(R u101 Z2004 101),Z3166,(R Z4523 u29 29)⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6986 u89 89),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u48 Z2260 48),Z3437,(R Z5142 u29 29)⟩,⟨⟨(R u32 Z1419 32),(R (R Z7310 u75 75) u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2472 112),Z3710,(R Z5751 u29 29)⟩,⟨⟨Z1727,(R Z7538 u82 82),Z1727,Z1727⟩,Z2865,Z3885,(R (R Z6294 u77 77) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6324 u77 77) u105 105),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1749,(R Z7688 u89 89),Z1749,Z1749⟩,Z2891,Z3991⟩,⟨⟨Z380,Z6684,Z380,Z380⟩,(R u101 Z2015 101),Z3182,Z4583⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z6991 u89 89),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,(R u112 Z2275 112),Z3451,(R Z5147 u29 29)⟩,⟨⟨(R u96 Z1445 96),(R (R Z7318 u75 75) u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2477 112),Z3724,Z5801⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6388 u82 82),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1818,(R Z7719 u89 89),Z1818,Z1818⟩,(R Z2998 u114 114),Z4131⟩,⟨⟨(R Z591 u10 10),(R Z6741 u105 105),(R Z591 u10 10),(R Z591 u10 10)⟩,(R u112 Z2064 112),Z3262,Z4695⟩,⟨⟨Z1114,(R Z7065 u75 75),Z1114,Z1114⟩,Z2348,Z3521,(R Z5265 u29 29)⟩,⟨⟨(R u96 Z1547 96),(R Z7392 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2651 u50 50) u51 51),Z3771,Z6014⟩⟩,⟨⟨⟨Z262,Z6534,Z262,Z262⟩,⟨Z1860,Z7763,Z1860,Z1860⟩,(R u121 Z3038 121),Z4231⟩,⟨⟨(R Z697 u10 10),(R Z6863 u105 105),(R Z697 u10 10),(R Z697 u10 10)⟩,(R Z2162 u10 10),Z3324,(R Z4827 u29 29)⟩,⟨⟨(R u32 Z1215 32),(R Z7119 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2388 112),Z3617,Z5503⟩,⟨⟨(R u96 Z1606 96),(R (R Z7446 u77 77) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2757 u50 50) u53 53),Z3832,Z6084⟩⟩,⟨⟨⟨(R Z322 u3 3),(R Z6632 u105 105),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u101 Z1955 101),(R Z7822 u105 105),(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z3104,Z4359⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6935 u77 77) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z2236 u105 105),Z3386,(R Z5062 u29 29)⟩,⟨⟨Z1307,(R Z7157 u105 105),Z1307,Z1307⟩,(R u112 Z2432 112),Z3672,(R Z5733 u29 29)⟩,⟨⟨(R u96 Z1650 96),(R (R Z7513 u82 82) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2813 u51 51) u53 53),Z3874,Z6166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6334 u77 77),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z7695 u89 89),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u121 (R u113 Z2930 113) 121),Z4015⟩,⟨⟨Z405,Z6696,Z405,Z405⟩,(R u101 Z2019 101),Z3208,Z4615⟩,⟨⟨(R Z1014 u19 19),(R Z7002 u105 105),(R Z1014 u19 19),(R Z1014 u19 19)⟩,(R u112 Z2285 112),Z3456,Z5213⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2482 112),Z3741,Z5815⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6396 u82 82),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1841,Z7736,Z1841,Z1841⟩,Z3009,Z4155⟩,⟨⟨Z622,(R (R Z6799 u82 82) u105 105),Z622,Z622⟩,(R u112 Z2071 112),(R u48 (R u32 Z3284 32) 48),Z4715⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7073 u77 77),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u48 Z2352 48),Z3540,(R Z5368 u29 29)⟩,⟨⟨(R u96 Z1558 96),(R (R Z7402 u77 77) u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2673,Z3810,Z6026⟩⟩,⟨⟨⟨Z289,(R Z6544 u105 105),Z289,Z289⟩,⟨(R u101 Z1899 101),(R Z7776 u105 105),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3052,Z4247⟩,⟨⟨Z736,(R Z6886 u77 77),Z736,Z736⟩,(R Z2183 u105 105),Z3328,(R Z4855 u29 29)⟩,⟨⟨(R u96 Z1232 96),(R Z7124 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2401,Z3632,(R Z5539 u29 29)⟩,⟨⟨(R u32 Z1629 32),(R Z7458 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2776,Z3859,(R Z6110 u77 77)⟩⟩,⟨⟨⟨Z336,(R Z6646 u105 105),Z336,Z336⟩,⟨(R u101 Z1959 101),(R Z7826 u105 105),(R u101 Z1959 101),(R u101 Z1959 101)⟩,(R (R (R Z3131 u29 29) u53 53) u57 57),Z4387⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6948 u82 82) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2242,Z3397,(R Z5104 u29 29)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z7300 u75 75) u77 77) u105 105),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u112 Z2436 112),Z3697,(R Z5744 u29 29)⟩,⟨⟨(R u96 Z1655 96),(R (R Z7524 u82 82) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2833,Z3878,(R Z6254 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6346 u77 77),Z141,Z141⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z7701 u89 89),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2962,Z4035⟩,⟨⟨Z519,Z6708,Z519,Z519⟩,(R u48 Z2039 48),Z3225,Z4639⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R Z7018 u105 105),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,Z2305,Z3467,(R Z5247 u29 29)⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R Z7358 u75 75),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2487 112),Z3760,Z5869⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6498 u89 89),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1847,(R Z7748 u105 105),Z1847,Z1847⟩,(R (R Z3025 u51 51) u57 57),Z4187⟩,⟨⟨(R (R Z643 u9 9) u29 29),(R Z6835 u89 89),(R (R Z643 u9 9) u29 29),(R (R Z643 u9 9) u29 29)⟩,(R (R Z2107 u9 9) u57 57),(R u112 (R u96 Z3310 96) 112),(R Z4740 u29 29)⟩,⟨⟨(R Z1147 u82 82),(R Z7080 u77 77),(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u48 Z2363 48),Z3557,Z5440⟩,⟨⟨(R u32 Z1578 32),(R (R Z7408 u77 77) u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2677 u114 114) u115 115),Z3820,(R Z6042 u77 77)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6574 u105 105),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z7780 u105 105),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,Z3075,(R Z4271 u29 29)⟩,⟨⟨Z740,(R Z6894 u105 105),Z740,Z740⟩,Z2205,Z3337,(R Z4910 u29 29)⟩,⟨⟨(R u96 Z1241 96),(R Z7130 u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2405 48),Z3641,Z5624⟩,⟨⟨(R u32 Z1636 32),(R (R Z7470 u77 77) u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R Z2783 u114 114) u117 117),Z3863,Z6136⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6656,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1996,(R Z7831 u105 105),Z1996,Z1996⟩,Z3158,Z4415⟩,⟨⟨Z900,(R Z6982 u89 89),Z900,Z900⟩,(R u48 Z2253 48),Z3433,(R Z5139 u29 29)⟩,⟨⟨(R u83 Z1395 83),(R (R Z7305 u75 75) u77 77),(R u83 Z1395 83),(R u83 Z1395 83)⟩,(R u48 Z2462 48),Z3704,(R Z5748 u29 29)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R Z7534 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2840,Z3882,(R Z6278 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6368 u82 82),Z160,Z160⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7713 u89 89) u105 105),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2984,Z4067⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6733 u77 77),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u48 Z2048 48),Z3248,Z4671⟩,⟨⟨Z1095,Z7030,Z1095,Z1095⟩,(R Z2319 u37 37),Z3496,(R Z5261 u29 29)⟩,⟨⟨(R u32 Z1532 32),(R Z7367 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2646,Z3764,Z5958⟩⟩,⟨⟨⟨Z249,(R Z6520 u89 89),Z249,Z249⟩,⟨Z1854,(R Z7752 u105 105),Z1854,Z1854⟩,Z3031,(R Z4211 u29 29)⟩,⟨⟨Z680,Z6844,Z680,Z680⟩,Z2138,Z3320,(R Z4773 u29 29)⟩,⟨⟨(R u83 Z1192 83),(R Z7086 u82 82),(R u83 Z1192 83),(R u83 Z1192 83)⟩,(R u112 Z2377 112),Z3613,Z5478⟩,⟨⟨(R u32 Z1582 32),(R (R Z7435 u77 77) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2749,Z3827,Z6062⟩⟩,⟨⟨⟨Z308,Z6584,Z308,Z308⟩,⟨(R Z1948 u37 37),(R Z7818 u105 105),(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z3092,Z4335⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z6899,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,Z2214,Z3378,(R Z5007 u29 29)⟩,⟨⟨(R u96 Z1247 96),Z7143,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2411 48),Z3651,(R Z5720 u29 29)⟩,⟨⟨(R u96 Z1644 96),(R Z7484 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2796,Z3869,Z6152⟩⟩,⟨⟨⟨Z372,Z6672,Z372,Z372⟩,(R u101 Z2006 101),Z3167,(R Z4535 u29 29)⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6987 u89 89),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u48 Z2261 48),Z3439,(R Z5143 u29 29)⟩,⟨⟨(R u32 Z1425 32),(R (R Z7311 u75 75) u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2473 112),Z3715,(R Z5752 u29 29)⟩,⟨⟨(R Z1733 u50 50),(R (R Z7547 u82 82) u105 105),(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2866,Z3886,(R (R Z6306 u77 77) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R Z6326 u77 77),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7690 u89 89) u105 105),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2892,Z3995⟩,⟨⟨Z401,Z6686,Z401,Z401⟩,(R u101 Z2016 101),Z3184,Z4587⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z6992,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,(R u112 Z2279 112),Z3452,Z5178⟩,⟨⟨(R u96 Z1446 96),(R (R Z7319 u75 75) u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2479 112),Z3733,Z5811⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6390 u82 82),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1821,(R Z7723 u89 89),Z1821,Z1821⟩,Z2999,Z4135⟩,⟨⟨(R u74 Z606 74),(R Z6769 u75 75),(R u74 Z606 74),(R u74 Z606 74)⟩,(R u112 Z2065 112),(R u48 (R u32 Z3274 32) 48),Z4703⟩,⟨⟨Z1137,(R (R Z7068 u77 77) u82 82),Z1137,Z1137⟩,(R u48 Z2349 48),Z3522,(R Z5266 u29 29)⟩,⟨⟨(R u96 Z1548 96),(R Z7396 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R Z2652 u50 50) u51 51),Z3773,Z6018⟩⟩,⟨⟨⟨Z263,(R Z6541 u105 105),Z263,Z263⟩,⟨Z1865,Z7764,Z1865,Z1865⟩,(R u121 Z3041 121),Z4235⟩,⟨⟨(R u74 Z715 74),(R Z6865 u105 105),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u74 Z2177 74),Z3325,(R Z4850 u29 29)⟩,⟨⟨(R u32 Z1218 32),(R (R Z7121 u89 89) u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2389 112),Z3618,(R Z5534 u29 29)⟩,⟨⟨(R u96 Z1607 96),(R Z7448 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2759 u50 50) u53 53),Z3852,Z6090⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z6636 u105 105),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u101 Z1956 101),(R Z7823 u105 105),(R u101 Z1956 101),(R u101 Z1956 101)⟩,Z3105,Z4363⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6936 u77 77),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2237 u75 75) u105 105),Z3388,Z5064⟩,⟨⟨Z1309,(R (R (R Z7293 u75 75) u77 77) u82 82),Z1309,Z1309⟩,(R u112 Z2433 112),Z3675,(R Z5738 u29 29)⟩,⟨⟨(R u96 Z1651 96),(R (R (R Z7515 u82 82) u89 89) u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2821,Z3875,(R (R Z6234 u75 75) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6336 u77 77),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1765,(R Z7696 u89 89),Z1765,Z1765⟩,Z2946,Z4023⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z6698,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,Z2021,Z3210,Z4619⟩,⟨⟨(R u83 Z1021 83),Z7004,(R u83 Z1021 83),(R u83 Z1021 83)⟩,(R u112 Z2286 112),Z3458,Z5216⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z7352 u75 75) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u112 Z2483 112),Z3756,Z5816⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6398 u82 82),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1844,Z7738,Z1844,Z1844⟩,Z3018,Z4167⟩,⟨⟨Z627,(R Z6829 u89 89),Z627,Z627⟩,(R u112 Z2073 112),(R u112 (R u96 Z3300 96) 112),Z4719⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z7075 u77 77) u105 105),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u48 Z2359 48),Z3542,Z5389⟩,⟨⟨(R u96 Z1559 96),(R (R (R Z7404 u77 77) u82 82) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2674,Z3813,Z6028⟩⟩,⟨⟨⟨Z293,Z6552,Z293,Z293⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R Z7777 u105 105),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,Z3054,Z4251⟩,⟨⟨Z737,(R Z6887 u82 82),Z737,Z737⟩,Z2189,Z3331,(R Z4857 u29 29)⟩,⟨⟨(R u96 Z1235 96),(R Z7125 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2402 48),Z3635,(R Z5540 u29 29)⟩,⟨⟨(R u32 Z1631 32),(R Z7459 u77 77),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2780,Z3860,(R Z6116 u82 82)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6648 u105 105),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u101 Z1960 101),(R Z7827 u105 105),(R u101 Z1960 101),(R u101 Z1960 101)⟩,(R u121 Z3132 121),Z4399⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6950 u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2243 48),Z3399,(R Z5116 u29 29)⟩,⟨⟨Z1360,(R (R Z7302 u75 75) u77 77),Z1360,Z1360⟩,(R u112 Z2437 112),Z3699,(R Z5745 u29 29)⟩,⟨⟨(R u96 Z1656 96),(R Z7527 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2834 u115 115) u117 117),Z3879,(R Z6270 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z152,(R (R Z6358 u82 82) u89 89),Z152,Z152⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z7702 u89 89),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2965,Z4039⟩,⟨⟨Z522,Z6712,Z522,Z522⟩,(R u48 Z2044 48),Z3234,Z4643⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z7020 u105 105),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2311,Z3488,(R Z5258 u29 29)⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z7359 u75 75),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3761,(R Z5895 u77 77)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R Z6508 u89 89) u105 105),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1848,(R Z7749 u105 105),Z1848,Z1848⟩,(R u121 Z3026 121),Z4199⟩,⟨⟨(R (R Z644 u9 9) u29 29),(R Z6836 u89 89),(R (R Z644 u9 9) u29 29),(R (R Z644 u9 9) u29 29)⟩,(R (R Z2108 u9 9) u57 57),Z3317,Z4751⟩,⟨⟨Z1148,(R Z7081 u77 77),Z1148,Z1148⟩,(R u48 Z2364 48),Z3559,Z5441⟩,⟨⟨(R u32 Z1579 32),(R (R Z7409 u77 77) u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2678 u114 114) u115 115),Z3821,(R Z6046 u82 82)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6576 u105 105),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z7781 u105 105),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,Z3077,Z4311⟩,⟨⟨Z747,Z6896,Z747,Z747⟩,Z2209,Z3339,(R Z4926 u29 29)⟩,⟨⟨(R u96 Z1242 96),Z7134,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2407 48),Z3644,Z5647⟩,⟨⟨(R u32 Z1638 32),(R (R Z7471 u77 77) u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R (R Z2785 u114 114) u117 117),Z3864,(R Z6142 u105 105)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6664,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1999 u37 37),(R Z7832 u105 105),(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z3163,Z4419⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6983 u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R u48 Z2254 48),Z3434,(R Z5140 u29 29)⟩,⟨⟨(R u83 Z1404 83),(R (R Z7306 u75 75) u77 77),(R u83 Z1404 83),(R u83 Z1404 83)⟩,(R u48 Z2466 48),Z3706,(R Z5749 u29 29)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R Z7536 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2841,Z3883,(R Z6282 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6376 u82 82) u105 105),Z161,Z161⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7714 u89 89) u105 105),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2985,Z4107⟩,⟨⟨(R Z586 u10 10),(R Z6734 u82 82),(R Z586 u10 10),(R Z586 u10 10)⟩,(R u48 Z2050 48),Z3258,Z4675⟩,⟨⟨(R u21 Z1101 21),(R (R Z7053 u75 75) u77 77),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u101 Z2329 101),Z3510,(R Z5262 u29 29)⟩,⟨⟨(R u32 Z1533 32),(R (R Z7378 u75 75) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2647,Z3765,(R Z5966 u75 75)⟩⟩,⟨⟨⟨Z258,(R Z6524 u89 89),Z258,Z258⟩,⟨Z1856,(R Z7753 u105 105),Z1856,Z1856⟩,Z3032,Z4215⟩,⟨⟨(R Z693 u10 10),Z6845,(R Z693 u10 10),(R Z693 u10 10)⟩,Z2141,Z3321,Z4775⟩,⟨⟨(R u83 Z1193 83),(R (R Z7088 u82 82) u105 105),(R u83 Z1193 83),(R u83 Z1193 83)⟩,(R u112 Z2378 112),Z3614,Z5480⟩,⟨⟨(R u96 Z1603 96),(R (R (R Z7437 u77 77) u89 89) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2750,Z3829,Z6066⟩⟩,⟨⟨⟨Z309,Z6594,Z309,Z309⟩,⟨(R u101 Z1951 101),(R Z7819 u105 105),(R u101 Z1951 101),(R u101 Z1951 101)⟩,Z3099,Z4339⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z6917 u75 75) u77 77),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,Z2215,Z3382,(R Z5010 u29 29)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7152 u105 105),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2428 112),Z3652,(R Z5727 u29 29)⟩,⟨⟨(R u96 Z1646 96),(R Z7487 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2797,Z3870,Z6158⟩⟩,⟨⟨⟨Z377,Z6676,Z377,Z377⟩,(R u101 Z2007 101),Z3176,(R Z4539 u29 29)⟩,⟨⟨(R u83 Z967 83),(R Z6988 u89 89),(R u83 Z967 83),(R u83 Z967 83)⟩,(R u112 Z2269 112),Z3445,(R Z5144 u29 29)⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z7313 u75 75) u82 82) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2474 112),Z3716,Z5760⟩,⟨⟨(R Z1735 u50 50),(R (R Z7548 u82 82) u105 105),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2867,Z3979,(R Z6310 u77 77)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17578 ok17578)
