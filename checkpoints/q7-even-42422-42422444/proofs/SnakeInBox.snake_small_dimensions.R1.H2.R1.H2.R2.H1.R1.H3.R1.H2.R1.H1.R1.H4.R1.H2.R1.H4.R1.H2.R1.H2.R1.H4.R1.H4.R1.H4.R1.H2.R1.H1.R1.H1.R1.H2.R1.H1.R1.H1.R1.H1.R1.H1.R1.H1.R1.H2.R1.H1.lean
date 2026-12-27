import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s13997 : Store4 := (node (node (node (node (node (lf 141841429250052) (lf 954875284611965122) (lf 1675407238955171892) (lf 127552476479496)) (node (lf 14295670941) (lf 130855776862350) (lf 2089087) (lf 1998964)) (node (lf 7046832169) (lf 972895731106496662) (lf 3260743) (lf 7046832169)) (node (lf 12416639145) (lf 132506789159081) (lf 900827138327379996) (lf 12416639145))) (node (node (lf 109961364504713) (lf 57729259987013) (lf 140204310421719) (lf 107761535320076)) (node (lf 48929945346057) (lf 16174948497) (lf 3252619) (lf 127556503011396)) (node (lf 1062952877965025420) (lf 1794139) (lf 3195235) (lf 1062952877965025420)) (node (lf 137451705688218) (lf 13429734148749316948012) (lf 927848737299611694) (lf 137451705688218))) (node (node (lf 112710479093899) (lf 119310502109321) (lf 1121531562716496056) (lf 134149948997646)) (node (lf 120407060603019) (lf 12544308438262711230546) (lf 3326231) (lf 134154512400466)) (node (lf 11879686313) (lf 14832853197) (lf 3277173) (lf 11879686313)) (node (lf 8523341883) (lf 13503521126143666798638) (lf 1080980471888609364) (lf 8523341883))) (node (node (lf 113810124955787) (lf 121509793800333) (lf 9298289549712696230074) (lf 115459056353306)) (node (lf 17044242358287) (lf 1761367) (lf 3195187) (lf 17044242358287)) (node (lf 1548469) (lf 1810641) (lf 3506557) (lf 1548469)) (node (lf 1548473) (lf 1085498367919390896) (lf 76974940848136) (lf 1548473)))) (node (node (node (lf 4630585349) (lf 1630279) (lf 1135043461982863540) (lf 137448081276936)) (node (lf 14228553880) (lf 5436465169) (lf 140204578889967) (lf 130855977467986)) (node (lf 11879653513) (lf 8120901719) (lf 3195219) (lf 11879653513)) (node (lf 16711622837) (lf 131957033337000) (lf 981891931620196380) (lf 16711622837))) (node (node (lf 1138699) (lf 114912455614661) (lf 1144050661371822262) (lf 130851279847436)) (node (lf 14563877001) (lf 1522266157712302146) (lf 3326211) (lf 135253084520516)) (node (lf 11142328850567662002190) (lf 121510733439131) (lf 3342691) (lf 11142328850567662002190)) (node (lf 4094009373) (lf 139104127393965) (lf 927841584031490102) (lf 4094009373))) (node (node (lf 774704907479523466) (lf 7969930299079227113608) (lf 68727732002907) (lf 115458787917846)) (node (lf 981886983952629915) (lf 14832804051) (lf 3391773) (lf 130857722298476)) (node (lf 16174686377) (lf 16980353237) (lf 3277175) (lf 16174686377)) (node (lf 12819325087) (lf 1144046262788374702) (lf 1135026961187029059) (lf 12819325087))) (node (node (lf 927837191354310794) (lf 1062963875027648652) (lf 14020088513050675347548) (lf 115461874925636)) (node (lf 87421510402190) (lf 65426780905495) (lf 3391797) (lf 87421510402190)) (node (lf 450583) (lf 1990891) (lf 711647910458277904) (lf 450583)) (node (lf 565315) (lf 16846332147) (lf 82472499068936) (lf 565315)))) (node (node (node (lf 40134926016521) (lf 1468220762757849154) (lf 2023543) (lf 108861046964236)) (node (lf 1252047979033116695) (lf 14027448521) (lf 140204511772910) (lf 134155988795496)) (node (lf 15637749897) (lf 16711885015) (lf 3391829) (lf 15637749897)) (node (lf 1531963) (lf 8255283307) (lf 1134993975838007326) (lf 1531963))) (node (node (lf 9597722763) (lf 128107132035271) (lf 66528440393833) (lf 108861181181966)) (node (lf 50029859659787) (lf 981902380739748034) (lf 3178761) (lf 129755660517446)) (node (lf 130853696299150) (lf 137453719216282) (lf 3309929) (lf 130853696299150)) (node (lf 12685107373) (lf 1135037413930401964) (lf 954873085252239432) (lf 12685107373))) (node (node (lf 43432789811215) (lf 8560262142083443753096) (lf 13946306040904549089338) (lf 135249997512726)) (node (lf 1279072875734867994) (lf 134704738771141) (lf 3211559) (lf 1279072875734867994)) (node (lf 20535754804) (lf 16980353181) (lf 3187075) (lf 20535754804)) (node (lf 17114325175) (lf 1974385) (lf 1135043453861691459) (lf 17114325175))) (node (node (lf 97316511015053) (lf 61028197523471) (lf 139105067245805) (lf 1622086)) (node (lf 1409192) (lf 135804250415303) (lf 3473729) (lf 1409192)) (node (lf 135802505322647) (lf 1908841) (lf 927820693310562320) (lf 135802505322647)) (node (lf 1630403) (lf 16846315731) (lf 127552476479496) (lf 1630403)))) (node (node (node (lf 9740205152083657170948) (lf 117661167575234) (lf 1684415537855774774) (lf 130851279847436)) (node (lf 117659959230615) (lf 16174948557) (lf 3187075) (lf 135256305746036)) (node (lf 15906250925) (lf 14564368537) (lf 3408225) (lf 15906250925)) (node (lf 138001528610971) (lf 16846282987) (lf 1116987273641484332) (lf 138001528610971))) (node (node (lf 1155085) (lf 128106595147913) (lf 136905775554777) (lf 130851414065166)) (node (lf 10404369013426501148682) (lf 1744981) (lf 3457297) (lf 137452242026566)) (node (lf 11879702701) (lf 6241820701) (lf 3244399) (lf 11879702701)) (node (lf 12684992669) (lf 69826572574799) (lf 1135019264605519939) (lf 12684992669))) (node (node (lf 9961593097067841052682) (lf 130306155323589) (lf 9372081034555501134042) (lf 8781695096670051434518)) (node (lf 14832345243) (lf 14832804037) (lf 3326247) (lf 14832345243)) (node (lf 7852204085) (lf 8523604047) (lf 3342715) (lf 7852204085)) (node (lf 1441185969646010416) (lf 132507192107185) (lf 9150539923744552026166) (lf 1441185969646010416))) (node (node (lf 936845489248256140) (lf 131405532684431) (lf 1139548161054703804) (lf 1720402)) (node (lf 19730382888) (lf 118211661586583) (lf 3293509) (lf 19730382888)) (node (lf 135252682399894) (lf 1621361844068098088) (lf 1134986279256612880) (lf 135252682399894)) (node (lf 11953832472922519257092) (lf 66528305913909) (lf 107761266884616) (lf 11953832472922519257092))))) (node (node (node (node (lf 1597579) (lf 112163609419970) (lf 139104933028053) (lf 129751499767816)) (node (lf 12080873624) (lf 1712209) (lf 69827243729007) (lf 2015350)) (node (lf 7046897705) (lf 1108004270018969750) (lf 3293511) (lf 7046897705)) (node (lf 16711622839) (lf 136904835670185) (lf 927848736091652124) (lf 16711622839))) (node (node (lf 109962438246537) (lf 40136939708425) (lf 140204310421687) (lf 108861046964236)) (node (lf 1261056277933662216) (lf 1728595) (lf 3260675) (lf 129755526299716)) (node (lf 1433647) (lf 67626072694811) (lf 3228003) (lf 1433647)) (node (lf 1548349) (lf 13429788191944845393964) (lf 1135002771931029550) (lf 1548349))) (node (node (lf 112710479126669) (lf 128106595131529) (lf 1121530463204868280) (lf 84672461881366)) (node (lf 120409073901723) (lf 119311307530437) (lf 3490073) (lf 135254024044626)) (node (lf 11879686289) (lf 16980353243) (lf 3162487) (lf 11879686289)) (node (lf 4228309039) (lf 13503584176538449985582) (lf 1135023662652096579) (lf 4228309039))) (node (node (lf 783713206245908618) (lf 130305886822541) (lf 9372076526007534436538) (lf 135250265948186)) (node (lf 87421577519247) (lf 65426781003847) (lf 3277107) (lf 87421577519247)) (node (lf 16443220149) (lf 1777873) (lf 3359103) (lf 16443220149)) (node (lf 1548465) (lf 1085498367650955440) (lf 7305541231908302716936) (lf 1548465)))) (node (node (node (lf 4630618117) (lf 47834058006599) (lf 1117027414004367540) (lf 78074720927756)) (node (lf 14228553884) (lf 5436448841) (lf 140204578889919) (lf 134154512400466)) (node (lf 15637815465) (lf 5973385289) (lf 3277139) (lf 15637815465)) (node (lf 12416524441) (lf 136355079848104) (lf 1135014318951071772) (lf 12416524441))) (node (node (lf 1006739467) (lf 119310502125765) (lf 1117028513516011702) (lf 134149814779916)) (node (lf 972878684850667656) (lf 1522266157846519874) (lf 3350935) (lf 137452107808836)) (node (lf 131403519221903) (lf 138003407855771) (lf 3178857) (lf 131403519221903)) (node (lf 8389107757) (lf 1135039063399416012) (lf 954870335600754742) (lf 8389107757))) (node (node (lf 918828891648401546) (lf 8560226109437932765320) (lf 68727732002875) (lf 127553416003606)) (node (lf 981886983818403978) (lf 134704470319301) (lf 3473693) (lf 981886983818403978)) (node (lf 16174686353) (lf 14832803997) (lf 3309943) (lf 16174686353)) (node (lf 17114325179) (lf 1080995317913600174) (lf 1117024657037197379) (lf 17114325179))) (node (node (lf 9346855575561) (lf 1062970472298815628) (lf 14020088513050675216444) (lf 127556503011396)) (node (lf 104464276209806) (lf 119311441748167) (lf 3350935) (lf 104464276209806)) (node (lf 974903) (lf 1925315) (lf 819734301515366416) (lf 974903)) (node (lf 581699) (lf 16443662547) (lf 107761266884616) (lf 581699)))) (node (node (node (lf 9740061028098951421956) (lf 118211393167559) (lf 66528440148023) (lf 1146892)) (node (lf 118208171548823) (lf 16174948559) (lf 140204511772862) (lf 135255500439656)) (node (lf 1044936280432255112) (lf 14564384921) (lf 3424597) (lf 1044936280432255112)) (node (lf 4094124059) (lf 8255299691) (lf 1134999473396146216) (lf 4094124059))) (node (node (lf 10403029131) (lf 114912455614601) (lf 66528306077785) (lf 1163278)) (node (lf 50031738740763) (lf 1089988771796639938) (lf 3293449) (lf 130855172161606)) (node (lf 130854635823246) (lf 1810525) (lf 3342697) (lf 130854635823246)) (node (lf 12685058221) (lf 1135039063399170220) (lf 1135017065582231619) (lf 12685058221))) (node (node (lf 43433863553039) (lf 1679437) (lf 139105067229403) (lf 137449020801046)) (node (lf 10478164998020038606860) (lf 14564368581) (lf 3227943) (lf 10478164998020038606860)) (node (lf 20535787572) (lf 6376087631) (lf 3219847) (lf 20535787572)) (node (lf 12819226783) (lf 62129856946281) (lf 9150422830154240180278) (lf 12819226783))) (node (node (lf 114908697059465) (lf 12322920488879407095878) (lf 139105067245789) (lf 115462009143366)) (node (lf 1474728) (lf 119311441649815) (lf 3178821) (lf 1474728)) (node (lf 104465954168982) (lf 66528037642313) (lf 954842291477438480) (lf 104465954168982)) (node (lf 1728707) (lf 1126035163149394130) (lf 130851011411976) (lf 1728707)))) (node (node (node (lf 110512261177481) (lf 117661570228418) (lf 140204444672243) (lf 134149814779916)) (node (lf 963870386419859607) (lf 14027432081) (lf 3195139) (lf 137455463252086)) (node (lf 12684992653) (lf 16711885001) (lf 3473761) (lf 12684992653)) (node (lf 104466222637210) (lf 1941613) (lf 1135001672419401772) (lf 104466222637210))) (node (node (lf 24740957921293) (lf 128107132035269) (lf 136905641238745) (lf 107761669537806)) (node (lf 87421711769739) (lf 64327135158341) (lf 3211543) (lf 127557442535506)) (node (lf 11879702697) (lf 8389369933) (lf 3285391) (lf 11879702697)) (node (lf 16980091053) (lf 62129856700463) (lf 1135020364117164099) (lf 16980091053))) (node (node (lf 9961593105863934074890) (lf 114912724033677) (lf 9372081034555501134010) (lf 8781713111068560949270)) (node (lf 14832345229) (lf 16443482325) (lf 3408169) (lf 14832345229)) (node (lf 7852236853) (lf 6375989279) (lf 3391869) (lf 7852236853)) (node (lf 1564861) (lf 132507192074417) (lf 8043744286519220420662) (lf 1564861))) (node (node (lf 936845489248256136) (lf 130855844044998) (lf 1139548161054572732) (lf 1900648)) (node (lf 19730448424) (lf 135804116164759) (lf 3342661) (lf 19730448424)) (node (lf 8120639543) (lf 1621357445551554600) (lf 1135014318145765392) (lf 8120639543)) (node (lf 11953868501719538221060) (lf 1675407239156768852) (lf 108860778528776) (lf 11953868501719538221060))))) (node (node (node (node (lf 1589386) (lf 116561655931074) (lf 139104664330421) (lf 130851011411976)) (node (lf 14228357272) (lf 5436465225) (lf 69827243728991) (lf 2048122)) (node (lf 7046766601) (lf 1108003719927611542) (lf 3342663) (lf 7046766601)) (node (lf 12416622761) (lf 136355549880520) (lf 954870333855924252) (lf 12416622761))) (node (node (lf 109962438312073) (lf 57729259986953) (lf 135805995245751) (lf 127552744914956)) (node (lf 10268893321) (lf 50033618231379) (lf 3293443) (lf 130855037943876)) (node (lf 7449485359) (lf 12765696389844770185242) (lf 3260771) (lf 7449485359)) (node (lf 4094124085) (lf 139104396091597) (lf 1080962874132160564) (lf 4094124085))) (node (node (lf 112711552868493) (lf 128107132035209) (lf 2056315) (lf 107762206408726)) (node (lf 837756402579759242) (lf 14564368595) (lf 3277083) (lf 137453047332946)) (node (lf 16174686381) (lf 14832853149) (lf 3211639) (lf 16174686381)) (node (lf 12819325111) (lf 140203907735759) (lf 1135023667417153620) (lf 12819325111))) (node (node (lf 927828394321764490) (lf 130306960629901) (lf 2072701) (lf 108864805060676)) (node (lf 105014032031895) (lf 47834326425623) (lf 3309875) (lf 105014032031895)) (node (lf 2007221) (lf 14765719760) (lf 3383707) (lf 2007221)) (node (lf 1515697) (lf 1085497268139327664) (lf 76974940848136) (lf 1515697)))) (node (node (node (lf 1122313) (lf 1468216364308684866) (lf 1135041812513849524) (lf 82472767504396)) (node (lf 1237015) (lf 7583965261) (lf 140204578824383) (lf 135254024044626)) (node (lf 12416524425) (lf 14564384981) (lf 3293523) (lf 12416524425)) (node (lf 16711622825) (lf 1925227) (lf 819741998096760862) (lf 16711622825))) (node (node (lf 1812045835) (lf 128106595147973) (lf 1144050111280234678) (lf 135249326424076)) (node (lf 1269787) (lf 133605092925651) (lf 3449251) (lf 115462009143366)) (node (lf 131404458745999) (lf 137453719216338) (lf 3211625) (lf 131404458745999)) (node (lf 8389107741) (lf 1135039063399415980) (lf 963877534855512118) (lf 8389107741))) (node (node (lf 918828892453707914) (lf 8560262138234951729288) (lf 67627146502203) (lf 130851950936086)) (node (lf 981886983952621706) (lf 14295916741) (lf 3490077) (lf 981886983952621706)) (node (lf 3959873589) (lf 16980353229) (lf 3342711) (lf 3959873589)) (node (lf 12819292335) (lf 1144046262788145326) (lf 1135039055815114819) (lf 12819292335))) (node (node (lf 10035389090457605734408) (lf 1062970472097415308) (lf 14020088513050138345532) (lf 135253084520516)) (node (lf 104464276177038) (lf 135804250415315) (lf 3375425) (lf 104464276177038)) (node (lf 7986405399) (lf 1990851) (lf 900799095143686160) (lf 7986405399)) (node (lf 680003) (lf 16846348531) (lf 1114120) (lf 680003)))) (node (node (node (lf 9740205143287027277828) (lf 963883583378350274) (lf 1684415537923153974) (lf 115458116829196)) (node (lf 100066162573463) (lf 14027448465) (lf 140204243271870) (lf 135255768875116)) (node (lf 1417261) (lf 14564368585) (lf 3391835) (lf 1417261)) (node (lf 8254873627) (lf 16040960235) (lf 1135014319756378152) (lf 8254873627))) (node (node (lf 10403045515) (lf 128107668906183) (lf 13872496543862660726840) (lf 127552879132686)) (node (lf 50031738707979) (lf 1089990970819895490) (lf 3211535) (lf 134153707094086)) (node (lf 3288719401) (lf 6241869909) (lf 3178861) (lf 3288719401)) (node (lf 12685058205) (lf 1957999) (lf 1135017070347386952) (lf 12685058205))) (node (node (lf 43433863667727) (lf 59928551661581) (lf 139105067163867) (lf 107762206408726)) (node (lf 1279072875734867980) (lf 16443449557) (lf 3260711) (lf 1279072875734867980)) (node (lf 20535787574) (lf 6376054863) (lf 3244411) (lf 20535787574)) (node (lf 17114325167) (lf 62129722695761) (lf 9371783759039157452854) (lf 17114325167))) (node (node (lf 114908697043081) (lf 131405666967751) (lf 139105067245757) (lf 130855172161606)) (node (lf 1474732) (lf 135804250415255) (lf 3195205) (lf 1474732)) (node (lf 135252682408119) (lf 66527500509225) (lf 963877532305375248) (lf 135252682408119)) (node (lf 46734143692805) (lf 2007157) (lf 134149546344456) (lf 46734143692805)))) (node (node (node (lf 110512261243017) (lf 1646665) (lf 140204444672215) (lf 135249326424076)) (node (lf 117659959279767) (lf 16174948553) (lf 3219847) (lf 108864805060676)) (node (lf 15906349229) (lf 14564270233) (lf 3514795) (lf 15906349229)) (node (lf 137451705696443) (lf 68727060930637) (lf 1135014320024813612) (lf 137451705696443))) (node (node (lf 95117487743115) (lf 114912455598217) (lf 1121531563521933528) (lf 108861181181966)) (node (lf 102815008792731) (lf 64327403610181) (lf 3277079) (lf 129756465823826)) (node (lf 11879702673) (lf 8389369885) (lf 3482023) (lf 11879702673)) (node (lf 16980091037) (lf 69826438324271) (lf 1135020368882270286) (lf 16980091037))) (node (node (lf 9961593105864873598986) (lf 130306155323533) (lf 9372081034555501002938) (lf 107762474844186)) (node (lf 990895282651873420) (lf 16443416773) (lf 3506473) (lf 990895282651873420)) (node (lf 1387172460931514421) (lf 1585318752055656528) (lf 3416479) (lf 1387172460931514421)) (node (lf 1564857) (lf 132507057856689) (lf 9298122883533751631926) (lf 1564857))) (node (node (lf 936845489248239752) (lf 114363102445710) (lf 1139548160517701820) (lf 1933420)) (node (lf 19730448430) (lf 135804116066455) (lf 3162439) (lf 19730448430)) (node (lf 3825639465) (lf 1621361843598065704) (lf 1143993478645571600) (lf 3825639465)) (node (lf 11953868503918561476612) (lf 1675407239156768820) (lf 9224263824355973709832) (lf 11953868503918561476612))))) (node (node (node (node (lf 872488965) (lf 116561924366530) (lf 1135043461982863572) (lf 134149546344456)) (node (lf 116560313417880) (lf 7583965263) (lf 14093884496544365527102) (lf 127557442535506)) (node (lf 10920940896786848227336) (lf 1777753) (lf 3457359) (lf 10920940896786848227336)) (node (lf 12416622745) (lf 136355549880488) (lf 963877533110681628) (lf 12416622745))) (node (node (lf 900812294652559497) (lf 57729259970569) (lf 1144050661371822294) (lf 129751768203276)) (node (lf 14563877015) (lf 1522263958689046594) (lf 3318163) (lf 134153572876356)) (node (lf 7449468943) (lf 138003542139091) (lf 3309923) (lf 7449468943)) (node (lf 8389107771) (lf 132507057627309) (lf 1135006070465912884) (lf 8389107771))) (node (node (lf 112711552966797) (lf 8560262142083443769540) (lf 69827377979451) (lf 1228822)) (node (lf 981871590655615114) (lf 121510330785989) (lf 3293467) (lf 129757942218856)) (node (lf 11879653521) (lf 14832804045) (lf 3252619) (lf 11879653521)) (node (lf 12819325103) (lf 1144046262788374734) (lf 1135024766928781398) (lf 12819325103))) (node (node (lf 927837190414786698) (lf 990906280989720716) (lf 68727732084845) (lf 1605700)) (node (lf 105014031999119) (lf 65426781003799) (lf 3326259) (lf 105014031999119)) (node (lf 1499191) (lf 23757406274) (lf 684626312694005776) (lf 1499191)) (node (lf 104466222612656) (lf 16577896691) (lf 78074452492296) (lf 104466222612656)))) (node (node (node (lf 22541666230281) (lf 1468220762355195970) (lf 1135043461982617780) (lf 84671790792716)) (node (lf 1252047979033067543) (lf 14027448525) (lf 140204310388927) (lf 130857453863016)) (node (lf 15637881001) (lf 14564384969) (lf 3342675) (lf 15637881001)) (node (lf 16711622809) (lf 7449976939) (lf 1116979577060089886) (lf 16711622809))) (node (node (lf 1812062219) (lf 110514274869385) (lf 2039929) (lf 82472901722126)) (node (lf 32437673615371) (lf 133605361377491) (lf 3482023) (lf 127556637229126)) (node (lf 104465417232526) (lf 120960977617050) (lf 3260777) (lf 104465417232526)) (node (lf 12685107381) (lf 1080994218401956012) (lf 954873077803057219) (lf 12685107381))) (node (node (lf 1171471) (lf 8560262142083443769480) (lf 13946297033705294348346) (lf 134150485868566)) (node (lf 1286173) (lf 16443416787) (lf 3162407) (lf 1286173)) (node (lf 168229171806260) (lf 14832738461) (lf 3424633) (lf 168229171806260)) (node (lf 12819292319) (lf 1144045712696787118) (lf 1144046255204073539) (lf 12819292319))) (node (node (lf 79724190736521) (lf 1695823) (lf 14020088509751603462204) (lf 137452107808836)) (node (lf 12148121769) (lf 119311441748119) (lf 3440961) (lf 12148121769)) (node (lf 7986405399) (lf 16242262210) (lf 918813493921603600) (lf 7986405399)) (node (lf 1614019) (lf 16577880275) (lf 115457848393736) (lf 1614019)))) (node (node (node (lf 9740205152083120300036) (lf 113263121064130) (lf 1684412239320891446) (lf 127552744914956)) (node (lf 117658348617879) (lf 14027432137) (lf 3162371) (lf 134156391448686)) (node (lf 11879686285) (lf 16711885013) (lf 3318163) (lf 11879686285)) (node (lf 138001394393243) (lf 16846266603) (lf 963877534184423468) (lf 138001394393243))) (node (node (lf 84671925944459) (lf 119310502125705) (lf 136905775554793) (lf 129751902421006)) (node (lf 10404369013426366930954) (lf 1089990970954113218) (lf 3244303) (lf 135253218738246)) (node (lf 3288702993) (lf 8389369941) (lf 3211631) (lf 3288702993)) (node (lf 16980091061) (lf 62129856929871) (lf 1117004865827602499) (lf 16980091061))) (node (node (lf 9961448981879765196810) (lf 59929625468941) (lf 140204578660539) (lf 135249997512726)) (node (lf 10537361549) (lf 134705007206597) (lf 3309863) (lf 10537361549)) (node (lf 1482805) (lf 8523604055) (lf 3277179) (lf 1482805)) (node (lf 17114325151) (lf 132507192107241) (lf 9150512902146787754038) (lf 17114325151))) (node (node (lf 792713258540826760) (lf 114912858267791) (lf 1139548161054703836) (lf 135253218738246)) (node (lf 3691372585) (lf 135804116164807) (lf 3260741) (lf 3691372585)) (node (lf 135252279746710) (lf 1621361844068098120) (lf 1116971880478695440) (lf 135252279746710)) (node (lf 11953868503918762827842) (lf 68727597867093) (lf 135249057988616) (lf 11953868503918762827842)))) (node (node (node (lf 92369178460297) (lf 48933166964805) (lf 140204444672183) (lf 137448349712396)) (node (lf 1253401) (lf 14027399313) (lf 3227907) (lf 115461874925636)) (node (lf 15906218125) (lf 16711884953) (lf 3162467) (lf 15906218125)) (node (lf 137451571470490) (lf 62129722466349) (lf 819750794189783086) (lf 137451571470490))) (node (node (lf 95118293049483) (lf 128107668906181) (lf 1121531563521802424) (lf 115458251046926)) (node (lf 120407194837147) (lf 12544200349672429731908) (lf 3293463) (lf 130855977467986)) (node (lf 16174686383) (lf 14832853205) (lf 3178869) (lf 16174686383)) (node (lf 4228341791) (lf 61030076637231) (lf 1080980466318344259) (lf 4228341791))) (node (node (lf 113809185431691) (lf 130306960629957) (lf 9372081034554964132026) (lf 1261594)) (node (lf 1302559) (lf 9003002018649834406084) (lf 3457327) (lf 1302559)) (node (lf 1515701) (lf 1810649) (lf 3441021) (lf 1515701)) (node (lf 1564849) (lf 1085498367919587536) (lf 9150566945342316298294) (lf 1564849))) (node (node (lf 14295670937) (lf 130855844044942) (lf 1139544861982818492) (lf 1949806)) (node (lf 1384489) (lf 1108004270019068102) (lf 3211591) (lf 1384489)) (node (lf 12416639157) (lf 136905372803241) (lf 878296495806578716) (lf 12416639157)) (node (lf 117111747322053) (lf 1675405039931916340) (lf 115457848393736) (lf 117111747322053))))))
set_option maxRecDepth 524288 in
private def p13997 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x102a3e9c16b01f51f460b780fa8f9f0b8415c82b28f9b159415c840080e30cac03847cb82da05523e4c1f30e411f1e0f981c2827306cc09c81e68f8b118c22d83430f291f0e218837c8f830aec20047bf82d605421fec43107f91ef63d5814904061eee14c83e48f73055c07947b782d61e0607d80ff0f011ed608880f28f67152426a47818f0203ca3d8c0a501111ebe05280208ef30b9c3bc47ad85c6083a276c293042d121e27684868f571c740a4814501e11ea60af80f28f4f0a6c39d47a5822208e41c447a3854e1e8610e82e104311e7e17082108f3b0be420982190522086403882350f0d1e6e27184a28f330fc415a82b305d61e1a3cbc2750ee91e560db847e83bb09d4118821682f30fc4159417782f207740bb474f82461d3a3c9c10501f51e4616482b48f1f0b2c2b2478d87e20b3415982b504020bac11487868f170b3438a4789861e0c0a3c3c32706c914d629a851e8f0b0d24230407187e20ada024c0710091126624c81f88f07140c108478182ae05423bfc503041d1df612187148ef70ae4154477982de02423bbc22f0e291dd6114821688bf08b410b445d88be0da422e477382de03f229dc4bb0121141e29d854a86bb141c1ae4771845a08623b7c6d3041d1db638a82030ed70c341a383648ed308743b3c2b90e290dd620b837501f51d96110820e8ec702940124761844a083a3afc53b06cd1d761018565043a0ae43adc20f0eb313cc15347578012129a3aac4a709ca05420cbc1970332079a3a9c2610ac91d460ab81528e9f12041e7474b854e1ba40a8447387d211cc230471782460f441e5455d80661c022a9c3990aa307c439245418362048229fc2bb054d137e052808483b3137c0ec453d81ae013229dc50d054d14b6019874a8a5707c4390451788320aac240832108c513ae0f98716835307bc0d441f783d207da0fec1e903f907ee0f481fa83f307a40fc420f83d6083a000c4eb0001139e27584e6898313ac26044c78a2e131a25fc517097d12ce28b84b28a0f14f428344df8a7a137a28ac55d0a29149e29d8540898b14ec262451b8aa614b228cc5510a7d13c62a8852a86cf149c1b3435d8a360d72254c51906b9076627881d8800312a4000449b89360002153c1ed054d0aae0f682aa8e9b07bc36a421183d60842101c1ef04050ace0f982b2856307cc158420183de080210cc1f10431085e0f88216856b07cc15a42b783e60ada378c1ef0de1011e0dc80468e97035c06546cd84f2086a066c0e3019914e61c8867c82670d9c3668538826304c40ef813287870e4c1e1443583d610d2212c095084a025a3a4c16705c21bca3a3c431082d152629d85488aaf14ec2ab420d83d608323a2c38f0dbd1bce0f586f301f9151e2a385388aab1b2c27a44a1894215523a1c0fd094b000425284d68e830d9c00084a50a4d1cfe071809c89ff000427f855309351cf626880fa8787120c1e145378aa614da294c52906cd1cee0a18078849b0a840a5807a8497092c1b1824c837b06f423e471f852e1b3e1a08364880b10142b0c34908f5081e187871e83530ea410340d5835200ec06a44b987d607cc16782b4886b10d407d446f867a12e4266846e8a3b07c4117820281a30cf40d6846f01a213362b0851d0999157e1f3836e8a2707c41f586ce895b08bc01042c18abe12b428982c0804f01fc01344c38a3a130a39cc395078d12e60d680d4895f12bc25c47378126021239ac41909c215162a985448e67065436d44a389460002398c0a501311cae0f7872a8e5f0da4203472d82ca03ca395c2dd040d1bc612182028da71b4c1b3451f8a3e0d9a2adc6d709f9153e2ae855a89f3145c27c40cd806a0332285c2ab09df0004285853b0945136600b84cf09631544258443589b21bc4107441385f2086a0e1c035000903061a280c101b905ee184817b0386104c0ec84350a9e13ba10dc1f10435132626480d48e5303040024719839a1c62393c2dd01111c961f4836e8e4704e409047218066001238fc29106c91c7614e83e48e370f4c1e04719827604ba38bc2b105660fc4198471583de0812276c4ed03b115960f782068ac700cc024454f895a153a264c35d0992157428c4047869e011c06e45118aba1442276c4ed0aca158a25dc553097513a62ae84e88e270e5c1d847118706110a387c397075d1c361f6836e8e170e5c1b74709838a066a383c1f100091c16041870501151be60f786f88e0b0c640554703863a02aa380c1ef00091bfe0f7836e89a7134c25bc547096d1bf61cc836e8df71224216421583e2085237cc2cd056914d62a885348def059407a46f589a203e2290c52106cd12f629d84bc8a07145c281449f893e0002253c001094b129c25244ab89561362379c4d904221bc62558504896b154c25a449d893a03f2377c5030a2e135a279c4ff0aa6142224cc4f30932125e24b8000855307b4154450d8a2e1432292c36705521494376c53b0a1513461b384d10aa61482375c1ed05560554374c50d0a2e1392373c12701f91b960b586db86ce1b6c0aa449d89a2127427081548dc70544270849d09a203ea370c16b02a91b7e29283668dbb0b3404546db8a4a138e29d84e28db307cc16682068daf154427946d580620012369c5210da3154c27f44a18942148e29183668d9f0be415b46cd8a8e148a365c55309a1) (q (ReplayFast.packedGroup 6 0x230a475c2e702da128c28584bd09c6024405987ca87830f441e044a5894a1b9a46ac47111aa21aa474c4710819239e0b586e691cb0c5c220489f85ce0a9c0b4889e8dd3065438e86e90dc11d5e0f4875691c71a141c9867e91c30aec46247a385761e8a46fc2bb0a49237627c887e9187230c3bc48db85ce05b436f86db097a1bb43bc80b30555227e284850f0d96139c07d87b90f7d12d600584b48a0f0aec283485f83d2227c42f48d987ce235e21b840a91a710dc213487d886e03d4205887d0811132e26580fa89a3134446948d588b2072c24a48d382d21fe4468c7b901f52056206840703122052467c3990cfd1f5e3eb840a8e8705a43a148cd8a360dea2abc1690ea909960b4855684bb0974132427784ee0d92099c3930265232e26b80fa919306ec22d450785ce05b42838746918f14342a541cd839a04ba462c50f09f61e8e3d181fa86bb05a4373427386ba09ca461c0b10555060e0c184429183194c32686fb0ca114ee29d8154917f0e3c33f48bd812202cc0aa48bb85761d7a45cc22111451e7e137879e88c7122423148b7857620f23acc02d000113be0f584ee89430b9415d87591145036e19181950722128406d41f984aa07e2411c2bb104512d601684a680b312d402c48b589e20df2459c38f0e811cce1c887328a7714ec27048b180aa03f2457c0ff0fa522b604f808e915705ac21a44f385ca13cc45146eb8a121bac25d80af01211cd60b6873489e713cc155455989ce15622adc2230576156a454c2230fc5229e19183930a492296172821089df13bc41e455b83f6156c451c2e5041d19061af830084cb09941b240cf819e021231fc641057618fa198c0d70661033e0c38313015502de06780b681b7119c22740758dd20a9a025c25d00ea012a026c26501b60132450c1c503cd074e119802081db074c076423585d608d410c489f8dae21fa44ec18d08850bce11a82f304310b1617782c50565226e04f80888fc71f8c0fd489983f6156c1074897885e205a44ac2390431224e25d808e912315540fd488f908e14a2446c2e10df5222e217842a9113059c240842c910f065419186ea8fd3065419187e8842b02ac38183130429148e1c785228ebf07b43af449983d21262237c1ad08dd211e0f5800083030604423488587321c323cdc33d0f35216e1cc885a90c308fc4304805872a2012403c395100d1bee1f686fa902f0fb440b488383ae124a440c1d701d9210e0f588428e230c6c388480b831e202a419c1ef10650ea61a683a8837b0d440de487f8012089c0fd487d83760d2423e438787ae0e1a174c2e9041d11ee1a1847a90f7047c078487988fe1c2c23d487785fa086243ac3ed0e1521ce1ca855e90e30e541eb83c8895f120c20c406d895e01b2437c11101e10e8e1c883a288e70d04239483990da20e23b7c1eb04421dba1a2c34501b9050e0a1807c85af00bc00042d185a20b5c1b2486d84320a4410d486b872e0fa4238846090d30d0413543a5823e213413183af074a0ec2433c22f043121961b4840703121032410c1c501ea2084079486384561c52430c2c30e29217e1c7851e8e370d342b24547869a11da291c5230a8e1c6a292c1ed0a4921760f781c290b712241e3485982ae215e0c8815287430e3c1d0485585ca05a437548538dde0832428c43708110e8e23383a28f3706b423545578f36055227ec55709f9213e0ab8086909b047c07a484b86460aaa424c239042d1cee00f8025053e1cea423c17f01e52116138822104190f160f883c5052609ea421c1e90d391c7619182a889db0c54186821884ff0d8413f4119823a04640f34405822e046c0f34207836e1012102c1f10426081c101834704090f9638e84ed07c906a60d4840e90830c4421e483f8962005a41ec2e5054d20ee06b80c487bf0a4c1ef483984a2086241bc2b9011120d61a1847c83f308840fc483386360c5c102483183a2124a40cc3c7079e04fc1f24207840e2064102482f842e1c7c10d482d81ea0614078482b82be043608680f2853b0a741f1482981e206cc079482785fa0262136c1b701e909a6136836104d12096214842d0622110a40ec81d06f9208e11081fa8e3f0c3c38f4821830206c60a081b103cd0e960db83a5080a159240fc3ad075e06dc1a6847a903b140c298481b853a0f7a40cc30d06c9205e24484268fcf05a43f3481586221102409c2fb07de0aca388c18d0e210ea60dd83a908f92046082837d0fde03ea407c30f063a0262406c2fd0435202e18f84429013098c101480787ae20140ea83c6900b0f5c1e5480386be036c400c2c90fff022c0428187015506861eb83ae833f067c0ed81a08ffb00ac25344cb81fe03ca257c4af09951fee08280f880bb00bc02e43c385f20ada02dc4b500b504ce09983c28ff31b7c27181508a7b00cc29e47f781ae022a3fac4d10dcd1fce16e87148a6b00a400243a38a6a0e8a3f8c26f0de51fa63f481528fdf12ac29947b981fe1ee23f6c39506dd155e36b81fa81c31d64108405d81c20172228c55708a11fae09380f88a9f153c25447a18f420df23f4c6e905511f9e25280fa8fcb0e5c39247e38ab608323f0c183088106d606e81b501111f7e19f83308fbb06e409043a187a614d41d047db87e20cac15a44ff89fe08321bcc43106f11f6610e83888faf10bc20b47d58706) (ReplayFast.packedGroup 6 0x22b2369c2210da5236e0b081e691af08843d640498062012237ec3f103e61bf202cc02b00d6016424d48cb81be230e170809c917f0bdc15b84ed856621b419f84ed06c905fe0d7817e91470a3c1b2443f863610fa057c4bd09c602ba0f1c317114504be0ed81e3025d1dc63b8845f117b08b43b648b989da1c5203bc14700ed1e4e0b58792881b059437b83e70752103239bc0bb0e6d145621883fd0a2a0df245bc217115708ac1b244ad8316044a14dc0a5095a0a6c1694079828e01e2074c0a501d1029e10c84a1012e029c12840e981d2128243cc2270b3d17f601a86328b3f05ac2fe43ff87fe146428f456b859a1f6a0dac1b501090cf6436836481ab07b40168007094501b606a803b00d90a462448399079106b618782130521034e19e81ad01a5015602a80510b3e15ac09e807888f70754249446b858e1592223c18d03cd0a760a48381053908fe11f8714831f063c18f80aa87730d1c45241438536050a1acc1c10772111c1ac848685830b04235444187061c4422083e70819114e43c845308f5110e221811302821bda454c1af038e079a39cc3d70e71229e0ee823506c90a46148824e8e6b1cd43e5445188a21b7a369c6d30419229614b8364914309d41b2424184821e6e11e836481d303a4075407d812a029403e44cd899a1e6a274c2cd054d00f605284db007a007a01fc0a5010600fc274489f87860be43ce82f3113e21b419483648feb0e4c3fa446387da0e64231476d84060a3c3b6489f85661f7c15b489b83e60fc438548998406096c3b642398472008a43fc1e1030a130a29cc5390d0920de041808502ae0ae43a541f7844207da153c2a705650846377821090670024454455b8012156a3b3c7670ebd14ee005853a828701140a1481181e2080c1d383888fe322fc33e47dd8da622921c7c38f06cd1cee1c883668c3b0b843b744d989b203ea304c007094d17f621888108b5b1d1c27cc5490dbd13de09187f088970b4c3a9886306c90b4e16982d906c9100627d84f709f2139c293836702a6112c2004561831a15660a081128aab20cc220453b8442226218cc319013506c60d880f28a5f09c43f145158a4e14ba0d8c1b101e9142e077840c81d3073c04c80e8864b12a428a8324889f0dac0f783ad07620d3c14c826685430a842274507821203c227ec7fd119513ce0a087dc89d306e4261417f82fe228226ec1ed094d12ce435833f065d0dd62a286cb0da20b8c0b583750f59006625984f9003202c40fd44db814a1cea261c08301120d2c06e44a585c622aa250c0a5012d113e0a58078856b0fac15a443d863610f2182c3d7075e0eac0dd85608557089427f42a7854e1c520bac1cf02e9031e0ce81c9018d0a9e2b2871f05690a8e0b3873084cb00ac25240db83da036a0fcc00b03f107d60f584a6815f023c0578150820f035c04140b1813e20da046c10705ca02c40468221117213cc0fa850109ca12f40b488bc816302c4083421f83e21b52083c1070ce207c400280310c6602340b481070146087c33881f103d219f439986850aa61a0428388850d05087e0f4867d0cfe22fc3fa408d811a19ea083c1070327002c309417381ea23bc0784107820e19c20aec14907c9041e08381e903e2057434086070e4905760f881e9057613f4462410783d21a140ca81690ab21ccc33e80a30c2502d6238845881671e4c2aa887e814705a4478408d811a0dc4059800905ca05a40fa84d709ca03f407d815502a204d40c9817d020e137426d84c309d2057445b84a10a12087c05140b3811a02c60f482e502d202cc15380b5016214ea059c16905ca128c28580b304c902be0ab889a811b05cc0f48609015e002404682a302da0b9c44381f103d2236c1c68725089d0a8e004800b0c390236046817705460c1433b82e702da16b444385fd11b60e3439240af82e607a434182e7118623ac27287cb015e02d425d8509055518762fb861d0ef308e4088870701e200f401146098d020aec0b9889f0d0502be3bc80af11d505ce0b9867103e207a43868607871a134227ec535000105ce0b98684889f002427e860882e7113c0b98606912b0e341b74173886e0f9c0ca808d02d2221c0aa82e109ca10ac213850d091e1c740b982b902fe235a303c60711f118fe15d86808c0f065415188a7057605a4443815505c2139444a86cd0c0e18fc0178756914f065445348f9832a1ad415d88a78e3a143c273816902a915660f4800b005a0992227c67f0d0a229c15d82b9064606541c9868107ce235c47a815708ca054c2ac844e914f229c342485187ce21421e0c3c10fb11c4e238871291d30f5c1c24893813e026a282c5010a0a138c3dbc4ab0f6d01d617180748fb31b44365820d0fb203e20cdc1df03351e060b2840c8dd70fa447440a38146224a27ec1650f6902ce25e80b301210a9e17286eb0555053611084fd117101d603a82a70a12143c36584e7029a1efa265c1690f0105360ab814d099501d617180750dc1228e186842a87170e2c1f0c14907c117f60b287b50bf907d6281850d114607d441e48f78d2a213430e475983d2002c3ac48f587ce10dc20348f388e20eaa461c8c3094d01ee0a3807a91cb0f5c1c4410d8812043447247d981fe1f6225ac1e9096923c6426887b11df055c07f86e291870b9c46148ed83ae1252461c4bf0a1a))) (q (ReplayFast.packedGroup 6 0x7ac356829f04520b442068564810f097414f81eb03da1ab4178889d030a1af436286c108ce1aec07786bf049a0f4c2e585cd08ee11e41b081b7010e1692077c25d03d20c143de81eb03da1ab40f483050f2e0194178889d04ba1af414f86c50d82119c07785cb0ba20d3423c85b703760e7c2cc40ef83d607b435681e9060a1e5c032825d053e0bc444e81850d7a1b1436084670d7610cc043820104260b4c199871b03d207b42e685c30b76169c1ea80ef0b360afc1cf85110b7212a441783530b9108060f581ed0d5a07a41828797040a085a0f2c34d0401021e0f581ed0d5a019412e86bd053e1b14233815707f2021c0f283730b9a0d242df41e58b660d242d7408783d607b4356806505fa07a4182822f0e060b4c04383510b8506160f686bd0d8a1b0423386bb03d20c140f586ad03ca07840c284790b4e17441fc85c307ca17341e986bf0f2e0b4a14fc1ed0cf20fc414f838080a30e14028857707ee15e21c2c58f07ee16421c0c33506760bac1c0836486c708a41b1820087031e341b1c28f0ee902de05b808a867707ac338432787e20a7e1938790801f07a4353821d0d5208c414f86a1087a10c43a3833b0aee150c00788b484bb097419a435d8afa120c352433583d2199a12ec33511e2159412e8335040608a409b833983da19e212ec33903d609721acc1eb03d20b3434e433983d207ac34e8335059a23c42b2425984b20ce219dc08f0372105a19ac30f061a1c5419d8842864b0cd4192433b83d207b41758668867308f4101433787de13a20c3c08b030e02120aec38102b90c46078882906210cbe3fd871704290c5e18b8818863319bc0ca865c862f11ec24983cb03be1eea18ac16f0fa21ecc20c4215820a0dea0c3c18704290c463918121028a0f2a146c30d0631010e146804286170fa423a8408860f0504223430583da1a7a17fc53f118e1d1a160c21d01a10176093835d09a60172155c2e501210a7609787228513096c1004285830a22a2022c0450f4d06861ca81a084f700cc41d4267886213e420a426384c2080212ec1ed0ce5093640d83df042d091e03f815f0e061c52115c1050fd5081e1c58384819f033c04541d788621e843a340e985fa03a2075c06101d5075630781950c3d030e0618561068213aa02ac04f00a907460d38358835f0d0c22941ab83d613fa0d1c4b30021066e0f582aa831f07ac3c14059800e01620c4c22b1171058e0c6844282970e54182414983d6182209fc22f0ed904f60f5838e82730c5c20140d387ce234a068c279042d030e18a83b8817f07ac447407b9012098c08f887b109a0a7438780be80370a7c00d807a817f03c42b28203040e0ecc1d88395053902f614983ce812f1224412406d86c623e40b882fe80cb0bc41b2404386760e742a7846c80770ae43af403983da13741b3402583aa071c22d4023838e04e2008c6eb002203bc396401187d211c420386eb03120e5c1cd83f5088a1c4c1d682990fca07c40f781f30086008c03283c503ae0044230847304ce0d941978039060e0c6c21c80ad017e12541ec81e70346009406985b50b8a16f42e3833906aa0a1426440258b0a162c2c385810b060cdc2348355050a153a008c0230e261f940f9806503ae0e5c23883ad078a0fa4203829903e2010c0f780030dd606241cd83f5088a06bc22b81e707ba0f640a4813f029600944768067087203ac1b280ad017a0ccc01d80110b1216142bf858b0b020a9418581ab0581004606885b50b7a16742ca857b05120044036403b8b2e171c2ba803b0b0d01961cb847107d2116c05a834101860cba011c3e908e2101c3898397075a0a643f281f103e6010c0118299013a025c18f80650d9e02d2032c1d1083e1f841eb849480870c4436780b5083a0bfa011c6eb07d211c420381890e260e5c1d687e5004607cc0f88299072e11c41f481630086116c032856104f60f640cb4065800601a4032813d1151010e14c81ef0682099c0f98003078a115c032832f008603120b1c003016a21ac1e281af039601a4032813d03cd008e389839708e20eb414c83e9080e008c47a83d708761b3c46a40238fca11c41f484070dd606240b183e908e2101c3898397075a0a643f281f103de0094011818e82c707cc389839708e20eb414c83e90292058c1f181e7091a116c05a81970ac1009618d82468047008c01282a1063e09720c7c7e503e607bc389839708e20eb414c83e9080e063c126819b0682099c2b1832e83371f94389839708e20eb414c83e9080e1bac0c480b510d606bc0e581e7010a0f6422780d7033500ee01d846e8ac30d04197419b83360f8a194c77f0ac1009e121877d0f6a044401342b386520b2415840cf819e0aca15bc3ef056d23ee0b2808a9023044412188108ac7035c2b1462f83e60fbc3f6440388060d2416f44cd824e18ba069c4cd01a523e61b1830091e3097c12c83648a47049c29140b587d20e5c05a48bf87de22fa3eec1ed0fb923be16682b0856b0b2c15a456183d60d9a205c1650dee1cb42b0840a826f0b1c1b2406d826e01b2475c3eb09d122b62b28715052e09aa3c0c2cf07d61e0217ac2f506c91e0e1c782710f05219e1f884e8812b029404a476d90ce1db410b485b86960b7a0e6c39910b60f3c09f81cc89831d1c04881b989821532060c1b9018120de27088370976) (q (ReplayFast.packedGroup 6 0x86212bc0ff0ec509361708730848700a4383423d82d607b211cc119103e03d2119c07b072a0e920d4c1650dee0b740d4401d82ca1fcc00e8726845f003c1d1846704a61f32116c3e702ca0b7446c840a842f0b940b4843484270b940b4874a8423147414d8776840b141403a87690f59080e00786070abd0806007816b0eaa129c0ab84d7115e03ca02fc11110921de43d2823900be0a820ffc2fd104e20e418f842a83db003c39e41eb801e1fe20f4c00f07fd07961b1836483a70fac27685128307060c10b40e985f213b41e1406185fa203407480610941073e39884a1039e03ac10d41bd85c20ca20dcc26f065d06de07d8221112106ce17c82b0835b05ac0b48656830f003c37a418385d609da0aec21101f5048611288530ff503be00782bb07fd003e0f4800f0ccd03b60ab803e8187109c0c1842c801f0ce400786d8814306540a94087824e18ca007c33906760cd4007808700a301dc14b88aa801f0cec19a80a106c60cd4007822d00a102861668334810f1e2c19a407985f208640ff80c3056101de1a08347056101561d4826d08f9014e0d98120801f0144187800f049e07b40f586ad066e07ac0ff871f03da1ab414f825d04020ad42a38052801f01440ff830f0eee084c00782f9030e0d92007c05103fe1ddc007829f04ba07b402a8065069a17fc35d86c50d7a04142c9840d08ce1b0202ac05500a2084c0ff829f04ba07b413586bb0d8a1af4361834d0f5603bc18b836900ee2054420407783da1cbc10286c080ab0144187826106c901463b5871480430da4274401b82821502007c335010e003c175830f0499003e043800f058e1c5400d800f010e014416380210426061c043846b001d01460438021066e0c0a007c0510e9a003a028c05104ba22b2010c08703d6015200dc0210035015617c867080430c3c18687148037003c00d8021010e04dc3bb833a804308f403980208037006c04381eb0ce2062c18982f901560b343bb401b83160c4c04f800f010e0a7c0f482e110861aac17c82f70caa02ac354801d01a21a940b684af0372023a007c08701fe07a4170801b10860be417b86550d52003c04f816d011e12f426a87d0801f003c03b8079010e006c42182eb00ee0d940f482f70d520be432a800f0c420974134863b053e1aac02a821301da121405080210bf1028619981e903da01ac2b3856f0ada028414584a90592144415f857281db006c0f4808710860bdc35482f90caa03fc170831480ab01dc00d81e9010e210c17b86a9001e188431d829f0d560974351805509221a941f081bd0906173c03583d30bf221243504055803601dc0d682e104ba006c043884305ee07a417c8655036e1204354863b001e05740b683cd01da1c642c680550b5106de0f486a901fe0c5203bc01b03d2021c42182f70d520be432a800f0c420974134863b053e1aac3518283036e17e403b806b0ace15bc0508257037a0ed413a857103a612141ad857d110615a20e9c1eb04e506f60f486a9053e1aac248835c836f210c11981ad052a074a0d6c2171085006e04382cd010e006c17c82eb0eee1c5411681ad04520d942b28187869e061a00dc01b010e03fc14f825d03d61adc02881e50efa1abc10082030d6a06dc10e801d00a614540de884e84070fac153420183d60974358829f0d72119423386b507d620520f2c05103d6003c311863d04ba1ac414f86b9010e17ec03b806b03ca15e423388eb0d690796043829f04ba23ac38d847680a707ac35a86b7048610f41004051859a021a00dc337010d003e043829f04ba07a40f5800f05ee0bec17686b90d3a1ac431e82030d6a119c0f2835905e20d8423b85c3051208ec0d6801b0e2216ec2bc805100a603b42d141e583d6021c17b82ed03d21a7416681eb03d21a740f2879b0e29080e165878f03ca229438a400f810e003c1018335045e098c17788eb05a20bc2100c2010d5d0b4612d823d0de206da131c7890f16021a117c2eb045e098c1b282cd0511080e04381e903d617ec2fc83050661061612d8202801f021c006818505a2003c198833484c70b1c131433185d60be4166880305120d92007c087030a0b4417c82eb001a0a7c0f482e104260c14354865504a205b41b0800f059e12e41988186860b0bac11482f183ca0d92168c00d010e0a7c12e81e903d61ae434e86b10d6e1abc126830f049e0d8412d878f10821ad423b8204849b093404341b783d61abc35b825d0d6207a434e829f0d7221040db86b4849b07ac0f4878b0d3908162338201886217420c2c08703d207ac0c2869d03ca1e2c0f481eb0d3a218411d836483cb0b1c3a94185810e061417c81e5001a200c45341e583d20a7c355808705f2195435480ff05c21a942418314830b08b444c408783da07a418281eb0d5a021c22f81e9060a07ac0f686ad117a021e0f4830503ca0b740f686bb010e09740f586ad030a057407781e503d20c141148213061e0a7c1b281e9060a15941a683170e5e21942aa40ef83da1b0c12e86bd053e03bc36241e583da07a418280870d861aec12e86bd053e1b14360884108ce10c42e8847706921c6a0c2c1ed010e1b0c35d81e9060a097435e829f0d8a06143608841036f119c21885d108ee0d240f2418583d21fcc18240ef8d7e12441e984830b9d021e04381e9060a1fcc0f4830503da) (ReplayFast.packedGroup 6 0x14627387b6808f02bc32f80ad00f2011c02888bf05f21b3405581f10daa238c14d80c10d5212d431640c184ee0654342407980f20142055c0e900a322fc0284091820a061a028c6830c8e011c060805104f202ac06880ab0a72011c36682e1076a013c04840ab808e1b340c182e103ba09e411a83f107321e1c055879903221e12068c80508f61ce2060c6830c8e05dc057816b01a212440cf867f0d0a197c24180c081a3226c3f882f0818306542ea4051815e0142055c1690e6a1d3c24e40518c8e014402386cd05c205dc37e80ab01a210f4175821d04f20ed40f8816901821e5c09b8365026a198c34d812904b904d6023804f012204a629c825f0ac90306341867b02d2067c17083b5009e024429c8681086213043a385d70ba6152c2a187ed0daa0d6c18c84f1055e0ab40ea83770bbe176425a8287089a0af419240ab808e1b3417083b5009e07c41f587ed0a7202ac3218651046e194a055c1690122198c34d82ed0d2902460b4827703da0a6c0f5828b097e1b2c04880fd037e04d409440518182011c42e867f01560144323816f00a2091a055c0c1027e096c05540c18c8e19fc05780c10d0605b433386810cbe19ec21882f10fe2028c309800b005a12d417b854b077a10520b7c6630d3605a412e40c1808e087c06040af8f8e011a028c3b511c5011e3198047015e01443234159800e06ea023c8bf0d0602bc09f805102da011a0a5c1f1112904ce0ca8230815f0c7c0c2813302de02bc0e9864702d6056417c889f05e6104c1b488a10296064c33e41d382de1a120c9c2ed0566197a0c2c13302de02bc02f8667117e1a0c2f6800905ae14e4051821b060a184a099c18502de1a14323867f117e104c09381330d0506160b78685030a19fa0b7c0af0f3a191c45f86830dfa226c0b7819309560e72057c0af063d064e373867e82eb1c9437b872d059e12e422a850a815f02bc19d841102ea191a0acc1d30c8d02be1ae8667067607c41d581f102b214e41c6836f01460d5c0b78707005200dc0f282e1055a02bc0c982b082b305bc1da82a70516056427385450cf61a043e58747069a065417081e50cbd0eae1f587ed0a720bc21c9c009001617921aec6fd06750d5e33d834d8d0221e42f641598cf60564340433b8cce05ac33f86e709ae135436584e3051605443f88157109a184c005830485af0a9c13982d70056197c3e48612863f22fc341423184621b8217ac2b9016508a60938393030d04ce137813283c30fbc1b7418582d20c7a0bcc02f0c65033e114818481570fc4193856b059a1be40bc80cf036a0bac1a281e10155030606086f685070024128425d832a0a0a123c16b02b707b43dc81ea81831c1c16784b902ca0304045404782e60b3436c815b008e1b74123808484a3178400585ea846f065413b41bb85a21ee417a41b381e6156407a41a5867607ea0bac2f904a2029c0c0817482fb03cc27980f4825306940be8128835f090c13941a191ba0a6a0a5c41305e60be40f883d7114201dc0d0814b075606ec0d781b28437135c2a5816f0ee609743e8421991b603d20adc13f02b50796159821b043208dc450415b859a056c43181e486631d5c14d403d807a03c202fc1f100be00120e6c4890399029e43680a685870f9c43e415b86be056a142c02b06b908b60c5887e838300741164137858604da02ac34d00a9007600e872c827704ec1424019801200620c6c18d0881060e175818280a30be410c82f900a21b620adc0d9100105660b581eb05060cc413381ed02b605640e083570202121a197c4d70a620cba1d9c0110d0101860308706871f0e3c32380610bd90766001838e8253076409442c582d61a0a122c1f1038501ce19383f1058a0d9403982450f5d0ec60168612875b1dc433843a58002231219ac12704e20cd21d1c18d08510e862ae8612873f0e641f6848911920d0a1cec7f1054d0e3e383867084b70b343c6825b0f3102f61cc8489017a0a421c5c43701a61d24214405d84e201721a1c48907da0e64231845b068611fa149c291079e0a4c13e438582ce232a136c271024e09b21c0c1f10fd90dce01b800486cf0ce43c9436387da098a1b0c08310b602220cdc00703350d76003806b044a04141acc83f057d0d4e0b482e50de50a9644b837c816f0ae415280b68137037c04d435182d60c5a199c271066503a61f880e884630a24272418386ca08c40c1434982ce07aa1a3c6cb0da212241cc80fb01f2059c09186fb0f3e0f3a1a0c20f043a1d9a19dc6d7053d0ce614484d6866b09b4145400f801e1b4a133c00f04cd0cce00785228663003c2d64059801e0162194c00f08a10c7e00787f4862f003c3aa4315801e1cea189c00f08010c3600784fc860b003c3fe42f7801e1d0a17ac00f0aad0996007826485e3003c26842ef801e22ca176c00f0e650b5e00782d685a3003c3f342cb801e1d12099c00f02650b2600783a0858f003c24d42bf801e125a15ac00f093d0ac600784a2854f003c29442a1801e1b7a14fc00f0a3d0a6e00783668517003c2904289801e129a000c00f00010a0e00786da84ef003c372427585ea1cc2139c00f0e8109b629b83c080f301e436c4269820a07b2131c1ef0e150986418887084a3104c17c827504321cc4407825084bb048c07f8871070e1204217841483a70be40e941838306)))) (q (q (ReplayFast.packedGroup 6 0x824042c18d0cf901de16e87f30e5a05943ea405d808218cc0f78013110a0fb40e9870d066a233a02bc67f00ba191a027c20901220a6c08a8333026d011633d8613050a17b2020c679040a1a0a010c1db02c2037a009c013004208cc19b855d0cbe1a1434180c10cf9008600982cd0e2a1b6414b804703de008402b8041049e02ec1af8132808301040cf80128083008442e8013059a1c5436c8297043a197c0f28077069e0b84045820f02ae140427180a10d09008600982cd008e1c5402b86d9052e008412780bb061e23bc1af81b5010a07bc394402180260b3436c8715052e027c135834f0116058406a8041010a024c4348701006e03240ce81cb0042011c0e3804f11d6037435886b9008a18f206ec013059a1c5410e80d50a7206f202bc013059a1c5436c8297066e015c166804701ba0352099c1c3036903563c586d9052e035202bc05704810376135835f069e137c18140d58db221a447740bb808e06543c540418f1608ec166877d0aca218438087ff069e0104135409f8f1608ec04f40918c061b2404886c6809f0f241e7829904f900ae37787ea8027004c1cd804f0056069433c8013072a0e6c027802b00ae07bc02c86710c8e081417281690d061d740b987ed074e0ea434280bb0842108c2ee832d0892176a05dc3c709ee0f2204fc05703c9019633f87eb0c6501560c482728027004c33e403f8e3a1a12015c23300ae07bc015853500aa0e3433888e30cf219ec30982050d061fb404f81c3007e058406e80650bda08940cd814904de0cba02ac1ef046614d43388679040a01540ad868302ce016e02b805a80cb0964032409f83de18cc14285ed04b200140528037084a02ec032c2d309bd016e12c8274807f03d40f78005038600fc099402b80b6026c338802b102208cc1c688e30bda184c37f83d7000e0fcc11c8807091e09bc43881ab025a0622015c811046607bc0158005038600a433c86850c2617b432f80b901a900ae33c86130bda00ac319405b85ba1bdc3f9872d0e5605940d483a900b5013e02787710cfa015c119800d013e056403281a591c601620d1c3b10cbd056600686130bda06240ac864680cb1b341c0879700ca0fca0c4c1bb0c6504fe0038060809f1c04108867d00ae08cc02788e30052015613985ed000e184a027c79703120692009c39b002601540274133826603ca02ac01d00aa027a099c22d036501661788646809f19e40f786850c66070c32f80db0d01004e00981330026013c1cd813f0a720a2c341867b00b217b204fc6f70e5a027c0a084ac807701443494013809e004c01d40458d6a011435941378d5e180409b8624807700ec0c6c67b0ce20ccc33f403b83821a140f7818d07220a2c36584bb0ce219e434080db03d6056c32f864702ce0014398809505c200ec39b418d8d0a0e44145851b0d961b4433d86710bda041413482250ec202dc1be816705c20da4445418589ae13942654091824e0242009c1c10d0a1a0433c8391027e0bc406d815b0bda191c32f880d05fa14ac13780130c2504ce3418671040a19e208ac6050d6604dc314404f8736015434287710cf2013c340402b8056001c01c404f862a036c02780270ce217b432f81370741011616582290a4e03fc07980f102ae045411740278de221bc022802680ab0b743f9872d0e5605941c18055081d00be0178132821f001c0d140f7872e23ca06fc09b0361027e0b287268137043c3d4405b8636063202cc6cb0f25015e12f82d90ac901361f48489086e0e2c214826f0399012e0b5837511ae13842848501030a1b8200bc04d009609d200ac2e102ce0afc25882b5096e01ac009820b002e005407b809f0136015a009c1670056001c15f84b100d6016c02c80f701be224c00941eb8fba05a445882aa83570b1c1eb81ab043a1f644748123083621c20f2c2d3047e0d920eec2250b3d0756005826483a7238c13187f0830b15240c8818483731a040dc8682839f1a0c4398680837f07bc1b941bb8056184a0dcc8d90cf502e626284e3017105b60b682e7106e05420cac31d049d02e637681950646212c0aa83850171068e01581a2834b228445b41a380d60d620cfc0470ce1031607180c4829b0aec0a6419385720aec1d9418585c6145a037c08d0c8d007e037801e83070a84271819502aa2224194417784460ba20b7c119075d016e015805a8297001c17741378056052209ac00904460a2c368820f0f9e0692094c249040d048617d82b680b7001c035805b058d03060b582ec816f08940dc820c815f09c40938120801b04fc006865f03e21c8400280290cce184c0058273071a011c33c82bf0dae0ac437681f10f461a04100855f0d0502b6052864680f307c443a400d827e0032030c30d0f720c5a006c0610cce01e404680ad001a082405780b70d020e3c06040e987da052a060c1f1000a01e404686470d06030407440b783e20014014838d02521a142af81950d061b840b586e909ca221c2638165016d04a61c6855080c3199c03c808d03e2191c057800500c222ec17080e9815a073a030c08d0c8e02b434080e900c2154c33f82a709ce0a2c365804704ee239c3df81910c66055c0d1821f01ea19f4309811504aa0b22074c08d015a191c342819504ee01860308682818305ac17082fe815f017c33d40ab85760e9203cc0470cf1) (q (ReplayFast.packedGroup 6 0x1cc2026c1510f82059c32787310be9012e34887c10d0d009e145851b082211140f68187068e059c013800f04421dbc1bd82e10776230439886970d1217cc15d81a0804f0a7c28c82a709ce1a44343868f05761f040778153024a1d7c0d3817a804b02bc07980ff0822111414582f1068e009200dc6710026006c1f481650006009c333872d01fe01440268679071a0fa40258682809b1a1c026869280a30fa433d87f1009f0884244804f02ce1bec21482e1085e20743b2404f81f610d426782e109e20a92013c72d01fe0594057844503da0a2c153829b05e2059c0b58025068e00ec32882210ede006417087310bed00960c381ed02ce19ec145851b0536003c110876f00320dec17083bb11821cc42f9401b8ce2000c00d80af0cf219ec341850511ad007e145866d0cd20dd4335401b8ce2006c00180250fe2013c33d801f09c212241f680bb0322009a00fc0130cce12241c683ed0da21b2c28d83470eca02dc07f82e10bda030c054801e809f004c333838d0cf6088424483ed0176064401384e10da20d1c03d820c804b000c02780250175013e00986670cf20bc40ad81670cfe19f4340867b0c8e0aec45d885f05c200e639885ec8037006c338401d810a18ca00dc3ed0006006c00e84890176064401384e1068e03fc07980f102be10140e28824804f054c0aa815702ce03cc1d18824804b0a2c153834709ce03fc42c80f2803b006c1f680030fe2007407f80f301e2055c0af840509160d24412401d80061fc400d81ed02ce007401281170a0d009641583ed004a03d40b08050804b0fb40278404803b1fc414586cb0071006e00e80bb0322009407f801b068e03d42708750804b03cc0788053053a0514148401d8006009c00e882b0049009e3f8828b0d960bc407f803900b6191a00ec00300261fc414f86d705e202bc1f6818703da059c012802702120074028c1e7009f122c412402780b61334306865903f2196a012c0930fe2013a00ec3ed02c206cc0be808b0106078c16f880b014a19042154003813600741f486f70e5a0594088802700a20e5c23880110232102416a82db004a0dfc3f280f70006050c451806680a30074009806d0ce21cb408880ff02ca0fa40098679014219b4026c16b00ea0b8c02882b90a9a1f5a013c01d0e5a1bdc0b283e90136004c026839708e2004408c840910a20b5416d802506fe1f9407b88a3017a009c03b404d809a19c2036c72d021604440b283e90136236421b806d05aa205c185848903ce10a40b88300809b0074396811101fe004c04f804d0cf2199c050c683094a088c2f6404d87d2122421b804d0852048c05081cc813f00743968111021603fc0b2809b002601b43f8823d0d0501b61f488d9086e0b5418581e70916034c214806d02510076338801d015e027c33c40bd87ae0e644388805091a09f4147816e813f027c34082bb00ea1a0c24480bd0176033e03f8870817b12241cc809b0042008c14883cf07b609bc0cb80e10e12223205dc48907da0e643e2839f01e9027e34082bb00ea1a0c1cc8489013e0a4a050c0bd04f9027e2448123025e008c1a1846307ae1ce4190826f05521f6428440238136071c06f813b004603c203fc09b025a04ac08c8218803b19c400e807f0133004c020407f8cf2027c057867f0136004c05086810326030432380bb02ce01fc170853f01c21d6c28483bf043a088c36580f904ae17b203fc3ed072e0dbc04d842b085a0264398848b0bda046441980f101ea0edc1bf807f0b8102ee1f6839706de05cc05d81188183156c10985ed02ae1ed205dc48b07da05c407385ab08520a3416f8139067e1162050c39702b6059c05040af8026199a04fc0130fe2199c33c801302b6059c04f836b01431a0414f851907da0aec45d88df05c20c84215842d085e122c0f483fb02ae119406f8460813f1a0414d83ed01360aec45d82e1085610b4217848b03d2055c07a87b5080a14d4141828880ef18c433a86650cee05ac0b9811f03aa184200ec013003a0a043388397004e1c34020c6830d0219e433382bb00e9009e09886330cfe09c404385a0803b19c43f88633066a19fa009c01310ce009c03b8027003a1dc40f781c3001a068c0208613012317b4048867a80830104341401d804e01dc00e405d831202ba00ec04100ba009c341816b0e0200dc0c48013001a0074028809f0a66153405040af8c2618cc09f85ec814305ac2fe85ed027e04140eb861a813f18d42f8813f0c2d02463c98007067101de067844a804f009c33840418026009c020802703de004c44287f100ba0a2c178851b0ce219fc323867b0cfa003443b83d30bda087410a405d804e0eb2020c0790ce100e6319867f0cf608ac2f64027804e1d340f780270386010400981ef110a00e41b180128073068c3f886130cfe19e433e82f1007204f40ad8647000e140c0b385ed0e620b841a0402780ba1574013401d87d201dc00e405b89b603c2013c0410c66024401381ef0026221433d867f0cf209c409380af06a617b4323882b00b6059c0b8811902e502460f78013110a009c048407b84de03fc18840278082004c01381ef07da2214385807b012706242f3860b0c72052c31b407b83de004c44283ed004e074c104828b053609b408a401d85ba0074205405d802606fc02e804103de221403d80918c66) (ReplayFast.packedGroup 6 0x1e001800d0dee000408f8165058614e41238682800319e400986670c26002c006872d01fe1bdc0a081650006008c29c811d000e19ec007801703e20db43388221042e191c00882b903f61d6c0db84fb05c2059c000873f0311003e00986670c26002c07f81a3001e130c16880ac800f000c01185390026199c309800b0d0a19e4006872d01fe05943da80070bda005c01081d8804719e400986670c26002c0018685001a0594011867b00b20a8414d83050c66009c012824501c62084338861d0139009e0d180b90cbd008e33c80130cce184c00580030d0a003439680ff02ca1ed42f68007004206bc33840218cf2004c33386130006088c10b810f0c8e008c31940178026199c309800b0e5a03fc29a83f50512080426b81cf03860192003c7b50bda0dc430983f50346197c00382010646143c3bd81b8801b19e40578027001a005434082bb004221340ab87e90cbe003408f882d002a21ec2b1814703ce14f41298033109a055c05786810026028c189864703fa14ac07280090ce209ec2f6804102fe005a010c2bb000614e433e80db0a4a197c1908020804f000c342402181ae00cc063852c802b058408d80f4801b02bc00a86810cf2184c338800b001a090c2f6800711c1005605786810cf2184c15d80150006002c342802703460084323814d018219ea010c00b05760094010867b0a76208c17083130e7e055c410402780060aec342884709de143c27d864705521c7441183210cbe19ec01080cc802b19e40c486130576002c42384ef0c66143c32380610a7e059c17080150071008e012802181c600d40108023033a01a403181df038a0a5403e4025819a00d406280d90659007616788fa8007007437e8002803b000c1f881f30e16000c02380250ce20fc402380270f8e0072013c0130fe207cc333802d0daa068c309800b017d009600180470ce21fc4001828b0da2026c012802700e2065c170810b041e03c410e8145071100960018025064e004c0158795004e1f6c195808108ba032c06480351102048447640278fe2004c00182a709ce0a2c36583f1004e00b403984cb0c8d00b63f8828b0d9619fc01681670cfa19fc3198013004e063c32f82e10e62015a016c08701f900ae3f883f10f6a009e33381350bd900961f881f302e9006e472843f070d000e00186788033041411380188007000c006801b004a004c3338027043e00ac0d68683005a05e4323865f01ae17b40b681570cf60bd43fb402b8026009400686670c8e17b40b481f10cf6080c31f80b2804f00343338243005a199c121800d0726000407482a6804b00ac02f80af043e009401381790a56197a013c1ad013617b40048289062e135c0ab80f30e0a03fc06b87d30cbe023432b402583e214d40f8888501d2017c01280310012009a018c2f10bd100ae02f80130cce0e4c0158031035a0624144831709ae2342015c02b00631c1c01a806f0cbd00ae0f8888500be0e4c0c48025004f0bbc33f401b800607c400980050052006c295800d004e199c015802d8d0619ec2f6800906cd00ae1f6880d05fa07fc053817101d5009e10f81f1000a00a40098667004e1a0c00685ed00120802013c2f303e2203417e888504fe0cf200dc01b000602bc30981f1000a00a400685ed01220cc407486828037000c02f81f1000a00a400986670036009c0f883930c4e1f94055862a804f017c0f880050052002c33e85ed0326001c462402580f219f200dc0130006199c30981f1000a002c02f8029003600d413980e9058a017200dc25500160e6c02f8029006e17b4198849905821fc2008c1650f62102a007c22d0225001e0038000800719c400d8003001e004200fc7d30fde1f0a008c0270131003e00d839700060fb4057800f0dee1cb40b284710022047c08e80ff08120ae416a830702c6122c05a845b0642064441081990392025400f86610c2a1924016800b05a1007e15488550a1e18343ac8642801f02bc007801b0006007c33c8157004a191c0c98212804b057c01280ff10f603c408c8171007600ac34b868f0c320aec082853b049a17ca015c0ff002619ec11081050056039c04a85ec8057016c2fa85e704a20aec297402582be055c3718167007619fc0af80130056047c43d80250daa00c433d8193002e088412581130b62020402440258c66009433d402b8c2619ec0c9800b044207ec02187e2804b00ac422401f8cf2006c07980ff109a02bc0078003003e00941f6864b0c9e1834110804f0576002c3f1864d1046010e1db88cd09e9007e07983ed0026007c0d9818103160d840f1808880770fb404b402582d203ec26b84bf0a1a0b9404780b11079007e07a811d109a20ac05281190106022426180e502e20d2c14682de801f000c00d8025004e0e6c2228013001e007a013c3e90e5a0594238801108120b540868162801f0a2c153829f05e21b44365851b09ce00ec36b85190eca003c1108355004e055c021810302020414025868d0d1605ac218826707fa053c0e8837680970b8417181510ca20a8c2fb404384421f4c1be837b0d1a1a64184815305761f040fb81a70085009e07980ff0fa61a3434c88f70016208a012c3ed00360e5c00180af004a055c0b2815f054e0a7c17884e70a32009c07f80f10232215c245845b08ca012c3b7810505c2013432485ef02e2))) (q (ReplayFast.packedGroup 4 0x4843ef8812801f001c00081f3000a000c01b805b002e03fc088800d0cf614e44718681044218bc00f8682801b07b40b3816b0e620bec34140098222006a003c0130cce001c0048001008e19c4000838d0032191c0c285030bda05dc34140098012000402381f300061b540e185390bda19c4471862f001e1a0c340816b03ba19ec00081f303861b54006862f000601fc06782610036034444180ff04de0072003c007001200040f980030026070c008401d91860572003c00103e6002436a8006801f1bdc25c801d001e04741a24007804200040d18047000e004c0d18283017d008600487c70001004632e83190006004c337800105e209dc322866d05f604841f78321030500260578011000200841c680190cbe18cc00185ed0d0a1a0c004802e8043008419885ec804305e432f401983e60782008c0110f920002008c0110002011c33880450c65004600081f30e42000400b80110002011c338809b0002000c1c980190c6617b429c82230c5e1a0c0b5801b01fe13640358612803306241c980be802f07cc25c8729003900461c9800311c60152007c16502fa0072006c15f045a03ca003c273001600242f140018cf2000c00686f70002047c29c800702ca0a84376829b0006004c33d866700b200642f680a5020e022432f82b9007d) (q (ReplayFast.packedGroup 2 0x213408f862f001203fc40f86830cf60f443e987ef06f1003600a816509721e044268834800b0164003800103e6002c36a8005007a03fc006400b8002011c338800f000207cc00280290c26191c00581f50309003e00081f30a6a001c001800f0f8e00443098683001605ac00081f3000a05cc07683508023) (ReplayFast.packedGroup 0 0x15e002c0038001000620ac0068005071a14e4471868110f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13997 : (runProg 6 (evenMask 217) (s13997,get4 s13997 0) p13997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h82 h83 h85 h89 h101 h111 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6461 u21 21) u37 37) u85 85) u101 101)
  have u80 := (R (R (R (R Z6462 u21 21) u37 37) u85 85) u101 101)
  have u64 := (R (R (R (R Z6463 u21 21) u37 37) u85 85) u101 101)
  have u128 := (R (R (R (R Z6464 u21 21) u37 37) u85 85) u101 101)
  have u19 := (R (R (R (R (R Z7570 u21 21) u37 37) u83 83) u85 85) u101 101)
  have u25 := (R (R (R (R (R Z7635 u21 21) u37 37) u85 85) u89 89) u101 101)
  have u17 := (R u49 (R u19 (R u1 Z846 1) 19) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s13997 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R Z1759 u114 114),(R (R Z2971 u50 50) u57 57),(R (R Z6857 u37 37) u101 101)⟩,⟨(R u74 Z504 74),(R (R Z2029 u101 101) u111 111),Z3211,(R (R (R (R Z7664 u21 21) u37 37) u85 85) u101 101)⟩,⟨(R u19 Z996 19),(R Z2237 u111 111),Z3647,(R u19 Z996 19)⟩,⟨(R u96 Z1444 96),Z2673,Z4152,(R u96 Z1444 96)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1821,Z3037,(R (R Z6993 u37 37) u101 101)⟩,⟨Z574,(R u112 Z2076 112),Z3322,(R (R Z7742 u37 37) u101 101)⟩,⟨(R Z1145 u85 85),Z2295,Z3767,(R Z1145 u85 85)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z2757 u50 50),Z4392,(R (R Z1518 u85 85) u89 89)⟩⟩,⟨⟨Z282,Z1859,(R Z3103 u128 128),(R (R Z7149 u37 37) u101 101)⟩,⟨Z653,(R Z2159 u10 10),Z3430,(R (R Z7800 u37 37) u101 101)⟩,⟨(R u96 Z1238 96),(R u112 Z2376 112),Z3847,(R u96 Z1238 96)⟩,⟨(R u32 Z1576 32),(R Z2810 u51 51),Z4660,(R u32 Z1576 32)⟩⟩,⟨⟨Z341,Z1968,Z3156,(R (R Z7427 u21 21) u85 85)⟩,⟨Z735,Z2189,Z3555,Z735⟩,⟨(R u82 (R u74 Z1350 74) 82),(R u112 Z2478 112),Z3878,(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u96 Z1648 96),(R Z2890 u128 128),(R (R Z6719 u21 21) u85 85),(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1765,(R Z2994 u114 114),(R (R Z6862 u37 37) u101 101)⟩,⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u48 Z2039 48),Z3248,(R (R Z7669 u21 21) u85 85)⟩,⟨(R u82 Z1027 82),(R u48 Z2248 48),Z3699,(R u82 Z1027 82)⟩,⟨(R u96 Z1452 96),(R (R Z2677 u114 114) u115 115),Z4172,(R u96 Z1452 96)⟩⟩,⟨⟨Z194,Z1845,(R Z3047 u115 115),(R (R Z7012 u37 37) u101 101)⟩,⟨(R u74 Z606 74),(R (R Z2108 u9 9) u57 57),Z3327,(R (R Z7746 u37 37) u101 101)⟩,⟨(R Z1172 u21 21),Z2328,Z3774,(R Z1172 u21 21)⟩,⟨(R u32 Z1533 32),Z2780,Z4483,(R u32 Z1533 32)⟩⟩,⟨⟨(R Z294 u66 66),Z1866,Z3113,(R (R Z7336 u21 21) u85 85)⟩,⟨(R Z667 u73 73),(R u74 Z2169 74),Z3452,(R (R Z7808 u37 37) u101 101)⟩,⟨(R u96 Z1245 96),(R u112 Z2386 112),Z3855,(R u96 Z1245 96)⟩,⟨(R u96 Z1601 96),(R Z2835 u115 115),Z4703,(R u96 Z1601 96)⟩⟩,⟨⟨(R Z352 u67 67),(R Z1973 u101 101),(R Z3179 u64 64),(R (R Z7645 u21 21) u85 85)⟩,⟨(R (R Z772 u80 80) u111 111),Z2209,Z3564,(R (R Z772 u80 80) u111 111)⟩,⟨(R u25 (R u19 Z1374 19) 25),(R u113 Z2515 113),Z3983,(R u25 (R u19 Z1374 19) 25)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u113 Z2924 113),(R (R Z6771 u37 37) u101 101),(R u49 (R u1 Z1669 1) 49)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z1791 u3 3) u51 51),Z2999,(R (R Z6973 u21 21) u85 85)⟩,⟨(R (R Z538 u3 3) u9 9),(R u112 Z2061 112),(R (R Z3258 u111 111) u128 128),(R (R Z7675 u21 21) u85 85)⟩,⟨(R u82 Z1031 82),(R u112 Z2274 112),Z3708,(R u82 Z1031 82)⟩,⟨Z1466,(R u49 Z2686 49),Z4247,Z1466⟩⟩,⟨⟨(R u65 Z221 65),Z1850,Z3054,(R (R Z7109 u21 21) u85 85)⟩,⟨Z633,(R Z2131 u73 73),Z3351,(R (R Z7771 u37 37) u101 101)⟩,⟨(R (R Z1197 u83 83) u85 85),(R (R Z2345 u101 101) u111 111),Z3799,(R (R Z1197 u83 83) u85 85)⟩,⟨(R u96 Z1547 96),(R Z2785 u114 114),Z4564,(R u96 Z1547 96)⟩⟩,⟨⟨Z309,Z1870,(R Z3131 u57 57),(R (R Z7341 u21 21) u85 85)⟩,⟨(R (R Z694 u10 10) u16 16),Z2176,Z3500,(R (R Z694 u10 10) u16 16)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u112 Z2390 112),Z3866,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1605 96),Z2840,Z4723,(R u96 Z1605 96)⟩⟩,⟨⟨Z382,Z1996,Z3189,(R (R (R (R Z7652 u21 21) u37 37) u85 85) u101 101)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z2223,Z3617,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1405,Z2628,Z4019,Z1405⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u113 Z2936 113),(R (R Z6823 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z1815 u67 67) u115 115),(R (R Z3025 u51 51) u57 57),(R (R Z6978 u21 21) u85 85)⟩,⟨(R (R Z562 u67 67) u73 73),(R u112 Z2070 112),Z3318,(R (R Z7685 u21 21) u85 85)⟩,⟨(R u82 Z1134 82),(R u112 Z2281 112),Z3759,(R u82 Z1134 82)⟩,⟨Z1508,(R u113 Z2718 113),Z4359,Z1508⟩⟩,⟨⟨Z247,Z1854,Z3081,(R (R Z7114 u21 21) u85 85)⟩,⟨(R Z644 u9 9),Z2136,Z3395,(R (R Z7775 u37 37) u101 101)⟩,⟨(R u96 Z1229 96),(R u48 Z2361 48),Z3821,(R u96 Z1229 96)⟩,⟨(R u96 Z1559 96),Z2795,Z4615,(R u96 Z1559 96)⟩⟩,⟨⟨(R Z322 u3 3),Z1962,Z3152,Z7384⟩,⟨(R u74 Z704 74),(R u74 Z2180 74),Z3506,(R u74 Z704 74)⟩,⟨(R u25 Z1311 25),(R u48 Z2409 48),Z3872,(R u25 Z1311 25)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2870,Z5690,(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),Z2022,(R Z3206 u128 128),(R (R (R (R Z7660 u21 21) u37 37) u85 85) u101 101)⟩,⟨(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),Z2230,Z3639,(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z2650 u50 50) u51 51),Z4043,(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z1735 u50 50),Z2962,(R (R Z6840 u37 37) u101 101),(R Z1735 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z1761 u66 66) u114 114),Z2984,(R (R Z6858 u37 37) u101 101)⟩,⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z2030,Z3222,(R (R (R (R Z7665 u21 21) u37 37) u85 85) u101 101)⟩,⟨(R u19 Z998 19),(R Z2240 u111 111),Z3649,(R u19 Z998 19)⟩,⟨(R u96 Z1446 96),Z2674,Z4160,(R u96 Z1446 96)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1822,Z3038,(R (R Z7001 u37 37) u101 101)⟩,⟨(R (R Z591 u10 10) u16 16),Z2083,Z3323,(R (R Z7743 u37 37) u101 101)⟩,⟨Z1148,Z2314,Z3769,Z1148⟩,⟨Z1519,(R Z2759 u50 50),Z4415,Z1519⟩⟩,⟨⟨Z288,Z1860,(R Z3104 u128 128),(R (R Z7295 u21 21) u85 85)⟩,⟨Z660,Z2164,Z3437,(R (R Z7801 u37 37) u101 101)⟩,⟨(R u96 Z1241 96),(R u112 Z2377 112),Z3850,(R u96 Z1241 96)⟩,⟨(R u32 Z1577 32),(R Z2813 u51 51),Z4667,(R u32 Z1577 32)⟩⟩,⟨⟨(R Z347 u67 67),Z1969,Z3157,(R (R Z7432 u21 21) u85 85)⟩,⟨Z761,Z2203,Z3559,Z761⟩,⟨(R u82 Z1351 82),(R u112 Z2481 112),Z3880,(R u82 Z1351 82)⟩,⟨(R u96 Z1649 96),(R Z2891 u128 128),Z6722,(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1770,(R Z2996 u114 114),(R (R Z6889 u21 21) u85 85)⟩,⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u48 Z2041 48),Z3250,(R (R Z7670 u21 21) u85 85)⟩,⟨(R u82 Z1028 82),(R u48 Z2253 48),Z3703,(R u82 Z1028 82)⟩,⟨(R u96 Z1456 96),(R (R Z2678 u114 114) u115 115),Z4184,(R u96 Z1456 96)⟩⟩,⟨⟨(R u1 Z195 1),Z1846,(R Z3049 u115 115),(R (R Z7013 u37 37) u101 101)⟩,⟨(R Z616 u80 80),(R (R Z2109 u9 9) u57 57),Z3328,(R (R Z7747 u37 37) u101 101)⟩,⟨Z1184,Z2340,Z3793,Z1184⟩,⟨(R u32 Z1534 32),(R Z2781 u114 114),Z4488,(R u32 Z1534 32)⟩⟩,⟨⟨(R Z296 u66 66),Z1867,Z3114,(R (R Z7337 u21 21) u85 85)⟩,⟨(R Z669 u73 73),Z2170,Z3455,(R Z669 u73 73)⟩,⟨(R u96 Z1247 96),(R u112 Z2387 112),Z3856,(R u96 Z1247 96)⟩,⟨(R u96 Z1602 96),(R Z2836 u115 115),Z4711,(R u96 Z1602 96)⟩⟩,⟨⟨Z354,(R Z1974 u101 101),(R Z3181 u64 64),(R (R Z7646 u21 21) u85 85)⟩,⟨(R (R Z774 u80 80) u111 111),Z2217,Z3613,(R (R Z774 u80 80) u111 111)⟩,⟨(R u25 (R u19 Z1375 19) 25),(R u113 Z2516 113),Z4003,(R u25 (R u19 Z1375 19) 25)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u113 Z2927 113),(R (R Z6819 u21 21) u85 85),(R u49 (R u1 Z1675 1) 49)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z1796,Z3009,(R (R (R (R Z6974 u21 21) u37 37) u85 85) u101 101)⟩,⟨Z545,(R u112 Z2064 112),(R (R Z3260 u111 111) u128 128),(R (R Z7676 u21 21) u85 85)⟩,⟨(R Z1040 u83 83),(R u112 Z2275 112),Z3710,(R Z1040 u83 83)⟩,⟨(R u25 Z1472 25),(R u49 Z2692 49),Z4307,(R u25 Z1472 25)⟩⟩,⟨⟨(R u65 Z225 65),Z1851,Z3066,(R (R (R (R Z7110 u21 21) u37 37) u85 85) u101 101)⟩,⟨Z634,(R Z2133 u73 73),Z3357,(R (R Z7772 u37 37) u101 101)⟩,⟨(R (R Z1200 u83 83) u85 85),Z2348,Z3800,(R (R Z1200 u83 83) u85 85)⟩,⟨(R u96 Z1556 96),(R Z2786 u114 114),Z4583,(R u96 Z1556 96)⟩⟩,⟨⟨Z310,Z1924,Z3137,(R (R Z7342 u21 21) u85 85)⟩,⟨(R Z695 u16 16),(R u74 Z2177 74),Z3501,(R Z695 u16 16)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u48 Z2403 48),Z3868,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1606 96),Z2841,Z5660,(R u96 Z1606 96)⟩⟩,⟨⟨Z386,(R Z1998 u37 37),Z3190,(R (R Z7653 u21 21) u85 85)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z2224,Z3632,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1407 u83 83) u89 89),Z2645,Z4023,(R (R Z1407 u83 83) u89 89)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z2942 u89 89),(R (R Z6825 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113)⟩⟩⟩,⟨⟨⟨Z186,(R (R Z1817 u67 67) u115 115),Z3026,(R (R Z6979 u21 21) u85 85)⟩,⟨(R Z563 u67 67),(R u112 Z2071 112),Z3319,(R (R Z7687 u21 21) u85 85)⟩,⟨(R u82 Z1138 82),(R u112 Z2285 112),Z3761,(R u82 Z1138 82)⟩,⟨(R (R Z1513 u85 85) u89 89),Z2734,Z4363,(R (R Z1513 u85 85) u89 89)⟩⟩,⟨⟨Z261,Z1856,Z3092,(R (R Z7129 u37 37) u101 101)⟩,⟨Z646,Z2144,Z3424,(R (R Z7797 u37 37) u101 101)⟩,⟨(R u96 Z1232 96),(R u48 Z2362 48),Z3823,(R u96 Z1232 96)⟩,⟨(R u96 Z1560 96),Z2797,Z4643,(R u96 Z1560 96)⟩⟩,⟨⟨(R Z323 u3 3),Z1963,Z3153,Z7388⟩,⟨(R u74 Z715 74),(R u74 Z2181 74),Z3509,(R u74 Z715 74)⟩,⟨(R u25 Z1314 25),(R u48 Z2410 48),Z3874,(R u25 Z1314 25)⟩,⟨(R u96 Z1643 96),Z2873,Z5693,(R u96 Z1643 96)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z2024 u101 101) u111 111),(R Z3207 u128 128),(R (R (R (R Z7661 u21 21) u37 37) u85 85) u101 101)⟩,⟨(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),Z2231,Z3641,(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51)⟩,⟨(R u32 Z1420 32),(R (R Z2651 u50 50) u51 51),Z4044,(R u32 Z1420 32)⟩,⟨(R Z1736 u50 50),(R (R Z2967 u50 50) u57 57),(R (R Z6848 u37 37) u101 101),(R Z1736 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R Z1762 u66 66) u114 114),Z2991,(R (R Z6859 u37 37) u101 101)⟩,⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u48 Z2035 48),Z3223,(R (R (R (R Z7666 u21 21) u37 37) u85 85) u101 101)⟩,⟨(R u19 Z999 19),(R Z2241 u111 111),Z3651,(R u19 Z999 19)⟩,⟨(R u96 Z1450 96),(R (R Z2675 u114 114) u115 115),Z4164,(R u96 Z1450 96)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1828,Z3041,(R (R Z7010 u37 37) u101 101)⟩,⟨(R u74 Z593 74),Z2084,Z3325,(R (R Z7744 u37 37) u101 101)⟩,⟨(R u19 Z1155 19),(R Z2319 u37 37),Z3771,(R u19 Z1155 19)⟩,⟨(R u32 Z1520 32),Z2774,Z4455,(R u32 Z1520 32)⟩⟩,⟨⟨Z289,Z1863,Z3105,(R (R Z7333 u21 21) u85 85)⟩,⟨(R Z665 u73 73),(R u74 Z2166 74),Z3446,(R (R Z7802 u37 37) u101 101)⟩,⟨(R u96 Z1242 96),(R u112 Z2378 112),Z3852,(R u96 Z1242 96)⟩,⟨(R u96 Z1599 96),Z2821,Z4668,(R u96 Z1599 96)⟩⟩,⟨⟨(R Z348 u67 67),Z1970,Z3158,(R (R Z7643 u21 21) u85 85)⟩,⟨Z762,Z2204,Z3560,Z762⟩,⟨(R u82 (R u74 Z1353 74) 82),(R (R u112 (R (R Z2487 u80 80) u111 111) 112) u128 128),Z3881,(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u96 Z1652 96),(R Z2892 u128 128),(R (R Z6723 u37 37) u101 101),(R u96 Z1652 96)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1788 u3 3) u51 51),(R Z2997 u114 114),(R (R Z6920 u21 21) u85 85)⟩,⟨Z512,(R u48 Z2044 48),Z3252,(R (R Z7671 u21 21) u85 85)⟩,⟨(R u82 Z1029 82),(R u112 Z2269 112),Z3704,(R u82 Z1029 82)⟩,⟨(R u96 Z1457 96),Z2681,Z4207,(R u96 Z1457 96)⟩⟩,⟨⟨(R u1 Z199 1),Z1847,(R Z3051 u115 115),(R (R Z7014 u37 37) u101 101)⟩,⟨Z618,Z2112,Z3333,(R (R Z7769 u37 37) u101 101)⟩,⟨Z1194,(R (R Z2342 u101 101) u111 111),Z3794,Z1194⟩,⟨(R u32 Z1535 32),(R Z2782 u114 114),Z4492,(R u32 Z1535 32)⟩⟩,⟨⟨(R Z298 u66 66),Z1868,Z3125,(R (R Z7339 u21 21) u85 85)⟩,⟨(R Z670 u73 73),(R u74 Z2171 74),Z3456,(R Z670 u73 73)⟩,⟨(R u25 Z1255 25),(R u112 Z2388 112),Z3857,(R u25 Z1255 25)⟩,⟨(R u96 Z1603 96),(R Z2838 u115 115),Z4715,(R u96 Z1603 96)⟩⟩,⟨⟨(R Z379 u16 16),(R Z1975 u101 101),(R Z3182 u64 64),(R (R Z7650 u21 21) u85 85)⟩,⟨(R (R Z775 u80 80) u111 111),Z2218,Z3614,(R (R Z775 u80 80) u111 111)⟩,⟨(R u25 Z1376 25),(R u113 Z2518 113),Z4011,(R u25 Z1376 25)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u113 Z2930 113),(R (R (R (R Z6821 u21 21) u37 37) u85 85) u101 101),(R u49 (R u1 Z1679 1) 49)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z1812 u115 115),(R (R Z3021 u51 51) u57 57),(R (R Z6975 u21 21) u85 85)⟩,⟨(R (R Z559 u67 67) u73 73),(R u112 Z2065 112),(R (R Z3262 u111 111) u128 128),(R (R Z7680 u21 21) u85 85)⟩,⟨Z1095,(R u112 Z2279 112),Z3735,Z1095⟩,⟨(R u25 Z1485 25),(R u113 Z2708 113),Z4308,(R u25 Z1485 25)⟩⟩,⟨⟨(R u65 Z231 65),Z1852,(R Z3077 u64 64),(R (R Z7112 u21 21) u85 85)⟩,⟨Z638,(R Z2134 u73 73),Z3384,(R (R Z7773 u37 37) u101 101)⟩,⟨(R u32 Z1206 32),(R u48 Z2349 48),Z3810,(R u32 Z1206 32)⟩,⟨(R u96 Z1557 96),Z2787,Z4584,(R u96 Z1557 96)⟩⟩,⟨⟨Z320,Z1943,Z3139,(R (R Z7354 u37 37) u101 101)⟩,⟨(R (R Z697 u10 10) u16 16),(R u74 Z2178 74),Z3503,(R (R Z697 u10 10) u16 16)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u48 Z2406 48),Z3869,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1607 96),Z2852,Z5662,(R u96 Z1607 96)⟩⟩,⟨⟨Z392,Z2009,Z3191,(R (R Z7656 u21 21) u85 85)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z2225,Z3633,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1408 u83 83) u89 89),Z2648,Z4028,(R (R Z1408 u83 83) u89 89)⟩,⟨Z1727,Z2946,(R (R Z6826 u21 21) u85 85),Z1727⟩⟩⟩,⟨⟨⟨Z187,Z1818,Z3031,(R (R Z6980 u21 21) u85 85)⟩,⟨(R (R Z564 u67 67) u73 73),(R u112 Z2073 112),Z3320,(R (R Z7733 u37 37) u101 101)⟩,⟨(R u82 Z1139 82),(R u112 Z2286 112),Z3763,(R u82 Z1139 82)⟩,⟨(R (R Z1514 u85 85) u89 89),Z2748,Z4364,(R (R Z1514 u85 85) u89 89)⟩⟩,⟨⟨Z276,Z1857,(R Z3099 u128 128),(R (R Z7137 u37 37) u101 101)⟩,⟨Z647,Z2150,Z3427,(R (R Z7798 u37 37) u101 101)⟩,⟨(R u96 Z1235 96),(R u48 Z2364 48),Z3830,(R u96 Z1235 96)⟩,⟨(R u96 Z1561 96),Z2802,Z4644,(R u96 Z1561 96)⟩⟩,⟨⟨(R Z326 u3 3),Z1966,Z3154,(R (R Z7424 u21 21) u85 85)⟩,⟨(R Z721 u80 80),(R u74 Z2182 74),Z3514,(R Z721 u80 80)⟩,⟨(R (R Z1333 u10 10) u18 18),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3875,(R (R Z1333 u10 10) u18 18)⟩,⟨(R u96 Z1644 96),Z2879,Z5696,(R u96 Z1644 96)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z2025 u101 101) u111 111),(R Z3208 u128 128),(R (R (R (R Z7662 u21 21) u37 37) u85 85) u101 101)⟩,⟨(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),Z2235,Z3642,(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51)⟩,⟨(R u32 Z1424 32),(R (R Z2652 u50 50) u51 51),Z4047,(R u32 Z1424 32)⟩,⟨(R Z1737 u50 50),(R (R Z2968 u50 50) u57 57),Z6855,(R Z1737 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z1763 u66 66) u114 114),(R Z2993 u114 114),(R (R Z6860 u37 37) u101 101)⟩,⟨(R u74 (R Z508 u73 73) 74),(R u48 Z2038 48),(R Z3235 u64 64),(R (R Z7667 u21 21) u85 85)⟩,⟨(R Z1015 u18 18),Z2242,Z3684,(R Z1015 u18 18)⟩,⟨(R u96 Z1451 96),(R (R Z2676 u114 114) u115 115),Z4168,(R u96 Z1451 96)⟩⟩,⟨⟨(R Z193 u66 66),Z1834,(R Z3046 u115 115),(R (R Z7011 u37 37) u101 101)⟩,⟨(R u74 Z595 74),(R (R Z2107 u9 9) u57 57),Z3326,(R (R Z7745 u37 37) u101 101)⟩,⟨(R u19 Z1167 19),Z2327,Z3773,(R u19 Z1167 19)⟩,⟨(R u32 Z1523 32),Z2776,Z4463,(R u32 Z1523 32)⟩⟩,⟨⟨Z293,Z1865,Z3109,(R (R (R (R Z7335 u21 21) u37 37) u85 85) u101 101)⟩,⟨(R Z666 u73 73),Z2167,Z3447,(R (R Z7803 u37 37) u101 101)⟩,⟨(R u96 Z1244 96),(R u112 Z2385 112),Z3854,(R u96 Z1244 96)⟩,⟨(R u96 Z1600 96),(R Z2834 u115 115),Z4688,(R u96 Z1600 96)⟩⟩,⟨⟨(R Z349 u67 67),(R Z1972 u101 101),Z3163,(R (R (R (R Z7644 u21 21) u37 37) u85 85) u101 101)⟩,⟨Z767,Z2205,Z3561,Z767⟩,⟨Z1360,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3975,Z1360⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u113 Z2921 113),(R (R Z6736 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1789 u3 3) u51 51),(R Z2998 u114 114),(R (R Z6934 u21 21) u85 85)⟩,⟨(R (R Z536 u3 3) u9 9),(R u112 Z2058 112),Z3255,(R (R Z7674 u21 21) u85 85)⟩,⟨(R u82 Z1030 82),(R u112 Z2273 112),Z3706,(R u82 Z1030 82)⟩,⟨(R u96 Z1458 96),(R u49 Z2682 49),Z4243,(R u96 Z1458 96)⟩⟩,⟨⟨(R u1 Z205 1),Z1848,Z3052,(R (R Z7056 u21 21) u85 85)⟩,⟨Z632,Z2121,Z3335,(R (R Z7770 u37 37) u101 101)⟩,⟨(R (R Z1195 u83 83) u85 85),(R (R Z2343 u101 101) u111 111),Z3797,(R (R Z1195 u83 83) u85 85)⟩,⟨(R u96 Z1546 96),(R Z2783 u114 114),Z4563,(R u96 Z1546 96)⟩⟩,⟨⟨Z300,Z1869,(R Z3130 u57 57),(R (R Z7340 u21 21) u85 85)⟩,⟨Z671,(R u74 Z2172 74),Z3498,Z671⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u112 Z2389 112),Z3860,(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u96 Z1604 96),(R Z2839 u115 115),Z4719,(R u96 Z1604 96)⟩⟩,⟨⟨Z380,Z1977,(R Z3184 u64 64),(R (R Z7651 u21 21) u85 85)⟩,⟨(R u82 Z920 82),Z2219,Z3616,(R u82 Z920 82)⟩,⟨(R u19 Z1380 19),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z4015,(R u19 Z1380 19)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u113 Z2933 113),(R (R Z6822 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z1814 u67 67) u115 115),(R (R Z3023 u51 51) u57 57),(R (R Z6976 u21 21) u85 85)⟩,⟨(R (R Z560 u67 67) u73 73),(R u112 Z2067 112),Z3317,(R (R Z7682 u21 21) u85 85)⟩,⟨(R u82 Z1133 82),(R u112 Z2280 112),Z3756,(R u82 Z1133 82)⟩,⟨Z1502,(R u113 Z2712 113),Z4348,Z1502⟩⟩,⟨⟨(R (R Z244 u85 85) u101 101),Z1853,Z3080,(R (R Z7113 u21 21) u85 85)⟩,⟨(R Z643 u9 9),(R Z2135 u73 73),Z3385,(R (R Z7774 u37 37) u101 101)⟩,⟨(R u32 Z1215 32),(R u48 Z2360 48),Z3820,(R u32 Z1215 32)⟩,⟨(R u96 Z1558 96),Z2790,Z4611,(R u96 Z1558 96)⟩⟩,⟨⟨(R Z321 u3 3),Z1944,Z3147,(R (R Z7375 u37 37) u101 101)⟩,⟨(R u74 Z702 74),Z2179,Z3505,(R u74 Z702 74)⟩,⟨Z1307,(R u48 Z2407 48),Z3870,Z1307⟩,⟨(R u96 Z1608 96),Z2867,Z5684,(R u96 Z1608 96)⟩⟩,⟨⟨(R Z400 u80 80),Z2010,(R Z3205 u128 128),(R (R Z7658 u21 21) u85 85)⟩,⟨(R u19 Z941 19),Z2229,Z3637,(R u19 Z941 19)⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z2649 u50 50) u51 51),Z4039,(R (R Z1410 u83 83) u89 89)⟩,⟨(R Z1733 u50 50),Z2958,(R (R Z6827 u21 21) u85 85),(R Z1733 u50 50)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1820,Z3032,(R (R Z6981 u21 21) u85 85)⟩,⟨Z565,(R u112 Z2074 112),Z3321,(R (R Z7741 u37 37) u101 101)⟩,⟨(R u82 Z1140 82),(R u112 Z2287 112),Z3765,(R u82 Z1140 82)⟩,⟨(R (R Z1517 u85 85) u89 89),Z2750,Z4375,(R (R Z1517 u85 85) u89 89)⟩⟩,⟨⟨Z281,Z1858,(R Z3101 u128 128),(R (R Z7145 u37 37) u101 101)⟩,⟨Z648,(R Z2158 u10 10),Z3428,(R (R Z7799 u37 37) u101 101)⟩,⟨(R u96 Z1236 96),(R u112 Z2375 112),Z3842,(R u96 Z1236 96)⟩,⟨(R u32 Z1575 32),Z2803,Z4659,(R u32 Z1575 32)⟩⟩,⟨⟨Z330,Z1967,Z3155,(R (R (R (R Z7426 u21 21) u37 37) u85 85) u101 101)⟩,⟨Z724,Z2183,Z3540,Z724⟩,⟨(R u82 (R u74 Z1347 74) 82),(R u112 Z2477 112),Z3876,(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u96 Z1645 96),(R Z2887 u128 128),Z5699,(R u96 Z1645 96)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z2027 u101 101) u111 111),(R Z3210 u128 128),(R (R (R (R Z7663 u21 21) u37 37) u85 85) u101 101)⟩,⟨Z989,(R Z2236 u111 111),Z3644,Z989⟩,⟨(R u96 Z1440 96),Z2672,Z4132,(R u96 Z1440 96)⟩,⟨Z1749,(R (R Z2970 u50 50) u57 57),(R (R Z6856 u37 37) u101 101),Z1749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13997 ok13997)
