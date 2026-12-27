import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s27702 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 810727102260609040) (lf 548875) (lf 548875)) (node (lf 1523884) (lf 9298239976024551850036) (lf 1523884) (lf 1523884)) (node (lf 7583965263) (lf 7453223270889304653832) (lf 7583965263) (lf 7583965263)) (lf 1684415537923153974)) (node (node (lf 112710479093893) (lf 1116992771199623222) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639143) (lf 9372026966613175435342) (lf 12416639143) (lf 12416639143)) (node (lf 119311441748167) (lf 9224281840953506480140) (lf 119311441748167) (lf 119311441748167)) (lf 115457138711704186634616894)) (node (node (lf 963857191877623942) (lf 9372026936926361485336) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 12819325087) (lf 10805690382) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 909818389160312852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490077)) (node (node (lf 8191210140627843104910) (lf 9371927861033094037534) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1035945575865442438) (lf 11141390374) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1990885) (lf 9224317882944665042980) (lf 1990885) (lf 1990885)) (lf 3359063))) (node (node (node (lf 1171591) (lf 810733699330375708) (lf 1171591) (lf 1171591)) (node (lf 12819226791) (lf 9372062982216054931510) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 639588114242846732) (lf 14027399313) (lf 14027399313)) (lf 9150697582724241866934)) (node (node (lf 113809185431687) (lf 1144027563506122819) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416622761) (lf 9150666044325327929434) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 6051225688587089690638) (lf 1777753) (lf 1777753)) (lf 2105585)) (node (node (lf 50029725442059) (lf 6862972507520915324956) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564849) (lf 141301337702420) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 14093533204) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 95119098552453) (lf 9372080988917983051816) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175202411205714526218) (lf 1107994370789785670) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 200119438377004) (lf 111063962566726) (lf 200119438377004) (lf 200119438377004)) (lf 3195235))) (node (node (node (lf 92919001325701) (lf 774711499381112872) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686381) (lf 9298077857433082495048) (lf 16174686381) (lf 16174686381)) (node (lf 1089988771796639890) (lf 1098955282677137420) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 69827377979483)) (node (node (lf 82209907429036952849055752) (lf 8043483056850111528976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16845856923) (lf 909815644542287880) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 7453376396575170412558) (lf 14564368537) (lf 14564368537)) (lf 3514795)) (node (node (lf 981886983818403986) (lf 8043735265026314502172) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 680003) (lf 1157536165243994138) (lf 680003) (lf 680003)) (node (lf 14967070935) (lf 91269800181786) (lf 14967070935) (lf 14967070935)) (lf 3350935)) (node (node (lf 96218610196615) (lf 7896026214343152943150) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912724082829) (lf 1157559258746617938) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846348531) (lf 137452510462026) (lf 16846348531) (lf 16846348531)) (lf 3178869))) (node (node (node (lf 5033287691) (lf 1135001672419401772) (lf 5033287691) (lf 5033287691)) (node (lf 7852171301) (lf 9150666036628746534988) (lf 7852171301) (lf 7852171301)) (node (lf 134705007206611) (lf 9076536751577721241612) (lf 134705007206611) (lf 134705007206611)) (lf 2072701)) (node (node (lf 1243039680132481045) (lf 5829873772398985314328) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685058221) (lf 10805673996) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 738675003700232212) (lf 138003542139091) (lf 138003542139091)) (lf 3178773)) (node (node (lf 1302559) (lf 8043591150937750011934) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 945846092506480676) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 9002758795676143108132) (lf 1827033) (lf 1827033)) (lf 3539273)) (node (node (lf 10920724719606218129416) (lf 9372026949020989390894) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5302181903) (lf 639585915219591176) (lf 5302181903) (lf 5302181903)) (lf 139104933028021) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 1080943082922860560) (lf 1204359) (lf 1204359)) (node (lf 3020201997) (lf 9372080995515052818484) (lf 3020201997) (lf 3020201997)) (node (lf 5436448785) (lf 9224110701968642834440) (lf 5436448785) (lf 5436448785)) (lf 136905775440087)) (node (node (lf 918828891648401540) (lf 981886979388497978) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1107989974287311014) (lf 9150566961834990714964) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384967) (lf 9224317869750525509644) (lf 14564384967) (lf 14564384967)) (lf 1153061709118619838)) (node (node (lf 963870386419810438) (lf 6715326497336932417564) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 17114325175) (lf 1157560353694859278) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 1107976775717404692) (lf 6241869901) (lf 6241869901)) (lf 3490079)) (node (node (lf 270361) (lf 7600842277067709333544) (lf 270361) (lf 270361)) (node (lf 12101460473106039095304) (lf 1157562554328760358) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16443547813) (lf 9076897052742051069988) (lf 16443547813) (lf 16443547813)) (lf 3539287))) (node (node (node (lf 1630343) (lf 927827290380328988) (lf 1630343) (lf 1630343)) (node (lf 855780697969049742) (lf 9298086856935755857978) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1522263958689046594) (lf 7305550241306580729868) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 13872528070710259515480)) (node (node (lf 783713206245908614) (lf 1135024762163740739) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16711622825) (lf 9372081016405773746266) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 84671925010446) (lf 5973401625) (lf 5973401625)) (lf 3219847)) (node (node (lf 10404368998033204142090) (lf 8043591149838238384156) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1548465) (lf 134149076582420) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 16509747220) (lf 14832738461) (lf 14832738461)) (lf 3391789)) (node (node (lf 125906229502117) (lf 8043699245025388494892) (lf 125906229502117) (lf 125906229502117)) (node (lf 119860593524939) (lf 945866983227408458) (lf 119860593524939) (lf 119860593524939)) (node (lf 8523472943) (lf 9002956972751445442630) (lf 8523472943) (lf 8523472943)) (lf 3342691))) (node (node (node (lf 110512261177481) (lf 1080956277062393896) (lf 110512261177481) (lf 110512261177481)) (node (lf 8855234388183685070992) (lf 9298239987019668127816) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327403610195) (lf 6125012663782550487052) (lf 64327403610195) (lf 64327403610195)) (lf 1702429936701104218)) (node (node (lf 7674566190327676371080) (lf 6715398548333900709904) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124061) (lf 1098966828892192776) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 9224263827654508593166) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 33537051025429) (lf 9371927859933582409756) (lf 33537051025429) (lf 33537051025429)) (node (lf 15369674953) (lf 17248239642) (lf 15369674953) (lf 15369674953)) (node (lf 14967038159) (lf 9002902905366661087258) (lf 14967038159) (lf 14967038159)) (lf 3473729)) (node (node (lf 100617059360903) (lf 9371783754641110941742) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027432077) (lf 17248977012) (lf 14027432077) (lf 14027432077)) (node (lf 2007157) (lf 135254024044626) (lf 2007157) (lf 2007157)) (lf 3211639))) (node (node (node (lf 42333143965709) (lf 837765192699297838) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025317) (lf 9372062994310682837068) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 7748380185467472363532) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 114852675792889672658288700)) (node (node (lf 14429659283) (lf 7895909108658213191704) (lf 14429659283) (lf 14429659283)) (node (lf 16980091053) (lf 88520215658510) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 10334978068) (lf 122610245066955) (lf 122610245066955)) (lf 3326229)) (node (node (lf 10551816850933027127310) (lf 9150422816960100646942) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1468220762757849154) (lf 1098968479837356068) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1810649) (lf 7748524313849688014884) (lf 1810649) (lf 1810649)) (lf 3293515)) (node (node (lf 101716168335497) (lf 8043618184630142189620) (lf 101716168335497) (lf 101716168335497)) (node (lf 122609439695047) (lf 78074452492296) (lf 122609439695047) (lf 122609439695047)) (lf 139104664330421) (lf 3375485)))) (node (node (node (node (lf 1122437) (lf 783709902542848024) (lf 1122437) (lf 1122437)) (node (lf 12684992677) (lf 9371864823832450269238) (lf 12684992677) (lf 12684992677)) (node (lf 14027448525) (lf 9002902895471056437256) (lf 14027448525) (lf 14027448525)) (lf 135805995245751)) (node (node (lf 43432789811215) (lf 1080976068271767619) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639541) (lf 9298276022413756923988) (lf 8120639541) (lf 8120639541)) (node (lf 14967038163) (lf 9224479999337111142412) (lf 14967038163) (lf 14967038163)) (lf 2105473)) (node (node (lf 84628054252200188107194376) (lf 8043492070646436053020) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516153) (lf 90170758299668) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 1098987168514752532) (lf 6241820701) (lf 6241820701)) (lf 3227941)) (node (node (lf 1319065) (lf 9371765736944066543656) (lf 1319065) (lf 1319065)) (node (lf 13490512009) (lf 1157536168196784198) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 7748542329347709157414) (lf 15503777959) (lf 15503777959)) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 1116978477548462108) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 9298122885732774887482) (lf 7583703081) (lf 7583703081)) (node (lf 118211795902611) (lf 9002650696090946486284) (lf 118211795902611) (lf 118211795902611)) (lf 13872528070710125068344)) (node (node (lf 1187857) (lf 1144046255204073539) (lf 1187857) (lf 1187857)) (node (lf 4094124059) (lf 9372081032898448162936) (lf 4094124059) (lf 4094124059)) (node (lf 5973286937) (lf 7453223274187839537166) (lf 5973286937) (lf 5973286937)) (lf 3285391)) (node (node (lf 120409073885339) (lf 9371765730346996776988) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515681) (lf 137449758998548) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 7453223280784909303834) (lf 8523604059) (lf 8523604059)) (lf 3277107)) (node (node (lf 1026919682362613892) (lf 9298113870836938735660) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1679437) (lf 1098989370558283850) (lf 1679437) (lf 1679437)) (node (lf 925777) (lf 135253218738246) (lf 925777) (lf 925777)) (lf 3342701))) (node (node (node (lf 7379454313395251101828) (lf 837764093187670060) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 20535787572) (lf 9298086866831360507980) (lf 20535787572) (lf 20535787572)) (node (lf 64327135158293) (lf 9002704739286475030540) (lf 64327135158293) (lf 64327135158293)) (lf 139105067032763)) (node (node (lf 1269907) (lf 9371765723749927010320) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 725164211797442572) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 9224281842053018107918) (lf 52232909905947) (lf 52232909905947)) (lf 3293453)) (node (node (lf 85837127663781805736280084) (lf 8043537107742221467678) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14295867525) (lf 1157562553523453978) (lf 14295867525) (lf 14295867525)) (node (lf 14966972575) (lf 115459056353306) (lf 14966972575) (lf 14966972575)) (lf 3211591)) (node (node (lf 1035923583082487942) (lf 9150512897748741242926) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535523139655) (lf 17249026170) (lf 44535523139655) (lf 44535523139655)) (lf 68727329169461) (lf 3375481))) (node (node (node (lf 9887797121271134789642) (lf 837768491234181172) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134152768102564) (lf 9150548944137946316878) (lf 134152768102564) (lf 134152768102564)) (node (lf 65427317907539) (lf 108861046964236) (lf 65427317907539) (lf 65427317907539)) (lf 1153060609606975676)) (node (node (lf 14429905049) (lf 8043492068447412797464) (lf 14429905049) (lf 14429905049)) (node (lf 4228341791) (lf 738678859104550926) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 747687700647411732) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 10671579279) (lf 7896134291938117009438) (lf 10671579279) (lf 10671579279)) (node (lf 127008023060679) (lf 1125990077601628196) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777873) (lf 9224263839749136498724) (lf 1777873) (lf 1777873)) (lf 3195219)) (node (node (lf 828759099802173604) (lf 9371864822732938641460) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 999913480378728646) (lf 9126969352) (lf 999913480378728646) (lf 999913480378728646)) (lf 9150688575524852891828) (lf 3539325)))) (node (node (node (node (lf 9597689991) (lf 1143997876692082712) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 9371900852629469298742) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 9224317867551502254088) (lf 14027432137) (lf 14027432137)) (lf 135805189939383)) (node (node (lf 9961593097067841052682) (lf 963883575726948419) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416639157) (lf 9371927891819419615318) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 909805195020632078) (lf 135804653068487) (lf 135804653068487)) (lf 1056881)) (node (node (lf 972878685320454280) (lf 9371657643955939688476) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1056817) (lf 108862456250388) (lf 1056817) (lf 1056817)) (node (lf 14832853205) (lf 13556596756) (lf 14832853205) (lf 14832853205)) (lf 3162407)) (node (node (lf 160531650773029) (lf 8855419032465845207080) (lf 160531650773029) (lf 160531650773029)) (node (lf 972891882211819656) (lf 1157540566243360838) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7583932461) (lf 9224317884044176670758) (lf 7583932461) (lf 7583932461)) (lf 3490145))) (node (node (node (lf 110512261111943) (lf 963857187447791646) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702673) (lf 9298140900131284402234) (lf 11879702673) (lf 11879702673)) (node (lf 120410953375891) (lf 891789696731086860) (lf 120410953375891) (lf 120410953375891)) (lf 9445854497302812229816)) (node (node (lf 26939175854089) (lf 5829873768000938803216) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107355) (lf 1157502079175065608) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 9076536752677232869390) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 120409073868947) (lf 9150422815860589019164) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105505) (lf 1157516374034399258) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 9076536759274302636058) (lf 6376054815) (lf 6376054815)) (lf 3359031)) (node (node (lf 161631296618535) (lf 9372026947921477763116) (lf 161631296618535) (lf 161631296618535)) (node (lf 5167996941) (lf 14093533217) (lf 5167996941) (lf 5167996941)) (node (lf 140753663295664) (lf 9076743951245441122378) (lf 140753663295664) (lf 140753663295664)) (lf 3285391))) (node (node (node (lf 1006739467) (lf 954857684640227372) (lf 1006739467) (lf 1006739467)) (node (lf 3825639445) (lf 9298122895628379537484) (lf 3825639445) (lf 3825639445)) (node (lf 12544308438262711230484) (lf 7453223273088327909388) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1144052860663513274)) (node (node (lf 46731190542357) (lf 9371873810140984098832) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107381) (lf 891801246301208588) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 9224317870850037137422) (lf 67626072629275) (lf 67626072629275)) (lf 3244303)) (node (node (lf 990879889489084556) (lf 7379481342685233922078) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 116561924391044) (lf 891802894830452772) (lf 116561924391044) (lf 116561924391044)) (node (lf 1056857) (lf 7305658340891777351716) (lf 1056857) (lf 1056857)) (lf 3375433)) (node (node (lf 26940786663461) (lf 9150548926545760272430) (lf 26940786663461) (lf 26940786663461)) (node (lf 43435743043599) (lf 1126035157578367094) (lf 43435743043599) (lf 43435743043599)) (lf 139104664576213) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 1135006070465912884) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228309031) (lf 9298140911126400680014) (lf 4228309031) (lf 4228309031)) (node (lf 12618104422856315822162) (lf 7748542315054057996300) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2089087)) (node (node (lf 14429708423) (lf 8043591147639215128600) (lf 14429708423) (lf 14429708423)) (node (lf 4228243487) (lf 909815644944941070) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 1098968476816801812) (lf 138003407790235) (lf 138003407790235)) (lf 3293467)) (node (node (lf 122608365592731) (lf 8043744273325080887326) (lf 122608365592731) (lf 122608365592731)) (node (lf 1035945575865450695) (lf 909818394999078950) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1712289) (lf 9076707901557701165092) (lf 1712289) (lf 1712289)) (lf 3342675)) (node (node (lf 828759099802157192) (lf 9150539922645040398388) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 999913480378695822) (lf 84671522357256) (lf 999913480378695822) (lf 999913480378695822)) (lf 69827109511255) (lf 3506559))))) (node (node (node (node (node (lf 17314627594) (lf 927820693310562320) (lf 17314627594) (lf 17314627594)) (node (lf 1523886) (lf 9372026952319524274228) (lf 1523886) (lf 1523886)) (node (lf 5436465169) (lf 7748371176069194350600) (lf 5436465169) (lf 5436465169)) (lf 1684415537855774774)) (node (node (lf 112711552966797) (lf 1135007169977540662) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577405111) (lf 9298276019115222040654) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415315) (lf 115458116829196) (lf 135804250415315) (lf 135804250415315)) (lf 140204578889951)) (node (node (lf 963870386419859602) (lf 9372080980121890029592) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 17114325179) (lf 17248141326) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 945847186716147732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359007)) (node (node (lf 1318945) (lf 9372026940224896368670) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 17248337958) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 134151425392676) (lf 1990887) (lf 1990887)) (lf 3408215))) (node (node (node (lf 11208351879) (lf 819740898585133084) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 9372080996614564446262) (lf 11745419407) (lf 11745419407)) (node (lf 16174948497) (lf 5682236762817187397644) (lf 16174948497) (lf 16174948497)) (lf 9372063017957162926262)) (node (node (lf 113811198713999) (lf 1135023662652096579) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 9298239996915272777818) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 6125012664882062114830) (lf 5973401685) (lf 5973401685)) (lf 3162371)) (node (node (lf 50031738724379) (lf 7822203199355556839452) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 1318932) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 1098993765584617492) (lf 16980353237) (lf 16980353237)) (lf 3424553)) (node (node (lf 125905692598437) (lf 9297969755648862617644) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175256454401242972170) (lf 1157560357452955718) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 8523751503) (lf 9002920943954426413126) (lf 8523751503) (lf 8523751503)) (lf 3228003))) (node (node (node (lf 110511187370117) (lf 783718698635870248) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879653521) (lf 8855365006862502707272) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970819895442) (lf 1107962482066096140) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 69827377979451)) (node (node (lf 79724190736521) (lf 7379409277394614468624) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126004373065261210) (lf 945844441561317384) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 7748524301755060109326) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 981886983952621714) (lf 8855419025868775440412) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14295867593) (lf 945844442769276954) (lf 14295867593) (lf 14295867593)) (node (lf 14967070927) (lf 7453376403172240179226) (lf 14967070927) (lf 14967070927)) (lf 3375425)) (node (node (lf 127005338443943) (lf 9150404811357684154414) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832738507) (lf 1157560358258262098) (lf 14832738507) (lf 14832738507)) (node (lf 16577880275) (lf 9224471026222716846154) (lf 16577880275) (lf 16577880275)) (lf 3277173))) (node (node (node (lf 5033385995) (lf 1144008871808360492) (lf 5033385995) (lf 5033385995)) (node (lf 7852171285) (lf 9298239989218691383372) (lf 7852171285) (lf 7852171285)) (node (lf 16443416787) (lf 9224110704167666089996) (lf 16443416787) (lf 16443416787)) (lf 8389615733)) (node (node (lf 1243039680132513813) (lf 6641530511643681980440) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685058205) (lf 17248124940) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439131) (lf 891797393312530452) (lf 121510733439131) (lf 121510733439131)) (lf 3227925)) (node (node (lf 34636696870927) (lf 8043600158137004769310) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834058006599) (lf 945846090358997028) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 9076545771971115532324) (lf 1827025) (lf 1827025)) (lf 3195211)) (node (node (lf 97318121824421) (lf 9298276001523035996206) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858300615) (lf 6051171642093026263048) (lf 114912858300615) (lf 114912858300615)) (lf 136905641074869) (lf 3244411)))) (node (node (node (node (lf 9798992004) (lf 1134986279256612880) (lf 9798992004) (lf 9798992004)) (node (lf 11068316686594672459788) (lf 8043618185729653817398) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965257) (lf 91268592222216) (lf 7583965257) (lf 7583965257)) (lf 136905775440055)) (node (node (lf 918828892453707908) (lf 1116994970222878778) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655833) (lf 9298140914424935563348) (lf 3825655833) (lf 3825655833)) (node (lf 16577667287) (lf 134149814779916) (lf 16577667287) (lf 16577667287)) (lf 9445881521099733975230)) (node (node (lf 1253401) (lf 6862900449926877265948) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 1157562552718147598) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 909835981346619412) (lf 8389369947) (lf 8389369947)) (lf 3522847)) (node (node (lf 270353) (lf 7527082322370501181480) (lf 270353) (lf 270353)) (node (lf 1477229061658451976) (lf 909835981346619425) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1876133) (lf 9224471005331995918372) (lf 1876133) (lf 1876133)) (lf 3391835))) (node (node (node (lf 13356032135) (lf 954848888547205148) (lf 13356032135) (lf 13356032135)) (node (lf 3288719405) (lf 9371873833230728282170) (lf 3288719405) (lf 3288719405)) (node (lf 1522266157712302146) (lf 7453124193896525578252) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 13872528070710259515448)) (node (node (lf 927828394321764486) (lf 1144031961552699459) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16711622809) (lf 9298276037806919712880) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 9076491716680959082510) (lf 8120901717) (lf 8120901717)) (lf 3227907)) (node (node (lf 10404369013426366930954) (lf 9371756723147742019612) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548449) (lf 141303619682324) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 16778215444) (lf 16980353181) (lf 16980353181)) (lf 3162419)) (node (node (lf 810742502202318980) (lf 9150503889449974857772) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13826097355) (lf 1157540566511796298) (lf 13826097355) (lf 13826097355)) (node (lf 201219084517454) (lf 9076743949046417866822) (lf 201219084517454) (lf 201219084517454)) (lf 3178861))) (node (node (node (lf 110512261243017) (lf 1134999473396146216) (lf 110512261243017) (lf 110512261243017)) (node (lf 3959873589) (lf 9372026963314640552008) (lf 3959873589) (lf 3959873589)) (node (lf 48933972369429) (lf 7305604284502109274124) (lf 48933972369429) (lf 48933972369429)) (lf 1702428837122097210)) (node (node (lf 7674638256168252850316) (lf 7379481334988652527632) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107771) (lf 1157559253780561928) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 7748542316153569624078) (lf 51133398278219) (lf 51133398278219)) (lf 3178765)) (node (node (lf 51129237069845) (lf 9372026939125384740892) (lf 51129237069845) (lf 51129237069845)) (node (lf 14295834757) (lf 1098966830100152346) (lf 14295834757) (lf 14295834757)) (node (lf 17114587351) (lf 9076689881661633511450) (lf 17114587351) (lf 17114587351)) (lf 3506497)) (node (node (lf 127005875364007) (lf 7600959373956556062766) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832738445) (lf 16510099574) (lf 14832738445) (lf 14832738445)) (node (lf 68727597867093) (lf 137453047332946) (lf 68727597867093) (lf 68727597867093)) (lf 3252619))) (node (node (node (lf 9887652997286160605194) (lf 900815587818102830) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103366442524836) (lf 9372081008709192351820) (lf 103366442524836) (lf 103366442524836)) (node (lf 1761367) (lf 91268860657676) (lf 1761367) (lf 1761367)) (lf 139105067245789)) (node (node (lf 12282224793) (lf 8043483061248158040088) (lf 12282224793) (lf 12282224793)) (node (lf 16980091037) (lf 141296773791758) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 1098962979258581012) (lf 138003676356819) (lf 138003676356819)) (lf 3408153)) (node (node (lf 10551960966121102983182) (lf 9297996769550045495326) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 118211393167559) (lf 1157559255659610148) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 108862657576996) (lf 1810641) (lf 1810641)) (lf 3342667)) (node (node (lf 97318121808009) (lf 9298059832039456702516) (lf 97318121808009) (lf 97318121808009)) (node (lf 113813078204559) (lf 9076437670186895654920) (lf 113813078204559) (lf 113813078204559)) (lf 9298276040563618513108) (lf 3391869)))) (node (node (node (node (lf 11074117765) (lf 810731500307120152) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 7896134305132256542774) (lf 11611185293) (lf 11611185293)) (node (lf 14027448521) (lf 111059801817096) (lf 14027448521) (lf 14027448521)) (lf 140204310323415)) (node (node (lf 43433863553039) (lf 1135019264605519939) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 9372062998708729348180) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 693632409685622798) (lf 135804116164807) (lf 135804116164807)) (lf 1056895)) (node (node (lf 12416393353) (lf 8855148809891132719132) (lf 12416393353) (lf 12416393353)) (node (lf 516145) (lf 141298250317844) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 1107994367903711252) (lf 8389369933) (lf 8389369933)) (lf 3260709)) (node (node (lf 1319057) (lf 8043618178033072422952) (lf 1319057) (lf 1319057)) (node (lf 119310502125705) (lf 945864778902454305) (lf 119310502125705) (lf 119310502125705)) (node (lf 135255433986214) (lf 111061815083046) (lf 135255433986214) (lf 135255433986214)) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 1134992876326379548) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703057) (lf 9371909862027747311674) (lf 7583703057) (lf 7583703057)) (node (lf 133605361361107) (lf 693631310173995020) (lf 133605361361107) (lf 133605361361107)) (lf 136905775554777)) (node (node (lf 9346855575561) (lf 1144050653250650179) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341787) (lf 141296773898254) (lf 4228341787) (lf 4228341787)) (node (lf 8120901657) (lf 7748371179367729233934) (lf 8120901657) (lf 8120901657)) (lf 3293443)) (node (node (lf 102815008776339) (lf 7822257242551085383708) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105529) (lf 141304022384660) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 7748371185964799000602) (lf 6376087583) (lf 6376087583)) (lf 3309875)) (node (node (lf 1026919682631049348) (lf 8855419034664868462636) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388921869) (lf 1107996569813041226) (lf 44535388921869) (lf 44535388921869)) (node (lf 925745) (lf 137452242026566) (lf 925745) (lf 925745)) (lf 3211631))) (node (node (node (lf 7379454317793297612932) (lf 900814488306475052) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 20535787574) (lf 8855392030659290234956) (lf 20535787574) (lf 20535787574)) (node (lf 64327403610133) (lf 9076491715581447454732) (lf 64327403610133) (lf 64327403610133)) (lf 140204578660539)) (node (node (lf 1728659) (lf 8043618164838932889616) (lf 1728659) (lf 1728659)) (node (lf 4094009373) (lf 1157509776025010188) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 115458251046926) (lf 67626072694859) (lf 67626072694859)) (lf 3326221)) (node (node (lf 85837127663781805736280076) (lf 6862963501421172195358) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369609349) (lf 1157516374705487908) (lf 15369609349) (lf 15369609349)) (node (lf 17114587295) (lf 134150754304026) (lf 17114587295) (lf 17114587295)) (lf 3260743)) (node (node (lf 1035927981128999046) (lf 9298086850338686091310) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5436465227) (lf 1108019659557224564) (lf 5436465227) (lf 5436465227)) (lf 1675407239156768852) (lf 3408249))) (node (node (node (lf 86321394720901) (lf 918833285130903604) (lf 86321394720901) (lf 86321394720901)) (node (lf 134153036538020) (lf 9298122896727891165262) (lf 134153036538020) (lf 134153036538020)) (node (lf 65426781003847) (lf 9002902897670079692812) (lf 65426781003847) (lf 65426781003847)) (lf 9445872513900345000124)) (node (node (lf 12282224787) (lf 6641584554839210524696) (lf 12282224787) (lf 12282224787)) (node (lf 8523341883) (lf 1157516373229092878) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 891802890870751252) (lf 138003407855819) (lf 138003407855819)) (lf 3522841)) (node (node (lf 12819095707) (lf 8855364983772758523934) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 1157562554194542628) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105561) (lf 7748542328248197529636) (lf 2105561) (lf 2105561)) (lf 3227987)) (node (node (lf 792726454291169416) (lf 8855364995867386429492) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8191291231262545068174) (lf 1125974681820758024) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298262528114529304756) (lf 3383707)))) (node (node (node (node (lf 1122439) (lf 711654507528044572) (lf 1122439) (lf 1122439)) (node (lf 3154436111) (lf 9298140897932261146678) (lf 3154436111) (lf 3154436111)) (node (lf 16174948557) (lf 134149546344456) (lf 16174948557) (lf 16174948557)) (lf 9372063017957968363734)) (node (node (lf 9961593105863934074890) (lf 1080977167783411779) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416639145) (lf 9372026971011221946454) (lf 12416639145) (lf 12416639145)) (node (lf 14967038151) (lf 9529622542) (lf 14967038151) (lf 14967038151)) (lf 2105599)) (node (node (lf 1269787) (lf 6641584557038233780252) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 111061479538708) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 1098989367538040852) (lf 14832853197) (lf 14832853197)) (lf 3211559)) (node (node (lf 160532187643941) (lf 9298239969427482083368) (lf 160532187643941) (lf 160532187643941)) (node (lf 1663051) (lf 13288874054) (lf 1663051) (lf 1663051)) (node (lf 8389238829) (lf 134151559610406) (lf 8389238829) (lf 8389238829)) (lf 3514795))) (node (node (node (lf 84122371432581) (lf 1080950779504255006) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686383) (lf 9371927876426256826426) (lf 16174686383) (lf 16174686383)) (node (lf 133605361344659) (lf 909804095509004300) (lf 133605361344659) (lf 133605361344659)) (lf 1153058410315055288)) (node (node (lf 82208726765350394861289480) (lf 6641530507245635469328) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16845873339) (lf 88519813005320) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 9224110705267177717774) (lf 14564384921) (lf 14564384921)) (lf 3416479)) (node (node (lf 837756402579759250) (lf 9297996768450533867548) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9445588753034933305504) (lf 891801247240732698) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 9224110711864247484442) (lf 8523604047) (lf 8523604047)) (lf 3522871)) (node (node (lf 161631833489447) (lf 9298276000423524368428) (lf 161631833489447) (lf 161631833489447)) (node (lf 6241755149) (lf 14094180434) (lf 6241755149) (lf 6241755149)) (node (lf 16577896691) (lf 9224317903835385970762) (lf 16577896691) (lf 16577896691)) (lf 3309935))) (node (node (node (lf 1812045835) (lf 963864884029186092) (lf 1812045835) (lf 1812045835)) (node (lf 7852204085) (lf 8855419052257054507084) (lf 7852204085) (lf 7852204085)) (node (lf 14564368595) (lf 7748371178268217606156) (lf 14564368595) (lf 14564368595)) (lf 1144052860663316666)) (node (node (lf 46732801155093) (lf 9372026932528314974224) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 909815644810723340) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961290) (lf 134149948997646) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3440913)) (node (node (lf 990895282853224602) (lf 7600842271570151194654) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 125358017413252) (lf 909817295487451172) (lf 125358017413252) (lf 125358017413252)) (node (lf 729121) (lf 7453232293481722200100) (lf 729121) (lf 729121)) (lf 3424585)) (node (node (lf 22542605918217) (lf 9371909855430677545006) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 1157562559697469558) (lf 6375989323) (lf 6375989323)) (lf 134706483601589) (lf 3506553))) (node (node (node (lf 112710479126669) (lf 1144013269854871604) (lf 112710479126669) (lf 112710479126669)) (node (lf 7986470967) (lf 9371927887421373104206) (lf 7986470967) (lf 7986470967)) (node (lf 12618104419557713788998) (lf 111060070252556) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8523833463)) (node (node (lf 14429905055) (lf 9371765728147973521432) (lf 14429905055) (lf 14429905055)) (node (lf 8523341855) (lf 1157536164438687758) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 1107975676205760532) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326235)) (node (node (lf 12819095695) (lf 8855419026968287068190) (lf 12819095695) (lf 12819095695)) (node (lf 963883583378350214) (lf 1157536166049300518) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9445732885817342951584) (lf 9224281854147646013476) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391829)) (node (node (lf 12550791341) (lf 9298113875234985246772) (lf 12550791341) (lf 12550791341)) (node (lf 999912930287337614) (lf 9076491713382424199176) (lf 999912930287337614) (lf 999912930287337614)) (lf 69827109511223) (lf 3539327))))) (node (node (node (node (node (lf 1106053) (lf 954842291477438480) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 9298276004821570879540) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 9002749773083725561864) (lf 5436448841) (lf 5436448841)) (lf 140204444672215)) (node (node (lf 774704907479523460) (lf 1144014369366499382) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819292327) (lf 9372062995410194464846) (lf 12819292327) (lf 12819292327)) (node (lf 14564384979) (lf 9002956940865608237068) (lf 14564384979) (lf 14564384979)) (lf 140204578889919)) (node (node (lf 963870386017157254) (lf 6346391615862070296604) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 12819292335) (lf 1098966829294845966) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 11140382740) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408159)) (node (node (lf 270367) (lf 9298275992726942973982) (lf 270367) (lf 270367)) (node (lf 48933166964745) (lf 1157559255793827878) (lf 48933166964745) (lf 48933166964745)) (node (lf 16242229476) (lf 135250937036836) (lf 16242229476) (lf 16242229476)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 837755297094647836) (lf 13355835527) (lf 13355835527)) (node (lf 12819226767) (lf 7896134307331279798330) (lf 12819226767) (lf 12819226767)) (node (lf 1728595) (lf 6051171644292049518604) (lf 1728595) (lf 1728595)) (lf 9372058511608756486326)) (node (node (lf 113811198697607) (lf 1144030862041055299) (lf 113811198697607) (lf 113811198697607)) (node (lf 16711622837) (lf 9372026973210245202010) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 7305604285601620901902) (lf 5973401673) (lf 5973401673)) (lf 3187075)) (node (node (lf 50029859659787) (lf 7379508363183486566428) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105535) (lf 2105364) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 1126015363751493652) (lf 14832803997) (lf 14832803997)) (lf 3457321)) (node (node (lf 99517145063557) (lf 9371765739143089799212) (lf 99517145063557) (lf 99517145063557)) (node (lf 12175256455500754599946) (lf 1126008769299300422) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523751471) (lf 9224281872839343685702) (lf 8523751471) (lf 8523751471)) (lf 3260771))) (node (node (node (lf 92919001391241) (lf 810740296400142376) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686377) (lf 9371873840927309676616) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954113170) (lf 1125976880844013580) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 68727731871803)) (node (node (lf 97316511015053) (lf 7895918111459421437968) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548349) (lf 10805641224) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 108861181181966) (lf 14564270233) (lf 14564270233)) (lf 3383707)) (node (node (lf 1286173) (lf 9150566931048665137180) (lf 1286173) (lf 1286173)) (node (lf 15369609417) (lf 1157540563290570778) (lf 15369609417) (lf 15369609417)) (node (lf 17114587355) (lf 7748524308352129875994) (lf 17114587355) (lf 17114587355)) (lf 3408193)) (node (node (lf 127005875314855) (lf 8043618181331607306286) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980237) (lf 1157562557281550418) (lf 13758980237) (lf 13758980237)) (node (lf 16846315731) (lf 9224480033421971603530) (lf 16846315731) (lf 16846315731)) (lf 3309941))) (node (node (node (lf 1155085) (lf 810743594935025710) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 9372026965513663807564) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449557) (lf 7305658327697637818380) (lf 16443449557) (lf 16443449557)) (lf 8389615709)) (node (node (lf 10671562899) (lf 6862891440528599253016) (lf 10671562899) (lf 10671562899)) (node (lf 16980091061) (lf 1098966829160628236) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139083) (lf 909811792090447892) (lf 138003542139083) (lf 138003542139083)) (lf 3277077)) (node (node (lf 52228882915343) (lf 9371765731446508404766) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468216364308684866) (lf 11006910500) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105567) (lf 9224119724561060380708) (lf 2105567) (lf 2105567)) (lf 3244363)) (node (node (lf 101716168335525) (lf 9372062977818008420398) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300559) (lf 7305550239107557474312) (lf 114912858300559) (lf 114912858300559)) (lf 139104664461525) (lf 3277179)))) (node (node (node (node (lf 9463472261) (lf 1143993478645571600) (lf 9463472261) (lf 9463472261)) (node (lf 11879686309) (lf 9297996782744185028662) (lf 11879686309) (lf 11879686309)) (node (lf 5436416017) (lf 7453376393276635529224) (lf 5436416017) (lf 5436416017)) (lf 136905775308983)) (node (node (lf 1171471) (lf 1135009369000796218) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 9298239993616737894484) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 135249326424076) (lf 122609976631495) (lf 122609976631495)) (lf 1153061709118423230)) (node (node (lf 10330573028833030774804) (lf 7822131141761518780444) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17114325167) (lf 88521021014036) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 945864778902454292) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 1319071) (lf 7822230227550390878248) (lf 1319071) (lf 1319071)) (node (lf 14027399367) (lf 909835987185123398) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 9224480012531250675748) (lf 16577781959) (lf 16577781959)) (lf 3490139))) (node (node (node (lf 1122313) (lf 963856087936163868) (lf 1122313) (lf 1122313)) (node (lf 3288719377) (lf 8043735281518988918842) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846519874) (lf 7748272099076415275020) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 113643749955258445950812216)) (node (node (lf 927837190414786694) (lf 1117024657037197379) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 9150418326558640242840) (lf 9372063014101892137072) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385241) (lf 6125057700878335901710) (lf 5973385241) (lf 5973385241)) (lf 3252619)) (node (node (lf 102814874558611) (lf 6863008536317934354460) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105533) (lf 135250735710228) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 6125057707475405668378) (lf 1826911) (lf 1826911)) (lf 3195187)) (node (node (lf 1026919682631073957) (lf 9371864818334892130348) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14631403723) (lf 13557309514) (lf 14631403723) (lf 14631403723)) (node (lf 201218144714798) (lf 9224317901636362715206) (lf 201218144714798) (lf 201218144714798)) (lf 3244397))) (node (node (node (lf 6198790635083801870468) (lf 1144006672785104936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 168229171806260) (lf 9298276015816687157320) (lf 168229171806260) (lf 168229171806260)) (node (lf 64327672045651) (lf 7748326142271943819276) (lf 64327672045651) (lf 64327672045651)) (lf 1702429936633724986)) (node (node (lf 7674638256168252850312) (lf 7600842263873569800208) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094074925) (lf 725157614727577612) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 111060204470286) (lf 67626206978123) (lf 67626206978123)) (lf 3244301)) (node (node (lf 33537051025421) (lf 9298275991627431346204) (lf 33537051025421) (lf 33537051025421)) (node (lf 15369576581) (lf 1157559254988521498) (lf 15369576581) (lf 15369576581)) (node (lf 14967038111) (lf 9224263834251578359834) (lf 14967038111) (lf 14967038111)) (lf 3522881)) (node (node (lf 127005338427527) (lf 7896134300734210031662) (lf 127005338427527) (lf 127005338427527)) (node (lf 990906280989769868) (lf 17248993398) (lf 990906280989769868) (lf 990906280989769868)) (lf 68727597867061) (lf 3277175))) (node (node (node (lf 9887797112474236461066) (lf 954858784151855150) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1098981675520925860) (lf 8043744299713359953998) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106587207) (lf 7453376395475658784780) (lf 48934106587207) (lf 48934106587207)) (lf 139105067245757)) (node (node (lf 14429708441) (lf 6641539518842936737816) (lf 14429708441) (lf 14429708441)) (node (lf 4228341815) (lf 725164211931660302) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 1107970178647539732) (lf 122610245066907) (lf 122610245066907)) (lf 3424537)) (node (node (lf 10551960982613844549658) (lf 9371783745845017919518) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 127007486189767) (lf 1107975679092113444) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105565) (lf 9002902910864219226148) (lf 2105565) (lf 2105565)) (lf 3391821)) (node (node (lf 101716168319113) (lf 7822338320538517733428) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609439694991) (lf 738665108095533064) (lf 122609439694991) (lf 122609439694991)) (lf 9298276040563618513076) (lf 3416479)))) (node (node (node (node (lf 1155205) (lf 837753098071392280) (lf 1155205) (lf 1155205)) (node (lf 12684992653) (lf 8855364996966898057270) (lf 12684992653) (lf 12684992653)) (node (lf 16174948559) (lf 115457848393736) (lf 16174948559) (lf 16174948559)) (lf 140204310323383)) (node (node (lf 43433863667727) (lf 1144026463994478659) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 9372081013107238862932) (lf 8120639529) (lf 8120639529)) (node (lf 14430134471) (lf 738668406630416398) (lf 14430134471) (lf 14430134471)) (lf 1056893)) (node (node (lf 14564139161) (lf 9150296715071022415900) (lf 14564139161) (lf 14564139161)) (node (lf 499761) (lf 91270269943828) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 1126008766681628692) (lf 6241755165) (lf 6241755165)) (lf 3309861)) (node (node (lf 1351717) (lf 8855355982071061905448) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 945864784204152902) (lf 14027399305) (lf 14027399305)) (node (lf 8389533773) (lf 9002920926362240368678) (lf 8389533773) (lf 8389533773)) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 1144000075715338268) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 8855419042361449857082) (lf 11879702701) (lf 11879702701)) (node (lf 120410819158163) (lf 738667307118788620) (lf 120410819158163) (lf 120410819158163)) (lf 136905775554745)) (node (node (lf 26939175854093) (lf 1144052852273938499) (lf 26939175854093) (lf 26939175854093)) (node (lf 8254873627) (lf 10805583892) (lf 8254873627) (lf 8254873627)) (node (lf 14564384981) (lf 90169483231246) (lf 14564384981) (lf 14564384981)) (lf 3318163)) (node (node (lf 120407194820755) (lf 8043618171436002656284) (lf 120407194820755) (lf 120407194820755)) (node (lf 1450145) (lf 738678859909857306) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 90170288537626) (lf 6376054863) (lf 6376054863)) (lf 3326259)) (node (node (lf 1368103) (lf 9298140892434703007788) (lf 1368103) (lf 1368103)) (node (lf 6241755211) (lf 1157560357721391178) (lf 6241755211) (lf 6241755211)) (node (lf 17181843664) (lf 115462277578826) (lf 17181843664) (lf 17181843664)) (lf 3244399))) (node (node (node (lf 7379454317793767399558) (lf 918828887084392492) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1482805) (lf 9150539935839179931724) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 6125057699778824273932) (lf 64327672045589) (lf 64327672045589)) (lf 138005018534075)) (node (node (lf 14161240211) (lf 7600959357463881646096) (lf 14161240211) (lf 14161240211)) (node (lf 8389107757) (lf 738678858970333196) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 9002956941965119864846) (lf 50033349713947) (lf 50033349713947)) (lf 3162383)) (node (node (lf 85837127663781805736230924) (lf 8043555122140730982430) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369674885) (lf 891802890870751265) (lf 15369674885) (lf 15369674885)) (node (lf 778329) (lf 135250265948186) (lf 778329) (lf 778329)) (lf 3293511)) (node (node (lf 1035927981531652230) (lf 9371873826633658515502) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 52232104534087) (lf 1157560360539963508) (lf 52232104534087) (lf 52232104534087)) (lf 1675405039931916340) (lf 3424633))) (node (node (node (lf 95117487743109) (lf 954862082686738484) (lf 95117487743109) (lf 95117487743109)) (node (lf 1098981675520925860) (lf 9371909873022863589454) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215151174) (lf 9076689873965052117004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609606779068)) (node (node (lf 14429708435) (lf 7600842268271616311320) (lf 14429708435) (lf 14429708435)) (node (lf 4228309023) (lf 891801246435426318) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 909817289648668692) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 14966579355) (lf 9371873817837565493278) (lf 14966579355) (lf 14966579355)) (node (lf 118211393151111) (lf 891803996489564198) (lf 118211393151111) (lf 118211393151111)) (node (lf 1777825) (lf 111061680865316) (lf 1777825) (lf 1777825)) (lf 3277139)) (node (node (lf 828755251310133384) (lf 9371873829932193398836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 936862535504150670) (lf 6051225685288554807304) (lf 936862535504150670) (lf 936862535504150670)) (lf 9298276040562678857908) (lf 3441023)))) (node (node (node (node (lf 11208302727) (lf 774704902311346204) (lf 11208302727) (lf 11208302727)) (node (lf 11879702695) (lf 9371927874227233570870) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 135249057988616) (lf 14027432081) (lf 14027432081)) (lf 9372063017957968363702)) (node (node (lf 9961593105864873598986) (lf 1117005965339246659) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639129) (lf 9298276023513268551766) (lf 12416639129) (lf 12416639129)) (node (lf 16577650887) (lf 1098956382188765198) (lf 16577650887) (lf 16577650887)) (lf 2105597)) (node (node (lf 32437673631771) (lf 6862945485923151052828) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 141300800765972) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 1107996566926999572) (lf 16980353243) (lf 16980353243)) (lf 3227943)) (node (node (lf 160532187676709) (lf 9372026945722454507560) (lf 160532187676709) (lf 160532187676709)) (node (lf 50033081294923) (lf 17248600134) (lf 50033081294923) (lf 50033081294923)) (node (lf 200119438671916) (lf 137450094542886) (lf 200119438671916) (lf 200119438671916)) (lf 3539297))) (node (node (node (lf 92918464454789) (lf 1134993975838007326) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686313) (lf 9372026955618059157562) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954121427) (lf 945832893064839180) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1153058410180837560)) (node (node (lf 82209907429036952849072140) (lf 6862891436130552741904) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325083) (lf 141296371138568) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 7453232281387094294542) (lf 14564368585) (lf 14564368585)) (lf 3449251)) (node (node (lf 981871590655615122) (lf 9371783744745506291740) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 581699) (lf 1157533966220705818) (lf 581699) (lf 581699)) (node (lf 6375989279) (lf 7305658335394219212826) (lf 6375989279) (lf 6375989279)) (lf 3359035)) (node (node (lf 161631833538599) (lf 9372080991117006307372) (lf 161631833538599) (lf 161631833538599)) (node (lf 12249052440094493458444) (lf 17248698450) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846332147) (lf 134153975529546) (lf 16846332147) (lf 16846332147)) (lf 3342703))) (node (node (node (lf 5033271307) (lf 1080958476085649452) (lf 5033271307) (lf 5033271307)) (node (lf 4094074917) (lf 9150566957436944203852) (lf 4094074917) (lf 4094074917)) (node (lf 134704738771155) (lf 90169349013516) (lf 134704738771155) (lf 134704738771155)) (lf 1135045111048782010)) (node (node (lf 46732801187861) (lf 9298275985030361579536) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 945844441829752844) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357895706) (lf 135249460641806) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457297)) (node (node (lf 8117414157133615939724) (lf 8043564129339985739806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125358554284164) (lf 1157536165915082788) (lf 125358554284164) (lf 125358554284164)) (node (lf 106390194915959185433296928) (lf 7748380198661611896868) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457353)) (node (node (lf 26940786647049) (lf 8855419035764380090414) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214671) (lf 6051162634893771505672) (lf 5302214671) (lf 5302214671)) (lf 139104933028069) (lf 3539321))) (node (node (node (lf 112711552868493) (lf 927841584031490102) (lf 112711552868493) (lf 112711552868493)) (node (lf 7986405415) (lf 9150666037728258162766) (lf 7986405415) (lf 7986405415)) (node (lf 12618104422856315822150) (lf 9002920912068589207564) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 8523833439)) (node (node (lf 14429905031) (lf 8043618169236979400728) (lf 14429905031) (lf 14429905031)) (node (lf 12819325111) (lf 945844441963970574) (lf 12819325111) (lf 12819325111)) (node (lf 8191345281055680184474) (lf 1125990074983677972) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375389)) (node (node (lf 14966579343) (lf 9150566932148176764958) (lf 14966579343) (lf 14966579343)) (node (lf 1035941177416278150) (lf 945847192018108454) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2900034) (lf 115459727441956) (lf 2900034) (lf 2900034)) (lf 3424597)) (node (node (lf 12483674284) (lf 9150566944242804670516) (lf 12483674284) (lf 12483674284)) (node (lf 1712209) (lf 6125057697579801018376) (lf 1712209) (lf 1712209)) (lf 66528440148023) (lf 702640711203520528))))) (node (node (node (node (node (lf 1204357) (lf 963849490866397200) (lf 1204357) (lf 1204357)) (node (lf 3288702989) (lf 9372062981116543303732) (lf 3288702989) (lf 3288702989)) (node (lf 7583965261) (lf 9076536749378697986056) (lf 7583965261) (lf 7583965261)) (lf 140204444672183)) (node (node (lf 918820095555379332) (lf 954865381221621818) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16577388711) (lf 8855419056655101018196) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415303) (lf 9076743917160580661260) (lf 135804250415303) (lf 135804250415303)) (lf 1153061709118619870)) (node (node (lf 963870386419859590) (lf 6641539521041959993372) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 12819292319) (lf 1157559254183215118) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 1098969576328445972) (lf 6241869909) (lf 6241869909)) (lf 3440927)) (node (node (lf 270365) (lf 9372080983420424912926) (lf 270365) (lf 270365)) (node (lf 1477229061658452038) (lf 1157560355305472038) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 2007269) (lf 137449960325156) (lf 2007269) (lf 2007269)) (lf 3473751))) (node (node (node (lf 1368199) (lf 900805692213452828) (lf 1368199) (lf 1368199)) (node (lf 105015105872015) (lf 8043708259921224646714) (lf 105015105872015) (lf 105015105872015)) (node (lf 50033618231379) (lf 6124958620587021942796) (lf 50033618231379) (lf 50033618231379)) (lf 2039929)) (node (node (lf 113811198828687) (lf 1080981565829988419) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524441) (lf 9298276025712291807322) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 7748326143371455447054) (lf 8120901719) (lf 8120901719)) (lf 3195139)) (node (node (lf 50031738740763) (lf 7822230220953321111580) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 134148203487252) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 16375513108) (lf 16980353229) (lf 16980353229)) (lf 3522857)) (node (node (lf 125905424130181) (lf 8043618180232095678508) (lf 125905424130181) (lf 125905424130181)) (node (lf 120410416455883) (lf 1157562556476244038) (lf 120410416455883) (lf 120410416455883)) (node (lf 7583948847) (lf 115462009143366) (lf 7583948847) (lf 7583948847)) (lf 3309923))) (node (node (node (lf 110511187435657) (lf 918826688061136936) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686353) (lf 9298113886230101524552) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 6051225687487578062860) (lf 1744981) (lf 1744981)) (lf 69827243499579)) (node (node (lf 114908697059465) (lf 8043492064049366286352) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094124085) (lf 17248092168) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 9002902898769591320590) (lf 16711884953) (lf 16711884953)) (lf 3178761)) (node (node (lf 15944730714125) (lf 9298140883638609985564) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758963845) (lf 10805788698) (lf 13758963845) (lf 13758963845)) (node (lf 14967070879) (lf 108861986488346) (lf 14967070879) (lf 14967070879)) (lf 3440961)) (node (node (lf 127004935774343) (lf 9297996778346138517550) (lf 127004935774343) (lf 127004935774343)) (node (lf 121509793849485) (lf 16375881844) (lf 121509793849485) (lf 121509793849485)) (node (lf 1126035163149394130) (lf 134154512400466) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3342709))) (node (node (node (lf 24740957921293) (lf 819750794189783086) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593222676) (lf 9298276018015710412876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443482325) (lf 7453232280287582666764) (lf 16443482325) (lf 16443482325)) (lf 8389566557)) (node (node (lf 12282175635) (lf 7600761203478323494936) (lf 12282175635) (lf 12282175635)) (node (lf 12684992669) (lf 1157560353560641548) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 945840589646282772) (lf 121510733373595) (lf 121510733373595)) (lf 3293461)) (node (node (lf 52231030431771) (lf 8043618172535514284062) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762355195970) (lf 17248321572) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1826977) (lf 7453376408669798318116) (lf 1826977) (lf 1826977)) (lf 3260747)) (node (node (lf 92919941079177) (lf 9371765743541136310324) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858267791) (lf 7453124191697502322696) (lf 114912858267791) (lf 114912858267791)) (lf 139104664461493) (lf 3309947)))) (node (node (node (node (lf 11074084997) (lf 774702703288090648) (lf 11074084997) (lf 11074084997)) (node (lf 11879686285) (lf 9371846809433940754486) (lf 11879686285) (lf 11879686285)) (node (lf 7583965201) (lf 108860778528776) (lf 7583965201) (lf 7583965201)) (lf 140204310421719)) (node (node (lf 25840603766799) (lf 1135017065582231619) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639449) (lf 9372026969911710318676) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068499) (lf 137448349712396) (lf 135804653068499) (lf 135804653068499)) (lf 1153061708849987774)) (node (node (lf 10330573028833030774792) (lf 7895918118056491204636) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325151) (lf 141297579147284) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 13288128532) (lf 8389369941) (lf 8389369941)) (lf 3195173)) (node (node (lf 1319069) (lf 7896017203845363302440) (lf 1319069) (lf 1319069)) (node (lf 14564270279) (lf 909835985037639750) (lf 14564270279) (lf 14564270279)) (node (lf 16577781927) (lf 7748524314949199642662) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 981870486714081308) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 8043744288718243676218) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 78074720927756) (lf 120410953392339) (lf 120410953392339)) (lf 13872528070710259286072)) (node (node (lf 927837191354310790) (lf 1135039055815114819) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1531963) (lf 9372081028500401651824) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 7305649321597894688782) (lf 8120901705) (lf 8120901705)) (lf 3260675)) (node (node (lf 120407060603027) (lf 7822239228152575868956) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515697) (lf 141303753916436) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 7305649328194964455450) (lf 6376087639) (lf 6376087639)) (lf 3227955)) (node (node (lf 1026915284316102788) (lf 7896134299634698403884) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14631420107) (lf 17248632906) (lf 14631420107) (lf 14631420107)) (node (lf 201219084238894) (lf 134153707094086) (lf 201219084238894) (lf 201219084238894)) (lf 3309933))) (node (node (node (lf 7379382255801213173892) (lf 810742495423397932) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 20535754804) (lf 9372081006510169096264) (lf 20535754804) (lf 20535754804)) (node (lf 51132995624981) (lf 84671790792716) (lf 51132995624981) (lf 51132995624981)) (lf 139105067229371)) (node (node (lf 7674638256168252833928) (lf 7822230214356251344912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074909) (lf 88520081440780) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 9002920913168100835342) (lf 51133398212635) (lf 51133398212635)) (lf 3260685)) (node (node (lf 51129237020685) (lf 9372080982320913285148) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369674957) (lf 1157560354500165658) (lf 15369674957) (lf 15369674957)) (node (lf 17114587343) (lf 111061009776666) (lf 17114587343) (lf 17114587343)) (lf 3547567)) (node (node (lf 819750800968704134) (lf 8043708253324154880046) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1695823) (lf 16778535034) (lf 1695823) (lf 1695823)) (lf 66528305913909) (lf 3342711))) (node (node (node (lf 9887797121270329483274) (lf 1144009971319988270) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 134153036562613) (lf 8855401038958056620110) (lf 134153036562613) (lf 134153036562613)) (node (lf 52232641470535) (lf 7748524300655548481548) (lf 52232641470535) (lf 52232641470535)) (lf 1153060609606975708)) (node (node (lf 14429659271) (lf 6862900447727854010392) (lf 14429659271) (lf 14429659271)) (node (lf 4228341807) (lf 1157509776159227918) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 1125984577425457172) (lf 138003676356811) (lf 138003676356811)) (lf 3473689)) (node (node (lf 10551960982613844549646) (lf 7600959365160463040542) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 113812943986823) (lf 1157560355171254308) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810593) (lf 9076689887159191650340) (lf 1810593) (lf 1810593)) (lf 3457357)) (node (node (lf 6789194545579406164104) (lf 9298077846437966217268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 122609439662223) (lf 945830694041583624) (lf 122609439662223) (lf 122609439662223)) (lf 9298276040563618382004) (lf 3506557)))) (node (node (node (node (lf 1351813) (lf 1134990677303123992) (lf 1351813) (lf 1351813)) (node (lf 846773498580074636) (lf 9150512902146787754038) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448465) (lf 9076743914961557405704) (lf 14027448465) (lf 14027448465)) (lf 140204310192311)) (node (node (lf 9961448981879765196810) (lf 954876376337989699) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8120639513) (lf 9298140915524447191126) (lf 8120639513) (lf 8120639513)) (node (lf 16577650899) (lf 891790796242714638) (lf 16577650899) (lf 16577650899)) (lf 1056889)) (node (node (lf 119309428007049) (lf 9297870667660967264284) (lf 119309428007049) (lf 119309428007049)) (node (lf 466993) (lf 141298384551956) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 945866977925742612) (lf 8389369885) (lf 8389369885)) (lf 3326245)) (node (node (lf 1315079681447624741) (lf 9371873823335123632168) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14564270217) (lf 945864782056669254) (lf 14564270217) (lf 14564270217)) (node (lf 8389533741) (lf 115459861659686) (lf 8389533741) (lf 8389533741)) (lf 3473761))) (node (node (node (lf 1188989886728896521) (lf 837756396606275614) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702697) (lf 9150566947541339553850) (lf 11879702697) (lf 11879702697)) (node (lf 133605361377491) (lf 747674506507747340) (lf 133605361377491) (lf 133605361377491)) (lf 136905641107641)) (node (node (lf 44531361898509) (lf 5756068777307456864272) (lf 44531361898509) (lf 44531361898509)) (node (lf 11585104751533025091610) (lf 2105377) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 9002749776382260445198) (lf 14564384969) (lf 14564384969)) (lf 3326211)) (node (node (lf 120409073901723) (lf 8855274910680699322396) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105521) (lf 747686059164614682) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 9002749782979330211866) (lf 8523604055) (lf 8523604055)) (lf 3424565)) (node (node (lf 1324087980348211239) (lf 9298239971626505338924) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 51132458688525) (lf 1157562556744679498) (lf 51132458688525) (lf 51132458688525)) (node (lf 17181843632) (lf 9002956974950468698186) (lf 17181843632) (lf 17181843632)) (lf 3260783))) (node (node (node (lf 7379454317793767399556) (lf 927836086473351212) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3825639461) (lf 9298113888429124780108) (lf 3825639461) (lf 3825639461)) (node (lf 12544308438262711230546) (lf 7305649320498383061004) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1144052860663513306)) (node (node (lf 29139004497941) (lf 7896134284241535614992) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107741) (lf 1157515273583230988) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 9076743918260092289038) (lf 67626072694811) (lf 67626072694811)) (lf 3211535)) (node (node (lf 103914386186381) (lf 6715398556030482104350) (lf 103914386186381) (lf 103914386186381)) (node (lf 125358554317000) (lf 891802896977936420) (lf 125358554317000) (lf 125358554317000)) (node (lf 761945) (lf 137449289236506) (lf 761945) (lf 761945)) (lf 3342663)) (node (node (lf 1384489) (lf 8855401021365870575662) (lf 1384489) (lf 1384489)) (node (lf 5302214727) (lf 1157562559563251828) (lf 5302214727) (lf 5302214727)) (lf 1675407238955171892) (lf 3449251))) (node (node (node (lf 112709673787525) (lf 1080962874132160564) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 8855419053356566134862) (lf 1499191) (lf 1499191)) (node (lf 12617996333166656897094) (lf 9224263826554996965388) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 1153060609204125884)) (node (node (lf 14429905043) (lf 7822230218754297856024) (lf 14429905043) (lf 14429905043)) (node (lf 8523341879) (lf 1157533965415399438) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 11006148628) (lf 138003407855771) (lf 138003407855771)) (lf 3277083)) (node (node (lf 122606218076303) (lf 8043735266125826129950) (lf 122606218076303) (lf 122606218076303)) (node (lf 127007486173319) (lf 1157533967026012198) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105553) (lf 9002920925262728740900) (lf 2105553) (lf 2105553)) (lf 3293523)) (node (node (lf 828759099802173576) (lf 8855392017465150701620) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 999913480378728590) (lf 7305604282303086018568) (lf 999913480378728590) (lf 999913480378728590)) (lf 2023543) (lf 3473791)))) (node (node (node (node (lf 13355786375) (lf 783712101566103580) (lf 13355786375) (lf 13355786375)) (node (lf 11879702671) (lf 9372026953419035902006) (lf 11879702671) (lf 11879702671)) (node (lf 16174948553) (lf 9224479997138087886856) (lf 16174948553) (lf 16174948553)) (lf 9372063017957968232630)) (node (node (lf 96216999387271) (lf 1135020364117164099) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622839) (lf 9372081014206750490710) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 1125977980355641358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105593)) (node (node (lf 50029859676187) (lf 8043537106642709839900) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 115459526115348) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 1126010965704917012) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 99517413531813) (lf 9298275998224501112872) (lf 99517413531813) (lf 99517413531813)) (node (lf 12175256455500821782594) (lf 1098987171535028294) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 200118633070636) (lf 7748542346939895201862) (lf 200118633070636) (lf 200118633070636)) (lf 3162467))) (node (node (node (lf 110510650499205) (lf 1144001175226966046) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686289) (lf 9372080998813587701818) (lf 11879686289) (lf 11879686289)) (node (lf 981902380739747986) (lf 9395404812) (lf 981902380739747986) (lf 981902380739747986)) (lf 2056315)) (node (node (lf 82209907429036952849072136) (lf 7822122127965194256400) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16845889723) (lf 725164211529007112) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 91268994875406) (lf 16711885013) (lf 16711885013)) (lf 3482023)) (node (node (lf 981886983952629915) (lf 9371864809538799108124) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 614467) (lf 909815645750247450) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 7748380193164053757978) (lf 8523603999) (lf 8523603999)) (lf 3506491)) (node (node (lf 100617059377319) (lf 7600878309163263246382) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027432139) (lf 1098993768604794962) (lf 14027432139) (lf 14027432139)) (node (lf 16443662547) (lf 135253487173706) (lf 16443662547) (lf 16443662547)) (lf 3482023))) (node (node (node (lf 1812062219) (lf 1116987273641484332) (lf 1812062219) (lf 1812062219)) (node (lf 3557072917) (lf 9298140910026889052236) (lf 3557072917) (lf 3557072917)) (node (lf 14832804051) (lf 9002749775282748817420) (lf 14832804051) (lf 14832804051)) (lf 1144052310303523002)) (node (node (lf 1243039678521868309) (lf 9372080975723843518480) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091067) (lf 1157540562351046668) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 137448483930126) (lf 121510733439179) (lf 121510733439179)) (lf 3490065)) (node (node (lf 990895282853224588) (lf 7822230222052832739358) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125358554316932) (lf 945846087204503585) (lf 125358554316932) (lf 125358554316932)) (node (lf 1827037) (lf 91270471270436) (lf 1827037) (lf 1827037)) (lf 3490121)) (node (node (lf 10920724719606218145800) (lf 9298239972726016966702) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6375989319) (lf 76974940848136) (lf 6375989319) (lf 6375989319)) (lf 139104933028053) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 1080963973643788342) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544570728486) (lf 9298239990318203011150) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12618104422856248672326) (lf 9076707888363561631756) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8523800671)) (node (node (lf 819742003801768070) (lf 9371864807339775852568) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 12819325103) (lf 1157540562485264398) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 891803990382395412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391773)) (node (node (lf 122608365592719) (lf 9298140884738121613342) (lf 122608365592719) (lf 122608365592719)) (node (lf 1035945575462789254) (lf 1157540564095877158) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892581) (lf 9076743930354720194596) (lf 1892581) (lf 1892581)) (lf 3539285)) (node (node (lf 1425580) (lf 9298140896832749518900) (lf 1425580) (lf 1425580)) (node (lf 5436465225) (lf 7305649318299359805448) (lf 5436465225) (lf 5436465225)) (lf 69826975031351) (lf 783705504496336912))))))
set_option maxRecDepth 524288 in
private def p27702 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xce4196815e9dcb0cb419286a505853b8e12f8b2a9d0317147404ee1867e01841d04aa187ae2e9a52ec6a10d3e29742ca8aa09dbf10b4357c0030eea1ee43574edd82e204f2363c7df0d8d3b6e72081bc9db3001c2b68339065a04f4039815e9d031a7434d865709ee1a92390c7211d020d9a76bc49507013b5601483809da703540054ed184ca0672767c69b0a9e15ea766c56507f13b2e1928565030104b6096800a9d93063c0ad4ead9d5a1572761c18f0a3e3b0a763c96f09f93b162de85849d87150c2bd4ec18826150c75e8eb50af60e9c25e835e8b731a8420f85b89d7f1a842dc4ebd8a32146c1af4ebb874e0fca75cc74506353ad62098eb50af525be21f84410b8a14024acc96f012602444ac496f92de023c4e54eb7833e07e275ac38f07e53ace1b7800a8c3f187c2c186229d631b0c3ce4eaf8d7a1f52394c55d0dfe1fb43c9420b8636082c3a287ed0e513ab63c987998fda1dea360c6c10f321572755c3a709f93aa66c084d51af52dce0fb802b07312b5e261863a8deb1f2c37a4ad595ae2b5419d4b7196e22dcc19d47378fae1cda753c5c10b093a960cf82e104d92c5658a8b1706753a8e1a285849d431d943b94e9f8df23a763c787e69d371c7436cc7cb0db11cf63f9873c8b3b1a5434c859c9d331dcc74bc7cb0fc53a5610980849d2716242c24e918aba11d43c887818fe61e023d5c7df0f553a3e72081b89d1b006c7394e8b866e0cb400b8e89802a085a743c57706720cdc03e80ca9c4b170c71247558f1e1d52742ce1f0e311ae635c87209d071c841b48e818d721d5a73fc3411bad1b5e3f086d69cfb125401481089cf70cf41ec8e049c6f38dc0de4e2b84fa38ac7114e798eaa1e3c38f4e778e621ac473ac6af000539ce008800a9cd30d047344e7181a6002a734c4731baf0da42168bd58ea21f843b847658f961d92352c69d0d361a9432d86570b7a17042e28bd48d471a8c0014bd5855e0c940da833305121a8434d8bd5178609f46eb4bd5855e39a4738827d17a939c61a0827d1c222cba734c2af1cd139be2cb89a48e2f1ae438b4e6d802a0f141af4e6b868210aa72ac05b1bd537b6199832d04dd21fe0018ded03391b863ef86e08d4b1a94264869d0d3621fc2c18659055e395435a8bbc9cc3016c0a3812a942b16a42d28a148d6b160c2bf869f0d3a0d0435a842d085611ac22385eb1cc239a61298e678e621ac4731c7a51cc5399613781b09cc70d042be4e618d3e1a6c13b827d0c3e2f5235ac5830afe1a7c34e87770d6a1ccc12882550bda2f2272fc27d1cbb11cc71e4e5b8036002a72cc3410b9a172c1288e3b0855395e3c787769cab2ef41a08e1b055e15b42b284fd09921a8434f869d0d3609447298e5515562ac42d285a313c62a0c0fd83a7137616645334e558682173c7284e4f9c9e15f2729c3410ba239462be842b1c9f1e94726c7b90ee9392e3a886a98d5239263d0857c910311a41ae487f8d4a21fc2de85c10caa22045de4e478452080a722c02906f9220644083410afa1e8435482030e36390e10c81bc9c8315f438d87e10f4122061a084c904fa2f5458986b10eea10ac2288b2e90ff1a94264869f0d3a1a6c32c82af0b0a21fc13b827d0c3a2f0c1a0888111071ac4589488186821a7c34e87310eea09442158255088e17bc5ea8e170b162dba43fc1b50d421a7c34e869b06660c9472082891c1a0d0443f8881110622142d285871c5a17345e04e418d3e1a6c30d849d08d638f45cc8e3f867a383271ec341085a094c71dc7770f1e1cca6fac21b03791a9626481b50d3a1a6c19983250b8a13cc32c82af0d4a38941448df51c75375e71c825310fe221439685a51bad38ee6e68e3b1c722ed271dce3b1c722d3a71dc0631bf60e9471c83d7174538e613e8e0d8afa38341294e31802a002a712c69f0d36386624b861a8d4b1714279869d0d36196470c856d0aee06d415786a51c4a0f347184e378e361aa439682529c6b036c5954e3181a638c2719c0d3088138c600b857f066e0ccc718800b06b600e40fb4e3186660cb41378017036138662bf869f0d3a3862717c14701c538b61268e2b837a38a66e7872c9c4f1aa438d81ba9c4b15fc34f869d06660cb40098213036609bc70cc4630bd51a962bf8333065a386413686a51791388e13e825296271e942be46a58d421a745898b5d04c2385c39587310d4a1ac438687a50afa21dc43c859703392c4e19f857d0f4a1ac43988e111c2e2c4a710c72b1c3f1f7c3864e1d9c2e386e706857c9c331a7c34e8333065a09ac2f64e1784c20942365c7df0d95385619f86ac9c2737443b24e1184c6383e2be82511c1b1e94705c7b90e6127962ff89e49c1317fc703c5fd1509380e0318e029c0b37ec1d24e038afa0f5c3d38e01874a37fe3c787689bfb009400546ad87461d9435686ab8d56000a6fdcddb0ec937e634f869b0926186a6fbc33f0af937d62b983390666034c014849506fe041400580430231378e6f1871a9be715f43d386b38d6a1acc0014df18042002a6f7c0031bdb1c343ef86a29bd7051c0384de98032002a6f3c3691bcb1d446f1c6a90d4f1a9c0014de18afa0da46efc7a11bbb1f843a84ddb8d5a37663d1857c9baf1aa438d81bc94ef29ec2d28a769bab12542224dd38b32166c5514dd18f961e8a6e7c7e10e35373619e833f1721) (q (ReplayFast.packedGroup 6 0x34435f898301e603d41188a9b0c3e17f45a78b870d4a3b945ed82b514791afe34d86a1002a02ec005873b1202144c2e4869f155a0a5c25986910d7e1aec36ec7d30c611afe34e869b0d422abc19680150176002c068856d0672056c4a582d70a2e1cec48085130b92034c0c480650d22159437f87eb02a619a408f863f09fe2a92289c69d0d361a84557869f155a15cc2b6833906660cb406980d104de11a40ad8a03151e24ac2e68b2a87bf2e145b581db159508b6547893f140502ee05d80210aee0ce419b801b019902ee00d8021005215dc7798ecd01761a6c35088db0d3e2ab439d890109660624032869d155e1a445408eb313c2024c1168af7017a0f7c1eb86dd15f61afc1e287971106144c2ae4eb3866e0c940e0822881771a6c35088db0012001439d8901031201944ce802f045e006c5078eff0d7a1b6c06080bb080602345408eb31de53bfe017869b0d3e1a8455682970966062477f4f01831204440608efd8dda1f5c36d4ef38d361a842bb83370672033446d8565080610245408883078a0fca39dcee91dfa1b0e350869b0d3a2abc34f8aad0d22039477980e901ce034c068898312962a6c118861f094e17f414682f5169e2f0c08f811d1cb228f43168ee50fba09fc361873a9dfb3bd40054efb8fe61ce277ac57306720ccc00681189de715b419c832d01a2056a394c72902a53bc63cd86f09ddb2e741eb8bae9ce3008c005415585ae0552737c33706663ada71acb730f21384e35f86dc96e71fcc3814a698c061cb43e4c7e10f91299615a8e0c94431a7c34e869b0b76186c30e85ed08d609dc12a8429143f38ec1274a1d8d3e1a6c24e861a93e30cdc1968087042d26f6350869d0d3627c44de8aae943316240d84a1180662b1a4dec599137927c6350869b13e1283e350869b120226745258035158d27c62ca859b1371279e1968325037e26b606882c3040524fe2e68e348bb7009c00541a9866e06a434d869d14d61a84532832d042e176a47fc02f158d220e0d4869b06662d9c1968b2504d6097c4f841a98d361a7453586a114ca176c10981a88f4b008406640398aee15cc19b833300722dca3cfc02b03ed1dd632c873185821a922edc597135910ae13e823083531a7c34d8a690d3a29ac3508a650b2e26b4215858903522f242e689f088571a6c34e8a6b112a1a7c534842b1792173433185cb17a2176c2e285c1177a2f3444187310eea093c2fe84288bb71a7434d8659055e383a215c69b0d3a29ac44a869f0bb617b42f58255088e10ac2318bbc8d631e7c2be442b8d3a1a6c2be87a50d621cc43ba825108560abc322865917a1176e34d86a114ca1a745358597135a15cc2b6833906660cb42ed89f11d16057c59281b106b624fc06b88ff009604622edc5db1de926962be8e130741264637f87ed0dd52596199832d04e924c600682168ebb18c41c587d90beb1efc3ae45ef8bea16042f7492b81b6036449548fb8026002a468c017002207e2118c6a10d3a1a6c5118a1f046239ba393c19504e908c634d86a1143e1a745118efd0d361a7c510893111f60a5c0c48ef3141e12bc3508a1f12ca08c403e88d104663c0477d423192ca1a6c34f8a210d3a288c4d285cd13ce24c447d82970d42287c7798a0f095e102c19b832d042e06540cf838b13221d8411881e10d861c9a4d2c69b0d3e288449888fb052e1a8450f8ef3141e12bc205869d14461a4431885950fb2284435f875d0716259634d893111f63bcc507802d00623bc446849319262259450c85730ada11a47748e8b1ce1259634d86a1143e1a747378a2292631a6c3508a1f0d3a288c34f8a211de6283c2ca8a110b2e26942e48a19095e0ccc19684630b0e3c2403283c500fa020c50e88d1126216f44b285ed052a3bb44c84f098d361a8450f8b250d3a288c2cb89a50ae615b419c833706660cb410b8ae302be24c40a38b491e1223ec08c8f0b81a23a32784c1950d361a8450f869f14423bcc50784af0d220a5c06b863113ce1f640cf86bf13221c94118803503c1286634d86a1143e1a7c5108ef30d3a288c50c85cb1e063a2c7374f0386ba161c5e44ef38d361a8450f869d14463bcc77e4ef58d3e1a74199832d0b0e17d41af801704d53bce34d86a1143e3c0c4c88ef3005a1a74511857306720ccc2cb8ef513493c1e014800a9e0b034400549658d3a1a6c51182d70a2e1a8450f840f0466062c34f8a210d220ce431887d30faa1aec35e86ff0db61e540a980bd0aba046c0b2808d1d962592781c69d0d36288c1a18a190d3e28842e583450d42287c779802d0b2e269419b833303f2067c2fa8bc89e031b6c35e8eff8dda043a779cef31dfe3c02779c69b0d3e28842b9833906660a5c7818ef29e032b1c34d869f14422864255869d1446172c34886310fb21afc39287d50d7a1b6c3508a1f0b2a28442cb89a5066e0cb47808efb042e0d140ca8bc903c217d40cf89909df7019403e88d103163bea781c295052e264402588fa9e0308c411989910092234277fc69b0d42287c34e8a2306863bf62ca8a109df7103c0604ef989b22eaa77bc7ed0fd53bd677888d1005e3bce08c88fa9de315dc19c833700fa033a771c5cd1dc62daa777c0831dcd3bb60cf826a943b2ebc5e8869b0ada159427d8bbd09a62872775c7df0f3d3ba62b983390666006c08c4ee78ada) (ReplayFast.packedGroup 6 0x5742c88b8282bb161c2c240b78ada0cb419c815d0d3a1a6c11681a905a2160c10180b70d7603945a884ab129e2524322893c81cb03944a4893d024e246235dc3391d96029c1c0837d01ea144e1a3800a895708b40d480b70d3615dc2b68339079a05a47658b4901cb03944b6811f147502de2b6832d0672057405a869d0d36220c1d680b685a308b40d4856d065a0ce40ae80b50d3a1a6c2bb8337064a080410182d10b0a16441148169079a220c05bc595016e253c5548123147d0b4619b832d0b12085a116c69d0d36082e2de86588353161c2b6856505aa13fa0cfcae31692051c592416987d60eba0aac0d30b7e3752096c39100a10396091811d130102ee19b832d042d02e65c1827d179902d6350869b0ada0ce419680bb016a057c4a540b796820ee456940b5825a02d435d86a10d3605540728e8d016e02e454783431495039634e869b0d422abc05a86bb0dfe0394199832d0d86240413585131405055634d86a101760cb419b80e5042e26e42bb833900ce082446d80cb019e3a340ff820101a2088c7728b52825b039405d8337065a220c10b89bc81df162c1ae40e5964a039400780bb15c6006c0a38f05169103b606882c281cb1a8434d80b50d7602dc5478577066e0ce405d80cf11b61bfc2b9833301ca046448080d7140603b41a1888300d226f455c819f005e2672076c69b0d420ce419985730232240406b8a030aee0cdc05d80cf11b6292c50780b9033e019c4dc40e58d361a842bb8337067202ec06788db0d3a2abc28b818702aa01a40d4834314961a6c3508577066e0ce405d80cf11b615cc1998119157a00c448040b78d361a843bd869d155e145c34f8aad0b9612ac22c86a10d3615cc19c833301b202da05cc69b0d4215dc19b83390176033c46d857306662ae401880b78232240205ac69d0d361a84557818701761a7c556857706720cdc37580b5140602dc48084b3052e043c086802d01b2033c54788db005e00c44ce8a4b0172067c4dc83430b36220a05cc337066607e205bc7d301761a6c34f86a1155a1a442bb8339066e02e454d84a701ca236c0678045133a0a545718b250c5e051c05b40e58d361a7c3508aad01722a6c076829501ca2672076c69b0d4202d450180b915361a6c35086910fa61a7c55684a70ae60ce4199832d023203b400782750b9218c2076cee906661a6c34f86a1155a129c348832d0016082c13785c90c59039619c83330ae60464774869b0d3e1a8455684a70f261a745578517030e1a440258041149610342ae85391306039400540b98d361a843a2869d155e0b5c0c3869f155a1a4407680e901e203bc4c18231051a0bd418d869b0d421c140c380bb0aee15cc19c83370666046405c88db019602345928ae3028e05a205cc6a10d3608bc4ce8041001502d63a287050dd61a7434d86a1155e0b5c0c380bb0d3e2ab4348857706720cdc148812d120208b42aa84a7153603b4078898304620bd418d816f011a032c46d80b90d421a6c18980b502de03b44c140b98d361a8434f8aad045a12bc52584a715361554375812d12020a443a287050d3a2abc16b818701761a4407680f1130608c417a831b02de08bc05c899d00962ae205bc7930e0a1a7434d86a1155e145c0c380bb0d3e2ab4348857706720cdc2fe823101d6260c29c855d02d6023405b80cb11b5082e34d869f0d42082c556422d8d361a7c3508aad05221a7455785cd0d221b72105c0e901ce2a6c2fe8230825b0a440c384b301ae043205dc69d0d361a84557869f155a019439d8901031212cc14b820b14061af400a869b0d4208b44c180bb0e7624040c4856d06720cb40ad811b025a0b440058a3d0fd204bc17886c5154a1c0c299816c85a31a7434d86a1155e1a7c556820b14061734168801501761a44096800b147a04bc552850b0c8a19a2289c1890a2e035c0aa422b8f7e1c92105c20b002a0ccc1968ded04d6162410981ae8417005434d86a1045a1afc05d873b0aee15b419c833706660cb4135826f032a16240f3819f1372082c11581d501fe03440ad80850446033216ac69f0d3a118c2df85ea845708b439d86bf01761a7c34e85730aca160c2c8858f0bd6118c24f810684171a7434d86a1155e0b5411689830d7e1a7c556873b12020a5c0c480650d2206fc4f082f90456082a13dc7d70dd908b605d822d01e638c2116c6bf0d361a8439d89010d3e09ec2c7861d0b76170c34e869b0d422abc34f8aad0ae615b4199832d04de11a4116427b846202ec34d869f0d422ab439d8901052e12cc0c480650d3a2abc2b6833906660cb4289800b002609ac501827b02b61af64a5851701ae05544c8810c84f71a7434d86a1155e0cb405d851300160ccc009826b14060b4439c800d0d3e2ab439d8901052e12cc0c486910aee0ce419b8171019a236c495810d15d62af4376827b01721af449fc747063524ae350869b0176144c005832d0666004c1358a030e76240406b894b00fe02043f5c9bd1105144e34d869f0d422ab428985fd01ea2a6a289c0d10a251ce6350869b06660cb4009826b16de2cbc12f8a028a271afc0da869b0d3e1a84556873b12020a5c259869d155e1a442b68339065a0c94289815b0b92252c316851705ae1f443e986c50d761ce43f5827f0cd20bb431f82c314791afe05d86a10d361a7c55680150016))) (q (q (ReplayFast.packedGroup 6 0x2f0c1eb84d31231273e4e78aa1176d273e5ed8bc516a22edc26a8e68938719ec326496d8b2a220a48cca77139d1f4e34e869b0fa628ba3f1c64d1bb61f8a0b5c69f0d3605ac2c98919004225b45cc83411386187c13b89e101a205c400589d9020127865cc8341174e299459e49c397320d04010846b0c3227840688171001603fc4e1813d099224aa4f0cb9906822e9c59e84d7125525b6010869f0d360cf44b680d102e2002c4f0861f020209dc4ec49e180420344005817108d6186407f803b01560f3c4e0403b9dea0ce42bb8337007527664e1813b055e38324e1cef51dcd25b648c869f0d3615b42b284ff12da09dc30f846b17a227041e783d7075e2eac5a084d70f11270619e8de093730f3c1d7496d865a0c94161820304320cf44b689d9138525b619683250586080c10c833d138124665ce869f0d3627844dc80d50aee159430c896d02e20fc448c49e18d3e1a6c19683250586080c10c84970c3e09dc5c189d9867a3b6a4e5c2b51691270e5328b38929f00844a746b59cb21ad24e0cedb17111c2e192833305122e9c5d1842b16ed05ae34f869b0aee159419b832d064a2c2c57b833d12b608a41fc8203055e0b0c0b58aff0e161e244dec46b1343252430f4789867a24aa385c4c909a60ebc57d45398d4226820b5c11b040617dc55985830d421a7c34d842501aa26f430c896d088a2bec09b83d70e4a1fcc29c816b0e161d3c3c48479094e2a144e885a514f91fce350869b0fe627324dec69f0d3626e624b861e934338dc50a823092b7256c585499d843238da4c8ca130bf629c24c3cb9d179a02e472e8bbc9307193474c842c930313d476c49738c82375a4b6c58309ea11124adc32506660a245798b09085719ec215494f81a205c4084494b81a205c40a1494984ee38323bdc7510ef524f619e8de69257393c2164919867215dc19b80210202002c0558ef5007700ec06749038eee10b2480cb83017238da47fce410375237e19c8573066603fc01d811891b73bb446ac67b0b5d1bfe34f869b0dfd1fce53a85a514dd1bfe37f87f30bf617e44e047f38d361a7c37f82310bfa276a3f5c02102e202ba3d9c7e10f651fa61998325051202e411847d59d0606f23e9ca970c862a623d2c7a90af91dee23583688edb006473947618d3a08c4505864114191d7e323864500711d763a28a7b0c8629e23acc57f002a0d6a3a2c69d0d36289c515864114511cee2bb85650b220fc22d4c5a90b4e02d239cc7a31bed1c96350869b12ea25cc2d2895a8e43297c52d859713511c161c186f38afa377c1b245e5939629142d28a4280af256446a405580ae001402a4389830e0364149811082b704441c4815b0de517662ec85e50b091c0e173815e8e0308fc06546ff938627944ec44238846091c06646f185d619d2376c4111d751bae20c851b0af51b7e21080ca8dbb1a7415285e10c71057e0c7815e8d8b157c2b183cc8d8712dc2a484130af51af601080a88c57157471a816e8c53008478245158b821962268c7210375102e07b81d4862f088c101403980722f2434e869b06660cb4592826f04c62822146c58d05190a4614a81e0851b170c6fc41a5878a021a0adc74f0ec1043e3cd86de817b08cc20780bc808b06240874039867200e4196856d008a057c0ad80151e0900e600d869b0d3a3ba448183390aee15cc19b81a5149e00e41cc89a1004a23fc06688de808b1a7434d83390aee0cdc0228ee912060a440d2828d149e033c01c88df11fe2682148c01b00890a3634d869d008a3ba44818005129e0ce42bb8573066e069452783990c5600940668086834b1a6c34e8ee912061a7c55882970b9202d434883390aee0cdc36180310f4a237a05dc00d0015011634d869d017628244a781870b921a7c55880b50d220b541488a4f081612bc5928bbd034a00b4361838b06220c5c1468295052e1d643af875b1446268448187f30f361f5c02287030fb61b6c46f80f101d618a40608a9f130e051c238816c834b1a7434d8bbd067215dc2b9856d0aca0cdc1998119158e240c01a80311342237c0fc8e6f019e06940458e31078a03445d784fd16921354554429185aa1a6c34e894f030e172434f8ab1016a1a4419c85770ae615b42b28333052204641cc8903016e0a5c2598065002a18ac53584070a2a2ef431887d30faa1fb43eb800b0eda1e5406883bd0aba2d241cd84d109fa2aa2315c2d50b0e1a7c34e869b0ada15941a183c5152a17ac06c85bd16422ccc58e84fb09a62aa2148c69d0d361a7c5588291052a0a5c4d0804b12050a4634e869b0d3e2ac41488903096600b40c385c90d2218c43ed879b0de2043a148c391005a0b540c385870b921a7434d869f156202d4348804711be08cc2078bbd173a0a445e6862b0b761f542f587d706861b6c535806901810a4634e869b0ae615942fb8473093e2a7a05dc69d0d36253c2e4869f156202d434883390ae60ccc12a82910176240c08c802d0d861af452746c3881612bc3ae46bd86720ccc2b9811900221a7434f85ef0686011c0258a1913e21faa05dc0d7164902de05d80b701a21af43f546bf892a040235ec69f0d3a0ccc196800b06a2005c13585ee8d7700441c8835a85ab161c16a44ab8f361c0205dc0b701760b4600b8f04845b0e4402941a98b76161205bc32d064a02dc16186a50b7a) (ReplayFast.packedGroup 6 0x1a6c2bb85651dca0fe44d681c513aa274c4d7c0e7038a373405c8e810d3e1a6c2c98b9d17a22ebc3208061074a1d8c3f087510e360da46fa899188d609dc30f46ff8ec2264437f85f706660c9414446ff8172125437f49918ec217dc073808d0aee15941998325135e0fe44eb8289132126be3b085f7040602e4073808d0aee1594199832505123b941fc8991038a26b627a83ae932326fc34f869b13aa17ec4e849718172160c46bc69d0d361fce27986568f9b1ee43e647e58f721f9235ac3390aee0cdc03a80ca8173039c04686b50b220c9419b8229017211ac2c683330fe5231619c8565064a03440c0473189f21a9205cc731079e039c04686b50b220c9419b822904060abc2c683dd175e2ef41d784c9017238f2074c0e9009d1cc6073808d0d6a164419283370452080c2c6869b118a2e0c5e6821b13aa19ec3988bd0918b039c0468591064a0cdc114858d06660dcc3f9cb83179a086c14486fe8d6b15cc2b286b50b1e127c073808d0b061a7434d83390ada1fcc32c8657058213f476589db0aca15dc073808d07f20eac46281fb144a26ba462c0e7011a07fc4d68e87118a25c404788d68fe71ad42c789db0d6a1fcc2b985650b1e127c2bb80e7011a0fe44c88a2587c22e724c8c69d0d36289453a8a730c862f424b9c99114e91fce35a858f13b61fca020c04103f11fce1968325058615cc2b286b50b1e127c2bb80e7011a0fe43f981cb039a07ec4d781c5075e04e409b81088fe70cb419282c30ae6159435a858f093e15dc073808d07f207fc3f981c507560ebc7438137135a2316049809511891ad634d869f0d6a25cc235861f04ee039c0468325066e08a410182af0ec238dc5c1497381ce023419283370452080c2c1869d0d3625cc32b82c109923b945bb8b7f13ae39fa4b9c0e7011a0c9419b82290aca15dc1fc869d0d361d845ce8bd1177a0cf41f089d512e6274a3b0c0e704362e0a35ac0e7011a0c9419b82290aca15dc1fc8333051215cc24f869f0d3a1a6c10182af0ec21c2c511898102d60f8410d86ff13aa27444e98bc30c821ad23b0c0e7011a0c9419b822904060b043b08ee513ad288e0468325066e08a42b2857707f215cc24f870b07c21fca501c4f90cad05ae5d3816b17b526064c08b8693cb003c72d49af8d421a745378a730b2e26ba4edcb9d179a11cc5de47618b061a7434d8657058213247728b770ec22e1a4ebc3e116ed27363208bd6935b1a8434d89cd13ae168c4ed498196ee11cc5bf47619cd22dfa39dc67b0cc600e20e2c3dd07c22e420b5c4731789039e2c1869d0d3605ac2c887610cb2195c16084c901ce2bdc577833d038a13cc7018afa838b1d8434d85830d3a1964073816b0b1e2c242c88af7067a195c26482af0afe1a7c57f8473085a1ddc3c7873304a209542f68aeb04c62c1a073c69b0b061a743b0865702d6164419c8577066e088c01181ff01ce002c0e284f30e762794056800f0426033a0e2c16b0046039c00580171359039e069800702d6088c0ff80230d36160c34e87610cae132432c82af0b2215fc34f83390aee0cdc199832d140609dc0e280f301ce02bc05483cf1302084c0d880cf04de014c2f58383088e094c399878f0eee288c7358b9894471cb43f0875114370cf41b249818aca1d8434d85830d3a1964160856d0cae13f40b58023044602bc1d381ff0b2215dc2b98337065a260410b83990eb128367108250940705ac1118023039e164434d85830d3a1d8432c82c10cae07fc2b2856d09fa15cc003857f067215dc19b89ad03ce084c1cc80cf015a0e9c1ad49ad82d61a6c2c1869d0ec219641608657044607fc2b2856d09fa15cc2bf869f06660cb413585ed08d215fc19b832d1cda085a4c0c16b044607fc0118337065a02a406182168ec305ac2c885770aca0cb41928b030446008c3b0820300160b0c4d681710fd602a44c083f0935b0cb4192816b1606088c10182c30ec2008c005858f0b2215cc2b2849f02e224c6080803b01511ea60d0893103f11d860b5832d064a088c4d6470d833a0d2e2be8eeb0e1905ae2c1869d0d3605ac32c865705821a941a587350e821ea43b084f31bee2dea3b0ce6716fd0d2e15785830afe1a7c34e8a0282d705ac2c685830ada15941998325141a0a244ad802500161d8424a8441088a0d2c1bd83eb129e14023b0c025001616341928333051215b42b2876107d60ebc27f88df82e2237a3b0c02500161634192833305121d844a7817106e6237e46f80aa8ec30cb419282c30ada159427d8bd10b1a0c9419982890ec2285650a8ef91689285626b84d3168128360b5858d12b62834069856d0aca284e06884fe941f15b42b2850101aa13ea506c16901a603442c6869b065a0c941618a0d17122ce45c38b7f056a19ec26b8a3a941b0cb419282c317a216341928333051228343b0c0b90d3a08c43b08643143528363af876104fa2d3c26c8bb494131a8434e80b51546190c51a416b8b0615fc34f869d0d3605ac32c82af05821a945bb833d1c36280e12882550bda2e141318b1689b7136c340878d0f361fe24f8c017035d1e8e331857d0c963a5c3d149e58aee159419b832d07e202b403a82168fab0cf43ea45e58d421a6c2f249e18d3a1a6c5398a750c8229b23e9c69d0d361f4c3af8a330c8228c24ecc7cb0f692466350869b176a)) (q (ReplayFast.packedGroup 6 0x7145e8869b0d3a15b427e865b055e15cc24f833d0347252411840758aee15941f880b906720cdc111802301ce02bc05681d101e601d40ff403d81720cdc19982230046039c05780ad03fe074407981a3001600f40fc44338aee15941f8833d0d3a1a6c2b98333064a2e1c5bd8b8907ae0a24118849f0b8a195c26484f70afa2ce43d380631c0108c6118869f0d3625ca215c5770aca0cb4192863f08561d1438581a78ebe0b0c101820104460fe41d783ab01a602e42bb8573066e0cb41e28e8b042e002c2c5801d0b0a0e6421980ee8083002c0e980ff034e01023a2c5650f5215dc1f8803b17061cc40e2874509920cf45d78b0300c23812398c0b90446008c07380af01e61cc23d4c03b0aee15941f88b830c7e0cb419282c30bca07143d487d388d627023d4c03b085615dc2b283f1170618fc1968325058617940e280d5055e0cf4013800b175e2f3458180610cf61ea426483a50ed3193474e87688f531a6c34f8a8500720ccc19684450b7e005c1368bc90b9a27d20e2c1c507ae2bea3afc0b90aee159419b833301aa26b41fc82230046039c38d81ff03a2002c07d81a10ebd1dd619e8dfa8ebf07e401e80a88e6302e419c8577066e088c01180ad03fa074403ac00b00ea00f4067442b93b61c2c21585730aca127c19e85770e621f4c10184c904460fe43af869b14ea0f8458147318ae6159424f863f067a15dc1968325055e0b0c38d83f9075e1324398875f8cf62f0c58483e11bad1cc619e869b14ea0f844c18afe8e3702e4111802301ce07444f381711262002a385c03b0e362e1a215c5730aca127c31f803b0aee15b41f884fb0856276c2bb856507e218fc196832513c21f4c0e283d705862bec2f2c2230fd510ae2b685650c7e13ec2b9849f13022dec1eb89e081d7009c08440e78446008c0ea403b8d3a1a6c01d85810856039c3ba8ba681cf03ac05c803b067a1a7c2c0869b0c3a09dc073861a81d7179407540e788d6039a2f2c42b1d022f42075c70b01d614e62f286a481d715cc2b2849f036a0c94199828908561d7c4a7853901d51c2e2b98565093e06d41928333051210ac398870b129e1d7c3c4c2c104051d7e0b58a2312b51cc635289ce885710ac5ce46a98afa1e9c706878f0ebe240a215c03b0b0202e434f869b0d5210aa38dc67b0fd11aa630e861b08d609dc19e80e78d52039c1b446a9867a392a311c67b0fc5039e2d48eda80772e743d480b90c4616142e081b51c4a039c2b68565066e0c9438d820304521aa41d784ff01a205c401d46a9840608641e786a88e371ea405c86230b0a3894073869f0d360abc77280d10e360ebc26481370076236c1f08aff1c1a1cc43c4471b8f5202e47128ee50b0a039c1e7871a8077008400580ab00761d7238dc0d10aee15941fc802102e2002c3ae803b01520864354c6a90e351d7607f86110201188e3ae87a90c462e9c35282c10a29188e3ae87a90c462f4428ac69d0d361452311c75d0f5202e471280e70d3e1a6c1578ee505822edc55086228ebb2e743d480b91c4a237c2b685650c7e13ec2bb83f10e8a07141eb8afb129615b42b2863f09f61a6c50a8b4114120ad42d18a3a8e8b1d143af875c91bf159405c8e250c7e15dc1f880e7065a0c9415782c301a224040e285a907ae2bec71b802104ee237c0054901855e236e34f869b0afa1e843f08751137a0da246cc66317911d7634e869b0eb91ea63d48e8117a210ae5e681b5064a0ccc144842a8e1706d41928333051215cc2b2849f066e1c2a3d4c5730aca127c0da833706660c9429c828901d61c2c10140eb836a1a94101821901d514e62b98565093e06d419b8333064a0a2477285390e17253c1144539836a3b9416082af0a721c2c1d784c9130d1c2e0da832506660a242b98565093e15dc4a78ecc8a7306d42b2870b064a0ccc144857707e21ea45ed827d0a711ea62b6856509f606d41928333051210ac48c477b89920eb23b0ce8b0015188e706857d04ee1e8431187e10ef51cc613b846b0c451c6e34f869b0ea21c6c1b4899103791c96160865a8dff174454e45e58d3a1a6c16087310cb50d966f28364838f09840cb40eb92022f42073c33d06822e6205cc0b90b221bfa05cc0e701d6070c0e380b9066e0ccc19681ff040625c406a87a90015039e05c80e7011a15dc2b28337064a0fe411482030bca07144eb89ad1dc91796073808d064a0cdc11482030aca15dc1fc80b90d3a1a6c5c18ee5135a086c4ea85e513a51ad64ba808f11b108c634f869b0d6a381c11846b58bf217fc50b45e5935e2e0a0e6c3390aee0cdc066800d019503ae05c80e7011a160c34e869b0aee159437f85910b1e0fe45ce8bcd144a289c0758219039607342f289ad0d6a2f4416086588d6b2e7433d876111b51796073808d06723b2c5a4805f127a11ac08440eb8dfe16442b2857701ce02341fc858f179a289451389d10d3607fc10185e514520b045e8867b132e2754013800b039e1ad446c808f14221c940758054945316444b8c0e7144a2e7419e85830d3a1a6c196832516920b0c02f865712e213247028bae944f034c05c476184621eec3aa876093a316442bb85730732272e00e8e728dff039c0468337064a08a437f4901939624023b0c33d0d3e1a6c70483688dff1bfc3b0858d17991d865c18761040602e4073808d0d3a) (ReplayFast.packedGroup 6 0x2ccc33d8b2e95af2f4433d8bcc95a738ec7354acb9c4e1c3a563c1e7003a074255ec29f0c752ae628c85009567005c1ad4ab184763afa557c02b03a92ab618581808097012c15381189553171427b80d508852a9605780ab154308e406743a187ae0e8254fc54f07e12a76369876a953719a477b8eb8953309dc0e9474184fa06ea39fc7410e7d2a5e27b80d5145d2a56194832f04dd2a3e170823506752a1632f86590a3a29b2540cadf15ba0cea53ec27d049d29ee1208ebe94f309540d84a2b84fa06ec0eb8a2b036129de239836691bf237c3ce4a7584d22862539c57f06f929c619081f894df197c32b82df0ced29b6172867694d70a7c31c47b587b21ed450d4a5f8b0e118c1af4a4f899211ac5174a4b9462110a522c4e109d615ea521c65d0cee0c7434747ab8f561ac251fc58706b528f670f89f49477118c519c4411463001c1af4a2f8b8a1112515c255049d1ce61d087650e7128a620d8ebe944f0e94512cea11cd5288e2288428944300440284a1f888e39aa50ec01107220d7250bc2970e6128561c6837c9413105c1f849f583b606624f0ce4b13ad276e208835a93af0f5c1b447098e120c6a4eac3b113a3111c1af49cf899210b24dec2af027526be130824e93430e0c223835c8f7f1efc2be499786b60d7c1c18991888e0d9c4c3cbd50851260e3598733049d260613481e5143125d6131824e8f73162c3dc4973883a03324b8c52b05d6057a4adc7770e5524c612a81aa923302cc037490387b224f2480c38306cd237e23583cf0701236e26a837d06fe0f3c23583a51d421e723f9c2e90ced1fb612f87de8fd3287c21447e181661aac366806e8fbf093c3ebce2103391f2e2de815c8f87162c1af47c18b16005c1af47a180521e823dfce5708511ee600b81b28f6b0e841c183b106b51eb62de8e928f530e4400f804e8f4f0ee41d047a180263c123cec4d508591e6e0148f048f2f37fc1d2479587b20da2258c24b0339056e258815a8f1f0d044c1478d868228821c4c4ad071108b6008822c825b004409646318d2e18c2317c6970c5d054e0c3815282a3061c0a846818d261a02316c6970c590d9e19e83668183062c060411183120442086c189021919a634a866887430cfc1d043a3867e0e8a1cfc33f073d0e9619f83a48e831e6c3c647098f361c22001c74100051cd63a087348df71d0437d46e98e821ba2369c7410da51be63c786f88dcf1e3c37346d18f1e1b423b7c7bf0edd1e163eb87848efb1f5c3be475b8fae1d6a3c5c7ed0f151e4e3dc87c28def1ee437b46e58f721b923c8c7cb0f591b363e586cc8d931f8436447778fbe1f022bec7a70af915763ce855c8eeb1e5c2ae475f8f2a15723a5c7930ab91d263c8855c86371d2c18d46b78e920c6a001c6b70005136e34a85310c82142c26d4429868210a2216c341085905b60c2816c817f062c05f4369867a0da20b7c18502dd1c0e03f87028ddb150c37647518d3e2b5a378c69d0de11c060c987008dbf064c36f41a5802a0692077c01701dd02f60c580bc8e9f00a476b474d817228723a3c0131d291d161508ea4819f064c06740c983260322066c1930199032e0c980ca82b3063c0ac45b78d4216da2dac6a10b6904660c881188cef1a7433b463d8d3e18f2347c69b0d1d18ee34f863a8c731a7c31c4181831a0602346c69b0d191a2e34d868a8d131a6c34446878d361a1a33ac69d0ce919ce34e86728ce31a74338466f8d3a19ba211c1930845077e0ef831b0e8e1c8e3eb87228e87198432e473186361574758874c8e371d0c18d470b86361d3c3a646a982e202aa30ec02507010ce619e847306710fee2be8dd10f690fd61fd856307e914560308e7a89a30cf42684433878a085a118c2b50c990716235892a807b0abc102820080772e7401d803d0d3e1a6c05c85c31c3101061118023015d00ee01e803b01721a7c34e869b0082170428a86570c3a186c15784c904ee11ac1438e3d16fd0106020823108d60712215c3e11bc107162b2857707f20cf40e283af099215f43d087a70fc21e3c3a8877706d20f842168afe838b0cf40e28de0846308c401e869f0d360a1c30f433989a6375a118c5650aee01041fc803d067a00ec19b832517122dfc1148af307c2080c157823108d6375c26484d3075e2dea118c69f0d3626820d3c3af026e02ba03ac0b90d3e1a6c30e82770d51010601e80b900ea0a1c073403d8d3a1a6c020803d034e17143f941a7807a0104215803b0aee15941968325034e2e2201ec04104620ebc264803d179a2ef458181a387c239a201ec04104620ebc2b98565093e10ac01d80b903460ce4398803d0caa161219cc04104620ebc264833d007626044958b7e8347068c5c44231817215942bb83f900ea039c13b822304060abc71f41a38446080c19683250e360b0a03ac03b17050106215833d007602e434e869b067215dc2b2832507e210cc03a8231038a2f442e285850cae196426484f7055e060438581a30872252401380b9066e0ccc020470b867a1c2a118c0b9065a0c942f287310586171401e858480eb00ec21584330d3a1a6c03a81c517a208c4160865b09921d12385cbb516120184385474593b60cf46eb8bbc846310ac01d843300ea071419e823117862ed45848b4f00c21354385c775074908c621585770aca0fc401d843300ea)))) (q (q (ReplayFast.packedGroup 6 0x196c2de82af120a0df41c080f701ea255402081d503a607ec57d8084920b15b406980d10aca13f45d7833f12aa252448249558ae615b4234869d16fe2e1459c8b1709aa114472c8a8a929b253405c80390b0a16f44a98baf067e1a7434d85730ada1594199832d01a213f4764846904de196c157895512ca2c847088bc092cb0ccc196826f175e1a7c26a8b0f169a114413189f892ab1a7c544894513fa17444aa494d975e00e405c869f0d3a15cc2b6856506660cb44a985850b7a034427e8ec908d209bc553894d1522281406e8b0f09aa2c824aac0dd1655254e01c8b88920b2eac05c8b9903a9237648289550246254a441c42f09f91f6616082008f3f0abc128478d80ba1dd619f8df28e9b27b42ca89f68e772eac005472180722e722faca0311050d36350869d069a26a44da859513650d3610286a10d3a374c1a6428d807617d41468bcd0e421cec5e4472185aa17d65d7863f00762eac05c856d0aca13ec5de84d30e422b5c50185f48e432c9434e8333065a1c845e4826f0cc6098c4ff45f5867e37643b28b131c9a17d41cf4721807202e434f869d0b761e3233ec0150f3517d61e78b6b070116a61c18a1a899b37bc4fa44af893a0a2221cc2530e5a373c6fa439d947204744a343878dae026a05ac0b514c10d36350869d0e4101d64d18599140100e62c58075066600e419b81f9072200ea074ce1f033501d62c58074816b1a7c34e8a670b2e26aa03ac039066e0ccc0f881f9003a0cb401d80b5042e004401c8075017215dc2b2879f06fe0fdc06180e91c6102d601c807500761e7c5cc81fe814713547354039873a00e42cc858b1bce0cfc5b38587169e2f2201cc075175e0d3401c80b50076160405c869f0d3a1a6c051834514a2299c1b5861b14b217e45e640a3869a00e41ce85a5016a00ec03a869f0d3a15dc2b283871506299c4cf89e3149a0fdc1a98b0b0146014450888dc870f0d342c5869d070e29041a9834f0b0e3c0c52389650b9e27aa1c3c39d156e0cfc1a680390b6202d401d83610d2212bc1c385f51bb22f143b28bd1073e19f42668774873b0d3405a803b06c2162c2c080b90d421a7c34e869b155629fc4cd8295073a17dc30d836b149212bc31787d90bea10e453185870b5110e62028386873b15dc03a85650d3a1a841a680b514fe0fdc01d858b0b0e01d4350869d066e0cb42d48a63073a01941dc821716ba08244db439d8d3a1a8421c8349073910e601280390b0202e434e869b06fe2b8c56b8e310872195a2d4c6a10d3a0d3c1cecdf715190d362c5803b016a161c1a6839c87bf018c1d2439d80ea160405c86a10d3a1a6c199832d16ce2f243318bd10cb20b0413686a504c22e0c4f9802b1bc90d362c380b500ea160434e869b0b2a2ebc5e4833f0cc62f4432b84c9176902d601d80b9079e379c1ee874d016a25b4581834516f502d63a685871bce16a41e7803b0b1602e4507802507020df41a2834d06920e444ca8aa30b021a8434e869b0cae02d41ce8a5d13ba088c1ef85cb150d02d605a86a114a6273452d49958d4226541ce8999154710e40054a0f9bce0f74581474d9bce16a41e7803b01721a8434e80390e9a168c585838106fa0d141a68a63073a2a8c5a0843980ea160434e869b0ada159421c8a0f09fa04e432c4df78d3a1a7c3508aab1792173c4b28a009bdb3abc3af4de780ea2eba4b6c5a312d90fee1fd88d49bcb2e640e84de18056074a6efcb131bb7382c1274bc58d361a742c0865709920cfc2d18bb59bf60e7a529c6a10d3e29842e58a5293bf0d0472849d384020eb415784c90c951d3601c86a10d3a277c4e9416b843207fa03acbb5177a05ac3a683410b0202e434d869f0c3611ac03a474d8e9a05aa501c0b50b2a00e23a6cbcd0cf6161c46c803882d705ac34d869d0b02195c5e8416b8e9a13245da85810d3a1a6c2b6856502d613fc32c82af14060d045de4a038f4a15f439a8e57140615f472b87a50e6a38341288bbd085a2f245e68e530bfe00e2501c69f0d3a094412a85ef088e39ac5de416b8e9a13245da80b914062f141a08b131c9a10b4235816b01a200a4005834d06fd24ae1a0892a8e9b16043a6803a9baf39046fa4a038b021a7434d8a028f1f19ec3c74dd1867a37ca6e6c0191da52f6e00e800a97af13d41d64bd5842e08025dbc3c507552ed65da849500752ed6069858108822eac1aa800a975700a401d4ba780560dfa46dc06311b52e8e1098013035d2e7605c8584973315dc2b2822307ed2e4600e8b908bf717ec7064b91801e079c0294b53801e2d4a3cfc0b9066e0ccc1be801f0f3d2e2605c8b878b8a16125bdc02506f92dde00a83cc96d711ac21647ab8f561682468c33706662342096c01f02592d4e0f381ae96a309940cd4b4f86963b445924ad395a609425a2ce85037129e60eb8a7896832c2c0054b3d803e02ea4c3c98706d12cce1c0846b139f273c1d748d78b8a235a549c0390ba22a4a597c381086e0eba58ec5770ada159419b83af09fe18a40b8803f01552c2e19b8325004a00ac1144ae78cf62b9a584c21b03712c1e02f86b295ff007c1bf4afb8092033201fc03f019d2bde77b874a80e704ec03980a895e70ec422387c08f1b17ac223878c95df134c21649df8b46277a48cc0591231184630884950b8d1f8602c87e095d72f0c33d8bc495bf) (q (ReplayFast.packedGroup 6 0x149c5004a11861a0c0c1014a0f898612fc07746a5860a1a92503c30d12c9281632d8a038cbe16f433b49c7802e162c4e34a01866e266433a43098a9e0c2434547c38f860eaa4ffc541016a12dc25a80ee93fb07342a480ef096a02d23e1c0170b161f0c1d68ab3097a150c28c8413016927ee1d589f9875e0df41c088f38a8223ca4f9c41d019d15362a68aac9377004c1098ba3135226ec0d949ef8cc6175a4f5c4d3144d279e57b866893c7134c73549dd800a271e10081ff035e06cc4d982d9138d26ee16c89ba939b0b040a049c9840207fc4e3c2ff137708dc03a49b78a52057a4dac52502bd26ce0d982a1035d26c600781ed035d1b4e2cf86d30f6126ae00781ed036126a6109801317460a840d945b3805616ca4cfc00f03ce267a4d1c5210169267e0d782e10361266e015838093330b7c100499585b208024c2c57f03a525b620883f68dab026c01b86c70da925962a7868e83d300740f481ce92ab1644557404b898a012a4a9c5430a9211124a6c4f3145d252610182db03fd246e2a7868c920b0ae409d82e70401180e33d860291e712dc12d43a587ba0e9246cc2bb0401235e16e81311d9123461e1838f01691c962c8802b0e4923160ff82fd05361baa392c1d10536080c17e86ff8dfe080a07dc3f5005615441fa83f70b22104c07d837e8e43085410046ff83fe1bae11e82db00e91b0e0e786a585fa080a350c20d03fd1a6e011869a8d3f064c0c8801d001e079c026469d8326063434dc22301510cb62c6832c8d23076c0dc8655947a1c62308c3dd1dc117f620a8ab08b6716441be441f883e16d22d8c4b50af7152405a457389b20e922b6c33f1c0915961738ec88ab7033c29cc23903fd11c625c863a889b155c2ac855b0c860bcc54d444981a6125c2e1844085530aa431e434d8a960c2430b868a8677080c0ff82db047e085a19bc2e90ce90aae26382ab02310cce26384bb0c3d0cb6014849d0701041e479898d01b2246a081c1030012041a192c4f307590b560ff82ff040109ce28d8521088509c60458087047e033201cc039151d09b601c8a4484b700e437541cd80721b0a07bc0391d8102e601c8ec2816f00e475a40b5807215ea03ac039067500ee139832704e100e605a807511ae2ef405c803900ea161401d85c1179900ee01d8075017200e42c285bd179100ee07b82af04da1134224869d00ea1a6c32d84c90076080c585821904020d040e680b90072161434f86910aca0cdc1928b131c92382c72687b3085a02dc2358471030208a41c082d5079e0b1c12d8e530b9e16b42d789850b6216cc17981850e610b5603a85bd01721a7c34d824f04ee17fc2fe81d30e8a281a136c69d00ea1a6c07b82af0cb6071626489de81ef0d0403a80b9007202d42c285bd11ae15cc2b681c50caa0ebc23480f70d3e1a6c5898e0d1c1617fc2fe8a9304a103de2b9856d016a01d446b80b9007216142de8469007600a41a0853901ee0dac7068e1104ee2c5c0e988d106b903de1a080f71625071634e80750d36196c264803b04062c2c1a080b904da07141c0426d8d3a01d434d865b0992080c10c83cf068239242be8e0d0f66395c2d785ff0859073603a80b50d3a1a6c27c872481ef1a7c34e8e0b1c9a094421485cf0dfd03b626489b8816f00ec05a80b907d60094599407f855e080a03ac0b500761c8405c856d0aca01d41f58025075e0eac1be8b2f09fe18a40b88b1d00ee02aa03ac07500760cdc1968325045207fc10182c301a203da03ac03b017200ac03a81d503a201fc4f3800a80ff01d474581fe80eb1c8403f85c30b7600ec01580ed00162f4405c869f0d3a15cc2b68333065a3a2c00b826d11a211a40e9861106fe0d1c5e4866300ea02dc53385cf069902de350869f0d3a02dc2e78aab0b3226ea03ac6a10d3a01d44f740b78d421a744d88599151901fe01d802b016a1c84076800b044602e4196832500fe080416180b70b8e12545eb834706fd02de01d802b01da002c0e6801517a202dc57382d515d60d045e8867b16de082456f825f0e19073601d802b01da067e00b800a80ff002c0e68337065a01fc00b821680ff01fc46c40ed865a0c9407686a5084a15b42b28a130d4a02d4100819f044623145e8869d075a3bbc09f8b4909ae1d861ce897e833f1a94212856d0aca284c196832501da1c8405a83ad0d4a1d8421285c70446231401d802b17a208047438eef027e236405b86430c82067c49a48d9834a02d23b0c7210b761d8446c8bd08f8b082438647618e4216ec352876101a210945e8869d0ada1594196832505862d3427f84d7056a28e23b0c7210b761a94199832d04de1d841318b248ec315cc2b6842508d21a744fd845116491cee08f893a8d4b034c5de45fb80b21aca2fac9c7139219044e245778bae39ac72b87c4851b075c0d840f780521d8205ac0b5051a2f4205ac0f70aee254c05a45778aee15b45bb40b581ee005405a434d8d3e1a7452b8a551dc627b205ac0f71d161a942fa8039017216141008655069a17ec350869f016917ee10082c1175e17ec26a8b488bf72ebc19f80390172161410085c1055e17ec5e146a5975e0ee457140f78e7603dc2bb856d079a00e405c857301a616142de846906bd03de01d8bab175e00e405c869d0d3615dc2b68565066e0cb44a680d301a213f43528ec90b0a) (ReplayFast.packedGroup 6 0x177c4948941058e0a3c06d84ad156a1d8448f827f128608cc49f827b0e6e0444133802d032a07e23b0c02f045e2a3c08842b18ade0cac0c780bd128e19dc0c6891105e218bc2bc8335128a3afc4a187610562063c0c988c1046612cc14b86970b92159c0c183230e161f744774761831e02f44a3856f06561a565018674817b06340c7891105e218bc1658761128a0a5c4728695031e064c46081830af20cd475f894304661c2c18d810f1de2198405e865a8abb170432e40bd831e0cd42bc8ebf12861fc43ee81931182103c25982970d2a20bc0c6891103be060c47886690aba172c2e681650f4a02f408686e91c5d23c625985670646199c477ca670bee1a3a472c1df179d1d8633081df0ec2222632d8bce8ec319842ba856706620c8c3b0868b0c7216f432e4761831a064430386050205077e2b383230c7e1a340ef44798ebe1e1423c473b831a063c4b4811f12711c6e0c6818f0322239408f88ee8e1302f40a3810c8c8f047428b897e8c5f06340c7819111e2047447545f58d2e0a5c2598ded0c5d09fe2bc83351d7d077e2b7832b0c7e19d40c6818f01ca191c39d8579066a3afc51a85a503be17d20b7cb7302dd077e2b7832b0c7e19d4323873b0af20cd475f8a350326234c11985a50cf606344b3818f126a28e416b853f05f6064447e869303060c8c3848229036a077c4c981bf14160a2c38d8efb04fd077e119802f0526077a384c19311a615e419a8ebf146a08cc0c7893505ae064447e818d12ce22240c1808d04461c243d286b9037a2e02384c28b0e1205ba323c18d031e191c32187608e7706340c786410e7625aa553c193031e0cac19a8aa7042d2e761e28015176e0eb452b80f706b51da62398a228ae7018c15a84d90ae619ec3b44b9994ba02d2076c0ed1cd52e5618682290b1e1a3a5c8c235042d2e2628f8ec88acb147c2b24b85898204625c1c22303a12dfe04189b696f708fc0674b6f80be000a5b5c46508ce02d2599c06116652d9e1bf841307012d76170826a969f0eb420883ae969b00441ac4b498a360f325a0ce750dca382c0718b398246094257fc39115fd2cce19f83dd1c092cbe0038edc9657146c077841913fd2c96112821f00e92c861e283a8963b097c58bc19d15cf00f41284adf871e0d722d8c4110b8a09cc2e28a2f0b62110a555c00d1bd12a6e17485230a4e0d7c3e08e888b530c7415f8a11140904e600a8628814b02942b785671536109427e84fb031e06341608ade814b2a6c21285750ade132458b83cf074e029409c8447155639ac3b88ddd08d2161c2d4835a9557132454d8b1715ce029209ccb17014a0f3c54d84c915562c5c1d387c10326063c0d280a506c215d42bc835907322c74566801b02712c761988193031a0cd400c8ae30d3607c257dc20903312b9e1e78aaa95ab067474281bc959f06340c88005000e0402555c18d032200140038afb1cfd0b462358e7e814b02945558b1d15ce00ac56682d1014a2aac58e8acf1556029458e8ad515362b34573802b031a063c0c884c904be04e4003813b055e09443998e5715f610b209cc32b066a002c09c8bd495ab0cc4195833506462b5402c8af0963b064c0c6869a814b029458b83a714ae0cd4191822915562c72567cacf00b22ba2052caab16ea2c5c0c9818d031e2b9c56c805b1676029456c805b01a22cea052c13b055e1af40c68191043202945458e36963b080c5668139095f0cc40c68323032200a407f84af02012b36566805900be2b42566cacd00b62bb258bcaa30326063c5808059034a2b82587c1bd04a62c2e10c807e960709543cf4afb88d6040257bc0ff020600a424f4aeb831a064401380d1050e03fa573cad900b22bd256fc0d102752abe13b81029547064c0c68aa295372a6c5578bbb09ea2d1a558cab117292abe5578ade95c7064c0c8801100992b7e02d8ae095b7064c0c68ad7804a0fac0554ab78706013a558c4f516752abe54d8aab8326063c0d24a9b9536064c0c6818f15562ea457c805900be2b6c59f874701aa2d6c09d82af002a064c0c78085040a2c6c12f87d78fae0942555ca9b031a063c031806115da2bf406a813b055e018402e8acd0326063c3a38af100022ba412f8e0e9537159c0c9818d0af22a6c1f88aa3804202aa54dca9b06620cac19a8323004a2a8c02e8aab0d7e2a02555c193031e2a9e00a80869537064c0c680210156159c2bc83f11546064c0c680ab079e0ec42648a9a95472ea435fc18d0322034c35f4a9b80022ed2549c6630f552a460868a8f84f624fa546c49705112a2e13b80fe95130a740e94a8785420a640e948838a32150444140bf82e2252c068813b0a3e057a022c2970966011477e80be9507023c17c816e94ff0a6c11b81bf03ed299e14b862c94c7135c7354a61878a1d6252ec4bd096a0dfa52dc55f0ad60fda52cc3e707de16e405a838f06fd295e1f583aa8b730dac4fe8ab30a4203ba11dc23b0bfa16e42d94a558b1e3a9a363c6c7006d0a16013828503a9294e21080cc94a3150c1fc49858b1606c236fc01d001e1b7c151829d130a06c2526c21304011b7e02686df1721292633886770abe1474347865e948f0c3c2a98180948b147433a4a418402080c108820d144f088403a49bb842626ea20ac4150b69284e508868c835316240d449bb83fe080416a89ba9403))) (q (q (ReplayFast.packedGroup 6 0x2a6a189c2210d850c465bd855a85f31c944aa42f3843a1a82177c587147507d60118b8283e707d419781f285db034c6ea42d3861a1a3a116c01f045905be013816e859f0b9c5bf42cb80521afa163c59113350ac62c88ba68553149c19b42978b162aca149c5250e050a4629586f0851f132423584448517074c0ea81e503c6289a13fc417019509ee17485230ce9099e130825f193908ce2b5857108260d6c1ac858708d108be2318441000e0d72115c3e104361f520f0c5050abe140a0efc45113bd060e4ec871c82df163c14381d482cf15fc1df835b02cb104c1d5414d845e00bc14986b7045607820a4c58f0b09048e32e865b0b822592090cad101662afa088c4b3142d043e0598aec81cb142c32284dc81af013455f40bd856e1cf437e40678cf6198c45a4045831a063c09f8b47031a06442b38323008a019c34786130c2a040a033c1df065615bc5028bce808b077c195856f008a19dc444856f065619dc2ae4045817a063c0338045024e064c0c68123117209fc489840f04661a640c888e103be060c2e480d7122e142c16586690fde1b0425684a90966243448789150bc6044448380e5051e113206bc56f065619d405e818f00ce0114093818d024609fc4898a05031e06342b7832b0cea16f40c988b9081e0644470856703060c8c34785f70b0a17642ee890d122a141c2fa40bd80ce0114093818f031a048c2b3832b0ade0c8c2978531121e0394347868d0c2e183c30989090b0a197433b85e70496241a022c067031a063c022890b024220dc6f94045808a15bc1958695008a077c4444045831e019c08f8579066a011475f8936808b019c08f818f008a24840c988bd0a661c6c2b3832b0ade0c8c347868d01ae17dc2e0873b0966043c285893b0cee172453387d116e62a0a022c04500ce14cc08f871b0ace063c195856f066a0c8c347868d0bee170406b873b0966043c285893b0cee172405e8a67172a1f44046816e821f019c38d84b3052e064c0c7811f117a103c34c853303060cac2b786c10fb618b42e4810d8cee197206bc18d03220bbc0888102817b063c195856f0a16141c49d89330bb219da022c193031e019c08f88bd0e36063418982fb02c60be417a80e5124224b413f82ef126e1cec2078045005e173448e406780ce15e419a80d70322019c47e80bd146e12cc14b8267031e24d40c988d3031a259c1988183066a08cc207810f021a0b3c1698149029a27a44d38f01005a00bc75b8992821f064447e819311a606344b3816305f20bd402289c5141600b40178a7f13250436087840f04661cc418d814b1de20432087c23302ce059418d810f1de21c2205ec26700ce064447e818f0326234c0c6896703be15d413d80bd05260a2c1478993141627a413f82ef146a0394207853f0552064447e818f126a06344b381830b92178c2f08a2d073a144425689e684cf019c2bc83350d32035e75f8a34817b019c148827b017a064447e818f126a064c469818d12ce077c2ba833103060c6c75c8ef11dee099c4c9802f071228b406b863c84cf019c148827b017a077c1334291831a259c0c782fb05ea03941778a0a84f7063c0338935031a259c195856f059e0b5c4f4867f0739099e0c888fd031e24d40c689670aea060c18d8eb91de23bdc15480d7145a12b406c810c81af17242ef839d0a2e19a205ec19311a608cc13f8a3480cf077c0c9818d0306063c31780bd023a0b2446380670aaa15642ab84ad095212cc4bb897912fa035c08880e504ce09ec3858233056109ee2ba818d05260a3c4a889610bc60aa2133c575066206343fd87f10d0217dc31c85c90bbe17a2088c5670646181434740d7831a063c17682f312c60bbc0724067831a02f408e8193118e0b2431783310306063c195826712a200bc117829304f6039413f897b0d32103c16382ed12c60bbc4be80671e02030406b86db12c23abc3918631052217243934067852608bc017818d031e0cac19a806500ce051c46e8111042e1bbc0ca822b05210b1e149822f005e0c6c3b0810f0e6d09ee31782930326063408e88c7045e00bc16481830af20cd434982f30ec20c6c0a3810f0182103c13d4267831a02f408e8193118e18bc0ef8183031e0cac2b782c704ce0c441458297051e258c4be896104fe25ec20782ef01ca181c2fb860d12f214dc34087f90d82191c33fc5e10ced181e0c6818f023a0bbc0728193118e103c164857503061b74535864712fe196c2e48bd90cd21fbc33f86c085df159c19186070d1d099e05e811d031a063c13382ef05da0bcc4ae896301ca17362e6855d8ace0c8c2ae45cd837e159c198832b0ade0cd419186750cee07c434786150f591576347855d0d19099e05e811d032606344638579066a099c119827a84cf02f408e82c7031a0b240ef857503061c2c3f8826712c217344be82a90b92178432385e98cd225fa2e6c0bd023a063413389610c5e060c16382c904fe25ec385877f0fe20cac2b785cd0cee17242f489770a22036422c45cd817a0b2408e81df031a063c323897f0cd217342cb85c912c21d1446e4737828e0302163c18d0d320ac613f897a84cf063405e811d0af20cd4133869904f73afc4bd4267817a18bc06b82c903062a4205ec62f0662064c0c68183031e0cac2b783351222230417880bd128e19dc2e482b10bc2) (ReplayFast.packedGroup 6 0x1354512866896071e0423e4acb91721de2288c3230ade0cac1618510940f163400480d1140d142e131850a958f12241bd48fd8012001c47e46b78d6e247239fcab90f490ade39f82b6896312c40de4ab98e6a1c5c004864693772ecc4dd8c7e956b03446764ab383662c0c1004a9b81a234e23e6cb130f9a180a54cc0d11a812a462b58563083213fc1d44a0b893a282a547c0d11a9d27be34f89ee950f018402e8c269507034469d450795b60fac2838a5694ff084c0d94a678d72155213dc5f104f617b252cc2bd03f927be4cf8ac703ce2d4c0e981b1046a0c145438074851b098c4f741bb851a06ea528ca87007128ee181868e947326ec10987108d3b1a7411182f8942f09f44a344718be617ac1528470940f281c0b78a17065a15445564a378cc209542f94a358b1a3a9a516c0d31a19289e1318d6c942f0cb450380a702dd282e5238624940f0a1c24e8a030b99281615782529407074c025810293f30b64137499d8426267452649e984c6377a4f3c3ef07ce02d24ecc4f90759157650384f90ab9273e02d8c2a938b1c7c0dd49a78afe00244cd496b8afe0024591896a8e471c8c27784e50e4d26760ff82af13391c8e1d787230759266e1f58adb13f526561d783ab074e16cc47982c69327121c1bf497784121f824b5cc9b14ae0fac4fc466980c619a2379c4511cd518f614f863c876b034c1da86f30b1635f2489c0d312ed1e6626a89de8de71bcc3cc88d389aa018c444c3d70ad91e662c583b5067a222406888ef03be1e642698d3a9113161c2c5874b81a234da379c6f3076a1d2c19e858b0b0e33d46bb86311af61e6613184510b022c4c0ef89151c211d2e2c5846d81a234c222cc45109b90f560698d0287a3034c69043b59112244c379833d12d6161c68d88d309aa018c2be856d1c2a277c72b83d107aa0ed43ce846d08b21e643a5496b81a625aa4bfc5871b7925e6069897892fb0344672474b96522c9c3a5497b80c637424a1c76b07411e7e3cf8a4c8de7034c37947c58d721cd458746f38b161bcc4a187c512f6374402d897692f7162c62d497981a235424bbc0d11a6525ce02f8c4c92d7161c691496981a630f2490c6b31241259e2c38dc692cb1b34038491780b61acc48b496384321af24b0c059194125763708e2e92b70824768427f848609fa318c4d70c61250e3e2894292a3016c6e849478e3e1ccc58747d180be1f424a1c58b0b0e360c3798943067a33dc228826301a234d402d87d0928b01646e849438b16317249dc58b1b0524e60688c50926f034461940b1870602c23e2c7c5067a161c41b87f10de60cf4359805b0ff2310249ac05b0d651f162c389130de60cf40688ceb186609843e240998dae0262379c58b078a1bca499c73304a124c627983ae925b2b2c48e45578aae1e92490c261122d1b7e13086de923f13e41d7491d84be066a058c0b100a1245e38a8733162d24563c982af0e8713243a185d692270cf43f84911867a2c1a487c1bd04321e22485c7330e2a2c72484c73503ae24c412849038b0e349a47ec0c3009923c62648ad291df034467048e5899238f246ec33d11b3017c6f948d381a233aa468cb6f118f1d5c3bc85f4918b034469a410b82160382460c0d119d122f634e857f0446039c0fa88c5062d22e638b8735162d1c16111816e8de7161c37987051112034c6e34889867a1fe613087f88e0b0eb41d583cf000e35f421a833d0e0a0d6241bc33d0af91fee11181fe8de70eac1e7833d0de60eb4264838313be001c22383588c8b1c5c32247f9962614cc35847f18d622c4c70f8e0b16391fbe13180e0826b00241d3813501551f7611983f88fb70ad470e47d180062d043bc8e6a8f7f08cc1d684ef07f118b6359862c8f6b157c2b583f08f23135c4ef477f89aa0f5c73f4761976e0f141198a510759021604280890a523b223a2c20f04011cf62a18ab88e7711ac1634737892a0dfa398c1db17d11c9e1e080b507c60eaa392c3af0756150428d84fe8e470fa41e0471d810a25cc0454711831e064c042470b8f26175a384c7770d611c0e2b583f88dfb0b844ca46f18cc6192a377c19d0b421e4438846df849e1f7c39682051b9e390c0ff46dd9c7610a228bc75706cd0f061e085168d8716042bf86c28db70b7476446738ca219ca361c48114ba1102339c2df0ce51b0611b81f88af70ebc5a7857a85cf021c17380888d7f0f5c2b946b79bb61c4a350c51d0cdd1a5638b87350c8d1a3613086468cff256c2eb466989aa0e8a32dc7150e66191e0cd81d71532093a322c735163918e63d2871703b627d42f08e8e8c630ad43d1462f89ca0eb2316c7150335183e28c85210759181e30287790f39181603180028beb0da41e789ce8bd3003472d45e783b627d40dc85e1840a05aa2d8c4f3064a16c41d745dd8a3202d22ecc4d500c61ab2074c1db01d21caa2e6c49d0b7300a41bf455d8582197a2adc7170e6a2c7464c455989a6277a2abc6b91c1a155658581bc8a67387c7058b168a63085446c4517878e02d2288c4ff0089142e15a84d715a5141e47983ae8a0b13cc19283c714dd062603087b48223062408845038b16296226ec3410f7d05360c5814c896701844814073800a01ca0adc18902b512b60f386de889b162c2dc439d871a2342119c411046508be2df822e87130cf400143378b0e)) (q (ReplayFast.packedGroup 6 0x183408785110f5a09ac5ab825f01ae111c2c385f0881706340c7802115ea2c3c052805f131104962ba8567066206341918191093e0a240138100824300c45dd818d032200a425780ff020209dc2358120821f06340c7810e824316440c6818f1c6a043e09d813d055e239206bc18d032203fc080827708d61fa2018cb23177606340c8803101a2035c12f826316d22e7c3d08029095e2b9407f81010d3e09dc2358ac9021e10a43bc873504a60abc022811f89920294595410f8326063c0c880db01ba22dc00b80b30c522c1206bc0d1177606340c7819100d22e7c01480ff020209dc235824f0e66395c21684c9027901a6068818d031e114409d813d055e23c2018c32b066209bc2b7857508d22eec2b38193032200c459d8b4b0052098c22888cf11ee01a459a810f09fa011415782510e661cac72b8e1f0852066c23581d7005e2b3c06b410f8326063c0c88adb15da19540d2812080d3064c467818f124e15e42b781910e8e2b4403489ed0caa0f3455f8adb021d00c65dd8193031e00c412f826316d22e7c08f81470e8e2b9208fc26304be2da42b7857508d2064c0c6818f066a0c8c08f88bf121a049426a8bb115b61d1c5828ae5011e02cc4918ac90d3e08a2092c18f0682250473580a50d5d047e195833104de15bc2ba84690ace064c0c6818f066a064406d88b711c2005c3e080ef0b16261470c81b3023e23ac27e83a715b6239c0488b04823f16440c8818f031a238401481270e36109c0fd88e90816002a018c32b066209bc2b7857508d20d040c9818d031e0cd40c88ad308a22e7c32a8ac9023e238c45d8907005e00c408389251c3207e43e088ed024e049458348ed8ace063c2b78929014a13f41d3873b1655047e2b38193031a063c2b7819101b2051c4768ae5023e069427e88f895a706340c7892712be047c08e8ad29c7b161c71dc5911d8938d62c38ec50a23159c288471181a22d0c003871089a3064c0c8801109a2013228bc0030a2d2b760688b430012001c1da8a550e23064c0c68b7d1c6a2bf455180a9079e08644df86a7014a016c0228add03f61c4271ac21b00be0f844df86a69c4f0b2c24b8ba0956f2c6c1318bb0955f2ccc57a44d18662064c19a819103ae07dc55b84d092b30f844ac8b8c937f06340c88ddd1b9e0da40de846b155d262609e8b3a92af0d6c1c18364919326fc464809112ad23d6198832b000e3992466c193032223d4466802f131125661eb83dd15e9232e19e833f171910ce19583350865230e1d885d98682176204ac5670af20ddc1fc4057832606344ac80571196025446140578326063402b4e258ace064c0c6857900460fc40554e21855e011270dc23d03ed38661c881f6847f148423441eb941e18ea02ac58b002e07ac11f80549c1f13040814e09802e261437581b283ab074c11b81d488c319c452284610ce9381e12180ce860f0c1c0824e05803603fa51fca3f08d12e0e7028d431706367a702ce051b5a13646a24e0589aa134c6a64e038b7e17ca700c58b035d01e603c870080f7107403d8529079907f610981fc9bf708340f581ae938b17ec4e246e38d9a1b8a11fc23f035d37e6292846885c70b8c0af446188c235026fbc3410d65142e228850a8f6f235433d87b69bdf0a1c01381d2968b076c5a2819a96732ce47354d319bda34ec69984d31a6137b675484d909ae35ca1fac3f501f61544556895497332e641fc4de5804e03fa4c2c017130933ae3078cea8f6f19343f287b683c337940f04de79d7a13fa6f2c4ff0a360eaa6edc229046a08026eac023039d374e2928ec89a8316fc2214d37810e105c05082709a4716fc231844099db160c1d68443088a1484675c4b50af5327628c84b50a8202d231bcc9d06b9131e31b84c7020a0404183828899cb2d3c76783ae99c323cc1e181cd075d32761af88f3088530ce2a180b493470d741ad84b513452f661e2835a97ab08d41854bd180b22c3a5e7c25515a52f362a883f88abb157448f41a98b1a06a25e4cc9700b230e25e2c58d1b0918c61a086308a07009428146dd803a1b72548c41315212f0e19f87a497670cf43594605867e1812595c3411dbd0d9619e836480e7001c03949ef803a27ba282c5c50a0912b619784ac8f532cac3e0422f8b0e08ba32ac0110f510bbe2df82ee8b9b16342e6430b82860c2c11441b783b62ecc12982af0406080410c82050caa06da5e0c4c902852ef618b8cc89473004c51c48bd804622f234ec02b0d392ece0ed872d0e56373c70f81b70bc227d230ec3eb0c39266e012899a96a703446a34a378ea61d5c7058a2b8d7228aa0ddc4730375267e70f8277146e0662468c47311a11f16239827d0f8a231a36ec99f0d3e079c5a9820d176506ee36e84290ee21de46e7873514fa095412581ba8dbb11cc36e8e22976b03446974621896a18825d9c31300e92ebe0688ce294d329a41294bab88e610a2565c26115952e9e239878e972b111c2dd864b9c161f943258250946f075c0e7464b946e192a0a4c5bb02911dfe239877e86730f5c19c4b8389ae36922aec55d0f11192633d864887bf13541ef4b7f848603325b9c54b0d0d237e26a87790ed6237c1ef45558aaa388a5a0c30f0d1d299e13e8e3914ce1e92594c73314f92c9e0688d2c962f09f46fa4b0f9bc637d2585c0d11aa92c1e3598932944b) (ReplayFast.packedGroup 6 0xc8c0c880271bca0404005827708d6005c00a808f012a1ccc06b804505860eb42e2810f86a2110a06bc33d014a1aca04ac24f04a60abc02284f3012a097c59882b516190256198832b066a0c8c5b882b51669023e19e8e25159a000c35987570e66093c047809504be1e545ad40958f2a2c6a047cae904be2bc2034c03101a615d4198818d031e0cac09e84f500ae01a42df84630b0e1124135863b0be101a6018818d031e034c09e84f500ae029409d82af05960cc40c98323032201a40028acf01fe11ac24b82890d36023c4ac893c811f0cf45828e1d15e101a619a8031031a063c069813d09ea015c198800b004e006c0f782cb0c522c045c08335064608a42b3857907e62564562821b1199015e0c9818f0af215bc14b87470799013604d8e9b037100c6018806900ae2efc19e85750662064c0c6818f065615bc19a8323032211a458f804d011e2d0c3a38a8100b61acc1c487330eae25d413b810301de11ac480408f80ae01a45df8b1f04c600c419e818d031e034409d813d055e0294583404d80ae01a45df8b1f04c60cac198826f0ade15d42348031009a02545be818d0322023c00d80d701a2040407f846b04ee134206bc0690062013404a8b7d0ade015c2ba846906560cc41378b1f177e098c047801b16c22d0c06b81d715c5035e0c9818d16a21c3c38a8dcf12221aba047cb61011e2b0a04acaeb012a1442047c331031e0cd40c881b503b607bc083406980ae00c419e8575066206340c7832b0ade0cd4191810f01ae0024013801b023e11a41378069055e011409d80a50b16023c58a8abb16220984074c1db0c59023e19a833103de11441318ad3131a2cdc55f81db166901a608f80d700360084013810f00ae00c42ba833103260634195856f08d209bc074845104c601a456988cf04a2257c59b8aed0e5a024404789be81d30cc4195833506462c5455d858b162209840748e16823f035c00d805700620d8408f41219cee385a034c26300d1047e002856f0aea15e41cc888081af043c02b857506620cac2b780d701a211a41378b2308a2098c5698b4681af00c4026818d032203fc06b85110202185c13b846b0eba015c19e856f023e029453740d7831a064406b411f96561acc2648733140a0112087c057178d02560c68191050e37941da8a54809b00c41b0811f009a0d842b38193031a15e434d83f8809b00c41b0811f004e064c0c8818d0aea159c24f8103024a15bc02b846901a20ed413b8acf0af2025402282af04a60ebc399872b0e6a395c70f835d07321a7c02681d7037e07fc102810f02422f4c5a58bb108e61e72090c1c716221da45b6410f97862ea204ac03106c206440c685750ace127c081812501a20ed413b811f00ae15bc26484fd075602541578203040206fc47a8432812b064c0c781a506620cac19a832304a61ccc37c8e57012a2d0c5408e61163d02562168e6b08e62f4c2288b2c80af00c41b085750ace06340c8805701a2048402b80d1031a063c09d82c1031a063c02b80d1021e04f4264813b055e006c0108aeb0062159c2b784fb0b0e0cc419a81f70aea0d842bc8399000a16ec1918585012a08a41d581ff177610cc1ae8985088e2f3a087c0570b7603440c6819101fe040430c815c81af03fc080846b04ee043a02bc0310a220dc40c8818d00ae040c235840b01fe10a42c38ec50c12163c00385bd0326035c026804f03ae0d9c306875716fa1ae458486af8372258c57e460d8b0e0d9c4cb87530686382c72685f1085a09542648e2104a1035e2c3800706c215d42bc80d7073226441ae44298b0e001c1c1835d01ae111c21487711bba1de419e800313ae261c05289b91759102e0c8818d00ae040c235858700620d8419e85750af20014010801b07320d742238bbb08521de45a38b6f1601015e1b8858700620d842ba85670af20cd419182870c1a008400d8e3504520fe41cc80571776102c5804057866a0c8c11480568c1b0dc4143827700620cf41988193031e0cd40c8860d002201340f8800b0e221d1c5c08b4715c2251c02d8df68c1b0dc42c385110b7a00c41b08575032606342bc83990c1a2a8c35e8219079e0a1c13b83610ace15e41f885850c322b3c1ad83a7008a0abc129872d137e2e02306c371050e0cd42ba803106c215e41cc8567064608a41fc8057160200c45dd857906c2159c1fc833506460dc414382290b0e14443e5840b86620a1c19a81f70aea0d842bc83990c322b3c1ae844708160d8c56288cd04362e021b8c03106c215d42b38193031a064424f811f0206009c71a81cb01520dc45dd44af88e6102e1f0898686e30cf45e58b47160211cc46884b3175904860928af680af015c580411f8aea159c198818d0646064424f82890205035e19e8adc806300c406b80d10a222e6c08f858d0f95047e5cd8bbb01ae03440188331031a0c8c0c8811f0512040c5918341023e161c2358009000e0cc40c9818d066a0c8c0c886551c6a0dc41b9835d015607dc223822908521de439a812100fe0942090c25504be286459a8b6f15e1047e71e851081af00c45dd818d031e064409080d7020603fc702846b000a008457a840b023e04f2205c3410aea15e459d8b6f0ef20e6421484470b0e0d7206bc121163200c45dd834106620634195819104ee04942dd828716ea102c080846b0c32))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc19085169247152435b49118b1627ba310c4bf0c41243600480070f96059c2ee8901120f126c1f4837a920317741a184ef07590486223812091f3170c221844109be120c05a48f789ea0f141df83c308b602d409e85118aa226b209ec143027a0b744db429f853e182c3a841cb89b238520e4c1c90396144247ac5911bc123ce2d481228feb1e143fa48f18b660ac4208844c81f303e40a14293955213dc3ec82c105260502384c20103fe0af415c870891db13e44e648eb892a23aa384c21d00e9175638485d486e30dc422248eb8b021114014837091d313cc22148e7878a0eb21f9c54300120014376835906be104c2c083f311cb110426f81cc910b08e45294867803e1aec1c88a728d1308e4065430d843619ec4338885061a1a22471c54307ed238616182ff03fd23462c385bf1495233e031805b1875233613e892c9197117c45f88c906d60eb43da48c986b20d5c0038581088522fe21e843f0b0228c227ec2fd09f922ee16d88b7857e01d2315c2e9133114f62a38180830b061420180910a7a18aa441cb2f0c5122062908419016901f620e807c8fd30b6417f80748dd7005c015859103a237844c28e010a230c1437541ab841a14440d547c388b602d2091c91f09f20b0409147ad9cda1a7c59047a987561e9e07b83ac8f430f14205479d867a392c53b479580b625823b8c17b02e21da6053820312920b0a316c6ad169e125401483eb07d210fc307862c8e73104c05a44ab86b60ec439c408f83b6023a183c30703010c6e12f82611a4d054618d84ab02a11d762a1851908b6185c05a80f713b51d1e2c184408e7b040408484c105a51cde010817102010cae010832a8e5700a439b4727876a1612187c553061e1c14347452b84fa38b2175c52b05d63b22391c54906b6104435b471b88821cf422247118b7e118c01846ff89a615b2018c031088102b600480ac8c6f06e473c8368806300c431b46eb8062294235bc03113451ad60188cea8d5f00c4672457b806215ea356c03119d91a7e0188c9c8d1700c4704463b80623382316c0311731186601889948c2f00c44f3460d80621c8a2d8c0310b610f0601883c08c1300c439345dd80622daa145c031051515e60188b9c8a0700c42814575806229022b7c0311649159e01888f28a7300c43d4444d8062113228bc0310dfd144601889c889fb00c437544d1806227fa21cc03113b910ce01889fc885b00c44e3439d80620e72214c03113f50be601882f8881700c43e14039806200e2136c03104d9096e018825a839b00c40e640f7806203da05bc031016d02d601880b480eb00c403a4371806215fc1c0854316ce110436185dc86cf0efc1d54335806200941bd8c9d075d0bde34982f7127d01f603e8b7a82ef05dc552433181961c0429c432b82e2253c191c10105a70a7408c42738062034c0088391092a0dec1bf857f0b0607dc1ae82ed04e6104422d8c328597161c0a441f78afe0db41ad41c78b1627c20dfc5c50879066e1018b910401064e1bc8ea30755064650f8358821f001c087418f868237ca0c6c4d30d5904ee19f83dd134904962648b3282430e0c077411f867e0174359410780ba1e9a034c05b00d103f60ed819a81af00141ae408f867a378c0dc408d8f3a1dcc3b2805787ba0f7a022ce610dea1aaa018c05700620b2c069818d0322035c0138de5050e09dc0c6818f01fa011459d89bd04ee011459d808d174210942b38193031a15e4191808f09922ac427b83f3174a1a2c4ac867b0d6a1eda022c05f008a067c0834045811a0abc15a8045174a13242798aaf1719041e08d8193031e094c39986f90d66232c09d81a5163213247308ad881fb064c0c6869b15e9035e08f802100620b2c02b8b75020e035c07e8af516ea159c0c9818d0af20cd4191822907f2086c46440fd80ae00c4165811f00422bd45ba810701a61094198832301fa0a244a685c3174a111455882b50871047e01880d3066206341918191023e040206bc0310596232c02b8b8d16ea041c57a80610d661c7c06b410780ae00c40c6819104ee09f4713810281af015c01882cb15ea37d45ba40a587f20eba02bc03101a60cc40c683230322015c00d8e050022040424b8bdb0511025612f86b680af00c402b82cb0aea15e41cc408f831a063c09e4069867a145a02bc33d0062034c0c6832b06460644034808f024a025406b810301fe381401080a5008a0abc16180570b8a110c2318107037e2cfc5ad8bb100be04820dfc46b0965041e5768af115f22c140318120814b1324052888301de0d741ac85870762385419a833103de0cac135818f03222de458d8b5b15822adc0ed810681af0254034808f024a00c40698331031a063c2bc832303220a2424b85c3088a040426480a50042006c06b8271076238545d640d78af20cd42b7832304520f3414b8aa703fd0256034808f024a00c4069818d032206fc24b85c3020611146918101003609dc0e3858b012a035c39941c786560cc413780a504ee0cf419a81f7036239dc04a41bf80d2023c01880d30662063419181910512040c07f8021031e064c0d28acd08d62c040aec3e1127904ee0c78193034a159c195856f066a0c8c02282c3042e17140ff82d30886118c53741258062034c198818d064606440028acf023f2a3407f408f80620b2c069818d0656) (q (ReplayFast.packedGroup 6 0x24ec46280d31afa114413183451aea269c04a8cb4868b0a9c2c380371276162c13180d31afa114401d88c5001215fc10e841f09aa289446d85770b2a0d244fb431b88a2025210ec2a7006e161c2c583b5176a35b40698d690c620d042288e63144e35c47088e4d0f260abc10e42a78b1600dc67b4197871e12041bf409586821f42046c3c506b1015e1538a88806f015c046831b086200dc04a83b51a1d02561e883411242018c02f896b1a3100de18d843104c2161c2c583b50afe002401d85230de614ac1bf8aff07060d141a481f30e26076c04a891d131a262c0cb8845131e09f438a845308aa1b24490847b126a00dc031878708121dbc1de471381a63052295c31b0a461bcc24e871304fa1fb4130852a8e27034c6e4452b840a07fc10c8201055e14aa379c3b501a6369a291c31b14a2288c2358431063609841da8ab70de62aec48e895b0992076c2918da111ce31c2291c57f00120dfc57f8345075a304a218c31b04c2161c2c583b50afe00245a988c112f2114401d8431144611ac1bf8aff069207cc4c680d103b62fe2218cacb0637161c18d80d11aa50c6e1da85871b5e0c6c6de89a719b6017c069818f12cd0c6e1da85871b5e15fc0048d2701a6097c4b388b911bd0bae1e1862e843b16043a18e6a811b015c3f8408b867e01846f940578b0e0c6c068808b076a343c004857f01160bac45e843107220e3c17c8885043a015c1c0846b117a346464d83d1011a230202bc8bd0afe00241b583f500ae093c13b8a0280af1ccc6ff8d1919360f4402b88c0843b0be410e82190b1615fc0048007154e0eb41e784e50aca27fc0fc8a0703a609dc127872d0f6634ac46a8d28886315fc004800706b20df41588a5d086228fc3078a5a85d7034c04583b505d634341a0873e85d70d142bf8009000e0df4158892705d5022e2bf8009000e2b4406980d1140e249c045834506fa0ac4175c54909122b4a045c57f0b0e002420f858b00760bac566857f04be2ae43e387790012107c045819d0a46387c56c859510e61ac2045c587000e0814104808b19161d3464145238b0e162c2c0857f0012001c0ce862b0fbe1c4c33b82771c16148c0e981d504a20d64157839114920c7c0fc4ad984be2b6a175c25f0b0e162c01d82eb159a2b6456dc8790e7d2b662c5858700761654439873e959b097c5664ad3816a0f0c45e8a5a883f107c20a837c95a3034c12f83b50e7e2b3e1a08da6959b21dc39f474d88a2288c2eb846b05620d141a4874c8fe334143f8834101a6365a564c9910759283612f8a0d12392b163f482009587016473a473f8afe1cfa0cbc72d0e1e094401e81969583086417c434b8696247255fc0630ee92aee26a86f28db71b6c2b580cc956f1c4c70587150dce1144558cb3901c5181630288de955f149c32e4aa980c21aca553c57f00120df42bf800907020ebc2b383aa93ff0cbc19382170e532384100431989be02d218ac18706320c5439448818a8622044ff851b074e25ba552c2030a6215ba075c28701d519fe331867e954700ac2c8801115fe0e44493892306f9249e1198a148c5b034c316442b867a10aa0e5c063039523de108892683570cbc0d5432b81a20caa19ac3eb066905de2b181768c0f0cfc30344d180221342345c0d511ed14fe2c5868a85f714fc17d4293800e0a4a468c46311a124460088910920f00a448348e98b8a23a239bc0d10e6d09ce00f8272951b00545ec4a81801e37ea27ec29b09f9194616f86509253146c49448eb81a623aa440c4bd110119ce28e86728aa7154c5a04a47884201245bf49638012001c05780ab12c6291c5504a73897202d2529c4210191258e0048963154929461a08e4e94970efc18849f5841227d20c6c341077201740c642ad80760ab23c5c41107f2121e24380b4855b07cc15647838f161e0a523c41d06b5291622384dc944f289c12f82611a21289e5138cf2948309b4517474996061d220c0c547060204dc0c04a3b8a9628ea518c4ef075d2866508868e93bb2fc44ee8cf6940b146c2a080b493ff146c2a18eaa89cb150c27283e3016919fe33f8250933326644fec4ed016913461cb80ef0982013a219c40b077e0f0c2688433075d27ee0148b6693e3135459949ef89e60ea24f6c009000e248c1bf441b883629ea4f3c5c308890746015859103a1145626985148e23161c38849dd83b634124edc103020a03440c046518ca2291217dc2fb0d01273671785d70dd21f1a4e4c3e7004a0e341bd49c7877e02d2480cbb717b239b42098900937f00142a18547015d26e61558104934b0d043584941865a170c4a0844901a623ac3ae82ec9347118c6a0436787c60d9a1b8c58106e126662228443132f12344cac45f0169264e02d804493230f0c1df83e9073a16344c980b48acb021c2b28088931310641e6425b8b1216fc23187c101de17ac261825a92eb15fc2c185f092c7104c21080aa92c30f941d5410f8b0e118c2df8357021e0d720afc88312960b740af495f83ae26124acc0211c6107262c1858103a606c40e881c9035d0a161138284845709f4115494780c22eca1d2c0610749026602c80b301321a9a4a0c007000a24fe2c68493088a1466220838116ce150c28c8a5d01691e0601381ce861f0c3c52344778e921e0423b49298a86104405a4927841a284403a4925846e) (ReplayFast.packedGroup 6 0x1a7c1d783cc82b70b7c33a414d829a09943c3815b03862d2436286c90886160c2c0837d000a1ada0e1c26502b600541ae857f1c89056e335814d84ca03bc1d8818509260f141e182e3091a0ebc27a8319029a12e414a835d02b2161c0e1815a852b0b8c13283af063212e43c3854111f2053421b84f5078a0f0c24680ef07620614249835302b2056c15484710385056e19e815b1ad60824638415b867a215c420885910a6217c407881d07fe0a5401a80d902b50b8e1e1826501de11ec3b784bb030a124c1a085b3090e08b45b98dcb182a35f46e48d970cf6076c426426584ca0b8c2a4874d09121dba171c33f05c6099613283c3092a1ed2132c549048b121405a41c3867a08146d98d0f1b5e35ac3318264830b172c12281c30a920614242874c830b09140e18549030a1eb42e586c1096e073418c88ca8f5b12d44ca46c1852e0d5c5a681f3030a070c2a485cb048a123445e83f8830b070c2e582450926104c20882970f5a23240c28b4d09ea27fc36085168f5b070c20885cb048a10bc1d641c38926172c12287ed096e12d41d781c3176e13d43c380ef07560d4c00589ff0a2e08dc0e081f08a2f145c0ff89490642085a0e1c2450b961fb42b884b7096a0ebc21b84f501de124c3d987ad002216140f981c313fe29c428b47ed8b961fb41df847a8fe322d42d1889e8fdb0eac2e547df8b2a2172246c481091a1d343ef848d09021d341f1836b132e0c6446447df86ce0c641d4437580d200540058375176d1f4615a8a0c848b1dbc24985cb0912127424d874d16e609143e8867b066d1f461a08dc8866f0d046e54245848a225419b88b08ce301a47184245848a16da19bc5990b2a218c45a823d05d219c419b86748a47035429147438b4620ea2e7c6630b9d1bbe6e086631b79173e059880a84cb099437745cb8d921254335449389261d0a2bdc0370015082e1c6835d06ae00141054493892a1ce2175c38d003e28745a6857f0417104450a408d8e72082c175808d0b8a123424984f314de28ec521408d85d61ce41b3857b0e720bac28385cf06ce082c25b84b50f0e15dc2e580150119172e06483411b8e334c6418c150166172a2bbc01f1ce5141e52b85070aed173e39c82eb0b9e0d9c2da88ad0fa202d42a4854b113a168c45947d189121ce2243c499090d173e1b384b90af702d42a0857a8b9720142e785cb100229b440547b386be159c1ae479d9bd634321cac39501691ce61a0833d0e72369a3c3c007006e0d7239cc0d30b6219ae19e833f1b4118ae19e833f1a86342c6368159028e206a309c74d08be27bc39c835a8a7318ac33b42a5910e22342e5888a8417161c2de85850416184c2a58a1884d7034c2d8420b84161d0c2de858708c60054069803084171d0c2de87870a72195c3a184630b0e16f43c385390bd617cc152854104b6082c16c826a8a73118c335866d021e14e40cdc65103351e465c88202821f23444c4810e8f0f1d0c279863b91a218ec08747738b0e005448047438e861dbe19e8ace8e87122424d87430d921d361e189c68e871b24272c3ab09ca0eb239fc3ab075a0f8c18c472d8cf62032389cead08ad1bce68c81471a9d1b2619f82e3868236d20b2c16506ad036e45280db01b221ec17188348473051c40f403f8c521fac0558239007d1ab652b851b02d115de01483eb120e0efc2bb837a8bcf13744d0879c8aef122405a45558b8a02d41368491088914ae17684950b063b52291c4f50d5912be1678200863313a418c447b940a0eba22aca2914f60ca404241e383c6079403a4453896a383a227c35d047e0d6a218c5630abe0f3433a84ef0cbd107e01b8581083e0fc410f88e50885107e01b858112a5087e30784bd016900e610f822500722b12204c05f184d0f46031806118450ef619f8aa886c701841ec8364861300dc0078bda85eb11ac4a742cd869a0c241c042b3804a3b4a150c0371679087638a871f0bcd061600a83c906b1053625d8a048253008405740ed85421fa206fc2e91721025629a8363094a11da036cbb707ca0ed2034c0370af1011601b800702ce011454683c5176e0ed43d34045800e08744628095006e037c1c180ed088e0d7c1d88cf71ad62d9462e805b028e112c227834100d20d9473a86a3084e1bdc3658045025201b4159818481db02546b580df070608744628c5d00b60e241b2877901d9037e10e88c5012a00dc003835b06ba0ec422383bd196a35ac02f834119ee12bc5b28c5d1b0a2b0c0a3893507c2163c37286a70d46037c071871f1abe1b5c3658df51612086c04d809d00e20bd4166814c877b001c01b835d18ba33dc462805b012a35ac10e8447000e059c1a083891cea1de43728e6b1c5e132413183af1b060fb42ee43b5806e39b45468bb70693183c25e834587da02d2153c27d0aa908c622e84830879025604a821d81a635f204ac8c5012a111c01b8e6d18ba016c0c74095806e02545e28344812b0a9c10e8255012a360c01b80071c7624046af8c5d19ee38bc3738b28843b02546c1821d1b0e00dc003890118ba38ec6af87cb0b7a17dc67b890d028e25d456f85f304fa2af44b8892e843b135c33d8a630ee63a5c1184095843a02521a2cd851d4e0a9e3c88d86843b098c67b4095812a114467b4095868200dc2bc8c5d0d62257467b40378b16161c01b82a7043a))) (q (q (ReplayFast.packedGroup 6 0x58e28d8521087d01c601080d3016a116c4b787eb02e201c4055415b81a600840be80ab00e204a20a7c0d30042144a098c0d3004204c4289814c8263008424a849101a606142498067067e0cf42b58419083a2884606809f13461aa4280409f867a0cfc2498da5030a368c33786631016223c019884a80ef00446e64071883a027c005807700222a82037c02506f5019e033829500de01c41a1812780520dea06dc45b063103660b4854712c637f206bc2a90cea0b943dc407180de0a5403380d7072203642b0852d077e0d042da83c5075e01c42a2854709de28041888ad701b60d3c09385f70b1a064c2dd813119b2198c66a4131829e04c40ad880282631a4c1a0833d0316058c44d8897081e143c2518e90824f0d04093813082c702443a1414f900e22640488838824f053c093889a829f053c0adc5a31011053e0488127107504c666c867b19ad049e1a08dc90b4622642ff85f910fa2af444e40db8682228441f880d0122334a06bc37906f615fc06b40d98e9a0e741bc837b0afe001456f407189d20e741bc87870e8d01be1e183bf078a019c14a83b1067a01bc4d6893100e205641d78a0109d20c6422d8131055e08040b1825901b2284c41a80db116a2294262812701de053c43d40d9867a0964000867901b220cc3218d4d18ee056c3698dea81b30cf412c822d040e190c37e826f11460a8c06c881684b3345415a8ce2840f0cf411686431146037443c413188b624c44d6833d0262216440e885110c2238437e884f024e161c701413188b60ebc2748931135a058c09882db05860c8418082fd042e03bc2628102826304c441241638b0e096c2df85f3029f27fc5ae4131910e223419e812710e21bf401d826f141e0a8c152881501b23442093c0dd0ba23442086c2e50ce901c61028067052a01bc49889ad077e0f1419e83af085a080450084c906320abc250845b11c20b1416e86fd00e230e463b8c5704be21d443c882101b2198c4098c73098a08ba038c341067a081c1048d711a5e2d5467981471cc220cc41588210dea1be4331866508ae096439787e70efa094c17b864c80df0f141a0833d18de12d40868341067a049c0988d0d09e21d3425084f9078a31bc1df8067052a0ec400084010f5e1ec4368873500e201bc50983c5067a0d04637814f021a049c278874d094213e45008dad172e2e4c1df8067052a058c14f836b08060d0419e853b0ebe19ec3c28475114e106c42d429f85c6218a0b1c4a106820cf45cb8b9302c622d43318da90bba0b7a0b1c341067a168c44f866302c60a7a200c341067a36b45cb8b93000216842cf86630cca36a42ee8a1305be056c14f87330da201bc20785a31132225c29b8712826304c425742df8682229445588a108ae14d42008eac853f190c12880dd0b46225a0adc8290b4620d2093c341067a04341e28c6f172e2e4c1e18067052a0ec40008d45024e36b4277874d094234340ac81471bd620a441686d10a6a1ebc2d0859f0802056c28786671056058e2328da882b70d0419e8476824f0d0419e8d45099231bc1d88001024e1b3c3ce4127856a0d0419e86f71cc23432086c3af00cf0f1424383ed0aa2153c2b0852d0abe04341d3829506820cf414f813d02b2019c6378cc31a1a35140a3881b106a20b40b181270c7e056c2fb847b0bfe2af4411415b86820cf423f4127828e206c4178127104a20d41a0833d1b5a19ec0ad84da80cf0a541d3810d090e157c1e2829f0aa204f40ac83ed0a9e1584208833d08aa25344f3843f0cde111c1a8800b00ce159c00d80c905be2fdc6a68c4b0b9e352216fc33d05be31cc63b85df84c60ad433f4067867a345468980671a210b7e2b3814709b620d4343882c853f0f1424383ed0aa2153c2b0852d0abe04341d3829506820cf40698cc301a20d0419e8d0d18de00dc6a28159028e206c41a882d105e058c09388250caa18fc32b82df0c9e19dc2c2829f08ff11fc3fa8680853f20b441a8037000e11ec2ff85df10460a7c1ae4657828e20b441a865709b617042de868788f617fc53588228cab0d0419e8d45028e20d46d6867b1402136e0a3833f0682206c41a882f1066058c26d4567867a33246148ca5198e051c331883288ab118c2df843c848f28a41238454896b0814104842d1ad1121e14a83a7021a1d3419e83411b4e116c13fc0d3087d08b663b81471a9904361d3862d0219036e06d8818821b0fa414a810d073a0ac2086c3e90e9a15a4086863f07d60fa420883c5073a08b406484bb01de119433785cd0c7e0d04343827f190630546e480b30e5909fe1a08cd500ce335a116c5770f0e1304116827f0ca904361f583e9074e0a541e2839d0e9a0ac4243810d096a03bc2bb84bb879e00041a08cd31906365c60a8d7d043612de059804d83b6013225ac10d06a23c1a181c7b9136627e2086c295074e0fa41ce874d090e0f0c004878713220dfc2328583066e29bc347831d06060432243c45b090b1e1c21f447b905a20d42fc8830886f086c715436b90ae106c44d434f8fe222ba171c41b11610a561df83c3029a07342b383ae84cb0f1406a813c838705342b381c3078607341d741c38cd612540a6836b0ace0ebc36440538036014a0a6c14d0a4212d405a849b029a148425a80b5067e0d0419e81c3078a12446cf41c3829a14841a783511246) (ReplayFast.packedGroup 6 0x1ffc6698c150166320a017c079011a0d0403f8163030a0dd41a680f1108621bc4088181005e00d43ff8a5310d5060633d8c1680f316341438079030204b414a803306ea01fc03384bb075500ce03c8181052a04b403f8067034a00cc18283ab045212ec1078088834b01fc002801509760e02019c07902c61ffc0c08843025a0d0403f8c15006600bc4358811071e0b4a0c0c067030a090203cc06700f2061414d8a470486051c14b81ee80f3056400f807906ce032203cc159176e007c2118005011a019c1f18d3700f20a4411641598ce2049c3448701038e0cea093c3e31429043e24e8108811b019c1d58029021e023403f80670f82051c33884bb05620e3c272410f80ce276404683ab07c60fa410f810f155a00a4033814702b61cf2087c067075a0eac30789d900fe043c0938005003e34dc46b8202824f01fc03389d90c1e19c4087c1630682320c6a881590472348203fc067034a295c1928067075a01fc0878127034a019c27483ab0e7e070c22e86730401043e0938067034a0eb439f820308ba19ca03fc12700ce06945eb8163021e01fc43483ad129210d40c082c30d4a39f2087c1a5021e17f411683e90387019c0d28bd7155a08d41f181270e7e081c10f82b104521a94229412780ce0eac033812709d206941f1831917ae295c0e1827e854b0ca4114427f890216e42c18e32838712041b6836f098a070c2c2843b04eb0c1c080426d802a15920d2c06707560eb426f81a50b0e118c17781cd06ad069603383ab082a0692116c06704da08b42cb859b112108b603388930b3222ba0d2c06708160692105c2b504a1069603383ad09be0cf401d82da82c709fc033816314be0acc152822d041608641d583ad129207fc5eb84df05be036c6e982c5082e069413a82a885bf0d641af8413083d0b16033827f02c6297c152822d067a289a0b1c163058a08b413f82b3054a082c033833d02960b6e51382a882c70acc13f80670b0e118c0b18356858b0054152821903fe09d61708275065e085a154c06705510ace116866a855321cc43b85950a7221e2152c22d0e720cfc116833d04fe019c00b8a5f052a368c3e0845f052e082c6d2866f0cc622bc2d385a5113e22d42098a9e853f0f941a2429580ce102a13fc22d0edd09b603388610fbe215212dc2970f82244425e839884b30ed4718422d841608b410c81d100ce0cfc12c825b012609b413f829706ae117c2318d93182635d40ed85391092211c2ca884a84ff019c136825b045a0964049838d092a024413f85830b8a0a541af88bf000a001c1c088e30ee201ea14ac25b00ce08b412c8093071a1254048810c84ff019c136825b045a0964049838d092a0244519810d88be043405a426d91d6096a049c09100221aec4338391003e01440fb8581006e105c049835884b3019c12c825b845a08640e8806706821b2452b8cd30436365a116cac1005208b212cc0910e7d09060a3840b03e508b60338185028e07cc2058067030a051c0f98297071a162c11682431c0e26a470c422d80ce06140a3822d0016086419f8341048202b40698d910436332a120c067030a051c0f9833f068209040698d908483086c033829706da0cfc1a082410a06034c665424180ce1f0419f834108be36d2116c01703e5082e2db824102d5081e240873e838700dc1b841bf8abe1584234416380ce052c17781cd0755056e003803706b505363d4835a8297137c46583a8828f1aec2bf8afe824f019c1d6410f80ce0eaa086c0d300521cf42a885470a55027e2e582b103e5024e22f89971482266438d83788123116c1c7878706ae0d6400286c280f70c8c084406f8b1628e2033c067067e0d046da807b00de024404a807b00de035403381630126116c04f89990b0616e204fc07b0822049a04ac0d502c610641a1838f13fa10fa049c0d502c610fc22084ed0b06160410580b516ee2b7a048c49500f7019c335406f80ce0cfc19e810d013e342c0378da301a6348a037c067067e0cf4086809f00de0d0c6a1807b1b4a0ad413182510e5e3a5c37884c904fd01ee0378343013e1714719406f813e0cfc033833d021a350c1178da31a1601bc24284470bbe36940698a2e80df027c1178093021a019c087854709d6019c19e833f1b4a01bc3768da31a8633045c78b8b0682342c3508663111e22a444f883d07fe024404a880b029601ec419410f8a36064c3c38ec68127043419f8067067a0f24636841d0822158c2b58d4300de33046858159028e20a43fe8091012618ac556881e813f019c19f833d021a124c0c2815b029a15ac2b183c9083a1404087809f181a006c510415b8832070a086c06700de04320a7c27d0619043624a80d3005204343a78131829e0dea086c0d3092a10440868343110210fa086c02906fe160c47182ec80df04c4037841100ce0cfc19e81c31b420fbc0c9815b068e0e3c30b8929021a0f2c293852908aa0acc63d86ef0de620ca0c9c5210f85056e2088787087e11042a189290b060fc401281968263019c364406f80ce01bc364410d84da06fa038c58312ea04342f5406f8262034c010807100de0e040a7c3430e8d01c60ad8131029e0cfc033833d01a6348c6d18b8f1716058c1a0807107fa0f2420e8c6d0316350c4b784471a1605640a38263105220b441389cd0cce02520c5c0210d51)) (q (ReplayFast.packedGroup 6 0x9660278361002a0f143df8bb6814300541e28bb704660eb4050825883230d943bc83830321147628d8499187d13f612f84ed84fa0e32272ca170eaa395c1c9448584761ccc13084851c2d0e4e5d589a114ed024e1df852109e6024a138c54b14dd087602d805f185d03ee58e8d28809f13b402780fb09fa266a0f8c5710ad200541e28ec904e103ee07d834d04862fa207dc04f09da007c338404f89da141c02740518a1e0142027c04f01f60d3408b805b185d045e6fb821d17d1013e276850709da143c02780518e9a1392027c4ed036a007c2b88393066200440278051022e24940f8410f80be043a1acc35909920a52283c16909de1ab41f58a57004a141c1ce837a84db00541e287a915190286050826c8a37016c01a45198172056a276c4ed006a016c2894403880639aa289c0c905ca382c38b8b1d1871140e11a850282cf059c1a444fd802a059a1a4c57f14c200541e287a7176d059e2bf8a611cda2edc0b3834889db0d341218cc5181e01b455540fb81f609ac27e84ec8a0708a418e879089fb163427e85028a1f0fa4518450399063724280c05b09bd13f62bf857889db09ac6d344df8476285a26dc63b08a9133613e836a859b098410482cc81f713346d3899b01f6334c75385850b7a37246e3827d162e38a44d740fb933603ec66943fb83b6043e1fd8b0881f700dc2c0805f1336046c07d827704fa00a46e48a0b021d13365c380370b61131e02e856c897b017462944bb963a33a2249c0c909260b3225cc645178512de69a849919d112d61d8838302b512be0698554894709f41a244a18436235224cc2e304be14cc06444939c162b9a248c3d708e90fd601581970e9e09cc1fa804a890f015c0fc4485807a0d020c4c7551bfe0622240c0231c6107d6073822303ea0c5c27e81fe830b01842b68185165511fe11d865a88f7134c599447784be11a223ac93d149e15b2234c0c905ca382c38b864688bb0b9438b80c91c161a3222bc2770565114e4a38836889b075c47e444387ae1bfa21dc25f06810bae1fb8a4505d510d62ee85ea88472fe40a7c14f19d1107e6ed8202883b08141a0441b847624ca20ac25f024d103e7268a1f0c95100e72682ee88030e244a143ff888e11221fdc23b0e3d000600084cc869700041a543f18002245a1f7c00113250f2e00087da876b00043d14099800202621d4c0010fc50e560008dd6871b00044c14379800224d21bbc00113890dc600085fa86db00042ab436b80022f421a7c0010f990d3600088d8868f00044bb4345800227a21a1c00114c90d06000887e867f00045b7433d80022a4a19bc0010f550cbe00083fa86470004311430d80021a9a183c0010d450bde00086aa85df000473a42e580021e92171c0010d610b860008dd885bf00042be42db80023922001c00100050b4e00087e0859b000438642c580023842159c0011c190aa60008e38853700043fc4295888e277a148c473165509fe008801f15fe0e44391837c81d300040744243800218e2120c46b15dd08ee00086b28473000470e40f5892a03d2116c473043f00044f042078002299a0fbc27d0dbd07be07f854d0209074e0158a070015070e4788296837711cc2f341a58b1e37ba0c2c3cf0e75060622889a50eee0a320bdc17b0d79058e0008a930cc60ec44e885d682b300442c68391003e0dfc49384990d6d048600b858b146e005c2c581bb024229da0aac00111fd053e00081db0695049e0008dde821b00042ea40fb80022c3a07ac5bf01a600a428c815481e3162451c40c980022c4a05cc3970729027e26084bd009d024e2e283cd08c6116c3578a6e812302ac07a800a811b1504539407f8ac2046203cc4b90c66131a033c0011d1d00ee2e184430d6a279a01ac0011be500ce51c8c6c805f186c31e862480030004017866a8003019c0178033006a024c0488163067e000424a8029009601341e78551007602d430b80b716ce0a5c1588759182633346c98c7b096e35d201dc03300ce024401780350126012c026849505de058c2b5845f14b6232c3e080a7017200ec0e8884310da219440f80dd13b9013601480d3092a1d3c1bd852b0b060e342a389950881012e24a80d3005201ea01ac067030a051c0178035013e00cc0f982c70056012c1c6809101a60414520807b0ee203ea01ac067006602440c28147052e0e3408687c080671b24017c07f067a0d046d3806714ae019c1d58035006600bc033808d068201fc1f4804d000a00ac1b78377052e0d6c1ac84bb0b02183c304862119a6365c0a78dc8809b01341f48035005e019c1b380c90ce201e42c8895503aa0ac411d838f016a0a540fc8327075a14745c8822c819300bc47a8079852a00d403f86710975013601a802f06ce01fc0c28375089a23d425d403580ce0044433801f028e07dc0c28159025900ce03f8341011a33640178163000230640198c89016600d4015859103a6075c0c282b1058e0e0c1e786d4806b01fc1a08cd902c6019c0008d990756102c1e7804d1b0100ce0148670805f019c019808d00fe00bc19b403380221aec00f857a805f01e4046807f005e00ac2c881270ce20b340648035068200cc406867b1b9100d61a08c1480670d0401980b319a500ce1a08c82805f01e4017830504520cbc144402f80fe058c1a0802f006615fc2bc83670192) (ReplayFast.packedGroup 6 0x3f424840ff892e11240828447021500b611d802c81fb034c074c09b001a0004690825f01d212dc3ec8789040a086456a83d704ee25e40108171129e241407f846b0ade18dc089824681d32ee403184ed03e1026e04d80e90163035405840e981361714000802f096e018c11d83070e2a1c7c39986e1022e097c276802101a603a41768495127e13842758ec7088e38bc07e811e81d3097c069802109da0c1c3708db10892111c7178c71017603a460741178b8a343c15380251a52045c49f409b801a00046d38d2104be0a8425b87d90f12081410c8ad504ee09f404d8dc88543018c27684851b9217042c689670b0906462e282ed09c212544e48190823f30745558c8c801b003408f82a1001a0a4c08f42d18476242a150c4b911810a4e26a8063006e001c126c9df13aa3852006c11f000200bc68c8a8f049a046c12f890b06f2003463d425984be106a08fc25900021db44ac824317e22f7c08f890a84b300043b6802f049b090c609423598f62aac60941f180c60e243de875707ae10044eb856d06ca101429784cf094a11e434c86930b55076600187570ed60f5c1d084b5143506f626a80630ad905b63cc844711860d7a016c7150e3e1ccc016824c820f154c32c40fb910614940af403f82e200fa04dc49d129d023e70580c8805b0abc1008203040a08642584001805a12dc068802d096e00041218f0b17d10006000802f005a12dc04781d900c206d41c4876b05ce03e2047c001005a12dc04d806107b20d8c1de84b3094a1c7c237830d0dae1e2410c808e813700bc01684b70f121f6410c82050d223c2c609408f811e06f404e809b04f205b420682588003041c030802d096e06d41de87150e3e1ccc11a82c1090a000414980fb0b8216342c287cb03e20a8460d42939e16303a083c02f005a12dc08380591b420b441498dbe85a300bc2c687891d4e086463d897f054209845a28c12852709f43c487d90432081463d81bd167a1c6451e8c12820f041c6d0825f04c20a4c6df858d0f96346a149c5f705a108d613e890e83b302c46da41cd82c22f02083c41d0fb100063ec8205000103e6160878917aa1f62060c2c10f121f6411a888909920c2a058c4f7152e0a4c16080f9001500b601680d3005a00bc058810700c60e243b580c106e6334a08bc0371469041e017802d0162041c6698037198a018c3cc8447143a045a083c02f005a0304058c107199a0024003805f05ee1b641a4810f07c2086c0eb83650162026a083cccd006e017c11d871f039a28d46d040c18c7e018c17b86d900061dac1de87bb0e3e086c1ee83fb021e2c5c308809d013616b42d781d905f6101c3fb8e13020e03021bac0030ed60dce1eb83de805b00bc1a6802d199a018c0ed823b0e2a247464d419188b612ba016c02d03220dcc031849086e70d340178be7003600d405d8146805b0d340c88373198a00b408d85c500520bb424a84eb088209d439e8b85063e14f21b9c34d03220dcc5f28be10e6225044668bea86e72afc1a6802f0aee33021a4c3fb18250c9635c8735054d0b9e26483a485a3346427e8dbe8313062416f419183220b44017897b0ab60b92168c8dd03230b4466982d1032200bc6da83bd0e2a369c59e8247123a3482168c191005e0d341688cc5167a018c08b42d199822cf41218be6848f076c60a41cd962e36fa0c8c02f028e00d20a7c25f1561051e031805f139d00be135802e812717142798092809f15241b983f8805f00bc0278d7c814f1b1c18340838a36316a027c0a7010609ac027802f1aa1020e27c89d9123e020c06f40a784d600bc02780a7036a051c6a84093875e0eb404983c30f0e073421e40a781be013c017826b189a329c02c82090876339a017c247005e276448f84f9029e020e16087890fb2029c041813e810318a40408882829f06d40a3c9d9078e13e416087890b521d1411440cd93b223b404187d8805f0b9c12384250142064412380cd176e0f141d684ef0c5e051c00a81670f9606d40a783cf075a1324734836117f61704168802e819b109405080cd1a8d091e06f824705cf064469a42ad8c4e187a12cc38b0eb61c1a124c123188d091e06f8191048e092424c88c084931db4211424781be091c0c88c4e848f037c0c8824700b232a2123c23b0e2a1ccc25d423192ca0bda091c0590069037e06889d909f204f40b987890fb2037c0914191884a064412c804f0a3631720dcc51b18c106461188361009e06d40dc8349002a0f145db87cb075a0f3c2648e691cfe11ac0c88cb90b8200ba0c8c05f067e06420f8c2030a0608020a3c3c50a3217a2066c3c5002a0dd41b381f1028e0ca406682e68463013c0dc811b0a6235ac0f8c60d00d215dc0f8420f8e9a1dea0f9c05b00be30920dcc04f03720d3461241b9809e046c0cec7950069031641b80899cae1d5423985f4808b0114393404f836a046c02783610a3a02240ce8571078213cc2e285b1064a1c9c0038009048e164c2418231087a141425f84c10372185434281f3055a14c403a856f018a083c12443c18a3a022412cc11b014106e6061809e833b06741d583af09de0f020cec3ed053e0f04317408984d6096428e402f875a13bc1fc8571082e00bc0448a110ca6083c723400d8a6200340618aab010a08143eb819d055e1c3c1018aa51b9e0864089844d0371)))) (q (q (q (ReplayFast.packedGroup 6 0x256401f842f06550dde2e1856d051e24f21a5c339197503ee0598387061900fe06880fb02e204f40af83570ad61ed401f430588ca119c2ee82fd853e28c2139c2b504e50bd615a84d71cc10a36228828c85d70f8425042cd99f634e41f78c60857f00dc00381ba85531de41c9429d80b60bba139c4d707dd098626483ee848f0eb45c48234836f0de4631409580560982048c029012a091c1cd8091006a018c02e8c1d03b60d2c55a800b002a310a04ac24704fa06dc123808b04fa0e6c048803500c6017404a84b702722f7a123c02904c2091c0e68273053a097c16f8405024e395c25b82771b3a32fc17a8aee853b01840018d9d0ed6134c1d242739a0a0986130808b039a164430284b7006a017434e867d1841091e25c82470eea018c02e84b70cfa30da123c24704c3097c2c88468848f164422e859112063b14693424189a61bfc16f824d079e395c2bf8241070108ce0318df6839b00c46be819f833e090c018839b0122091c5e18717123a2fba0cfc0310eea365c03080310d3a334a0cbc05d013207342b64191805616440a7415984be340a0a7c25f08fd02ee05d80911e16353a063cd5b016f12646804091832202440c880c7002202ec00f8f0507220a5c1d8858b006205640a780b71955053e2c5801105b5031e05d8191018e00440a740c78b160e440e182970762024451c8a87018d064605d8f0b096d055623583fa829f007c782411784be29f2083c56f040503d624c8c3681df0b043c487d9172224143368106818f04ec65140bb80220e4455f80c7017603d40488de90f0e03bc6ba40f58022007c01880f5157e02ec0088391018e045c1ae8447029e2afc06380bb022e00441c8835d088e0554008839106ba111c13f85830d76007c17284dd13be1cd423584c906f625b42a7865f055e0afc15482511af209544d5853e82ab00040a7c2e513be1ae426b8cd1162e371208bc391003e15fc57f837d08d6152417540ef8002111c4ef84d71b8102ee0088abf018e00c407780911bd200dc55180bb1ab503d62bd815881df2afc06381170176356c2c58a3907220a5c0778521088e007c26e846b06f610441e640bb80220e4400f82df05ca1b9c72b8735017603d41ae40bb806e161c05d8d95059a31aa098c37714f20e3207ac447029e3402063cabf018e00c45518d9102b236e413e8011026203d46b9413180020aa415a8dba818f2afc018801f006e162c2c38d731b6e098405d83f118f102462c5839101de0a5c2908011003e28e41e683e71392031c048411780220e4401882b10b66152411983f6819f1cd4515407387ba15ca018c0d3092a00c4012807307d618740988a5680e701cc06781551a9d01ce139849500621cdc0398117056105560698031004a067c06984951a46033c0c883df07ea05540678031004a034c0cb8dbe82ab09f40aa82a8819f101c0da8273081a01ce018802501a6065c24a81710c521cdc4a7829d05120c8418282fd015e1af403983e7019d1036018802501a6067c08f440780620094069819f006200940698197092a0f7c1fd84b707eb06441fa84058192382c1058d9c87f71cdc4a7829d0d4a0a221fac49501a6348c15243df8d3a00c20c8c03101a612542e2819108810e5647d838b806e28e21b1c06309790bfe0098a7e82ab0ad40aa42ed824e0a961b1825f071509960ff820105fe0a9447041559b860d1468f403184ca00c204ac73102a900c60188ccd04ca02544a080311b7d02561ca809504cb12341b380d304ca160c17680db0881099601480d304c90b1e15882c707d20e72197c0931299025601880951b2509d617c832f085109964fd872b0e9e0fa413284f504ea0c62197c219079e0cba1cac27d07290f4612f820a878f0ad41e0c08f04a10e8665e800119610e2e1318d6086c733c41308d0686930abc15942db84fa03d60aa8a79024d013615a82c4806303d41cd8030809706c470d81b2806323ac01480d3092a005c139804b0b061114026803083ef13b43a0825512bd03d607a80b1023f2afc25b40f5823e07dc2c680f4823f07dc08f808b069215fc1b18cb905b632ea1a7c05d18490b6e33d827d0b7e0b8416d834f1d2e1f2423586010c4e0acc09382b504aa12dc2f680d50cc21114264864886c7047c66e827d082a326a1a4c0f503ef0d242c6811f0116337465a81f719b50d261cd804b892a27ec3a783f70ac21544139804a84eb131413a404d8eba116c026807a812b164404a43078d960c1a181c58b06050c2e22d8612807f008401f41118d2e0442038c57f00e10bee01b896285cf15243c542a1806e27b2132c62d0a5505961df816481af149c06b423789ea09920d5c329035508d60028d3683e30c2436e41978b8624fa0b3c01502cd052e1e1814a830f01741e840ed846e03b2000c195000105460c38150823f047c2c8839b012b125476a85b9012a0fd208fc08b197d02de3088dff05bd0256014849504e6065c04a804b0aa202dc27188ca808718a424e85cd0e6e010c08bc4c50655042e235892a81fb1e3462d409b855e1972016c06303b1003631a85f080030034017809b1b6a02c4000802f013600346da84b701a6346412f802d04ee09f46df802101fe1b94177805b01d338c463d402d84be24b401681db00b608d205fc171120a02fa04dc0e9016203a404d84b700c6) (ReplayFast.packedGroup 6 0x2a401b8007010605341e280ab057e06e2041c06d010502a60178037000e35740dd8d628107002411181ff067625240548217124a03cc3c04047806e001c0238d7f122602b40a683c5010502b60368c5b015a016c26f8d5c815700dc00381bb1535011e01b8007008e05341e280ab01a20fd412440ab984a03440ce4047806e001c1b0806d015a03444ff804707ca1dc41f68de7075a28043a685930e4e171c2ee8787072e1d4418885ef00721af2023c06d015a03444ff8009075e1c940f084c90a8e0bec09480ab044a0a240818047052a1e1a056c00904460c5c19d80a9015a04cc1808768807b0f3c1f083ab075e32ec65b83b1099200f2027c04f01fa04040928d7d023235d465a806106ea018406041199396009c2c7828703aa069408c81f90fb20b0471883270f2104960808d7d1aea0f5c0de84b7058202fa080c1011afa361c6ba8515196904063b685f712b204045b18b5f1ae6300c62d83d700ba10042b68365127a14241d9852f070a11e2080c101024a12dc0de8d7b02ab31641398cf4824b0d84092815f0ad61ed4188818a824b132473f846b065615a42b084fa820300841e783d71af6316467a8273096e1fac0c58177154215ac27d815e809f03f402780df005e040406f802f1d1a357c08cc58f050e05bc0d2802703aa121c0f741018e0a34b44ac851b18a9013e0278d7c81d700844ac8e8d020a0572027c0fd01d604040b98e8d024a013c0aa8265040a046426481a302eb08547184173863a0ca4114894882330eb41d883c502e60cf408c41559d1a0494027836102ea132409b8905034600540aa41a382e6046401e83b50192198c1d882af0fca1e444e941759d1a04941b083ad075e2d3c1d883c3078a0b9c1fc854f02e6270408c8175007a0324331842706da1e4c2e98277055905d61ef80348233302465d8c63023235920b9ccb71ac2317c6028119843601ee02c80fa809f3a341b085870b7616140b3807b04ca27fc02784c91cfe11ac08c85430e0613fa08cc5870b7616140b389ff0756078450085610a8e0462027c5870b7616141d683af169e280402783f90ac2154408ccb5d023217b4305810280f7161c2dd858502ce0d840ba84c909e239fc235813703463a341d383f9029a15c4002807a826f05cc09b841e83470eac17583bf140204220bac3ad075e2d3c1c383f8824b0f8465a403d876a00f419e410181d60402084c5870b7618cc21a41018eda2564010812502ba0f3c1f2877107da0c4435e817508d61cf4084807b020209dc1418569055600e427f83ad140217bc1b682ec82eb0864092802112b21db446389871cfe1cd422384c9075a27fc500874d0072122c084810104ee0aac12787d50bde0a920aec3af0e4a07842b0854700f504964ac876d02e2241408283cf07ca0fb418886bd0ade0a0c4a7846b0916083c73f41058756292c0c540eb81d6015e38289cb0b1e0a1c0b7802703de015c08c856114260cca075c12513960b2c14380271c62057423580eb020a05d41558a130c3d05761f08369127a1d4c02c8e4d18be288c61a41258e0a272c1658cb7050e05bc0138221192a114409283cf1236261c23589b90c3d04960e283ae81fb03f4123815d024a12dc0d18d7f1aba35cc03184de83470c9423981a30efe32c41158d5a834725643038d5b0a023162092c247058204946bf8d5d1ae602fc13e83d701f232cc6fa84c900c21e5c38f41258582068c6bc80bf01f2049465c41a3858202fc07c84c9034639a41eb83a0817f256405f415d81fa35f4123815d096e0a44239832591a635e2148c6071ae9057612382c10f12272c18b821902ba35cc6018cb3004e0f5c0308e3101f6316a0aec9cb02ba065e0138e3082bb05742398d7918c2301c65c83d7032d05760ae83f7069e32c20aec15d127a0f5c6584247805e091c6b180c51ab9091e12380271c6235f4062895118c1091e013824681bf033406f42479c62037c1f88d3281fb03f41238ded07ce0a440138021064a0d2c0318d7885230a441f3434b83460d2a1f3cd811afe1afc6b942919bda046c00580150522363415a82cc852311cc148860700b63162123c0fd080e0f9a10ac3c5176e085412343e7880a00841f3840d069a32e2206c7c5006a017c6564407804e1016718808307eb0fd46c68cfb04e631821fac473118e000c02d8c6309ae0ad45d343e79b0235fc1fa8d5c864b10146c684431af10556314876081fb0c9425b80fd02aa36046bf8d5d1ae6060c1eb8cb312b20fec62d846b00ba24f20aac3e71b1a35e41eb84d3166639fc0aa8cb887cf0f9c4ac8405806a0d2c0308d7b0306356a1f3c361006a10141fd840702be157c1f344078a8213ec1f3c569093d03f61f38d73004e38c407e43e786c2009c718800b006a00fc1f3840588e60fdc1a5c34b19610fde259839380b2316201fc8bd044600fc2f281710d7a26fc504432587260c9469943f5830632ca192cd7f1b020fd46ae818304fa0c9465987cf02aa180a1facf0b004e38c462d803500b232cc2f2838d82e20f941c643f1818a34e21f3ccb900b231821efccad00b231521c9c0c51b090e36188869a870f05d409e42eb87560ebc278874c83072c5c0c182ea8103020427a8171027a2f5a040c4f501022f5a1bac375096d0df60118ed286ab18a41aa837c8703125c4f3437d88b6)) (q (ReplayFast.packedGroup 6 0xfa403b4047804a010c023811f0582046c46280be808f141c6ba4043807635aa01fc0110e21009601d8025006235aa012c043004a02ec01f804700ae05cc13280bb003e0d9c33889ff17220cc428b812c80af18641f1859107220a844e54047817600f64cd857f007900960128043007e011c25b804900ae12dc04c8abf196102664f8804f19e9015e65d89f11af5011e012803f008e32cc1a68d32809f017c15a84d7067e37dc17787790e661bdc0278a62808f00fc02180251b0e011c02b82650132028464a8cf113ba043a050c27318b9015e15a84d700560be430c867104320f3c3db805717da325403d8c3480af142c15a84d704e60b341658c5e808f00fc021802517ea328402382651a5a081410d805707560f3c03d8c47013301a40ba405787620f141698c46808f00ac17c86190ce208641e7807b188d0096021803f008e0094024c1cd1ae5009601f8043008e12dc02480250132005402b8d748133010c024803f008e12dc55f815480e7398474f89c280af018c120404f813204aa024c043007e33f46c08d3b008e35ec69881df1b16161c02b801502d9011e01283670ce20c440558ad6808700fc01d8cf31ae235a46978043008e32bc02f850b1ada135c15a85870092359c03983a507ba013c6b740498a1635b42c3801109ae0ad40a683c50091026606e820a808f34bc6798d690a1635b426b80110b0e02640238d6681331db46b484d7056a33cc036804987de315a021c03b19e635c46b4803f1a5e142c6b68bff0b0e010c65789f104e6359c62b8a8d176e012400a80f6808700ec6798d711ad200fc697850b1ada161c1398c57002a05b40508d66807f3c2c01f80430cfa015c62e818d0399015e3c68c62808700fc01d8cf31ad200ec6b884d3166632bc0218d5900ae04e462b405789a62d645aa805d098e0c3417b823b05de2cac1e983db1b9e1d943998e4d07460a9c4f183b708961d22021c4d3166632bc08d802300862ed4718404389a62ccc6578171008100fe6be8043007e03ac02b8c011ab632c404c867d18b1026610d805906d603ec13e83cf065a35e202bc07900ae2ff45f18bdd00b2137c603832d005202d456440798ce200541e28bb7075a0dbc1ac405782e600a40688671001603f41e783e9016a0eb43a6813d132228041ce835306a212240b085b90b0601e402b81050132318203cc0790bd502d607e83e901a200a41b384e7026e0e9c05a838f09120dfc39e857f06ad04161d6813d136e05840a08099055e10dc62a40fd80520bac1c78ac681d735d4061c591005610a41f4836700ee0eb427380b501830e3c24482b080ef0b1c244874c808700fc0128043018235ca021c077007e030c02180eb1ab6046c6bc867b04fa11b40b883fb01fa11ac24d84c909f6147c4de878e81fb252c1fd82af08d629a2075c02507d605a417584c9071e042c1bd40c3804a35ec060c3eb0ce2041203bc69d007f00ec6b3803b17fe00fc657804909e2020403b8c56810300543ee8bb680ef00ec0918cae80930eb41d783b1078a0f3c62b805905a6178407d403f807600fc6ac804909ce03440758959004205c405f83e5053e241415783110d7a08642b78e37022a2a2a024c3ad07860f140af403f8446008c0fa831702ce0e340d3403d872228741b383348077011401d803d008a00ec1358d74807b02c425b806307ae00b423a403b807600fc022803d096e018c1eb802d06ed00f6022803d01aa0f5c1c084c90ada018465a403d808a0d841cd803c807f00fc01d404180821a6c20b8310807f011401f811f00921dd40308cb9040e32b2024c0d50eea065c0244057997232dc64a84a31959013603084b3051e15b2024c061069d00fe01f84b70092018c1eb856d09b2363426f8d64809312dc03183d70046088c45e831712920b0c18f832106260c040fc869b00220124255403f87ae00fc3e983fa807f011406a839b06c20df4240803e807700ec6ba403d80ee03541aa84488077013404080450076034c1c081191d1a030c02b84c9007a05cc0d14081809a0204022403b81aa13d401d408181a611241c08df101b60d444b0404d808a01340408d7b1af232c40c18d5b01a6009c71880fd196102061b0804501020304061c0d31d1a0f145db8e31075a009c11a81731711020627a89ad17ae2d3c1fc8511046d013602280c31aea020408c82071b1a34e467d804d1b110466069858708c6268c691814b02ca13a412240c3808a030c6bd8d5b19ea046425b82b5058a35dc06989591346098462c4119808a008c1b080d506fa38c401f40c38186020469680d312b2254462a408181aa0202061c023062e088c0fa81ff1292148c161831f06420c4c18081f9042e030c34d410180b2063a060c0c1006903f61c98034818307cc3ca8c46815b0abc22b40ab82fa1dc40f083ae809f1d9c5ca89ea808b013c02280ab1ae600b448940ab8106234c6ba408381a212da023c063049901160278037008e01140178a551d4e059c16f8c5506f22c9a022c083006e001c0a683c5015600dc0038083029a0f140228046810701b404180ab98b60b7c1bc89128107011c0368045808a020c17282df0df606dc15a863109ae33e47308c5e808b16ec02240a98c82103a041c8ef150606043a54047806e001c02380a9010605341e280ab18b6048c65940ab808e) (ReplayFast.packedGroup 6 0x353c28d80b11a9e098c1a282e5069a081c13b86e91856042463f4077804202046a7826300620d14172827d0e6a01dc105805b07123692040c02104c6005c06a800b006a0d14064827d0f2601dc02c80810c523342040c0170b1603ec0b1407782520ffc63f402180de008403b878d002e162c0188c7318a2018c083402180ee023404085c5002e162c1318031024e032413b827d0dca382c12882af0042043c04b8e2f088e0d741af8419079a2d2455740978062025c63a408180ee0202046c077002e098c018808101920b7c70580d31be202d41b88c4b041631da040c263024e032413b827d0dca374407b810906c5019e1098013133a0204125816b00cd02060648e0b0f3d01de00b803101aa002c0408077004300d4030805d004230a2040c58b05fe26a4046826e80ef035400b800b00ee005c6e8808100ba00846184077806a017413180170b16046c17282df068a1ba439a87551bfe09e412883d7043e286c252838306b60d741d886c50326111c1cf83fd021a038c070852f0592143418a811080cb162c032403d80ba00f202ac077006900f60318c4c803f007c007858b06ce0e4401e8a1d089e13442608055019504b60df86c506bd04ae4da89b706bd04a60928c8081fb03f414e41258cc61c2c0644123920e177208fc35f06ba0e5c3a6411d89ae103a08ac6291859043e67180971a95042e12a83c0808737f4021862902fa379c0b4409380ba041a032c0930e221714049806511d1041e1eb8107080104260108096820f0ec44ab410581a61c4207fc0070b6103f63728e2e81f7081421c40f7828e061c6a740b38ade02cc0ff406785ca242403340ef80c2017461740eb9176041a06ec27d01b903a63348af30145037e1868dcf03ed037602c813081b7158417e40c38b82157c277868314dd02d66148ca50186332203bc0b500ed03662b083ed05d500e601c81fe819b18a46a740c38772072a060c2d3183502ce101820d057a01d2055c0170605010e0048042809300c4024409f8ac2042203dc06d00f502460ca8090802312b4008409d808e357204cc1950021011e0238010812f034c07f409587da0362046c2b90e41006e00d809f047d01c62df858708c6136c2c2816502960c6403884c3011a08ba047c2b51c4500562c8858f1b550046008801500750226131831a804f06242c08037004d02060c48581004d019622f84f3065e09c4185402b800600aa026c23305bd00ae3ab82a8802b005417286451935009e1ec804c802b009c00a808100220354691846b085500560458081005600d402c801518f500ae0138011006a00ac02c836100c900ae02c85c906c20b7c24c80890056240c0a4406580ca320a015c0651919009e040808f012a0a6c666877500ba009c068802a812b0a6c0408095002b005406040958022023c4a2845318f9023e047829b00220d844a2806509323102047c267092502060088499006a12dc1b0805f00c6016c64c8065184101de653805b185900ae7188c3080230094008802b0932325a015c08b002201dc015801100cb00541e28bb700f638c403283ad17ae0fcc06d84170ac901961e28bb7075a150c040402b824600440158499179100ae11d890b187100460328011015600c466985910056337c13a8cdd0596099c34a87c719b60a3464d406b80b20262008c0110056164404a812300d638c401a805f011d01ae04a802b0b220272008c02b0b2201ac008857b04fd01ae035803500be00ac33880c3189d01ae015859100b20824066814f01660d1c11d82f706820eec38a87330f5e1b3436c825704ba06642ce806b03ae077447a81d104ee0864129809705e204740a840cd89322fc2060c0271e09029e16e871c8143005438840998166029a032c065004901ee01b826c80cb0194050809900f60b7c17288b904be0ef468540a1813200dc003814d078a33140918512813300dc52a80910b223b140508009013102860048367085201441c782a080cb009403280a10182014205ac05912e5028603280a10157025466640a18b221f2c01580950142346c24280590016005461d40a18056064402c80e880cb019466280df0142351c02f80eb0ee631c2050c39b016a0b44687406580ca01ec045819718d9019605089cb00ca01ee64b84b919810196032825f0116342a032c0651a1e01ec2de82cb01de12dc6d089f11b4d01ee02c80ab096e1e2410c8485182201ec1ee8da2815702ac6cf831b1b4502ae06680590909028605580dd01ee330466380a1090903de02f80ea81bb1c4400a80dc81d712146d740dd8b8a161c4d18d2308c60b2c238866d033503364f88da8817f0ee409d40b580b2016c66080df194902ae05884b6814300c403080630162329204ec4771875026623b845d1a35023e23b897c80ef12646854057811e0f42023c023004a088c10181ff055e08140234045808a35a2023c2e3133e0aca021c3eb007a19c417d4025804a00c402140258086015c023802500ee32d40e689f1166612dc26488c501f101de0218057039a00940238cb507ba01842c887cb030a27c4001830d099212dc3b586d705821e243088219076202740b08143027e001c01b815b06be0e3c6fc4057808e010c012805700ee35d401a802f00be0f7c6968069019901de1d0802f1959015e1728cb5067e35d469a891f13b2))) (q (q (ReplayFast.packedGroup 6 0xad405483a8801b006400f801b036a0034205842d0762081404940198042007c216820508160ec404080190036162400b80b106ce0c4404a879b013d008600f80190036008401cc50f0b12005c1b380508043008400f80190036162400b840b01620d9c1888095185e1e6c027402180320084018801700ed00860258019803e006c0da801900ca00e4010801b003e102c06b842d040a0ec400b80b3011e351c057801b0b1236c406e8cc4811f39543678e0b1b62023c6d940b38036007c20580d7085a08141d880170b12020405980af016a139466e82d31e16307205ac01b003e102c06b842d040a0ec404080b3015e334c2668dc88167007c6aa87c51aa100e62c485931d89008600f801b00ca006400b858918e2320c2728c8c8033007c00d81b50b76102c21683b1077e0814167800d003200e401080710102027e5fc82d3195100e600c801f08160efc21681b5003600341678211041a08141d880170072035c03e809f00ea1d3405580b305be0dc466240b3810220dc1b88ca8803306d400d801f001a102c21682cf077e02cc010801880e310b4108820d08160efc00b858900fa23dc45d8659086201c2059c01f0816006c21683bf036a00341678211041a005c01c80d700fa027c03a874d01560062027cc8f009e313a00cc035043a313a006c42d0422083420583c3077e005c006803901ae01f404f807500321d32028c0510bba2b7a058c367143a0e4409140af885a084420583bf01b202cc2ee874d04d2283c2f740218582247c27c8bcd027d00362dd840b077e005c2c48305004209a400640ab89e205e415e813e8033006414f817f0ade02ba01cc40b077e035c04f842d0422083421980170b1200e41cc826906ba23dc03a85e30d4a187a038c5dd023d019600b806500e1028e007807d0b7e162452f846300ca02c406b84e90bd6115424781ea80e7005c3144067856a01ca025c1a9003500e62dd8589036600e4025401f80ce007a01cc63504f500860518038803f007c0108c7b1b6a02ac0808ccc8157005c314808c8147083449281ae807300e404dc21101d500863c68020807300e40d94021803e008204bc3d706e61d8c3b38ddd1c9a286c4d080a280fb07b453a40778036162416d8c868043005c00d8589190605b43ba8061189e18a4617401f802e041400dc1b5003601dc00f8013042628e416a81ff0afe026a00fc01b00ee00c4010858b002e102c216801f076201f4102809501270b843668c3f17e2246464d407780ee006c014c029072901de00b80770036008461d82df006a0dc44678c9912fa37f203bc0210036005c2c580770052002c0b6878d126d01de00d8031004202aa00dc0670b16006c0108d0e8037006c04940539502003c0ff820113621fa40d9401b8042349c03b8425081610b410283bf0762005c010833d012e04846958053066234a400d80c3023d014e216820d0422102c1e180db00a603aa04bc40b076210b4102833d07861fcc00b8021016a025c61f8dd100b2016c64988c11be102d65f98c4505a6327c31480b481630efc0c9811e80ef102c1e1842d0fe608141d8843300420cf405880771a4a025c28d8ce680ef005c0328077016b146c67740b1802e30f40328c4480a7044c02940938b160084058809300423462049c021187e005c04940b19a161e3461c40ab9a2e1e3461e409b933608a454a81aa8043019c0558021013600c42c58017081610b400f83b100fa081404a8c8b0182336a055c0ab013600842c58017081610b41d882050162114413180b906c20e6c05e40b184c611440588a35068a09f46464095806205a41f585071bfa025409a81e08137032c04d80b50042102c21683b1040a02046a980170c52040466d40b58196026c05a826308a20084205842d0762081405c8d47004210b420583c30fe6025c0c08db2817339543718e2e816b0084065809b08a2098c07e839b0169026e6458021019631c43e28c8d0042102c1e1842d0fe6114413180b10b82114413180b113be0b14264809a80a7005c0f680b900a5032e0558dc719160084219840b085a01dc1d882050102354a055c0210156320c205842d07860ec410287f301020cf46a880971b9502c60928c8e8157008405580210866102c21683b100ee08140588081067a355a058c33d191d02ae07f8064812f13e4479408180b60c1c72a407781aa13d4345843e8043019c010403d8426162c3dc80ab13521c841374021807a020403b803d0162008404b80170b16032c02d80bd88a2098c06482e503be1164162810d0f26033c29784a7017a175a065c45104c603f4177841b01be100c3728e4d0f261fbc51185d7095214bc05ec0e50f0611f204bc017012e00d2058c03d18f501de010803d00ee098c058845101fa02d60c0845104c603240ef8459068a0b14372879308de09e407185d705ae0adc07240b1802e374404bc05b00b2353c3148cca80ef098c63c8451024204a463f85c10192077c48a82c4807b008401e878d0b16005c64282df02da0ef449c8df1186100f63c680210b16005c01e816d00ed00f600b82e505be000c1de803c80ef11442ac826303be03241a282c509961b943c9827901c6175c16b80bd02a500f608a803c804301bc01080770103020463e408d8a36353a040c01705be0dc41bc80cd199d01de01080770162) (ReplayFast.packedGroup 6 0x4007800901a2034c69f80a90139000600480d1032a12dc000803d00c6003c00480d3000e07646c7400181a2065425b8abf0002003c06880d3032a12dc6dd80571a2d001e0078015001a001c024819f0041001e00780d301a201a40038054802b00240688015007a01a4003801a802b034c007800901a234fc05481cc800f034c01b80070a0e010a007c00f00de00b4012400f8056002454c8009001e00ac057400f805a009400782050859003e00a802b001200b4007802518d6341420583b11caa1b3c37b82f51b3a00e42838d9b011232fa00ac02b002900b600f802b801a003c06980370056001c0178043004a01dc06882e50e6a00b465483d1193500b6007802b05be0b9403480d1067e0dc4627402b8056003c010c0bb001a03446a780250002304c68c80211b8100ae00680d1052612da010c1db0fa1003e010801f001e00ec010802b001200dc51c851b18d50086007800d007600ac026800f0056000401b802d00f600cc68f84d7056a0f2c72f80c90042346a019c00105ca1cd41e88dc0805b12640168951187500860108d1c805b00043e28951188a0ad411c803712a203246218021188100ae00a800d010500560048a98801f0024068800f1a7a2ebc00684991a5d003e004800f002a003467f842d042601946324015804a0d340078499192e01b428d8c38801f002400782931ace00f4685800104be0f1c6d2400f801200dc003800d007a33fc055873315660034102821318ca0ee472a8a9d0cd10026023800701a2003c0478009002a074c2c886eb0082016c015805f1936337c66e804f185d00ae06980470dd6075c04c838319a6320c0358c14802b00ac0698009011e03440168dad010e0ad41a182e517060c8c13b833f002a039c661402d805600240478047006e001c016808709ae0b840b686f51a160ad47308032805b002401b800702da0b946d2833f00fe2ef2004c00701a6011c01b800914aa28e4016807d00ce0c7c0f28981050204b434781c9039e01c4542408f805603446a3804701a2164437580411952034402f804680b70e2c0234041808e003c01b822301ce0a1407981e300820bfc16c81fc8057023c015836100b6021e023800701a2017c216840b040a0ec403f8575062e260419e8cda80ff034c0238093085a0844007808708160bcc4f9843301a200dc00382c306020c7c3528095020601fc052408f81a600ac1b0805b010e011c068842d081608141d88d571a560204647405b8056016c0478abf1b81023e023800f01a6023c6da800700b6135c1b0803713be111c1af878708320e642b48096804316ec0104097806e026c1e6408f957e016e0688d4f01a200ac6ab89790a2a32a419c8705161500ae023800901a200ac0478047016200ac05a803700b6146c4dd405b857e034c02380090056034402d808f8166353a02dc03500b6011c01b80090136019c63c402d806e001c0d981b1047a0794047402b805600b44bc402b800e034401b80970efe00ac02e809b189d025e0588007006e025c58540b5808e0024059c7a100cd02c601b8a54801f00dc058800e810f011c0b38037000e0f14546825b010e2a44209812f164102c60f38ba2815f0a4c01e40a59bce029202fc58b147200d402f8059189d02ae6ff8e5701d102860258d5880f3366c037829b1ab1014e08581ac807f132470a40198b7e118c0698441134602ac00c863f0b0e11c4230865105d2080200cc0190062041400b80470145006600680790062014c00c80d3014100661728735007e02ac05780190d721c5c0ed874113ea3242057c00d17e6307c08b8c088157118c224403f807e03541c48d5700b6018c08c8c80815301bc28d8c68810f0f240438421052d02363c6803c80e70d24100403d818e00f40398c66807b00f42c380a880e7023401a8059197e007c0398d5a815328e406340a3803e027e01d8d588037006c01a409b9472011a04cc1c3008d0256113817a810b004c1098a4d0e3a1b6c04240938ae2158c3a6840a8023034407c400f83ce0c240f8800f0362004414c82231ba9024615a805b04b101f6179808e80cf0bcc00b842d08160efc005807d0622024403388bb0ae9019e00b858b14aa10cc18f81e5130207244c2855d05320a8c08189db061e019a048c2f30136088c34d81e501e6073a03ec1e700fa07c44c28223053207a2017c00d005d023e2ba82bb116d01f618481f11472004203cc001004901de6958499003101c60fd81c701da1ee2033c55f09de29ba032c42d081608141d8808080a700346b580011b650146012801f803e012c382809880971264682401f80a20654023801f012202da00fc195008e012c0288195008e007c029822d016d014e05b805301a606543c680f501420a942494051832a011c028803100a601e40ca82e50932124c38b8c37054a2bec2c380b113b901460ca80470096014424c80c519fd014e0ac849280a3124c0ca825f054a0464681404f89ae019a025c4991a11007e24c8cfe8037006c65180591891006e02d840880330094006c01b01e20064006801b0352081c694400d801a007c00c801b00ca007c6908d0f0f8a34a2010c2b502390036006801f003616240298211001e01f454080750d4a23dc10280190b7610cc2058071014604ac30f83b10c661d340558d211a5633a4064833709ae)) (q (ReplayFast.packedGroup 4 0x1c24003c001000e088c01781a10035001e1098003802a03bc666805918f500060018361003e027c000802680070144004858b1472005401e8019002e001c65f8003166611ec26480111b39000e00a803d00c2000c3b58611077227c46244019803200a46348015007a017400b8007017e32fa013c037197d002600c8015007a363c0198cff0b0e00246ce84991ab228e40c68c648013028400c8d8f0066005401e80f118ca01741dc80091a7a1f641608027007e00aa004c0150011009e1028145046100660188027003200ce019807918c900de00a808b0079009e01880a3004e000600b8000804f005401e8cbf002e009a019c015011900060008df0805f0004738402d80023a32005c001001500ae0008140802b00ac00a402380461fec0d08211062601d2015c001008e005c2ed402184460a046ea401b862e02b46ea401580a2000400b8df1000210b4102840b0762162c51c8cbf18d60b4c4f28c0a801f15d402340098bb200f2003cdfd0003034c003800f002a0274004800101a234fc1ea842d081601ec10283b1010231a200ac0090096001e0698007001e03440068045002a1264673401581a6003c0038001001a011403d802f002a28b46d6809118dd0056000807b001e12644a889688003001c00780d3000200540068044802b) (ReplayFast.packedGroup 3 0x40068025093200040068025048600b45f84001806a0144000801505e6000c0038009117a0c24002800f01ee084c00980a70e510026000800900262e8c17f82550016070400b81fc80130004004800305e6005407b8023005d002600380030002005418f832713520b0c18b80f6800f000c000801500fa07940028ba3004203da002c001064e000c1798015117a0c2404280f68007000417980070ff60024002801d00061c740ab801103c6380200bc2af078100461108a588007000400387fb000500260008007001215fc384820103ca0abc02940098002001c0048327051609dc03940098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27702 : (runProg 6 (evenMask 217) (s27702,get4 s27702 0) p27702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h52 h54 h55 h57 h69 h74 h75 h85 h89 h98 h116 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27702 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3999,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5648,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2038 48),Z6798,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z291,Z4503,Z291,Z291⟩,⟨(R u75 Z1394 75),Z5834,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2217,Z7015,Z2217,Z2217⟩,Z3234⟩,⟨⟨(R u75 Z560 75),Z5053,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u96 Z1601 96),(R (R Z6146 u52 52) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2345,(R Z7219 u74 74),Z2345,Z2345⟩,Z3456⟩,⟨⟨Z774,Z5306,Z774,Z774⟩,⟨(R Z1817 u97 97),(R (R Z6426 u52 52) u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2508 113),Z7551,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4139,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 Z1185 85),Z5706,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2074 112),(R Z6884 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3049⟩,⟨⟨Z333,Z4647,Z333,Z333⟩,⟨(R u96 Z1450 96),Z5863,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,Z7068,Z2242,Z2242⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z627,Z5104,Z627,Z627⟩,⟨(R u96 Z1645 96),(R Z6208 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7272 u52 52) u74 74) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3506⟩,⟨⟨Z921,Z5417,Z921,Z921⟩,⟨(R Z1894 u53 53),Z6594,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R Z7770 u52 52) u116 116),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3767⟩⟩,⟨⟨⟨Z181,Z4255,Z181,Z181⟩,⟨(R u96 Z1242 96),Z5759,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2133 u97 97),(R Z6914 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3108⟩,⟨⟨Z379,Z4763,Z379,Z379⟩,⟨(R u85 Z1512 85),Z5998,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2281 112),Z7137,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3337⟩,⟨⟨(R Z669 u69 69),Z5173,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6320,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2428 112),(R (R Z7417 u52 52) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3613⟩,⟨⟨Z968,Z5526,Z968,Z968⟩,⟨Z1954,Z6644,Z1954,Z1954⟩,⟨(R u113 Z2930 113),(R (R Z7807 u52 52) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4363,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u25 Z1316 25),Z5811,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2168,Z6957,Z2168,Z2168⟩,Z3158⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4904,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),(R (R Z6078 u52 52) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,(R Z7188 u74 74),Z2327,Z2327⟩,Z3412⟩,⟨⟨Z724,Z5242,Z724,Z724⟩,⟨Z1765,Z6374,Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z7498,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3660⟩,⟨⟨(R Z1015 u52 52),Z5583,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u55 Z1996 55),(R Z6731 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z2985,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u54 Z1114 54),Z5652,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2045 48),Z6805,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3033⟩,⟨⟨(R Z296 u69 69),Z4535,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1408 u89 89),Z5844,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2224 75),Z7021,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R Z3259 u119 119)⟩,⟨⟨(R u75 Z564 75),Z5061,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u96 Z1605 96),Z6164,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),(R Z7225 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3465⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5332,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1843 u52 52),Z6448,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2557 113),Z7564,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4159,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R Z1199 u119 119),Z5730,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6892,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R Z3073 u52 52)⟩,⟨⟨(R Z347 u69 69),Z4687,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1457 96),Z5868,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R (R Z7076 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3320⟩,⟨⟨(R Z640 u9 9),Z5122,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1649 96),(R Z6223 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7281 u52 52) u74 74) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3528⟩,⟨⟨Z927,Z5476,Z927,Z927⟩,⟨(R (R Z1919 u69 69) u97 97),Z6602,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u55 Z2807 55),Z7779,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3774⟩⟩,⟨⟨⟨Z186,Z4299,Z186,Z186⟩,⟨Z1250,Z5784,Z1250,Z1250⟩,⟨Z2139,Z6933,Z2139,Z2139⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z401,Z4814,Z401,Z401⟩,⟨(R u32 Z1522 32),Z6018,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z7144,Z2295,Z2295⟩,Z3352⟩,⟨⟨Z677,Z5186,Z677,Z677⟩,⟨(R u98 Z1752 98),(R (R Z6328 u52 52) u116 116),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u112 Z2432 112),Z7458,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3617⟩,⟨⟨Z979,Z5541,Z979,Z979⟩,⟨(R u98 Z1963 98),(R (R Z6664 u52 52) u116 116),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2946,(R (R Z7821 u52 52) u116 116),Z2946,Z2946⟩,Z3852⟩⟩,⟨⟨⟨Z262,Z4379,Z262,Z262⟩,⟨Z1348,Z5815,Z1348,Z1348⟩,⟨(R Z2185 u74 74),Z6964,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3181⟩,⟨⟨(R u75 Z542 75),Z4915,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1560 96),(R Z6102 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,(R (R (R Z7196 u52 52) u74 74) u116 116),Z2332,Z2332⟩,Z3420⟩,⟨⟨(R Z745 u11 11),Z5265,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6390,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2477 112),Z7532,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3668⟩,⟨⟨Z1023,Z5603,Z1023,Z1023⟩,⟨Z2014,(R (R Z6742 u52 52) u116 116),Z2014,Z2014⟩,Z2991,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4067,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u85 Z1126 85),Z5679,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2058 112),Z6853,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3041⟩,⟨⟨Z309,Z4607,Z309,Z309⟩,⟨(R u32 Z1426 32),Z5850,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2228 75),Z7036,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3264⟩,⟨⟨Z591,Z5068,Z591,Z591⟩,⟨(R u32 Z1628 32),(R Z6178 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),(R Z7262 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3491⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5362,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1848 98),Z6572,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2617 113),Z7605,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩,⟨⟨⟨Z159,Z4179,Z159,Z159⟩,⟨(R u32 Z1219 32),Z5741,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2113,Z6898,Z2113,Z2113⟩,(R Z3078 u52 52)⟩,⟨⟨Z353,Z4719,Z353,Z353⟩,⟨(R u25 Z1472 25),Z5872,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u48 Z2260 48),Z7087,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3324⟩,⟨⟨Z654,Z5137,Z654,Z654⟩,⟨(R u96 Z1653 96),(R Z6230 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z7403,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3559⟩,⟨⟨(R Z933 u81 81),Z5492,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1924,Z6618,Z1924,Z1924⟩,⟨(R u55 (R u54 Z2843 54) 55),(R (R Z7785 u52 52) u116 116),(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩,Z3817⟩⟩,⟨⟨⟨Z190,Z4327,Z190,Z190⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5794,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2146,Z6943,Z2146,Z2146⟩,Z3141⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4848,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1532 32),Z6042,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,Z7151,Z2308,Z2308⟩,Z3378⟩,⟨⟨Z694,Z5203,Z694,Z694⟩,⟨(R u98 Z1756 98),Z6348,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2436 112),(R (R Z7468 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3644⟩,⟨⟨(R Z985 u81 81),Z5563,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1978,(R (R Z6672 u52 52) u116 116),Z1978,Z1978⟩,Z2965,Z3858⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4427,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5825,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2201,(R (R Z7003 u52 52) u116 116),Z2201,Z2201⟩,(R Z3206 u118 118)⟩,⟨⟨(R u75 Z548 75),Z4932,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1575 32),Z6114,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,(R Z7202 u74 74),Z2336,Z2336⟩,Z3437⟩,⟨⟨(R u75 Z761 75),Z5286,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1799,Z6398,Z1799,Z1799⟩,⟨(R u112 Z2481 112),Z7538,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3699⟩,⟨⟨(R Z1037 u116 116),Z5624,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z2024 u119 119),(R (R (R Z6758 u52 52) u74 74) u116 116),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2996,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z5692,Z1148,Z1148⟩,⟨(R u112 Z2067 112),Z6868,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3045⟩,⟨⟨(R Z322 u3 3),Z4627,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1440 96),Z5856,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R Z7045 u74 74),Z2232,Z2232⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z617 u74 74),Z5072,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1640 32),(R Z6198 u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z7266 u52 52) u74 74) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3498⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5408,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1869 u116 116),Z6576,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u54 Z2750 54),Z7617,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3762⟩⟩,⟨⟨⟨Z177,Z4231,Z177,Z177⟩,⟨(R u96 Z1235 96),Z5745,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2122,(R Z6908 u74 74),Z2122,Z2122⟩,Z3101⟩,⟨⟨Z359,Z4751,Z359,Z359⟩,⟨(R u85 Z1500 85),Z5956,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2274 112),Z7093,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3328⟩,⟨⟨Z663,Z5145,Z663,Z663⟩,⟨(R u96 Z1657 96),Z6300,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z7409,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3572⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5505,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u54 Z1934 54),(R (R Z6629 u52 52) u116 116),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2892 u116 116) u118 118),Z7801,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4343,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u25 Z1310 25),Z5805,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨(R Z2162 u34 34),Z6951,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R Z3153 u117 117)⟩,⟨⟨Z472,Z4882,Z472,Z472⟩,⟨(R u96 Z1546 96),Z6066,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z7157,Z2315,Z2315⟩,Z3385⟩,⟨⟨(R Z719 u74 74),Z5225,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6367,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u48 Z2466 48),Z7492,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3652⟩,⟨⟨Z990,Z5574,Z990,Z990⟩,⟨Z1990,Z6710,Z1990,Z1990⟩,Z2978,Z3862⟩⟩,⟨⟨⟨Z287,Z4463,Z287,Z287⟩,⟨(R u25 Z1371 25),Z5830,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R Z2212 u11 11),Z7009,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3211⟩,⟨⟨(R u75 Z556 75),Z4986,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1580 32),Z6138,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,(R Z7212 u74 74),Z2341,Z2341⟩,Z3447⟩,⟨⟨Z766,Z5298,Z766,Z766⟩,⟨(R Z1812 u97 97),Z6418,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2485 112),Z7544,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3706⟩,⟨⟨(R Z1041 u116 116),Z5635,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z2028 u119 119),(R (R Z6787 u52 52) u116 116),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3005,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4019,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5649,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2039 48),Z6799,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z293,Z4507,Z293,Z293⟩,⟨(R u75 Z1396 75),Z5835,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2218,(R (R Z7016 u52 52) u116 116),Z2218,Z2218⟩,Z3249⟩,⟨⟨(R u75 Z561 75),Z5056,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u96 Z1602 96),(R (R Z6148 u52 52) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2346,(R Z7220 u74 74),Z2346,Z2346⟩,Z3460⟩,⟨⟨Z777,Z5309,Z777,Z777⟩,⟨Z1818,(R (R Z6428 u52 52) u116 116),Z1818,Z1818⟩,⟨(R u113 Z2512 113),(R (R Z7554 u52 52) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4143,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1186 85),Z5707,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2076 112),Z6886,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3050⟩,⟨⟨Z336,Z4667,Z336,Z336⟩,⟨(R u96 Z1451 96),Z5864,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z7069,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3317⟩,⟨⟨Z628,Z5108,Z628,Z628⟩,⟨(R u96 Z1646 96),(R (R (R Z6210 u52 52) u74 74) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),(R Z7275 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3510⟩,⟨⟨Z922,Z5441,Z922,Z922⟩,⟨(R Z1896 u53 53),Z6596,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u55 Z2795 55),Z7773,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3769⟩⟩,⟨⟨⟨Z182,Z4259,Z182,Z182⟩,⟨(R u96 Z1244 96),Z5764,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2134 u97 97),(R Z6915 u74 74),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3109⟩,⟨⟨Z380,Z4774,Z380,Z380⟩,⟨(R Z1515 u89 89),Z6002,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2285 112),Z7138,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3339⟩,⟨⟨(R Z670 u69 69),Z5183,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u98 Z1749 98),Z6322,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2429 112),Z7453,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3614⟩,⟨⟨Z969,Z5529,Z969,Z969⟩,⟨(R u98 Z1955 98),Z6648,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2933 113),Z7816,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4367,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u25 Z1317 25),Z5812,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R u98 Z2170 98),Z6958,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u54 Z3163 54)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4908,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z6080 u52 52) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2328,(R Z7193 u74 74),Z2328,Z2328⟩,Z3415⟩,⟨⟨Z738,Z5253,Z738,Z738⟩,⟨Z1770,Z6375,Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z7499,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3663⟩,⟨⟨Z1016,Z5584,Z1016,Z1016⟩,⟨Z2004,Z6734,Z2004,Z2004⟩,Z2988,Z3869⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4043,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z1116 u21 21),Z5658,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2047 48),(R (R Z6812 u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3034⟩,⟨⟨(R Z298 u69 69),Z4543,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1419 32),Z5845,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2225 75),(R (R Z7024 u52 52) u116 116),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3260⟩,⟨⟨Z565,Z5062,Z565,Z565⟩,⟨(R u96 Z1606 96),Z6168,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),(R Z7257 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3467⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5343,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6569,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7565,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1203 32),Z5731,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6893,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R Z3074 u52 52)⟩,⟨⟨(R Z348 u69 69),Z4691,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1458 96),Z5869,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z7080,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3321⟩,⟨⟨(R Z643 u9 9),Z5126,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1650 96),(R Z6224 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7282 u52 52) u74 74) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3553⟩,⟨⟨(R Z930 u81 81),Z5478,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6604,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z7780,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,Z3810⟩⟩,⟨⟨⟨Z187,Z4307,Z187,Z187⟩,⟨(R u25 Z1255 25),Z5785,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2140,Z6937,Z2140,Z2140⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z403,Z4816,Z403,Z403⟩,⟨(R u32 Z1523 32),Z6020,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,Z7145,Z2300,Z2300⟩,Z3372⟩,⟨⟨Z678,Z5189,Z678,Z678⟩,⟨(R u98 Z1753 98),Z6338,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u112 Z2433 112),Z7459,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3618⟩,⟨⟨Z980,Z5543,Z980,Z980⟩,⟨(R u98 Z1968 98),(R (R Z6666 u52 52) u116 116),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2958,(R (R Z7822 u52 52) u116 116),Z2958,Z2958⟩,Z3854⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4383,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5816,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2189,(R (R Z6965 u52 52) u116 116),Z2189,Z2189⟩,Z3190⟩,⟨⟨(R u75 Z544 75),Z4916,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1561 96),(R Z6104 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,(R Z7199 u74 74),Z2333,Z2333⟩,Z3433⟩,⟨⟨(R Z746 u11 11),Z5266,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1796,Z6392,Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R (R Z7533 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3670⟩,⟨⟨Z1027,Z5615,Z1027,Z1027⟩,⟨Z2016,Z6746,Z2016,Z2016⟩,Z2993,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4071,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1127 85),Z5681,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2061 112),(R (R Z6857 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3042⟩,⟨⟨Z310,Z4615,Z310,Z310⟩,⟨(R u32 Z1430 32),Z5851,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,(R Z7038 u74 74),Z2229,Z2229⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 Z599 75),Z5069,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1629 32),(R Z6180 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),(R Z7263 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3493⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5368,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1853,Z6573,Z1853,Z1853⟩,⟨(R (R Z2626 u116 116) u119 119),(R (R Z7606 u52 52) u116 116),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z3759⟩⟩,⟨⟨⟨Z160,Z4183,Z160,Z160⟩,⟨(R u32 Z1221 32),Z5742,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2115,(R Z6902 u74 74),Z2115,Z2115⟩,Z3081⟩,⟨⟨Z354,Z4727,Z354,Z354⟩,⟨(R u25 Z1478 25),Z5882,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨(R u48 Z2261 48),Z7088,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3325⟩,⟨⟨Z656,Z5141,Z656,Z656⟩,⟨(R u96 Z1654 96),(R Z6232 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z7404,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3560⟩,⟨⟨(R Z934 u81 81),Z5499,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1928,Z6622,Z1928,Z1928⟩,⟨(R u55 (R u54 Z2844 54) 55),(R (R Z7786 u52 52) u116 116),(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩,Z3820⟩⟩,⟨⟨⟨Z191,Z4331,Z191,Z191⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5798,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2152,Z6944,Z2152,Z2152⟩,Z3147⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4854,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1533 32),Z6044,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,(R (R Z7152 u52 52) u116 116),Z2312,Z2312⟩,Z3380⟩,⟨⟨Z695,Z5211,Z695,Z695⟩,⟨(R u98 Z1757 98),Z6352,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u112 Z2437 112),(R (R Z7476 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3647⟩,⟨⟨(R Z986 u81 81),Z5564,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u55 Z1980 55),Z6702,(R u55 Z1980 55),(R u55 Z1980 55)⟩,(R (R Z2967 u50 50) u57 57),Z3859⟩⟩,⟨⟨⟨Z284,Z4435,Z284,Z284⟩,⟨(R (R Z1358 u74 74) u89 89),Z5826,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2203,Z7006,Z2203,Z2203⟩,Z3207⟩,⟨⟨(R u75 Z550 75),Z4939,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u32 Z1576 32),Z6120,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,(R Z7206 u74 74),Z2338,Z2338⟩,Z3439⟩,⟨⟨(R u75 Z762 75),Z5288,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1808,Z6400,Z1808,Z1808⟩,⟨(R u112 Z2482 112),Z7539,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3701⟩,⟨⟨(R Z1038 u116 116),Z5628,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2025,(R Z6763 u74 74),Z2025,Z2025⟩,Z2997,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4123,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u55 Z1167 55),Z5700,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2070 112),(R (R Z6871 u52 52) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3046⟩,⟨⟨(R Z323 u3 3),Z4635,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1444 96),Z5859,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2233 75),(R (R (R Z7047 u52 52) u74 74) u116 116),(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z618,Z5075,Z618,Z618⟩,⟨(R u32 Z1642 32),(R Z6202 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),(R Z7269 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3500⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5413,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1871,(R (R Z6578 u52 52) u116 116),Z1871,Z1871⟩,⟨(R u54 Z2754 54),(R (R Z7620 u52 52) u116 116),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3763⟩⟩,⟨⟨⟨Z178,Z4239,Z178,Z178⟩,⟨(R u96 Z1236 96),Z5746,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2128,(R Z6909 u74 74),Z2128,Z2128⟩,(R Z3103 u116 116)⟩,⟨⟨Z374,Z4755,Z374,Z374⟩,⟨(R u85 Z1501 85),(R Z5962 u74 74),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2275 112),Z7094,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3331⟩,⟨⟨(R Z665 u69 69),Z5146,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1658 96),Z6314,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z7410,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3579⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5506,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u54 Z1944 54),(R (R Z6630 u52 52) u116 116),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u113 Z2921 113),Z7802,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4347,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u25 Z1311 25),Z5807,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨(R u98 Z2164 98),Z6952,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z3155 u117 117)⟩,⟨⟨Z475,Z4900,Z475,Z475⟩,⟨(R u96 Z1547 96),Z6070,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2316,(R (R Z7160 u52 52) u116 116),Z2316,Z2316⟩,Z3394⟩,⟨⟨(R Z720 u74 74),Z5227,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6370,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u48 Z2467 48),Z7493,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3654⟩,⟨⟨Z992,Z5576,Z992,Z992⟩,⟨(R u55 Z1991 55),Z6712,(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z2982,Z3863⟩⟩,⟨⟨⟨Z288,Z4467,Z288,Z288⟩,⟨(R u25 Z1373 25),Z5831,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R Z2213 u11 11),(R (R Z7010 u52 52) u116 116),(R Z2213 u11 11),(R Z2213 u11 11)⟩,(R u55 Z3222 55)⟩,⟨⟨(R u75 Z557 75),Z5001,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1582 32),Z6140,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,(R Z7213 u74 74),Z2342,Z2342⟩,Z3449⟩,⟨⟨(R u75 Z767 75),Z5303,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1813 u97 97),Z6420,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2487 112),Z7545,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3708⟩,⟨⟨(R u85 Z1070 85),Z5636,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2029 u119 119),Z6791,(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3006,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z5650,Z1095,Z1095⟩,⟨(R u48 Z2041 48),Z6803,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3031⟩,⟨⟨(R Z294 u69 69),Z4511,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u75 Z1403 75),Z5836,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2219 75),Z7019,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3250⟩,⟨⟨(R u75 Z562 75),Z5058,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u96 Z1603 96),Z6158,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2347,(R (R (R Z7221 u52 52) u74 74) u116 116),Z2347,Z2347⟩,Z3462⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5310,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1827,Z6440,Z1827,Z1827⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z7555 u52 52) u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1188 85),Z5726,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2083,Z6887,Z2083,Z2083⟩,Z3051⟩,⟨⟨Z345,Z4671,Z345,Z345⟩,⟨(R u96 Z1452 96),Z5865,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),Z7073,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3318⟩,⟨⟨Z633,Z5117,Z633,Z633⟩,⟨(R u96 Z1647 96),(R (R (R Z6212 u52 52) u74 74) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),(R Z7277 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3512⟩,⟨⟨Z923,Z5453,Z923,Z923⟩,⟨(R Z1897 u53 53),Z6598,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u55 Z2796 55),Z7775,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3771⟩⟩,⟨⟨⟨Z184,Z4263,Z184,Z184⟩,⟨(R u96 Z1245 96),Z5767,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2135 u97 97),(R Z6916 u74 74),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3115⟩,⟨⟨Z382,Z4778,Z382,Z382⟩,⟨Z1519,(R (R Z6006 u52 52) u116 116),Z1519,Z1519⟩,⟨(R u112 Z2286 112),(R (R Z7139 u52 52) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3341⟩,⟨⟨Z671,Z5184,Z671,Z671⟩,⟨(R u98 Z1750 98),Z6324,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u112 Z2430 112),Z7454,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3615⟩,⟨⟨Z971,Z5537,Z971,Z971⟩,⟨(R u98 Z1957 98),Z6652,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2936 113),Z7817,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3848⟩⟩,⟨⟨⟨Z247,Z4371,Z247,Z247⟩,⟨Z1327,Z5813,Z1327,Z1327⟩,⟨(R u98 Z2176 98),Z6962,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u54 Z3166 54)⟩,⟨⟨(R u75 Z539 75),Z4910,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1558 96),Z6090,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2329,(R Z7194 u74 74),Z2329,Z2329⟩,Z3417⟩,⟨⟨Z739,Z5257,Z739,Z739⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6379 u52 52) u116 116),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2475 112),Z7500,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3665⟩,⟨⟨Z1017,Z5585,Z1017,Z1017⟩,⟨Z2007,Z6739,Z2007,Z2007⟩,Z2989,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4047,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1122 85),Z5661,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2048 48),Z6848,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3035⟩,⟨⟨Z300,Z4547,Z300,Z300⟩,⟨(R u32 Z1420 32),Z5848,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,(R (R Z7025 u52 52) u116 116),Z2226,Z2226⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z588 u11 11),Z5066,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1607 96),(R Z6174 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),(R Z7258 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5345,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1845 98),Z6570,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2615 113),Z7566,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3739⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,⟨(R u32 Z1209 32),Z5733,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6894,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3075⟩,⟨⟨(R Z349 u69 69),Z4711,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1463,Z5870,Z1463,Z1463⟩,⟨(R u48 Z2255 48),Z7082,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3322⟩,⟨⟨Z650,Z5127,Z650,Z650⟩,⟨(R u96 Z1651 96),(R Z6226 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,Z7398,Z2401,Z2401⟩,Z3555⟩,⟨⟨(R Z931 u81 81),Z5480,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6606 u52 52) u116 116),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7781,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3813⟩⟩,⟨⟨⟨Z188,Z4311,Z188,Z188⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5786,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2142,Z6939,Z2142,Z2142⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z404,Z4818,Z404,Z404⟩,⟨(R u32 Z1530 32),Z6030,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,(R (R Z7146 u52 52) u116 116),Z2303,Z2303⟩,Z3375⟩,⟨⟨Z679,Z5190,Z679,Z679⟩,⟨(R u98 Z1754 98),Z6340,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u112 Z2434 112),Z7460,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3619⟩,⟨⟨Z981,Z5560,Z981,Z981⟩,⟨(R Z1974 u118 118),(R (R Z6668 u52 52) u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2959,Z3855⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4395,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1355 u89 89),Z5823,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2191,Z7001,Z2191,Z2191⟩,Z3191⟩,⟨⟨(R u75 Z545 75),Z4924,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1573 32),Z6110,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,(R Z7200 u74 74),Z2334,Z2334⟩,Z3434⟩,⟨⟨(R Z747 u11 11),Z5267,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1797,Z6394,Z1797,Z1797⟩,⟨(R u112 Z2479 112),Z7536,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3672⟩,⟨⟨Z1029,Z5618,Z1029,Z1029⟩,⟨Z2018,(R Z6750 u74 74),Z2018,Z2018⟩,Z2994,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4079,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1129 85),Z5683,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2064 112),(R (R Z6863 u52 52) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3043⟩,⟨⟨Z320,Z4619,Z320,Z320⟩,⟨(R u32 Z1431 32),Z5852,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2230 75),(R Z7039 u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z601 75),Z5070,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1633 32),(R Z6182 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R Z7264 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3495⟩,⟨⟨Z883,Z5386,Z883,Z883⟩,⟨(R u98 Z1857 98),Z6574,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u54 Z2748 54),Z7609,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3760⟩⟩,⟨⟨⟨Z161,Z4187,Z161,Z161⟩,⟨(R u96 Z1229 96),Z5743,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2116,(R Z6903 u74 74),Z2116,Z2116⟩,Z3082⟩,⟨⟨Z356,Z4731,Z356,Z356⟩,⟨(R u25 Z1485 25),(R Z5887 u74 74),(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2269 112),(R (R Z7089 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3326⟩,⟨⟨Z657,Z5143,Z657,Z657⟩,⟨(R u96 Z1655 96),Z6294,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),(R (R Z7405 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3561⟩,⟨⟨Z936,Z5501,Z936,Z936⟩,⟨(R u54 Z1932 54),Z6624,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R Z7797 u52 52) u116 116),(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R (R Z2887 u116 116) u118 118) u119 119)⟩,Z3821⟩⟩,⟨⟨⟨Z192,Z4335,Z192,Z192⟩,⟨Z1307,Z5799,Z1307,Z1307⟩,⟨Z2155,Z6946,Z2155,Z2155⟩,Z3150⟩,⟨⟨(R u65 Z450 65),Z4860,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1534 32),Z6046,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z7155,Z2313,Z2313⟩,Z3382⟩,⟨⟨Z697,Z5217,Z697,Z697⟩,⟨(R u98 Z1758 98),Z6365,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u48 Z2457 48),(R (R Z7477 u52 52) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3649⟩,⟨⟨(R Z988 u81 81),Z5565,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1988,Z6704,Z1988,Z1988⟩,(R (R Z2970 u50 50) u57 57),Z3860⟩⟩,⟨⟨⟨Z285,Z4443,Z285,Z285⟩,⟨(R Z1359 u74 74),Z5827,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2210,Z7007,Z2210,Z2210⟩,(R Z3208 u118 118)⟩,⟨⟨(R u75 Z551 75),Z4971,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u32 Z1578 32),Z6134,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R Z7207 u74 74),Z2339,Z2339⟩,Z3445⟩,⟨⟨(R u75 Z763 75),Z5291,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1809,Z6414,Z1809,Z1809⟩,⟨(R u112 Z2483 112),(R (R Z7540 u52 52) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3703⟩,⟨⟨(R Z1039 u116 116),Z5631,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z2026 u119 119),Z6779,(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z2998,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1175 85),Z5701,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2071 112),(R (R Z6872 u52 52) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3047⟩,⟨⟨(R Z326 u3 3),Z4639,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1445 96),Z5860,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2235 75),(R Z7050 u74 74),(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z621,Z5077,Z621,Z621⟩,⟨(R u96 Z1643 96),(R Z6204 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),(R Z7270 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3501⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5414,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1873,(R (R Z6580 u52 52) u116 116),Z1873,Z1873⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R (R Z7622 u52 52) u116 116),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,Z3764⟩⟩,⟨⟨⟨Z179,Z4247,Z179,Z179⟩,⟨(R u96 Z1238 96),Z5749,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2130 u97 97),(R Z6910 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z3104 u116 116)⟩,⟨⟨Z377,Z4757,Z377,Z377⟩,⟨(R u85 Z1506 85),(R Z5964 u74 74),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2279 112),Z7099,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3333⟩,⟨⟨(R Z666 u69 69),Z5147,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6316,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2410 48),Z7414,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3589⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5508,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1946 u34 34),(R (R Z6632 u52 52) u116 116),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2924 113),(R (R Z7805 u52 52) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4355,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u25 Z1312 25),Z5808,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2165,(R (R Z6953 u52 52) u116 116),Z2165,Z2165⟩,(R Z3156 u117 117)⟩,⟨⟨Z478,Z4901,Z478,Z478⟩,⟨(R u96 Z1548 96),Z6074,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2319,(R (R Z7161 u52 52) u116 116),Z2319,Z2319⟩,Z3395⟩,⟨⟨Z721,Z5230,Z721,Z721⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6372,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u48 Z2471 48),Z7494,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3656⟩,⟨⟨Z1001,Z5577,Z1001,Z1001⟩,⟨(R u55 Z1993 55),Z6717,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2983,Z3864⟩⟩,⟨⟨⟨Z289,Z4483,Z289,Z289⟩,⟨(R u25 Z1375 25),Z5832,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R Z2214 u11 11),Z7013,(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R u55 Z3225 55)⟩,⟨⟨(R u75 Z558 75),Z5007,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1599 96),Z6142,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2343,(R Z7214 u74 74),Z2343,Z2343⟩,Z3451⟩,⟨⟨(R u75 Z768 75),Z5304,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1814 u97 97),Z6422,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7546 u52 52) u116 116),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3710⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5644,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2030,Z6793,Z2030,Z2030⟩,Z3009,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u54 Z1111 54),Z5651,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u48 Z2044 48),Z6804,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3032⟩,⟨⟨(R Z295 u69 69),Z4527,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u75 Z1406 75),Z5843,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2223,Z7020,Z2223,Z2223⟩,(R Z3258 u119 119)⟩,⟨⟨(R u75 Z563 75),Z5060,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u96 Z1604 96),Z6160,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R Z7224 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3463⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5312,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1839 u34 34) u52 52),Z6444,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z7556 u52 52) u116 116),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4151,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1191,Z5727,Z1191,Z1191⟩,⟨Z2084,Z6888,Z2084,Z2084⟩,Z3052⟩,⟨⟨Z346,Z4679,Z346,Z346⟩,⟨(R u96 Z1456 96),Z5866,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),Z7075,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3319⟩,⟨⟨Z634,Z5120,Z634,Z634⟩,⟨(R u96 Z1648 96),(R Z6221 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7280 u52 52) u74 74) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3515⟩,⟨⟨Z925,Z5459,Z925,Z925⟩,⟨Z1899,Z6600,Z1899,Z1899⟩,⟨(R u55 Z2797 55),(R (R Z7776 u52 52) u116 116),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3773⟩⟩,⟨⟨⟨Z185,Z4279,Z185,Z185⟩,⟨(R u96 Z1247 96),Z5772,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,Z6932,Z2136,Z2136⟩,Z3121⟩,⟨⟨Z386,Z4779,Z386,Z386⟩,⟨(R u32 Z1520 32),(R (R Z6008 u52 52) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z7142,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3351⟩,⟨⟨Z676,Z5185,Z676,Z676⟩,⟨(R u98 Z1751 98),(R (R Z6326 u52 52) u116 116),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u112 Z2431 112),(R (R Z7455 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3616⟩,⟨⟨Z972,Z5540,Z972,Z972⟩,⟨Z1959,(R (R Z6662 u52 52) u116 116),Z1959,Z1959⟩,⟨(R Z2942 u89 89),(R (R Z7820 u52 52) u116 116),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3849⟩⟩,⟨⟨⟨Z261,Z4375,Z261,Z261⟩,⟨Z1333,Z5814,Z1333,Z1333⟩,⟨(R u98 Z2179 98),Z6963,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u54 Z3175 54)⟩,⟨⟨(R u75 Z541 75),Z4913,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1559 96),Z6096,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2330,(R Z7195 u74 74),Z2330,Z2330⟩,Z3418⟩,⟨⟨Z740,Z5263,Z740,Z740⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6380 u52 52) u116 116),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2476 112),Z7531,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3666⟩,⟨⟨Z1018,Z5597,Z1018,Z1018⟩,⟨Z2010,Z6740,Z2010,Z2010⟩,Z2990,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1124 85),Z5671,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2050 48),(R (R Z6850 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3037⟩,⟨⟨Z308,Z4583,Z308,Z308⟩,⟨(R u32 Z1425 32),Z5849,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2227,(R (R Z7026 u52 52) u116 116),Z2227,Z2227⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z590 u11 11),Z5067,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1608 96),(R Z6176 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7259 u52 52) u74 74) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3489⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5346,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1846 98),Z6571,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2616 113),Z7598,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩,⟨⟨⟨Z158,Z4171,Z158,Z158⟩,⟨(R u32 Z1218 32),Z5738,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,(R (R Z6895 u52 52) u116 116),Z2110,Z2110⟩,(R Z3077 u52 52)⟩,⟨⟨(R Z352 u69 69),Z4715,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1466,Z5871,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z7086,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3323⟩,⟨⟨Z651,Z5131,Z651,Z651⟩,⟨(R u96 Z1652 96),(R Z6228 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z7402,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3557⟩,⟨⟨(R Z932 u81 81),Z5482,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6608 u52 52) u116 116),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z7784 u52 52) u116 116),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3816⟩⟩,⟨⟨⟨Z189,Z4319,Z189,Z189⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5788,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2143,(R (R Z6940 u52 52) u116 116),Z2143,Z2143⟩,Z3138⟩,⟨⟨Z405,Z4831,Z405,Z405⟩,⟨(R u32 Z1531 32),(R Z6034 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,Z7149,Z2304,Z2304⟩,Z3376⟩,⟨⟨Z689,Z5192,Z689,Z689⟩,⟨(R u98 Z1755 98),Z6344,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u112 Z2435 112),(R (R Z7462 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3620⟩,⟨⟨(R Z983 u81 81),Z5561,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1977,(R (R Z6670 u52 52) u116 116),Z1977,Z1977⟩,Z2962,Z3857⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4419,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5824,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2200,Z7002,Z2200,Z2200⟩,(R Z3205 u118 118)⟩,⟨⟨(R u75 Z547 75),Z4926,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1574 32),Z6112,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,(R Z7201 u74 74),Z2335,Z2335⟩,Z3436⟩,⟨⟨(R Z749 u11 11),Z5269,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1798,Z6396,Z1798,Z1798⟩,⟨(R u112 Z2480 112),Z7537,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3675⟩,⟨⟨Z1036,Z5623,Z1036,Z1036⟩,⟨Z2021,(R Z6757 u74 74),Z2021,Z2021⟩,Z2995,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4115,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1147 u118 118),Z5684,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2065 112),Z6867,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3044⟩,⟨⟨(R Z321 u3 3),Z4623,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1432 32),Z5855,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2231 75),(R Z7044 u74 74),(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z611,Z5071,Z611,Z611⟩,⟨(R u32 Z1636 32),(R Z6184 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R Z7265 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3496⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5396,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u98 Z1859 98),Z6575,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u54 Z2749 54),(R (R Z7612 u52 52) u116 116),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4211,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z5744,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2121,(R Z6904 u74 74),Z2121,Z2121⟩,Z3094⟩,⟨⟨Z357,Z4733,Z357,Z357⟩,⟨(R Z1490 u21 21),(R (R Z5930 u52 52) u116 116),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2273 112),Z7092,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3327⟩,⟨⟨Z660,Z5144,Z660,Z660⟩,⟨(R u96 Z1656 96),Z6298,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z7408,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3566⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5504,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1933,Z6628,Z1933,Z1933⟩,⟨(R (R (R Z2888 u116 116) u118 118) u119 119),Z7800,(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R (R Z2888 u116 116) u118 118) u119 119)⟩,Z3822⟩⟩,⟨⟨⟨Z193,Z4339,Z193,Z193⟩,⟨(R u25 Z1309 25),Z5800,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R Z2157 u34 34),Z6950,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R Z3152 u117 117)⟩,⟨⟨Z471,Z4877,Z471,Z471⟩,⟨(R u32 Z1535 32),Z6048,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z7156,Z2314,Z2314⟩,Z3384⟩,⟨⟨Z705,Z5223,Z705,Z705⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6366,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u48 Z2461 48),(R (R Z7478 u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3651⟩,⟨⟨Z989,Z5573,Z989,Z989⟩,⟨(R u55 Z1989 55),Z6708,(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R (R Z2971 u50 50) u57 57),Z3861⟩⟩,⟨⟨⟨Z286,Z4455,Z286,Z286⟩,⟨Z1360,Z5828,Z1360,Z1360⟩,⟨(R Z2211 u11 11),Z7008,(R Z2211 u11 11),(R Z2211 u11 11)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u75 Z554 75),Z4984,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u32 Z1579 32),Z6136,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,(R (R (R Z7209 u52 52) u74 74) u116 116),Z2340,Z2340⟩,Z3446⟩,⟨⟨Z765,Z5293,Z765,Z765⟩,⟨Z1810,Z6416,Z1810,Z1810⟩,⟨(R u112 Z2484 112),Z7543,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3704⟩,⟨⟨(R Z1040 u116 116),Z5634,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2027 u119 119),Z6784,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2999,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4135,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1177 85),Z5704,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2073 112),Z6883,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3048⟩,⟨⟨Z332,Z4643,Z332,Z332⟩,⟨(R u96 Z1446 96),Z5862,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,(R Z7052 u74 74),Z2236,Z2236⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z622,Z5083,Z622,Z622⟩,⟨(R u96 Z1644 96),(R Z6206 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),(R Z7271 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3505⟩,⟨⟨Z920,Z5415,Z920,Z920⟩,⟨(R Z1892 u53 53),Z6590,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7769,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z3765⟩⟩,⟨⟨⟨Z180,Z4251,Z180,Z180⟩,⟨(R u96 Z1241 96),Z5752,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2131 u97 97),(R (R (R Z6911 u52 52) u74 74) u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3105⟩,⟨⟨Z378,Z4761,Z378,Z378⟩,⟨(R u85 Z1507 85),Z5970,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2280 112),(R (R Z7101 u52 52) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3335⟩,⟨⟨(R Z668 u69 69),Z5164,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6318,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2411 48),Z7416,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3595⟩,⟨⟨Z967,Z5524,Z967,Z967⟩,⟨(R u98 Z1951 98),Z6642,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2927 113),(R (R Z7806 u52 52) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4359,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u25 Z1315 25),Z5809,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u98 Z2167 98),Z6956,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R Z3157 u117 117)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4903,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1549 96),Z6076,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,(R (R Z7162 u52 52) u116 116),Z2326,Z2326⟩,Z3397⟩,⟨⟨(R Z723 u74 74),Z5240,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6373,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u112 Z2472 112),(R (R Z7495 u52 52) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3658⟩,⟨⟨(R Z1014 u52 52),Z5582,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u55 Z1994 55),(R (R Z6725 u52 52) u116 116),(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z2984,Z3866⟩⟩,⟨⟨⟨Z290,Z4499,Z290,Z290⟩,⟨(R Z1385 u11 11),Z5833,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2215 u11 11),Z7014,(R Z2215 u11 11),(R Z2215 u11 11)⟩,(R u55 Z3228 55)⟩,⟨⟨(R u75 Z559 75),Z5028,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u96 Z1600 96),Z6144,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2344,(R Z7218 u74 74),Z2344,Z2344⟩,Z3452⟩,⟨⟨Z770,Z5305,Z770,Z770⟩,⟨(R Z1815 u97 97),Z6424,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2506 113),Z7550,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3715⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5645,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2035 48),Z6797,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3018,Z3995⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27702 ok27702)
