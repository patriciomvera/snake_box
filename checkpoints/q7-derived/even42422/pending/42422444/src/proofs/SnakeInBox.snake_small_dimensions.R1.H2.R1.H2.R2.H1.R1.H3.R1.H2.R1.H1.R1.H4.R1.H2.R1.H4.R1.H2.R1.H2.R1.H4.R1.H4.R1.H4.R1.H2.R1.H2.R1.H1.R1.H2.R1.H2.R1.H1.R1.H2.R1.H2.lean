import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s11816 : Store4 := (node (node (node (node (node (lf 1155209) (lf 126457663258823) (lf 3326245) (lf 9371900848231422787630)) (node (lf 972878685320454292) (lf 7852433491) (lf 7600761199080276983824) (lf 127552476479496)) (node (lf 1417261) (lf 6375989279) (lf 7896161310237346398232) (lf 115459727441956)) (node (lf 12416622761) (lf 1117027413064843444) (lf 7822203200455068467230) (lf 12416622761))) (node (node (lf 11611021453) (lf 120410416455883) (lf 3211591) (lf 7822347338732888768584)) (node (lf 8117414157133615890572) (lf 122609976631495) (lf 7896107262643771342864) (lf 127552879132686)) (node (lf 3154436111) (lf 1827037) (lf 8855148809891132719132) (lf 1933482)) (node (lf 12685107357) (lf 139654890217658) (lf 9298086841542593069086) (lf 12685107357))) (node (node (lf 113261375783055) (lf 1695823) (lf 3408241) (lf 9372026969911710318676)) (node (lf 160531650773029) (lf 16711884953) (lf 9297861658262689251352) (lf 15838904340)) (node (lf 11879702701) (lf 15638257831) (lf 9150395794262824747036) (lf 127557442535506)) (node (lf 12819325087) (lf 9445881521099733975230) (lf 7379517376979811090472) (lf 12819325087))) (node (node (lf 679963) (lf 14027448525) (lf 3408255) (lf 6051198663690790535176)) (node (lf 57727112224777) (lf 8389369947) (lf 8855220865286147522584) (lf 1933334)) (node (lf 9002857885867424645268) (lf 1080994217999302828) (lf 9298086840443081441308) (lf 9002857885867424645268)) (node (lf 1548473) (lf 3440913) (lf 9298239969427482083368) (lf 1548473)))) (node (node (node (lf 1351821) (lf 4899528713) (lf 3522857) (lf 9372080992216517935150)) (node (lf 120409073885339) (lf 119311307530389) (lf 9297861653864642740240) (lf 93467883782156)) (node (lf 130303739125925) (lf 17114587355) (lf 8855401009271242670104) (lf 11409866790)) (node (lf 138001394393259) (lf 69826975031351) (lf 7896017198347805163550) (lf 138001394393259))) (node (node (lf 13758734477) (lf 14631403723) (lf 3539273) (lf 8855392028460266979400)) (node (lf 999903581619609754) (lf 1777753) (lf 9298086833846011674640) (lf 93468420653076)) (node (lf 96218744414351) (lf 1810641) (lf 7379454319987958022172) (lf 16778870954)) (node (lf 16980091061) (lf 1711438235534327868) (lf 9298113863140357341214) (lf 16980091061))) (node (node (lf 82209907429036952849072140) (lf 114912858300559) (lf 3449251) (lf 1318934)) (node (lf 1368103) (lf 138003542139035) (lf 6641539518842936737816) (lf 93468823339030)) (node (lf 11879686313) (lf 1908841) (lf 8855256896282189807644) (lf 135255500439656)) (node (lf 12819226783) (lf 1056893) (lf 9371765736944066543656) (lf 12819226783))) (node (node (lf 46731190542357) (lf 14027432137) (lf 5829855753602429288464) (lf 9126985736)) (node (lf 128104447402149) (lf 14832853205) (lf 7896026202248525037592) (lf 91269800181786)) (node (lf 135802505322663) (lf 8523751503) (lf 9150539909450900865052) (lf 135802505322663)) (node (lf 2105529) (lf 3375385) (lf 9297978763947629002798) (lf 2105529)))) (node (node (node (lf 22541666230281) (lf 128107132035271) (lf 3440961) (lf 9298086854736732602422)) (node (lf 119859250954395) (lf 1098997070630109332) (lf 6420223621556246741008) (lf 909808498118918158)) (node (lf 130304007577765) (lf 14967038111) (lf 9298239960631389061144) (lf 15839051814)) (node (lf 138001260044443) (lf 66528440393833) (lf 9371765731446508404766) (lf 138001260044443))) (node (node (lf 25840603766799) (lf 114912724082829) (lf 3318163) (lf 9298239987019668127816)) (node (lf 270365) (lf 5973385289) (lf 9371900831738748370960) (lf 6125057704176870785044)) (node (lf 855780697969049742) (lf 1884388) (lf 9297915703657241051164) (lf 115462009143366)) (node (lf 4228309039) (lf 139104664527069) (lf 9372026940224896368670) (lf 4228309039))) (node (node (lf 7674566190327676371080) (lf 999913480378695822) (lf 3391869) (lf 1392801)) (node (lf 100067236446375) (lf 122610245001371) (lf 9297870665461944008728) (lf 93469628743702)) (node (lf 16174686377) (lf 136904835915977) (lf 7822320292945868685340) (lf 16779214964)) (node (lf 466993) (lf 2105593) (lf 9298086847040151207976) (lf 466993))) (node (node (lf 47830836387863) (lf 16174948497) (lf 7822104113566684741648) (lf 7305649318299359805448)) (node (lf 8560118009301034123428) (lf 14832803997) (lf 7600959361861928157208) (lf 115459056353306)) (node (lf 1107989974287311014) (lf 13577380161131920359472) (lf 9298239962830412316700) (lf 1107989974287311014)) (node (lf 21743960136) (lf 3391773) (lf 9150485876150976970798) (lf 21743960136)))) (node (node (node (lf 11342585993) (lf 1044949476249747592) (lf 3195205) (lf 9298113876334496874550)) (node (lf 85837127663781805736230924) (lf 65426781003847) (lf 8855220860888101011472) (lf 909811796653850638)) (node (lf 6936768500368374268044) (lf 729169) (lf 6715326497336932417564) (lf 13288947782)) (node (lf 1126004372998013082) (lf 9445854497302006923448) (lf 8855337962174994251806) (lf 1126004372998013082))) (node (node (lf 1216014783430656015) (lf 130306155323533) (lf 3473761) (lf 9298239990318203011150)) (node (lf 1319069) (lf 16711885015) (lf 6715317487938654404632) (lf 8560036929110215540756)) (node (lf 7583703087) (lf 16443613413) (lf 7895990175650529263644) (lf 1933514)) (node (lf 8523341871) (lf 14093889002893308837950) (lf 7822203205952626606120) (lf 8523341871))) (node (node (lf 221205) (lf 5436465169) (lf 3506557) (lf 2105594)) (node (lf 1384489) (lf 138003407855771) (lf 9371702677753190219800) (lf 16778608662)) (node (lf 134702322458773) (lf 132507057627309) (lf 9371846795140289593372) (lf 16779149514)) (node (lf 1564861) (lf 3514795) (lf 9371900844932887904296) (lf 1564861))) (node (node (lf 84628054252200188107210772) (lf 14363033811) (lf 5829873768000938803216) (lf 1044928581165973512)) (node (lf 102816082665643) (lf 6376054863) (lf 9298059816646293913624) (lf 16778477594)) (node (lf 3825541145) (lf 1153054011328954544) (lf 7600815249972386922526) (lf 3825541145)) (node (lf 179226167279687) (lf 3490079) (lf 9371873826633658515502) (lf 179226167279687))))) (node (node (node (node (lf 1220745) (lf 126458200129735) (lf 3162407) (lf 9298122879135705120814)) (node (lf 972878685320454280) (lf 5704933397) (lf 7822122127965194256400) (lf 16778330120)) (node (lf 97318390292645) (lf 8523603999) (lf 8855392002071987912728) (lf 135250937036836)) (node (lf 16711622837) (lf 1135041811574325428) (lf 9297942726354516951070) (lf 16711622837))) (node (node (lf 112711552868493) (lf 119860593524939) (lf 3293511) (lf 8855365006862502707272)) (node (lf 86441664369572614550798358) (lf 135804116164807) (lf 8855337954478412857360) (lf 16778379278)) (node (lf 97318524510375) (lf 1827033) (lf 9371657643955939688476) (lf 2048170)) (node (lf 16980091067) (lf 138555311210682) (lf 9371873817837565493278) (lf 16980091067))) (node (node (lf 927837191354318991) (lf 44535523106831) (lf 3457393) (lf 9372081013107238862932)) (node (lf 99517413531813) (lf 12765570287955625000986) (lf 9371648634557661675544) (lf 134150351650836)) (node (lf 11879702697) (lf 16577781959) (lf 7379517370382741323804) (lf 134154512400466)) (node (lf 17114325179) (lf 1153061709118423230) (lf 7822239234749645635624) (lf 17114325179))) (node (node (lf 1220629) (lf 14027448521) (lf 3441023) (lf 6124985639985762959368)) (node (lf 89464347826477860678582280) (lf 8389369941) (lf 9297942723055982067736) (lf 16509747222)) (node (lf 65424633159703) (lf 1135039063399170220) (lf 7896161312436369653788) (lf 65424633159703)) (node (lf 1548465) (lf 3457297) (lf 9372026945722454507560) (lf 1548465)))) (node (node (node (lf 1351829) (lf 57729259986953) (lf 3359031) (lf 7896026217641687826484)) (node (lf 120409073901723) (lf 134705007206611) (lf 6198817656675055681552) (lf 137448348893196)) (node (lf 103915460059277) (lf 14967070879) (lf 9298122867041077215256) (lf 108862791794726)) (node (lf 138001394393243) (lf 140204444672231) (lf 7379517371482252951582) (lf 138001394393243))) (node (node (lf 112711552966797) (lf 14631420107) (lf 3359063) (lf 9298113886230101524552)) (node (lf 8191210140627843104910) (lf 5973401685) (lf 7896161305839299887120) (lf 9932292116)) (node (lf 105015105904783) (lf 1777873) (lf 7600815248872875294748) (lf 137453047726162)) (node (lf 12684992669) (lf 14020102025498824769596) (lf 8855401012569777553438) (lf 12684992669))) (node (node (lf 82209907429036952849072136) (lf 122609439695047) (lf 3187075) (lf 2105366)) (node (lf 30239724216359) (lf 122610245066955) (lf 7600770210677578252312) (lf 10334978070)) (node (lf 11879686289) (lf 62129453998121) (lf 9297978754052024352796) (lf 16779116648)) (node (lf 17114325167) (lf 1056881) (lf 7896107275837910876200) (lf 17114325167))) (node (node (lf 12147990677) (lf 16174948557) (lf 6420151563962208682000) (lf 7305604282303086018568)) (node (lf 97318121824393) (lf 14832853197) (lf 8855256894083166552088) (lf 11409768474)) (node (lf 104465954168998) (lf 8523751471) (lf 9371900838335818137628) (lf 104465954168998)) (node (lf 2105521) (lf 3424537) (lf 7600959373956556062766) (lf 2105521)))) (node (node (node (lf 40134926016521) (lf 128107668906183) (lf 3522881) (lf 9371873831031705026614)) (node (lf 119859250970779) (lf 1098999269653364884) (lf 8855193839290336739344) (lf 747675606019391502)) (node (lf 130304007577741) (lf 17114587343) (lf 9372026936926361485336) (lf 135251071254566)) (node (lf 855787295844155546) (lf 136905775554793) (lf 7600959365160463040542) (lf 855787295844155546))) (node (node (lf 43432789811215) (lf 130306960629963) (lf 3375457) (lf 7896161339924160348238)) (node (lf 270361) (lf 5973385241) (lf 9298239956233342550032) (lf 90169885884436)) (node (lf 855780147877691534) (lf 15906709733) (lf 9371702679952213475356) (lf 16778838086)) (node (lf 4228309023) (lf 9445872513900345000124) (lf 9372080983420424912926) (lf 4228309023))) (node (node (lf 7674638256168252850316) (lf 1712209) (lf 3416479) (lf 2105514)) (node (lf 126455515512999) (lf 138003676356763) (lf 6715371531134182948888) (lf 11140382742)) (node (lf 64324987297813) (lf 136904835915945) (lf 7896107269240841109532) (lf 16779231350)) (node (lf 1056825) (lf 2105585) (lf 9371873823335123632168) (lf 1056825))) (node (node (lf 47832447000599) (lf 50033618231379) (lf 7895891089861657165840) (lf 8560027915313891016712)) (node (lf 8560081976655523119240) (lf 16980353229) (lf 7822320290746845429784) (lf 127553684439066)) (node (lf 135252682399910) (lf 132507057856721) (lf 9372026939125384740892) (lf 135252682399910)) (node (lf 1630279) (lf 3490077) (lf 9298059828740921819182) (lf 1630279)))) (node (node (node (lf 900812294652559497) (lf 1044953874296258696) (lf 3293509) (lf 9371900852629469298742)) (node (lf 6936696433977169445004) (lf 47834326425623) (lf 9297942718657935556624) (lf 7748380186566983991310)) (node (lf 8707709976289488486540) (lf 1056849) (lf 7600770212876601507868) (lf 1654954)) (node (lf 8389107741) (lf 139105067032763) (lf 9298059819944828796958) (lf 8389107741))) (node (node (lf 113811198828687) (lf 130306960629901) (lf 3490145) (lf 8855401042256591503444)) (node (lf 1319065) (lf 14564368585) (lf 7600761203478323494936) (lf 108861583835156)) (node (lf 3288670225) (lf 15906676901) (lf 8855220867485170778140) (lf 16376217716)) (node (lf 8523341855) (lf 140204578889951) (lf 7895990182247599030312) (lf 8523341855))) (node (node (lf 679957) (lf 7583965257) (lf 3539325) (lf 6124958618387998687240)) (node (lf 22542605918217) (lf 138003407790235) (lf 7600842268271616311320) (lf 13288128534)) (node (lf 846777897163456660) (lf 139104127393965) (lf 7822347314543632957468) (lf 846777897163456660)) (node (lf 1564857) (lf 3547567) (lf 8855401018067335692328) (lf 1564857))) (node (node (lf 84628054252200188107210760) (lf 14631469267) (lf 6198808649475800924176) (lf 1107978975949275144)) (node (lf 11678351531) (lf 8523604055) (lf 7822347312344609701912) (lf 8560181047596826542106)) (node (lf 12416639157) (lf 2007157) (lf 7895963155152276619294) (lf 12416639157)) (node (lf 127008023109831) (lf 3178789) (lf 7896161322331974303790) (lf 127008023109831))))) (node (node (node (node (lf 1351817) (lf 126458200178887) (lf 3309863) (lf 9298239972726016966702)) (node (lf 1269787) (lf 7852433429) (lf 7895909104260166680592) (lf 8560235080896750436360)) (node (lf 97318390292621) (lf 14967070935) (lf 9298113859841822457880) (lf 16778559524)) (node (lf 16711622825) (lf 2023543) (lf 9371729702649489375262) (lf 16711622825))) (node (node (lf 11611119757) (lf 119860593524939) (lf 3342663) (lf 9298086864632337252424)) (node (lf 86441664369572614550765582) (lf 999917878962176198) (lf 9298059812248247402512) (lf 1107996568537972750)) (node (lf 97318524510351) (lf 1827025) (lf 6420223628153316507676) (lf 111063963353158)) (node (lf 12685058221) (lf 139654822838458) (lf 7896161313535881281566) (lf 12685058221))) (node (node (lf 113261375897743) (lf 5302181903) (lf 3506545) (lf 9298239994716249522262)) (node (lf 12148121765) (lf 121510733439179) (lf 6198817661073102192664) (lf 135249863294996)) (node (lf 11879702673) (lf 16577781927) (lf 7822239228152575868956) (lf 135254024044626)) (node (lf 12819292335) (lf 1153061708849987774) (lf 7896026211044618059816) (lf 12819292335))) (node (node (lf 5704458261) (lf 16174948559) (lf 3506559) (lf 81372987424776)) (node (lf 89464347826477860678565896) (lf 6241820701) (lf 6715425574329711493144) (lf 2048022)) (node (lf 93696104730989123407757334) (lf 1135037413527748780) (lf 8043735265026314502172) (lf 93696104730989123407757334)) (node (lf 2105533) (lf 3490065) (lf 9372080988917983051816) (lf 2105533)))) (node (node (node (lf 90169886736520) (lf 7047028745) (lf 3424567) (lf 7896107283534492270646)) (node (lf 119857371906203) (lf 134704738771093) (lf 7379409277394614468624) (lf 13557137420)) (node (lf 130304812884139) (lf 14967038159) (lf 9371909843336049639448) (lf 13557350438)) (node (lf 138001528610987) (lf 136905775440087) (lf 7600878300367170224158) (lf 138001528610987))) (node (node (lf 918828892453732493) (lf 1679437) (lf 3424599) (lf 8855401035659521736776)) (node (lf 999903581619609742) (lf 5973401673) (lf 8855391997673941401616) (lf 945837291111366676)) (node (lf 105015105872015) (lf 9445732885817342951584) (lf 7822176177757792567324) (lf 16779149482)) (node (lf 16980091053) (lf 139105067245805) (lf 9298122870339612098590) (lf 16980091053))) (node (node (lf 79724190736521) (lf 113813078204559) (lf 3219847) (lf 10805788698)) (node (lf 161631296618535) (lf 138003676356819) (lf 7895918115857467949080) (lf 747687700647411734)) (node (lf 16174686381) (lf 1621357445551554600) (lf 9371765730346996776988) (lf 2048236)) (node (lf 17114325151) (lf 2105599) (lf 7822347321140702724136) (lf 17114325151))) (node (node (lf 14295474325) (lf 14027432081) (lf 7379382255796850196496) (lf 8559982879317617229832)) (node (lf 101716168335497) (lf 16980353243) (lf 9150404799263056248856) (lf 108861986488346)) (node (lf 135252682408119) (lf 7583948847) (lf 8855401011470265925660) (lf 135252682408119)) (node (lf 9445588753034933305504) (lf 3522841) (lf 7822320302841473335342) (lf 9445588753034933305504)))) (node (node (node (lf 40134926082057) (lf 119310502125705) (lf 3547567) (lf 7896161326730020814902)) (node (lf 15944730714125) (lf 1098999269854716052) (lf 7379481334988652527632) (lf 9529638926)) (node (lf 130303739076749) (lf 14966972575) (lf 9372080980121890029592) (lf 1107996570148585510)) (node (lf 1126004373065261210) (lf 136905775554777) (lf 7822320294045380313118) (lf 1126004373065261210))) (node (node (lf 43433863553039) (lf 121509793849485) (lf 3408225) (lf 8855392031758801862734)) (node (lf 270353) (lf 14564384981) (lf 5829873772398985314328) (lf 8560027921910960783380)) (node (lf 1450033) (lf 16443580645) (lf 7600842270470639566876) (lf 14094516306)) (node (lf 8523341879) (lf 9445872513899808129212) (lf 6715398561528040243240) (lf 8523341879))) (node (node (lf 7674638256168252833928) (lf 5436465225) (lf 3441021) (lf 1654945)) (node (lf 126456052383911) (lf 138003407855819) (lf 7895963151853741735960) (lf 1392662)) (node (lf 134702591025317) (lf 136905372803273) (lf 8855337961075482624028) (lf 1107996572296069190)) (node (lf 1056817) (lf 3350935) (lf 7896161319033439420456) (lf 1056817))) (node (node (lf 47832447049751) (lf 120410953392339) (lf 8855121781696298680336) (lf 7305658325498614562824)) (node (lf 8560118005452542083208) (lf 14832738461) (lf 7896107267041817853976) (lf 15838953498)) (node (lf 3825655849) (lf 132507057856689) (lf 9372080982320913285148) (lf 3825655849)) (node (lf 47834058006599) (lf 3359007) (lf 7822347324439237607470) (lf 47834058006599)))) (node (node (node (lf 1155085) (lf 8560262142083443769480) (lf 3342661) (lf 9372026953419035902006)) (node (lf 8117414157133615939732) (lf 103367511432038939215052822) (lf 7600959357463881646096) (lf 13557153806)) (node (lf 8707709976289488437388) (lf 663585) (lf 7822131141761518780444) (lf 14094254162)) (node (lf 12685107381) (lf 140204578660539) (lf 7822347315643144585246) (lf 12685107381))) (node (node (lf 95668115996815) (lf 990906280989769868) (lf 3514795) (lf 9298122900026426048596)) (node (lf 1319057) (lf 16711885013) (lf 7822122132363240767512) (lf 13557202964)) (node (lf 7583703081) (lf 16577798375) (lf 9297942725255005323292) (lf 16510435446)) (node (lf 12819325111) (lf 140204578889919) (lf 9297942731852075089960) (lf 12819325111))) (node (node (lf 221207) (lf 5436416017) (lf 3359103) (lf 78074452492296)) (node (lf 57727112241189) (lf 8191345281055680184474) (lf 7822203197156533583896) (lf 1654806)) (node (lf 1098979476296204436) (lf 1135039063399366860) (lf 7896134290838605381660) (lf 1098979476296204436)) (node (lf 1564849) (lf 3178761) (lf 9298122875837170237480) (lf 1564849))) (node (node (lf 84628054252200188107194376) (lf 14631485651) (lf 6420169578360718196752) (lf 13557104648)) (node (lf 12483657899) (lf 6376054815) (lf 8855364980474223640600) (lf 111062084255780)) (node (lf 12416639145) (lf 1135043461982748884) (lf 9297915704756752678942) (lf 12416639145)) (node (lf 1035945575865450695) (lf 3195173) (lf 8855392014166615818286) (lf 1035945575865450695))))) (node (node (node (node (lf 1220749) (lf 7047028807) (lf 3424553) (lf 9372026949020989390894)) (node (lf 50029859676187) (lf 134704738771155) (lf 8855139796094808195088) (lf 909805199449767948)) (node (lf 130304007577771) (lf 14967070927) (lf 9371900836136794882072) (lf 8560181053094384680996)) (node (lf 16711622809) (lf 69827109511255) (lf 6715425577628246376478) (lf 16711622809))) (node (node (lf 13758603405) (lf 13826097355) (lf 3490121) (lf 7896161336625625464904)) (node (lf 122608365592719) (lf 1108007568621101254) (lf 7822347307946563190800) (lf 693635708220522516)) (node (lf 105015105904807) (lf 1810649) (lf 6715371533333206204444) (lf 127556906205288)) (node (lf 12685058205) (lf 1711438235534524508) (lf 8855392005370522796062) (lf 12685058205))) (node (node (lf 9346855575561) (lf 114912858300615) (lf 3539313) (lf 9372081014206750490710)) (node (lf 1026919682631073957) (lf 138003542139091) (lf 6420178589958019465240) (lf 16778428436)) (node (lf 16174686383) (lf 15503777959) (lf 7896026204447548293148) (lf 16778936402)) (node (lf 17114325175) (lf 1056895) (lf 9297978760649094119464) (lf 17114325175))) (node (node (lf 29139004497941) (lf 14027448465) (lf 5756068777307456864272) (lf 8559955857719852957704)) (node (lf 101716168335525) (lf 8389369885) (lf 7896017195049270280216) (lf 90170288537626)) (node (lf 135802102669479) (lf 925775) (lf 8855392004271011168284) (lf 135802102669479)) (node (lf 1515697) (lf 3522833) (lf 7822239238048180518958) (lf 1515697)))) (node (node (node (lf 1122313) (lf 99135754527527676485877768) (lf 3408193) (lf 7822347328837284118582)) (node (lf 981886983952629915) (lf 134705007206549) (lf 7822131135164449013776) (lf 115458116829196)) (node (lf 130303739125901) (lf 17114587351) (lf 9298140881439586730008) (lf 115459861659686)) (node (lf 138001528610971) (lf 1144050110474928310) (lf 9297978755151535980574) (lf 138001528610971))) (node (node (lf 1171471) (lf 130306155323595) (lf 3473755) (lf 9298122893429356281928)) (node (lf 270367) (lf 5973401625) (lf 9298113855443775946768) (lf 84672327663636)) (node (lf 792729753094504590) (lf 1892581) (lf 7895963154052764991516) (lf 13557612614)) (node (lf 1564735) (lf 139105067180253) (lf 9371909846634584522782) (lf 1564735))) (node (node (lf 114908697059465) (lf 122609439694991) (lf 3375485) (lf 17248239642)) (node (lf 161631833489447) (lf 138003676356811) (lf 8855148807692109463576) (lf 11006148630)) (node (lf 11879653521) (lf 136905372803303) (lf 7600959364060951412764) (lf 135256305746036)) (node (lf 1056829) (lf 2105597) (lf 7896134297435675148328) (lf 1056829))) (node (node (lf 30238650343447) (lf 16174948553) (lf 7600743184681767469072) (lf 90169080578056)) (node (lf 128105521160359) (lf 14832804045) (lf 9371765728147973521432) (lf 13557252122)) (node (lf 135252279746726) (lf 8523472943) (lf 9298122869240100470812) (lf 135252279746726)) (node (lf 21743894600) (lf 3375389) (lf 8855337970971087274030) (lf 21743894600)))) (node (node (node (lf 1188989886728962057) (lf 1044953874766045382) (lf 3178821) (lf 8855392018564662329398)) (node (lf 85837127663781805736280084) (lf 1761367) (lf 7822203192758487072784) (lf 111060204044302)) (node (lf 130304812884109) (lf 17114587295) (lf 6420178592157042720796) (lf 1062964971921096742)) (node (lf 1126003273486385306) (lf 136905641238745) (lf 7896107270340352737310) (lf 1126003273486385306))) (node (node (lf 43433863667727) (lf 130305886871693) (lf 3440993) (lf 9371909873022863589454)) (node (lf 1319071) (lf 14564384969) (lf 6420169582758764707864) (lf 91269397528596)) (node (lf 3288719401) (lf 15638241445) (lf 7822203199355556839452) (lf 15570911336)) (node (lf 4228243487) (lf 9445872510601273245884) (lf 7527055300772736909352) (lf 4228243487))) (node (node (lf 188437) (lf 7583965263) (lf 3473789) (lf 14094180434)) (node (lf 126456052433063) (lf 120410684874907) (lf 9297915701458217795608) (lf 127554758180886)) (node (lf 134702591025301) (lf 8855486620552901755048) (lf 9298059818845317169180) (lf 137453047988306)) (node (lf 96718788214909369626001440) (lf 3482023) (lf 8855392010868080934952) (lf 96718788214909369626001440))) (node (node (lf 13745439023113) (lf 119861130461395) (lf 9297843639466133225488) (lf 11409621000)) (node (lf 8560118009301034107016) (lf 1826911) (lf 8855337958876459368472) (lf 134150754304026)) (node (lf 3825655833) (lf 1153054011597586640) (lf 6715371534432717832222) (lf 3825655833)) (node (lf 179225630408775) (lf 3440927) (lf 9298086850338686091310) (lf 179225630408775)))) (node (node (node (lf 42333143965709) (lf 1044953874766045320) (lf 3162439) (lf 9372080996614564446262)) (node (lf 8117414157133615939724) (lf 119311441748167) (lf 7822320286348798918672) (lf 115458251046926)) (node (lf 1433647) (lf 106390194915959185433296928) (lf 7895918118056491204636) (lf 15570649192)) (node (lf 12685107373) (lf 139654890217690) (lf 7896134291938117009438) (lf 12685107373))) (node (node (lf 113260302041231) (lf 1062970472298815628) (lf 3211625) (lf 9298239993616737894484)) (node (lf 1351717) (lf 16711885001) (lf 7895909108658213191704) (lf 115458653700116)) (node (lf 7583703057) (lf 15638257863) (lf 9371729701549977747484) (lf 2048202)) (node (lf 12819325103) (lf 140204578693311) (lf 9371729708147047514152) (lf 12819325103))) (node (node (lf 679959) (lf 7583965201) (lf 3383707) (lf 666607513118081032)) (node (lf 57727112241161) (lf 6241869909) (lf 7895990173451506008088) (lf 14093533206)) (node (lf 1098981675319459988) (lf 1135039063399366828) (lf 8855364982673246896156) (lf 1098981675319459988)) (node (lf 2105535) (lf 3293455) (lf 9371909852132142661672) (lf 2105535))) (node (node (lf 828750302635262088) (lf 1744981) (lf 7379400270195359711248) (lf 115457848393736)) (node (lf 12483674283) (lf 8523604047) (lf 9371873814539030609944) (lf 13557334052)) (node (lf 16711622839) (lf 1135043461982748852) (lf 7379481342685233922078) (lf 16711622839)) (node (lf 117661570236615) (lf 3309861) (lf 9298113871936450363438) (lf 117661570236615))))))
set_option maxRecDepth 524288 in
private def p11816 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa660f8844b05311e2608087b48d270c14153429385aa1e241fd822a85230a4c19382908313017c34a410b821606221f9c23503310c0e02f869283cf02bc181409983360262093c1270f3901de3d3807681eb0f241f940f381ea079c07943a985ce0ea21e0c1ab0f6d02060c3808085e3070c1e0402585e200920b5c1dd03ce05aa0f1c1e703c6056a3dfc0cb00f6059420583e887570b9c1d542e185c20e9a3dec23704510ede1db83a28f77050408e40d38252034a3dbc02b01411e6e0a580548f1b080c1318204882b08a4130822a87fb0eb41d1434d841a0384208834d082a0ff2095c26506ed04960958125032d087e1918325043d0fee130832d04fa1e3413d43a5831a0adc1d240bd817a02dc126803e87df036c1fd8448812f025c05183f507dd0f861f0804a85770aec15a82028ebf0934113435786820d5a07cc345066103a6122872e81ab048c07c80e901f603f406a875f024e05ec3db43c186120e741e042b78396070c07f41c5838a1e6a100c227045608041028305056d1ee6084833b06c91ede0ce81968f6b047c07d47b3832202423d8c1910745028617a80a08f5f09bc1bb40d581d20d0406a47ad841207ba03bc34701ad005e03b80168f570b5413e47a981fe067c07d42b7856e07b2086c10d0313062407e402d821e110c01681a10112001c04e47a7868e03fc06987a581f606f40be879e8f4703fc3cf80fa8f430704056479f8292067c0cb479d81a21e6e0de80fe8f3302f405b8797825200f2179c35f06c206a417983b28f2b09940a383768f270cbc1b2879186be1e3e13583768f1b0ad43c5c30d03311e2616a82288ecb0704185808b015100860a5802085730ae41cc4081858202023afc337018d10ce07d81bf01f90cb617582ef04f5077e0ef8764858f077c163418b83be062a0f6c1df0ebd07660ef84328333077c196419783be07b20afc19703b206620aec15f03c2057205dc3770176051c3c3c10701f517261168241044d0c0e18181bb0b9112fe28f806f097d12e628c807109711e160c880fc8f070b5c11443fb87f603323c0c33906611dfe12687768efb043c07d477b88360f4a3bcc19101fd1dde11b82268843081c2104775889607da210c42103ed104e19d8330863f05fc1cc41d1816a0c7c20983d707d6012c0e8807c8ee7011401f8771828a01523b7c0610dd1103e20d840e8edb00d4025476b85b209f23b4c0a900891d960d2814103d91d8e104865c8ec308243364299853207e23aec33f040105ce1d183a1038e086a0b7c17303b605ba335c29703f1193e16c827a858f0b1c166832c8c9707740f3816c8b270cd419844c780be1b6a226c0610dd9112606d80c0887f017c369443d841a19aa21cc17d02d9062e0c5818f03d9104607080c0827304e42084099816202621e6c3cd0c950fce05883f2886f131c2c943f181620fc221ac2b30ec90ea61e483a88867060432740978162025a1dcc3c70771012605a804886e30f2c1b8407d816601f203cc0b300f101ee059807a87570f241d543a787920e9a213c43d084d0fe621e83f8885b1124216440d8892103220ac44d087d0c7e21c831e882710dc18f43d3886a0c7a1e8c433063d028e05780a2809702d402540a5815e02921e7c25b0ec10096012876284370f3410d437987a21d7202ac0bd00a9014605e8050813b02e404e4053817a014a04dc0b9013502b605b80ac815302dc054437787a60de205dc3d306ed020605d8080876f0f3c1db43c5879a0f121ccc3d1073102ae05b80aa87870f341e143c1879a0f021dac3cf07690ece1e783b2813f06ac04f44078892101a0ebc05f0d9d04ce0eb8415082504be09781dd026519660fb875b07f9114609480448887043c07e401981ee006401e44318252035a215c45103ed108622581ee87bf0a040f841eb88620f7a067c0df019d07a616b822a8043008408e41df83be0f3c1e684430cb10796226842083bf07ac0ef81e903ca10aa210c42103ed1d9e10381ee8ecb02c4034817900f91d8e03681ab01411d861e5813d06960dc210dc3090789086610c832b04351d7e13482eb0659028605c80a08753066c1d4464b86660c5c0e6833d078910a618f864b01490f8e18f83e300f10f9e09480fe87cb0f9c20a842887b310f41f2433d867a0cc204cc2e707b202621f9c2e703360fca10fc20503fe0cfc10f445f849a08aa22cc33906bd0fce04b83d987e60f6422c83aa87d711241f544118822075a1f0c3eb08920f82205c45f081502660cd80988c970fd421943e387d6112421b43d787ae0f8a1fac45f07e917ae0ac80070231110e1d081910c9510261eb844287b70f6c204445383f211460f8844b882e107a20dc45308a1100e218841a87db0f6c1f640c3818603c21eec40308960f72189c3cd06260cb22e4c31f0772117421945b584f20b72263c0350066131a2c9c4cb0062136a207c40f03ad15fe2c98035006615fa2c9c593006217aa0dcc5c9037216d204fc0b905ea00ac04f443b87b210ec18f445d88be11723aec2bf0731194e0a481a501860462328c3330661193e0d2814903d901fe05d807e8857194c32881ec810702ec04143f183360f2417381d70132103c22983f08847117c21544018862108a1fdc3fb08050f561ea84008c97193c02e864a87f7112c1fd44178896105a3adc44d0841) (ReplayFast.packedGroup 6 0xe9a051c5b301ea148a04bc2ab015e0bf40d983c7014604b41fa82e5012e073c1e843d387a60bf421b80750366028c1fb83f9081a11941f185d902ca180221bc54501ea18621e9c51d01ea16a21e3c3c905c60f1a1c7c0bb033f041c0ee819e84df0c9c195823c84d3060c0cb80cf0386059c1c78399064e1e8a10bc21704d209ba08ac1a5022a056a1e3c3d308360e9a1bac0b5055a12c203cc2ab00f10c8619082eb058d0dce0e581de83ab05d406581d486bf0eb40a6818b032e0e8c1d083bf077a0b241af832b06e60e621afc4d506ed0cf61d683a102ce0bac185808b05b9085e15f82168357059c1fe83bf03550bc613582f10b3a00c42fa42f1806600d42c0426b894e0cf424b419d886e11bc234803708d501ce25f84b900ea01cc25a412d8ac215d41b7853c81770ce41988339075a0d7c1be834f01760e8c1d0838b05e102ee1ba8307033a0ce41d6837d06be0d3c0968183017611640b340bb84d60f1c05d4375825a0c1c19c83ad06fa0d7c1ba819d069e060c273815a8b1b09542bb458b8b1a162c2c7856f85f209541e4857689cf0bac1358009047a0b6c05d437583060ce40b383fd038606740cb8375066211661c5839906460b1a0c9c2e505c615ba05dc37703ba02ec0c943c785d60b6c1e342f185e21e4a151c38b066107f61a182a303f9088e16a82228393001c004815a80830eb422c403f807e072402040e181b6038435c44b184ba0f4a14dc5450ac60e242b5420d85360834104870687e704dc008876c8583199c273866083730be417d85d2830f0b040c38398836306e40da81b10b7d0e061c083f3093d0e06009801109e50cf61b784b0862b1afc14086c280f301a403c41bb85f6173a0d3c1bb0771009e0d38026854b0c9419582a4860f0ce43ba41e383c6033a174c32f0701087619e833106860872056c315007602b215dc05f00b61a9a102c06100b20174356417786860a8c13e8279040a1e3418382e90576066203cc17700e601e2067c19d019d17161838261033113161058659082110f621e82070ec110f621e86fa812302343d08090804b193c16c8785032200940484403845a1082200c22d040107de200840303ee17240f7441385b61eca05bc2d704fa0b5c05b827a8153073405443e385f6131208dc11b082604620b2c175019605921f0c0b305ca01a41f141d5879e004c1a5876683a706cc18080a482bf06540af81bf01f5068e0d1819683a307440e981d500fb0f8403e43ab83360eaa21dc2ff04aa10ea2bbc0b105ce1dec1d444d5872e0662269c0af04b200cc18084288107061c1608082898709b426144c587120ee2037c4c500de135403a84d280df01bc03885c4898b15ec26280730aed04e61e58138812f0bf403a80968a8f06740df819689df0b6c3d8414f84ce053a276c6b101be1ad2274c66500b619fa06ec0dd040e19d2273c0dd0cc50a6e14d867081db0a043a340eb81d603b40cb44e5861e0a9a0d5c19d032d02de05b81aa872702dc1c940cf816e033a11cc0b7047109de05b8276852702dc1494231816e08c208bc0b7022d049605b812481ab02dc06a43fb816e0fea03bc0b700ed077e05b81de831702dc0c541ed816e07b2189c0b70625076605b81d8833302dc0cc4197816e065a261c0230f3512fe25f8546878f001c11e412d867204b205bc3c7098602dc32a43c7878e192205bc2d7016d02e62de85d1006e15f205bc0b701720232264c4c90c1a01c42c544c980e601bc2cb438789da13a41c384ee8987195c02f8648805300a408c41e58f5a106412281e487e7005423843dd8896064a1e3c05d0c990ece1038452829f053c02a420f83520eca0dec1f5041d05c60de817082f70dbc26140cf82f60fca00bc0cf01be0f7400b4317867e0cc2177c4c909c906ae17783c6824700f40d5804081530c5c05441038206048c07d444987060df415f818307310f1e15a84e687270ba415a8305033109be137835c819b05ec0bf837e8143036c22487890199009e013806b0141079e1e381e681330f2404c4335866a0e4a21cc43101a60f9c06b81bd08710a2e3cc828a8f470c8c16e419f833e064a0b3c3ad073d035e1a281290f32059c06b460b8f32182a3cfc3410b2503be1a080ee81af034c09480d70f4505a61268204825b0eb41b240ef8f3204a41f380d301f60634077879e81af05a409680d687270e4c1be4793875a0ff41d0879303ba086a3cec1cd07890b1e1d682c707f91e2e10a81fe8eeb0eb41c142c7873e0ae60e183c4851704a403b423b83060ae211cc2390475005e106801684ef0664163828b04ed080616d8228817b093405e820083570c5405441a1813606840d580fc87db0fb422d476781c60f6c223444b85b608aa212c209089510761038425083a07dc2e487668ce70a1c13b416782ce035a305c32f025210c406987a507cd112e3ba87ac8537081c33941f9841207da0e4c1c9015107c610381f108960a6c0fc4105820a03f211dc23b033108c61188199048e089a2c4c08901390fce0de8196846308c41f9421f84960a8410f409d834202722c3c39b03460eca273c22b082a1e2a272c60b0b0e01c427244c98992162403784e6899301d403984c8815b07240564117822e044c0cb430d83d20b5c3c1826104fa0c34128469b841207c2181c3030d350bbe17482ef0451)) (q (ReplayFast.packedGroup 6 0x1c604f80d9003601c405480b3002a06dc0da81cd03920be412a83c703a212ca0e4c55f039218e20e8c0b305f20f1c2b8860505ca01a401a81d0839b15b432281c9886a0fb41d441b5895a159c31f863b0c6a09741e481b4836f00541a586808153036400d814904ba02a425e85030a0a140427d83cb036b0be42bb40a984ba02d405485110a1206d427e40a980260d2c34280610cd901c604f8071029213cc27c84f509ee13c405a81c880fb052c0298197039a0112038c0b3013e073c05480370c52127c31386210c5617b42ca83cb05ce01c201bc2e500d200dc251862d0c62188c2f78599079201c60db807109a500de1e5807d092a12742468257036e00dc25080b305f201c4214407d827a05e4008857f04be01f20e7c47f0aaa153c2a985570aa2072612f81b585f204420d3c4f900d218aa0cfc52b0a5211ec296852f0a620be412a80b5078d063e03484ab094e12bc24f82f90b1905ee2438069095905961d480690c7d0526239846708de11b42b78476814b0ce41d68029060e0df40c1839906ba02941d1822102370c1c05d81a506720eb41be8183039209ba052c09706720eb41be8307030600a41cc83230571025e1838339075a0df40c180bb06ba00a41cc83a1014a067c04b40c58a860e242ac4097860e0ce41d6837d030602ec1ae802904760e6419383230742059c0528097034a065c0c6811902b209bc3d580c500ba046a09fc68f012a1afa08dc2bb0de1031610286ca814b059c1d683a1060e02ec19c837d03060b6c0c5811304dd0226044809e812f08dc2da4029875a0ce41ae8307017606941be818301f20e540a48097032e0ef41d08167031e0634067854703820bac2e2809f018600a416e81ed047206640fe8119023609b40ac838d0102006c01881930d5201ee0ce805d087a1322014c30706720eb41be818301760d741ca8149012e06940cb83bd07420634014807a80eb0aac0d9844f08ba0fd42058423077204fc06280af00ea02941e3829d02ca090c2fc40c58792148c2d880c50b4504fe1e486130a9a031430e4029834a02040ac8028827304fc0ea40498366026422b855d0a72121428f855307ae00dc09b825d009104b60d28183032e06bc1bd8139025a169431e863b0c2a158c05783c9075604f40ba819b081d04e60bd8175034e0ee42b586010c8619040cd8165081a02c409c41a788c2118c20d840d02ca14dc1d485fe82f7186c2f3836f0c1d04b60d28183032e06bc1bd808100c6056408c801d004604b42a280990c3104b603a8175091e14742d485a7027e0fc205cc0f101ba0ee4230846508360fe40d985dd0b8e15f405c85d100ea074a06ec5df0bca174c2f1853305560f24062c2570aed01ee1838339075a0df405d81a503060d741ca8149012e065c1de81670742063c18282f7064a03e4061809f05d617140e08547019e06bc1c2837b018a01ec07880790772177c26c85e50ba6178c15780b301b901e6230846308360fac0d985dd025a135c03c85c681e317642dc836f0b9901ee1c2817b016601ec00780150022087426184a1093a129425180f104d501ee0bc81a7036a01ec1f4845d077216443df8584836b0abc15985a4834f05e40da81cf034e118c1f5807b055e0acc31941cf82f218dc2fc8613055e1efa0dac179036a073c01b80a507ee0fac206807b02ca0abc1598614839f14fc30486010c0e0f24159825707c106d60d3836f08c60fac03d82af056617ea0bdc1b5096e05ec25d41b583ea06d426e836f0a0d06d605882e5036a079c0e782ab0a1a0dbc26f41f589fe136c1b584fc83cf095c289836f09c1073e1e381e70a2906d60da84cc818b0c1c19c83ad06fa02ec0d2818306ba0e540a48097032e0ef40b382cd0742063c182826906860c9417580f9018a008c11e41b589a2133c26580f184ae044206ec257078d031605d8307034a0ce41d6837d0306065c1d081c1019e059c17585c50a8e06340da819d018a03c4037821700361324106801501ba19e20dac30706720eb41be81830742151c05d81a5032e07040c7809f019e06342f58193808604540188690829308bc1198199059e0eec0b34031808606d434b819d05e200c40348149032506d6021807302d61a6404a86868063067417880690a36120401885348327145c019847c82d7067403482f0829306741788037006a01a423c41418cb6091433a40e185820384276409786720eb41be809705460e82088c2ab078d025e19c83310292025c05d81410222044c19c83ad06fa0e541c2835d060e06940c1837b07160d0c1c68167042e0e3c16480890b8a021411e815b04a6018c0b5863d0c5e191c0c982b103cd05ae07a855d0ada0db429c4149812e02ec0898339075a0df41ca835d0f020e2c1a1838d02ce085c1c782c9011602242e2823d0b56167c28f85af0b2e16b42d2825307960bfc051c2b10aed025e19c83ad06fa0e3c15183070176069419c83ad06fa060c088815b00c6193c042814902820e5407c838506ba0dec0b3833d05920b4c04481990b8a07b4129816b07a60aac04b81f50146073c0da83e308c2106c0d9858306de16820fac2ab015e0bf403a81f4812f0aac04b81cf015e0bf40fac3c70c2217a41b7861e839f162c28c4097812e028c0da83e305f60aac2308463083610b414e81b30b3607d42d041b385c6) (q (ReplayFast.packedGroup 6 0xdc06e801509660744322402f8792066c1d4845708b610240998045026e04ec24c401d80e600d2009c19d005e007409d801308ae06cc1d584bc805f02d4288836d09c500760a48473055611c2008c3ad060e0ce41be818300520cd41988341012e0d4418b835d072e0c8405180bb015e01c41a481a506f601f4011801d00c60f0404f8011079a070c1ce83c5032e0bdc09a80810036014c017819d00661024009804508e900ce22b842f014e143c04284c109a2142c16f8273010e0b0a009c3d70812012c022801309ed00be0298043016600bc0348033016a029c22b8409008a072431a4033828200cc02280c50196020a019c44508820f6420d804b07e6029c019858280d305ec02284410836029c08d80b480a70c7418d831900d205240c7802f00a6120a034c25d04be09643114011813e0c1c19c83ad06fa060c05d801d00c604541ae81a500520e5c19a8321014601f401183310682025c1a880af00e20d241bd8167010200441298199059e08f2029c31d00d2073c12d8255039100be1c0801500d2073a008c0630782060c03e81a500a604f40228075088e110401783db083602ac0ce817902b602fc0728381002a00440d984a480a7014c09d813702f611aa055c30b0382022c0554053818a014c041c0b10a75014e0ba80cb00a6157c1b7857280a7020c22a840701c60e0403485090a2213f417c8052818b13ac30b80690a91027e19c83ad06fa00a41cb8335062e026404f40b18bfa01a4270408382ca0eac28840758796020c02280b1088a110420d83ab016a02140d3808900d20b9421d8514806b00d403a8557091215c429e81390a95026618782b8803b00a41d68335003a0264052c167061e0b1a04cc01d06720eb41be8029072e0cd418b869281130acc15884f8810b18ac31f8619095e04e42ff408386e2111422083d9083602140d980830169021624183810095020e1b4857480eb06cc2b3855b06da14da01ac44f08ae0fd42048035008b04f41b840358abe152429084870066074a00ec339075a0df41838183017606941ae8029072e0cd419080a300fa008c1988341012e0d241bd8035003a094c192822f058e0e74044804500ea0a6c0d98457081216d40c5813506e215cc2a483890ad901d61d6833906ba0df40148397066a0c840518307030602ec0d2807d004600741178325058e00d41bd8074808b0eb419c835d06fa00a41cb83350642028c18381830176069401180a5058e0cc41a0831706f61c54022807581ea02142da40498ef20b72022c75500861a9409082450a69007619c83ad06fa0c1c0c180bb034a0d740148397066a0c84051807d004600d41988341012e0d44057807106f6066417b8045020e0c2416780890106006c11e801d021e045c08981af013204b403a8048813302641e480c4810702ec1d6833906ba041c0448029066a0c841be839703320b3c184804505ee0c1c0c181a5014601f4011803507920cc41a0809706a202bc038837b047a00740878117013206bc041867b018b0a6c0d982e30092115c20d80c508120f3c1ba848681070dec04c8043010601cc1c08695009201d40ce80150189041e1d6833906ba0df40148397066a0c841838183017606640b381ab077e044c083823d075a0ce41ae837d00520e5c19a832101460c1c05d81a507b9029e17081b307561592029c0b1079215dc08882ad0c5101161e6830b02cd008e136814b0046014c0cc8197014e011201ac30706720eb41be8183017601f4014833506620d0404b835106ba0e5c19080a3015e01c401a80b481bb04f408d8371088a109c06e40b58c4a18442fb84a9027218e201ac02906720eb41be833106a20d741cb83350642028c0578071069202d431884b30c8a18fc30282b104aa004c09d8035037a0f9402540b5875a0ce41be8029066a0cc41a8835d072e0c8405180af00e20d2405a811b86da126a05ac13d016a1114213825701bb0db42ff86030be60aac00981bc81730e8c18483a0816b095c1b840af86720d4c19840a384c21714189816680e30ce41d6837d00520e5c19a8071062e139404fc69302cd01c60148339075a0df40388351066101c603883ad060e0ce41be818306ba02ec1bd80a5013e094c13680a306e602a405785cf0af6172c2ea85dd060205c2057c0af05f20bf42bc40af815e04442e885e106da16f2057c5b90b9a0db42eb40a9815e02d424540a3813e094c0548029067202941d6830706fa060c19a8357012e0d7405d837b074201f404481b102e606e405c811b079203741c485270b82028c2e140dd81ba17620b9c5cf0bbe0da42ed417185620f1a04fc0290672029405483ad06ba0cd4190830706fa060c1ab8097072e02ec1bd819905ee0c2416983a1013e01f40d880b9047a007408a806302e2173c2dd836d0bb505c608d80990a660e24293411b8bca0e242e340a980520ce41d6835d066a0c84183837d030602ec0b383fd058e070c19281170479029601483ad06720d741e682790679025e0b8817280fb06fc0ef407180520ce41d6837d072e0d74117823303320b3c1154029875a0ce41ae8307017606941be818306f600a41cc81870476112419583230552025c1b980a5023608dc3d5844b013e01f403880a9033e1e741e281dd056e071c08c806f02b21aa434480950d9102a60ec82b70ca5) (ReplayFast.packedGroup 6 0x6202ac05f0dc90136395805f0db100f601e814f00aa192c0684041830203dc0ec816102a20102016c3e7025210e407d87a9016e0d040ca81db03ba049c0e080f7023a01343cb401d8f7a043c11b877d003a00b202bc0c3006900a637f802900da000c02b406d809e0b5c037866e803f09ec13e806d0512007a037c20904fa09ec14b827f08a501ae20081ee80cf112c1008063848208b4212401f803e0a9c188808c806700cc115404f83ae1c02011c023088500fe3bb877d046e043c042403b80561c12011c777046e1df43de810f00460212014c03b0dcd005e019806b044d0026050800182ee000400580f10002002419b8316801302f400080910516038c002800900161b740b180168003000438180290e2602e43a94029812201f405e4001800200a437f800100520414018c0b90e7d000600080310e720244126875f08be0b2c0f480a900f100c639c8091049a1d7c22f8075059607a411f804f007d0006003800100c6037a000c0010dc2041406480f3012202f4003816f02c6005c12680a30ebe117c03a82cb006202740f480fd046202043b2808302be0a7c0ae81e103fe01fc1bc806f00e60bbc0338386802f1af433e80170e6d041604880bd020a0a2c014870c820b024405e807d0e2100260148091049a1d7c22f8075059602dc01f800904da08fa014c091049a07a4014409d812209340f4875f043e130c01f407d868e0272031c09100c60cfc12681690eba0a8403e40bd8daa041c05b871a8053089c22f8777045e0b2c0148079053e1e2a051c091049a0b541154083817a0244126845f00ea089c05182cb007e09b4014829f050e07fc10a82bf00f21ddc04140bd817a0242052c76b05b20292065c6dd0016032a048c10501220a4c37241058dba024604880b705260412048c05d0dde1cfc3b582d90c9e0a84048806d0195041e02e86ea80c70c9c191829f00c5006e00d86f480af1acc02b86ce814f029c357410580ba1be2071c00b01c5020e197808281f30d04328409980b2026207ac0610111007e13a801e817302fc05c40f18dc6015c36240e58dca015c36340e38da6015c35b4015862a0054141874281c3131c39840df81961b7206ec00300b5034e05a871c80b7016c35f80570dbd033e03086ee8197015c35e40c583121a7a05cc02b011f023c37780b9004a1c6a05cc02b01431cd402f86dc811f017401586dc80770174367402b811e02e401d844b04020b6c1fd871d05b60804225802b0069023e149808f014202e406486f101961c72047c0b9007600d410082db08960fec38e403b814202e414986f0805706443bc8785007600ac04740b9818a02e2065c2db03221de41d2810502610316003805a81870804209802b0f09016e02d805f0d5502ee1ea841c8173028405a8089006b08043bc80350f0902d602f86d4806b00d427740b3821a065c0928786816308240fb407180c201c2057c27f04f5028603080a081571ef411b877708861df4087839b010902a6136803e814f016402e86aa81470b54051822b082a07ec125827681470a7c33940a1852601c204fc05d0db50276069843102fa07140b6409980ae1b2a04bc05d0db9024e3b7870e8113017c36540878df20174372408586ca0d8c199879480670924019406780ce0382041c2e906fa06a41da408185ea027203ec21100520664196822480f70e8c04c839e80f300fc02a877103ba1da203ac75f05d6117a031c33f0f1a018c101407180ba1b7a014c2cb005101ae119822f033101a636f805d0de1019633f805f0cd1018e10981988097091c025405385020a62025c22f044d012616d8092808b08241ef404387fe10140504037837e068a01ac1ad06b61eea019c24f033100c615b83c2805f08ac228876507cd00a61628198804f0dfc1c182bd063d00561bd801480470bb42c3401f854a0e4a00ec12f028a10cc098401b80ba1b8200ac2850629004e1d6837e80230eb419c837d017600440a6801306620d3c0954013860e02ec008814d06720eb41be8183034a065c01180cf0382005400982710f020d3c1bb401581760ce41d6837d002205341aa87ae80270eb418380bb034a0ce41be8183002205340cb80150026009c01181c302ce06340d7835f06b20dec1bb801b0652094c192838501f2030c0548331071a007408a8589010201bc07880790d12007c01483b906de06ea014c5df0bca06e4088401f8b6e149400f8490804f0ce41d6837d00220d3c2c9402386720eb41d083bd00360d3c198401b86ee0cac1cc4015839606fc1d04013817600441ac8339060e06941d6837d030605340cb835f06620d3c1bb8329064a0cac1cc80f9077a0d0c1c683a102ce063400e81150b12020400a801300621aa40c980d9003601ea009c0d90036010c1118023033a0bc4009802701be1b42013c0650cbd004e0ce801302d6132410386ba80470c0c06f865c803b06940ac827902321ddc16e40158086036400d86d70cf200540ce86a0802b0054264401380e601ac2c4401186720eb41be8029066a0e5c18b801101720a9c1d6830706720df40c18029066a0cc41a0809706ba0c841cb80110172066411783a304a60e8410d81dd035e02ec0d280a306e6008c11c83cd06a202bc0388349002602040ac827900920462009c37b004e004c0598179003a00bc05a80850112)))) (q (q (ReplayFast.packedGroup 5 0x1ce41868003005e1bd200cc0030029005e06e8010802b0264053401180221a7400980090022197400a82d70ec6006420c875b0cd609f200ac0c50023004c008800903e6005410480b701d210ac13f864f0e7d005601080128023005c00980650012082400a833900221cfc05883ff003e08b40f2401f83e6089c11482d104a2098c1328361020200f406080d906ae1d2a008c1f30022007c13f842a802b082400a8245085603b43a84015841207cc00f81f9083e105c0358014804302dc33e40178e9a005c00980090e7207cc00f879f00ae0804201871e802f004c00b874c803f090422580e8802f1ce400b872080330b5c057869a802f00d40558201046a0b6c0858191076d005639d80450e69004e00986ef01121bc414986f88027025c0388293010d0026004872f002a002405b8012802b0384004c009000201543a34013813e1bb2004c0090e320054398809f0025005626380098012000406940098012015c00080f500d1004e01282930ddd001e0068345000e005c14984390e3500360068015002e1cf400c800701f21bfc39b80010e5e1c6c09480ff0efa004c07d818d0e760404059839100da007c001867d098a0d9c1a6401f8e761a3437786ff02ba068435e8153012a150200cc007001a005c000876b0c9e0b64052807b056a0ebc00f8294802f1cfc00ac00705261c8c00380b70031003600687390526001a006c759000e00b43964007801a001c145871c801b001c14580b4800f034c006804f000e04a407d810107ce06343bc87a901ae03bc010877d0166004c03687450e821cc43a18207072200540018219002e19fc2f8836d06990056378809b002a0a4409f8568802f1d0433f84c50e61003600680d3025200840038779089a004c06b80ef0e9e1d2402986e2801b034c09480070ef200342264013804e04a41f3818d016601b43058013002d00360698129000e1de400680ce804f04a41f3818d0f52035c30580ef075a009a009c1570025005e09483e7031a02cc03687a90c1603bc1d680cd06fe0104068400d81a6001c010800d01de04a43bc80610de600cc37b400d81de182c1f381290efa06343d480d7002e0eb4013800c8043034c094800701f61ea4010877907ce0634091402781d6000c06881e3004d014e14081f08067081c029401780220a341478017059e00ca01ec0bb082100be02c86c0800f00bc00380190e5500be07a8007809a04a403b80550eae0154026805b0006001c09480ff005e035c21c8241007a0d040458229045a1cc42108740807b04a4228879704ce00f2036c18502fe034200cc12901fe10e43d48341032a076c0ee81270382) (ReplayFast.packedGroup 4 0x1cca005c019017200040268007004a032400e8003001e006c0068051003202e400080270242004408080fb037e007c09881470052002c345402980be006405c8746804f006405c86a2804b009400c401f837e007a00dc0010032001c001800f0efe093422f800d0ee61d9400d802581fe03f408f81010021006e00c80b90099006600c803b00321bfa008c3ef0005001600380050011003602580068017000c021800301b607ac023803906ce124a003c7390e421d34010801a800b040c084833b01f603f406a8005006e039c06381550021001619d81090f221ee2001c007000a000c07240078d0600160038027000a00260068008800b00941498005001613a2013c0250052009c0148293087e1c5a014c0190055009e0038025004e0a4c05580350125009e003802502120a4c3c28092804b0064003808f004a0034386402580121c32006c0d70019001e003802380321c8c01580b90df9001e3848007000a19da010c44b03221de40568048803b008c3bf801d076200fa00cc019019602dc00a401f828604c200ac00b00290066005805a802f07a4031878280230bcc1bb878f0652083c3dc4007800e0022006c00d001300240148009003e005c00880b70e7e009407c876b0c9e0a5c13f83b30e3d004600c8010803f005c004801103e6)) (q (ReplayFast.packedGroup 2 0x1caa005c00300ce1b62004c00b001a00443694005801e00140068009001e032c002c019000a002401080148033004400580e30d99003e00580bf00121b4c00780bf00120046005800300ba017c374870f002e0004385400f817e0024006c70d0017002c01880188017000c00c8023008602c400c800b0172) (q (ReplayFast.packedGroup 1 0x400280d28007004c002800b0e52002c050800700160024002800301f21dac3278727052e1c9413f820b08a5002e00287190016017c001801700ce) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11816 : (runProg 5 (evenMask 217) (s11816,get4 s11816 0) p11816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  intro h9 h25 h34 h50 h51 h53 h55 h66 h75 h89 h98 h117 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u55 (R u53 (R u49 Z2682 49) 53) 55)
  have u61 := (R u55 (R u53 (R u49 Z2692 49) 53) 55)
  have u37 := (R u55 (R u53 (R u49 Z2693 49) 53) 55)
  have u21 := (R u55 (R u53 (R u49 Z2694 49) 53) 55)
  have good : Claims4 f s11816 := ⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z1814 u67 67) u97 97),Z3496,Z5571⟩,⟨(R Z614 u75 75),(R u34 Z2144 34),Z4760,(R (R Z6833 u25 25) u89 89)⟩,⟨Z1095,(R u48 Z2410 48),Z5036,(R (R Z7515 u25 25) u89 89)⟩,⟨(R u96 Z1450 96),(R Z2996 u121 121),Z5228,(R u96 Z1450 96)⟩⟩,⟨⟨(R u66 Z285 66),Z1899,Z3644,Z5761⟩,⟨Z723,Z2226,Z4862,(R (R Z7122 u25 25) u89 89)⟩,⟨(R u55 Z1167 55),(R u112 Z2472 112),Z5069,(R (R (R (R Z7638 u21 21) u25 25) u54 54) u89 89)⟩,⟨(R u96 Z1548 96),(R (R Z3153 u117 117) u121 121),Z5290,(R u96 Z1548 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1977,Z3827,Z5849⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 Z2287 112),Z4919,(R (R (R Z7243 u25 25) u54 54) u89 89)⟩,⟨(R u96 Z1229 96),(R u113 Z2605 113),Z5124,(R (R Z7712 u25 25) u89 89)⟩,⟨(R u96 Z1601 96),Z3260,Z5353,(R u96 Z1601 96)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R u112 Z2058 112),Z3882,Z6750⟩,⟨Z1005,(R u48 Z2351 48),Z4975,(R (R (R (R Z7348 u25 25) u54 54) u75 75) u89 89)⟩,⟨Z1359,(R Z2783 u117 117),Z5170,Z1359⟩,⟨(R u96 Z1648 96),Z3394,Z5413,(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u34 Z1822 34),Z3515,Z5586⟩,⟨Z654,Z2166,Z4766,(R (R Z6920 u21 21) u75 75)⟩,⟨Z1128,(R u112 Z2430 112),Z5043,(R (R (R Z7567 u21 21) u25 25) u89 89)⟩,⟨Z1501,Z3018,Z5241,Z1501⟩⟩,⟨⟨(R u66 Z292 66),(R (R (R Z1922 u69 69) u97 97) u117 117),Z3660,Z5770⟩,⟨(R Z773 u75 75),Z2242,Z4881,(R (R Z7176 u21 21) u75 75)⟩,⟨Z1186,(R u112 Z2478 112),Z5078,(R (R (R Z7666 u21 21) u37 37) u61 61)⟩,⟨(R u96 Z1558 96),(R (R Z3182 u54 54) u61 61),Z5296,(R u96 Z1558 96)⟩⟩,⟨⟨Z377,Z2007,Z3861,(R (R (R Z6250 u25 25) u75 75) u89 89)⟩,⟨Z936,Z2331,Z4924,(R (R Z7295 u21 21) u75 75)⟩,⟨(R u96 Z1238 96),Z2628,Z5134,(R (R Z7721 u25 25) u89 89)⟩,⟨(R u96 Z1606 96),(R u48 (R u32 Z3280 32) 48),Z5362,(R u96 Z1606 96)⟩⟩,⟨⟨Z472,(R u112 Z2067 112),Z4734,(R (R (R Z6768 u25 25) u75 75) u89 89)⟩,⟨Z1019,(R u112 Z2375 112),Z4996,(R (R Z7412 u25 25) u89 89)⟩,⟨Z1404,(R u55 Z2795 55),Z5175,Z1404⟩,⟨(R u96 Z1654 96),Z3432,Z5530,(R u96 Z1654 96)⟩⟩⟩,⟨⟨⟨Z158,Z1850,Z3616,Z5685⟩,⟨(R (R Z669 u69 69) u73 73),(R Z2186 u98 98),Z4785,(R Z7045 u37 37)⟩,⟨Z1134,(R u112 Z2434 112),Z5052,(R (R (R Z7583 u25 25) u54 54) u89 89)⟩,⟨Z1512,Z3054,Z5257,Z1512⟩⟩,⟨⟨Z308,Z1954,Z3756,Z5784⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2253 48),Z4888,Z7202⟩,⟨(R Z1199 u119 119),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z5086,(R (R Z7698 u25 25) u89 89)⟩,⟨(R u32 Z1577 32),Z3201,Z5309,(R u32 Z1577 32)⟩⟩,⟨⟨Z401,(R Z2028 u119 119),Z3874,(R (R (R Z6450 u21 21) u25 25) u89 89)⟩,⟨(R (R Z983 u67 67) u81 81),Z2336,Z4935,(R (R Z7320 u21 21) u75 75)⟩,⟨(R u96 Z1245 96),Z2662,Z5150,(R (R (R Z7731 u25 25) u61 61) u89 89)⟩,⟨(R u32 Z1636 32),(R u112 (R u96 Z3309 96) 112),Z5395,(R u32 Z1636 32)⟩⟩,⟨⟨Z519,(R u112 Z2076 112),Z4744,Z6797⟩,⟨Z1037,(R u112 Z2387 112),Z5013,(R (R Z7437 u25 25) u89 89)⟩,⟨(R Z1411 u75 75),(R Z2866 u54 54),Z5188,(R Z1411 u75 75)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z3452,Z5548,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),(R Z1867 u98 98),Z3633,Z5691⟩,⟨Z697,Z2203,Z4822,(R Z7074 u37 37)⟩,⟨Z1142,(R u48 Z2465 48),Z5061,(R (R (R Z7634 u21 21) u25 25) u89 89)⟩,⟨(R Z1518 u89 89),Z3103,Z5273,(R Z1518 u89 89)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z1966,Z3761,Z5833⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2274 112),Z4909,Z7221⟩,⟨(R u32 Z1210 32),(R u113 Z2553 113),Z5109,(R (R (R (R Z7707 u25 25) u37 37) u54 54) u89 89)⟩,⟨(R u32 Z1581 32),(R Z3234 u61 61),Z5333,(R u32 Z1581 32)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R u48 Z2039 48),Z3878,(R (R (R Z6532 u25 25) u61 61) u89 89)⟩,⟨Z989,Z2340,Z4951,(R (R (R Z7342 u21 21) u61 61) u75 75)⟩,⟨Z1353,Z2776,Z5156,(R (R (R Z7811 u37 37) u54 54) u61 61)⟩,⟨(R u96 Z1643 96),Z3337,Z5402,(R u96 Z1643 96)⟩⟩,⟨⟨Z588,(R (R (R Z2133 u73 73) u97 97) u121 121),Z4751,(R Z6823 u21 21)⟩,⟨Z1070,(R u48 Z2406 48),Z5019,(R (R (R Z7443 u25 25) u61 61) u89 89)⟩,⟨(R u32 Z1430 32),(R Z2891 u119 119),Z5200,(R u32 Z1430 32)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3465,Z5565,(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z1815 u67 67) u97 97),Z3498,Z5575⟩,⟨(R Z616 u75 75),(R u34 Z2145 34),Z4761,(R (R (R Z6838 u25 25) u61 61) u89 89)⟩,⟨Z1122,(R u48 Z2411 48),Z5038,(R (R Z7520 u25 25) u89 89)⟩,⟨(R u96 Z1452 96),(R Z2997 u121 121),Z5233,(R u96 Z1452 96)⟩⟩,⟨⟨Z289,(R (R Z1918 u97 97) u117 117),Z3649,Z5764⟩,⟨Z747,Z2229,Z4864,(R (R (R Z7127 u25 25) u61 61) u89 89)⟩,⟨Z1175,(R u112 Z2473 112),Z5072,(R (R (R (R Z7642 u21 21) u25 25) u61 61) u89 89)⟩,⟨(R u96 Z1549 96),(R (R Z3156 u117 117) u121 121),Z5291,(R u96 Z1549 96)⟩⟩,⟨⟨(R Z350 u69 69),Z1984,Z3829,Z5852⟩,⟨Z920,(R Z2318 u61 61),Z4920,(R (R Z7245 u25 25) u89 89)⟩,⟨(R u96 Z1232 96),(R u113 Z2615 113),Z5128,(R (R Z7715 u25 25) u89 89)⟩,⟨(R u96 Z1602 96),(R Z3261 u119 119),Z5356,(R u96 Z1602 96)⟩⟩,⟨⟨Z459,(R u112 Z2061 112),Z3883,Z6751⟩,⟨Z1014,(R u48 Z2360 48),Z4977,(R (R (R Z7351 u25 25) u75 75) u89 89)⟩,⟨Z1380,(R Z2784 u117 117),Z5172,Z1380⟩,⟨(R u96 Z1649 96),Z3395,Z5414,(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1828,Z3572,Z5592⟩,⟨Z660,Z2168,Z4768,(R (R Z6931 u61 61) u75 75)⟩,⟨Z1129,(R u112 Z2431 112),Z5045,(R (R Z7579 u25 25) u89 89)⟩,⟨Z1502,Z3030,Z5248,Z1502⟩⟩,⟨⟨Z293,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3716,Z5772⟩,⟨Z774,(R u48 Z2243 48),Z4883,(R (R (R Z7177 u25 25) u75 75) u89 89)⟩,⟨Z1188,(R u112 Z2481 112),Z5080,(R (R Z7672 u21 21) u61 61)⟩,⟨(R u96 Z1559 96),(R Z3184 u54 54),Z5299,(R u96 Z1559 96)⟩⟩,⟨⟨Z378,Z2014,Z3866,(R (R (R Z6252 u25 25) u75 75) u89 89)⟩,⟨Z941,Z2332,Z4929,(R (R (R Z7296 u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1241 96),Z2647,Z5136,(R (R (R Z7722 u25 25) u61 61) u89 89)⟩,⟨(R u96 Z1607 96),(R u48 (R u32 Z3284 32) 48),Z5376,(R u96 Z1607 96)⟩⟩,⟨⟨(R u66 Z502 66),(R u112 Z2070 112),Z4737,Z6784⟩,⟨Z1021,(R u112 Z2376 112),Z4998,(R (R (R Z7423 u21 21) u25 25) u89 89)⟩,⟨(R (R Z1407 u75 75) u89 89),(R u55 Z2796 55),Z5177,(R (R Z1407 u75 75) u89 89)⟩,⟨(R u96 Z1656 96),Z3434,Z5543,(R u96 Z1656 96)⟩⟩⟩,⟨⟨⟨Z160,Z1852,Z3619,Z5686⟩,⟨(R (R Z670 u69 69) u73 73),(R Z2187 u98 98),Z4795,(R Z7055 u75 75)⟩,⟨Z1137,(R u112 Z2435 112),Z5053,(R (R Z7586 u25 25) u89 89)⟩,⟨(R Z1513 u89 89),Z3080,Z5269,(R Z1513 u89 89)⟩⟩,⟨⟨Z309,Z1958,Z3758,Z5817⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2255 48),Z4899,(R (R Z7204 u25 25) u89 89)⟩,⟨(R Z1200 u119 119),(R u113 Z2549 113),Z5087,(R (R (R Z7704 u25 25) u61 61) u89 89)⟩,⟨(R u32 Z1578 32),Z3207,Z5312,(R u32 Z1578 32)⟩⟩,⟨⟨Z403,Z2030,Z3875,(R (R (R Z6452 u21 21) u25 25) u89 89)⟩,⟨(R (R Z985 u67 67) u81 81),Z2337,Z4940,(R (R (R Z7321 u25 25) u75 75) u89 89)⟩,⟨Z1327,Z2663,Z5151,(R (R (R Z7732 u25 25) u61 61) u89 89)⟩,⟨(R u32 Z1638 32),(R u112 (R u96 Z3310 96) 112),Z5396,(R u32 Z1638 32)⟩⟩,⟨⟨Z522,Z2084,Z4745,Z6800⟩,⟨Z1038,(R u112 Z2388 112),Z5014,(R (R Z7438 u25 25) u89 89)⟩,⟨(R (R Z1412 u75 75) u89 89),Z2878,Z5189,(R (R Z1412 u75 75) u89 89)⟩,⟨Z1765,Z3456,Z5549,Z1765⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z1868 u98 98),Z3639,Z5692⟩,⟨Z718,Z2204,Z4824,Z7100⟩,⟨Z1145,(R u48 Z2468 48),Z5065,(R (R (R (R Z7635 u21 21) u25 25) u37 37) u89 89)⟩,⟨(R u32 Z1535 32),Z3141,Z5275,(R u32 Z1535 32)⟩⟩,⟨⟨Z346,Z1970,Z3762,Z5839⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2279 112),Z4913,(R (R Z7239 u25 25) u89 89)⟩,⟨(R u32 Z1218 32),(R u113 Z2555 113),Z5111,(R (R (R Z7709 u25 25) u37 37) u89 89)⟩,⟨(R u32 Z1582 32),Z3249,Z5334,(R u32 Z1582 32)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R u48 Z2047 48),Z3879,Z6735⟩,⟨Z992,Z2341,Z4971,(R (R (R Z7344 u25 25) u75 75) u89 89)⟩,⟨(R Z1354 u89 89),Z2780,Z5165,(R Z1354 u89 89)⟩,⟨(R u96 Z1644 96),Z3339,Z5404,(R u96 Z1644 96)⟩⟩,⟨⟨Z590,(R (R (R Z2134 u73 73) u97 97) u121 121),Z4752,(R Z6827 u21 21)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u48 Z2407 48),Z5029,Z7455⟩,⟨(R u96 Z1440 96),Z2946,Z5202,(R u96 Z1440 96)⟩,⟨Z1808,Z3488,Z5566,Z1808⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z1817 u67 67) u97 97),Z3505,Z5582⟩,⟨Z618,(R u34 Z2156 34),Z4762,Z6863⟩,⟨Z1124,(R u112 Z2428 112),Z5040,(R (R (R Z7521 u25 25) u61 61) u89 89)⟩,⟨(R u96 Z1457 96),Z2999,Z5234,(R u96 Z1457 96)⟩⟩,⟨⟨(R u66 Z290 66),(R (R Z1919 u69 69) u97 97),Z3651,Z5766⟩,⟨Z749,(R Z2237 u75 75),Z4866,(R Z7150 u37 37)⟩,⟨Z1177,(R u112 Z2474 112),Z5074,(R (R Z7652 u21 21) u37 37)⟩,⟨(R u96 Z1556 96),(R (R Z3157 u117 117) u121 121),Z5292,(R u96 Z1556 96)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u55 Z1996 55),Z3831,Z5858⟩,⟨(R u66 Z926 66),Z2326,Z4921,(R (R Z7246 u25 25) u89 89)⟩,⟨(R u96 Z1235 96),(R u113 Z2616 113),Z5131,(R (R Z7716 u25 25) u89 89)⟩,⟨(R u96 Z1603 96),(R Z3262 u119 119),Z5357,(R u96 Z1603 96)⟩⟩,⟨⟨(R u9 Z463 9),(R u112 Z2064 112),Z3885,(R (R Z6753 u25 25) u89 89)⟩,⟨Z1015,(R u48 Z2361 48),Z4979,(R (R (R (R Z7352 u25 25) u61 61) u75 75) u89 89)⟩,⟨Z1385,(R Z2785 u117 117),Z5173,Z1385⟩,⟨(R u96 Z1651 96),Z3397,Z5417,(R u96 Z1651 96)⟩⟩⟩,⟨⟨⟨(R (R u66 Z87 66) u98 98),(R u34 Z1834 34),Z3575,Z5666⟩,⟨(R (R Z666 u69 69) u73 73),Z2178,Z4774,(R (R (R Z6984 u25 25) u37 37) u89 89)⟩,⟨Z1130,(R u112 Z2432 112),Z5046,(R (R (R Z7580 u25 25) u37 37) u89 89)⟩,⟨Z1507,Z3033,Z5250,Z1507⟩⟩,⟨⟨(R Z297 u69 69),Z1924,Z3719,Z5775⟩,⟨(R Z775 u75 75),(R u48 Z2247 48),Z4885,(R Z7181 u75 75)⟩,⟨Z1191,(R u112 Z2487 112),Z5081,(R (R (R Z7681 u21 21) u54 54) u61 61)⟩,⟨(R u96 Z1560 96),Z3189,Z5301,(R u96 Z1560 96)⟩⟩,⟨⟨Z380,Z2016,Z3868,(R (R Z6306 u25 25) u89 89)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2333,Z4931,(R Z7307 u75 75)⟩,⟨(R u96 Z1242 96),(R (R Z2651 u50 50) u51 51),Z5137,(R (R (R (R Z7726 u25 25) u54 54) u61 61) u89 89)⟩,⟨(R u96 Z1608 96),(R u112 (R u96 Z3300 96) 112),Z5390,(R u96 Z1608 96)⟩⟩,⟨⟨(R u66 Z503 66),(R u112 Z2071 112),Z4741,Z6787⟩,⟨Z1023,(R u112 Z2377 112),Z4999,(R (R Z7435 u25 25) u89 89)⟩,⟨(R (R Z1409 u75 75) u89 89),(R u55 Z2797 55),Z5179,(R (R Z1409 u75 75) u89 89)⟩,⟨(R u96 Z1658 96),Z3439,Z5544,(R u96 Z1658 96)⟩⟩⟩,⟨⟨⟨Z161,Z1853,Z3620,Z5687⟩,⟨Z676,(R Z2188 u98 98),Z4816,(R (R (R Z7057 u25 25) u75 75) u89 89)⟩,⟨Z1140,(R u112 Z2436 112),Z5056,(R Z7610 u37 37)⟩,⟨(R Z1515 u89 89),Z3081,Z5270,(R Z1515 u89 89)⟩⟩,⟨⟨Z310,Z1959,Z3759,Z5819⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2269 112),Z4904,Z7209⟩,⟨Z1201,(R u113 Z2550 113),Z5107,(R (R (R Z7705 u25 25) u37 37) u89 89)⟩,⟨(R u32 Z1579 32),Z3208,Z5328,(R u32 Z1579 32)⟩⟩,⟨⟨Z405,(R u48 Z2035 48),Z3876,(R (R (R Z6502 u25 25) u37 37) u89 89)⟩,⟨(R (R Z986 u67 67) u81 81),Z2338,Z4946,(R (R (R (R Z7332 u21 21) u25 25) u75 75) u89 89)⟩,⟨Z1348,Z2671,Z5153,(R Z7774 u37 37)⟩,⟨(R u32 Z1640 32),Z3328,Z5397,(R u32 Z1640 32)⟩⟩,⟨⟨Z531,Z2110,Z4747,Z6809⟩,⟨Z1039,(R u112 Z2389 112),Z5015,(R (R (R Z7439 u25 25) u54 54) u89 89)⟩,⟨(R u32 Z1418 32),Z2879,Z5192,(R u32 Z1418 32)⟩,⟨Z1770,Z3460,Z5559,Z1770⟩⟩⟩,⟨⟨⟨Z247,Z1869,Z3641,Z5704⟩,⟨Z720,Z2214,Z4860,(R (R (R Z7120 u25 25) u37 37) u89 89)⟩,⟨Z1147,(R u48 Z2469 48),Z5066,(R (R (R Z7636 u21 21) u25 25) u89 89)⟩,⟨(R u96 Z1546 96),Z3147,Z5285,(R u96 Z1546 96)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z1972 u98 98),Z3763,Z5841⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2280 112),Z4914,(R (R (R Z7240 u25 25) u37 37) u89 89)⟩,⟨(R u32 Z1219 32),(R u113 Z2603 113),Z5113,(R (R (R Z7710 u25 25) u37 37) u89 89)⟩,⟨(R u96 Z1599 96),Z3250,Z5338,(R u96 Z1599 96)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R u48 Z2048 48),Z3880,(R (R Z6737 u25 25) u89 89)⟩,⟨Z993,Z2343,Z4972,(R (R (R (R Z7345 u25 25) u37 37) u75 75) u89 89)⟩,⟨(R Z1357 u89 89),(R Z2781 u117 117),Z5166,(R Z1357 u89 89)⟩,⟨(R u96 Z1645 96),Z3351,Z5406,(R u96 Z1645 96)⟩⟩,⟨⟨Z591,(R (R (R Z2135 u73 73) u97 97) u121 121),Z4754,(R (R (R Z6831 u25 25) u37 37) u89 89)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u48 Z2408 48),Z5032,(R (R Z7504 u21 21) u37 37)⟩,⟨(R u96 Z1444 96),(R Z2993 u121 121),Z5206,(R u96 Z1444 96)⟩,⟨(R Z1812 u97 97),Z3489,Z5568,(R Z1812 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u34 Z1821 34),Z3510,Z5583⟩,⟨Z622,Z2165,Z4764,(R Z6893 u37 37)⟩,⟨Z1125,(R u112 Z2429 112),Z5041,Z7533⟩,⟨(R u96 Z1458 96),Z3005,Z5235,(R u96 Z1458 96)⟩⟩,⟨⟨(R u66 Z291 66),(R (R (R Z1920 u69 69) u97 97) u117 117),Z3658,Z5768⟩,⟨Z770,(R Z2240 u75 75),Z4876,(R Z7173 u75 75)⟩,⟨Z1185,(R u112 Z2477 112),Z5076,(R (R Z7661 u21 21) u37 37)⟩,⟨(R u96 Z1557 96),(R (R Z3179 u54 54) u61 61),Z5294,(R u96 Z1557 96)⟩⟩,⟨⟨Z354,Z2004,Z3832,Z5862⟩,⟨(R Z931 u81 81),Z2327,Z4923,(R (R (R Z7247 u25 25) u61 61) u89 89)⟩,⟨(R u96 Z1236 96),(R u113 Z2617 113),Z5132,(R (R (R Z7717 u25 25) u61 61) u89 89)⟩,⟨(R u96 Z1605 96),(R u48 (R u32 Z3274 32) 48),Z5361,(R u96 Z1605 96)⟩⟩,⟨⟨Z471,(R u112 Z2065 112),Z4733,Z6758⟩,⟨Z1017,(R u48 Z2364 48),Z4985,(R (R Z7400 u25 25) u89 89)⟩,⟨Z1395,(R u55 (R u53 Z2790 53) 55),Z5174,Z1395⟩,⟨(R u96 Z1652 96),Z3399,Z5525,(R u96 Z1652 96)⟩⟩⟩,⟨⟨⟨Z141,Z1843,Z3615,Z5680⟩,⟨(R Z667 u73 73),Z2181,Z4777,(R (R Z6985 u25 25) u89 89)⟩,⟨Z1131,(R u112 Z2433 112),Z5049,(R (R Z7581 u25 25) u89 89)⟩,⟨Z1508,(R Z3051 u121 121),Z5256,Z1508⟩⟩,⟨⟨Z300,Z1953,Z3738,Z5777⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2249 48),Z4887,(R (R Z7191 u25 25) u89 89)⟩,⟨(R Z1197 u119 119),(R u113 Z2506 113),Z5082,(R (R (R Z7697 u25 25) u37 37) u89 89)⟩,⟨Z1572,Z3192,Z5302,Z1572⟩⟩,⟨⟨Z386,Z2018,Z3873,(R (R Z6308 u25 25) u89 89)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2335,Z4933,(R (R (R Z7309 u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1244 96),Z2659,Z5149,(R (R Z7730 u25 25) u89 89)⟩,⟨(R u32 Z1635 32),(R u112 (R u96 Z3306 96) 112),Z5391,(R u32 Z1635 32)⟩⟩,⟨⟨Z518,(R u112 Z2073 112),Z4743,(R (R Z6795 u25 25) u89 89)⟩,⟨Z1024,(R u112 Z2385 112),Z5001,(R (R (R Z7436 u25 25) u37 37) u89 89)⟩,⟨(R (R Z1410 u75 75) u89 89),(R u55 Z2807 55),Z5181,(R (R Z1410 u75 75) u89 89)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z3451,Z5547,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z1865 u98 98),Z3632,Z5689⟩,⟨Z694,Z2189,Z4819,(R (R Z7060 u37 37) u75 75)⟩,⟨Z1141,(R u112 Z2437 112),Z5059,(R Z7613 u54 54)⟩,⟨(R Z1517 u89 89),Z3092,Z5271,(R Z1517 u89 89)⟩⟩,⟨⟨Z320,Z1960,Z3760,Z5827⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2273 112),Z4907,(R (R Z7216 u25 25) u89 89)⟩,⟨(R u32 Z1206 32),(R u113 Z2552 113),Z5108,(R (R (R Z7706 u25 25) u37 37) u89 89)⟩,⟨(R u32 Z1580 32),Z3210,Z5331,(R u32 Z1580 32)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R u48 Z2038 48),Z3877,(R (R Z6506 u25 25) u89 89)⟩,⟨(R (R Z988 u67 67) u81 81),Z2339,Z4950,(R (R Z7337 u21 21) u75 75)⟩,⟨Z1349,Z2677,Z5155,(R (R Z7802 u37 37) u61 61)⟩,⟨(R u32 Z1642 32),Z3335,Z5399,(R u32 Z1642 32)⟩⟩,⟨⟨Z567,(R (R Z2130 u97 97) u121 121),Z4749,(R (R (R Z6818 u21 21) u25 25) u89 89)⟩,⟨Z1041,Z2401,Z5017,(R (R Z7441 u25 25) u89 89)⟩,⟨(R u32 Z1419 32),(R Z2887 u119 119),Z5196,(R u32 Z1419 32)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3463,Z5564,(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩⟩,⟨⟨⟨Z262,(R Z1870 u98 98),Z3642,Z5707⟩,⟨Z721,Z2217,Z4861,(R (R Z7121 u25 25) u89 89)⟩,⟨Z1148,(R u48 Z2471 48),Z5067,(R (R (R Z7637 u21 21) u25 25) u89 89)⟩,⟨(R u96 Z1547 96),(R (R Z3152 u117 117) u121 121),Z5286,(R u96 Z1547 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1976 u98 98),Z3794,Z5848⟩,⟨Z883,(R u112 Z2285 112),Z4915,(R (R Z7241 u25 25) u89 89)⟩,⟨(R u32 Z1221 32),(R u113 Z2604 113),Z5114,(R (R (R (R Z7711 u25 25) u37 37) u61 61) u89 89)⟩,⟨(R u96 Z1600 96),Z3253,Z5339,(R u96 Z1600 96)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R u48 Z2050 48),Z3881,(R Z6748 u75 75)⟩,⟨Z999,(R u48 Z2349 48),Z4973,(R (R (R Z7346 u25 25) u75 75) u89 89)⟩,⟨(R Z1358 u89 89),(R Z2782 u117 117),Z5168,(R Z1358 u89 89)⟩,⟨(R u96 Z1647 96),Z3388,Z5407,(R u96 Z1647 96)⟩⟩,⟨⟨(R Z612 u75 75),Z2136,Z4758,(R (R Z6832 u25 25) u89 89)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u48 Z2409 48),Z5035,(R (R (R Z7514 u25 25) u37 37) u89 89)⟩,⟨(R u96 Z1446 96),(R Z2994 u121 121),Z5225,(R u96 Z1446 96)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3495,Z5570,(R (R Z1813 u67 67) u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11816 ok11816)
