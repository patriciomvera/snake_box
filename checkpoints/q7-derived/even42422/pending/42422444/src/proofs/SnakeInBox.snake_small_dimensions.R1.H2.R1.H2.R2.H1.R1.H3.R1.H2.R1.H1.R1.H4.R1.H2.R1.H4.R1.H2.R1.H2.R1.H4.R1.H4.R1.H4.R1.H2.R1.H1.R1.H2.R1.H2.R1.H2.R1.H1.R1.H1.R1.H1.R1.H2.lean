import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s14266 : Store4 := (node (node (node (node (node (lf 57349) (lf 57729259970569) (lf 3227973) (lf 137452510462026)) (node (lf 1237015) (lf 8120901657) (lf 756694358065217564) (lf 1062930883168059412)) (node (lf 26941055131685) (lf 9298240007368016167116) (lf 1080983768276009050) (lf 108856349179942)) (node (lf 12416622745) (lf 16980599021) (lf 115458653700116) (lf 1126029657402867762))) (node (node (lf 13221666949) (lf 13758980293) (lf 3391835) (lf 675618011981463566)) (node (lf 119857371906186) (lf 2072789) (lf 810737553727979550) (lf 945837292588253204)) (node (lf 11879702701) (lf 16577896691) (lf 107761266884616) (lf 1062958370958917670)) (node (lf 8389107771) (lf 3318163) (lf 14093533220) (lf 1107994367903989830))) (node (node (lf 2885804043) (lf 185823237144659) (lf 3342709) (lf 1107963581578412046)) (node (lf 270361) (lf 1925283) (lf 1144008874291871788) (lf 1062931982680129558)) (node (lf 29140480991253) (lf 9298262528114529304756) (lf 74770146426888) (lf 9224254835848416624682)) (node (lf 12819325111) (lf 3424537) (lf 16778215462) (lf 12819325111))) (node (node (lf 10035244966473436872712) (lf 117112149942421) (lf 3383707) (lf 945837291111497748)) (node (lf 22542605918217) (lf 66527500509225) (lf 918834390481076278) (lf 1098986069003108388)) (node (lf 65424633258023) (lf 2056315) (lf 1098953083654569992) (lf 1098986069003108402)) (node (lf 1728707) (lf 3326251) (lf 111063828348996) (lf 1728707)))) (node (node (node (lf 1335429) (lf 50033081294923) (lf 3162443) (lf 15838576744)) (node (lf 118209782161559) (lf 1558312547588464714) (lf 819744752848519196) (lf 7453367392674450538516)) (node (lf 103365905588394) (lf 17114734799) (lf 1135043456478969976) (lf 129749620244518)) (node (lf 16711622809) (lf 2089087) (lf 10066640918) (lf 909834883848290372))) (node (node (lf 1543626759) (lf 1695823) (lf 3514795) (lf 78072305205262)) (node (lf 156134677938205) (lf 2072733) (lf 954855490918711336) (lf 1098959680724336660)) (node (lf 11879686313) (lf 16577880275) (lf 639585916427550728) (lf 1099008059235991590)) (node (lf 8389107741) (lf 3449251) (lf 16509747236) (lf 1107996566927245386))) (node (node (lf 11476787339) (lf 1089990970819895490) (lf 3449251) (lf 81366410887188)) (node (lf 1315075283132653572) (lf 15906676933) (lf 819754099167117364) (lf 107756703236132)) (node (lf 64325524299813) (lf 140204444672183) (lf 74770146443272) (lf 9002902914162754109482)) (node (lf 17114325151) (lf 3473693) (lf 115460130095146) (lf 17114325151))) (node (node (lf 11812348040) (lf 134704470204565) (lf 981874338628845584) (lf 765693303869227028)) (node (lf 12349472937) (lf 2056427) (lf 1116994973108994106) (lf 1098993765584617508)) (node (lf 135802505322647) (lf 1702429936633724986) (lf 9529769998) (lf 111057654333490)) (node (lf 1459212463588810756) (lf 3309875) (lf 134153572876356) (lf 1459212463588810756)))) (node (node (node (lf 1409359877) (lf 1486237360290619402) (lf 3539279) (lf 134156257230956)) (node (lf 84628054252200188107210760) (lf 2056411) (lf 927831143905607708) (lf 9224254823753788719124)) (node (lf 1433647) (lf 17114456239) (lf 13556596769) (lf 891820483057057830)) (node (lf 67623924949035) (lf 140204511772862) (lf 129752439291926) (lf 9003074065242245660740))) (node (node (lf 1122313) (lf 13893165199) (lf 3309933) (lf 882783599270068238)) (node (lf 12684861589) (lf 6376054815) (lf 810742501865848876) (lf 82466727837718)) (node (lf 8855234388183685070992) (lf 68727597867061) (lf 666607514191822856) (lf 1098971775351799850)) (node (lf 12685058221) (lf 3293455) (lf 13153894438) (lf 1099008059235991656))) (node (node (lf 13624500363) (lf 64327135158341) (lf 3342715) (lf 81370840072212)) (node (lf 2751782919) (lf 860199) (lf 954862087988478004) (lf 882798990016725028)) (node (lf 134153036562613) (lf 1144050111280234678) (lf 7231889363602151653384) (lf 945849387216158762)) (node (lf 1564849) (lf 3260709) (lf 137450362978346) (lf 1564849))) (node (node (lf 46732801155093) (lf 118211661586583) (lf 810737553325326360) (lf 765693307493105684)) (node (lf 1342097980676988938) (lf 15772246187) (lf 981896879892283468) (lf 882798990016725030)) (node (lf 3825639449) (lf 9372076526007534436538) (lf 129751902421006) (lf 1126010965704917042)) (node (lf 8412670170696942895236) (lf 3375425) (lf 13288407110) (lf 8412670170696942895236)))) (node (node (node (lf 4630683653) (lf 1679437) (lf 3293523) (lf 666610813532012558)) (node (lf 101165338640520) (lf 1794253) (lf 1080953531236483100) (lf 9224263830953043476500)) (node (lf 1450033) (lf 13577380161132188794928) (lf 78074452492296) (lf 1062957271447273510)) (node (lf 16845856939) (lf 3162371) (lf 409636) (lf 945864780378947654))) (node (node (lf 110511187435657) (lf 5436416017) (lf 3482023) (lf 891790798524825614)) (node (lf 12819095703) (lf 1990885) (lf 954857689941966892) (lf 891795196571336726)) (node (lf 168229171806259) (lf 1675407238955171892) (lf 675614713446580232) (lf 7748515309948968140842)) (node (lf 1564735) (lf 3277077) (lf 852006) (lf 1564735))) (node (node (lf 113810124972175) (lf 12544308436063486623764) (lf 3441021) (lf 765693303332323348)) (node (lf 10846928735012546469894) (lf 1612353544764571686) (lf 1116991674574110772) (lf 134148203626532)) (node (lf 31339772796967) (lf 113643749955257345633878072) (lf 882780300735184904) (lf 1125993373519118378)) (node (lf 104466222612656) (lf 3162411) (lf 15838576690) (lf 104466222612656))) (node (node (lf 117110136316053) (lf 5973401685) (lf 954852741401444376) (lf 891794094777843732)) (node (lf 8633859947400709554314) (lf 62129722466349) (lf 1135020366734786638) (lf 93465468026918)) (node (lf 12416639145) (lf 14020102025499227553852) (lf 93468420816916) (lf 134148204068914)) (node (lf 117661167575234) (lf 3506497) (lf 115462277578826) (lf 117661167575234))))) (node (node (node (node (lf 90117) (lf 110514274869385) (lf 3260741) (lf 14093713490)) (node (lf 10256777044239291965446) (lf 1794139) (lf 774708756574732316) (lf 1098959680723894292)) (node (lf 59926672416811) (lf 9298240007368016167084) (lf 1117012565295038554) (lf 111055640870950)) (node (lf 16711622837) (lf 16980549869) (lf 9932963860) (lf 1126034055449444402))) (node (node (lf 1006706695) (lf 130305886871749) (lf 3318163) (lf 675618016410648590)) (node (lf 119859250954378) (lf 1745053) (lf 918823944785068062) (lf 8707809040083765051412)) (node (lf 11879702697) (lf 16846332147) (lf 9127657480) (lf 115455700910118)) (node (lf 8389107765) (lf 3326211) (lf 852004) (lf 1126008766681907270))) (node (node (lf 5033287691) (lf 185823505580115) (lf 3252619) (lf 7231799298206673846292)) (node (lf 270353) (lf 1990819) (lf 810743601377476654) (lf 1107967979624923158)) (node (lf 64324987412517) (lf 2023543) (lf 882780298319003656) (lf 7453376411968333201450)) (node (lf 12819325103) (lf 3490073) (lf 11408916522) (lf 12819325103))) (node (node (lf 10035389090458612408328) (lf 16443416773) (lf 734172510832263184) (lf 81370840088596)) (node (lf 57727112241189) (lf 1941739) (lf 1135007172595253302) (lf 108858631045156)) (node (lf 65424633258007) (lf 69827377979483) (lf 1107960283043528712) (lf 1107993268392067122)) (node (lf 1613893) (lf 3162419) (lf 115461874925636) (lf 1613893)))) (node (node (node (lf 1335435) (lf 50032947060747) (lf 3244363) (lf 16375513192)) (node (lf 117659959230615) (lf 16846119123) (lf 837759151358033948) (lf 882786897804951572)) (node (lf 129754184655018) (lf 17114734767) (lf 1144052854756982908) (lf 134148203626534)) (node (lf 1531963) (lf 17114816759) (lf 108861718052886) (lf 945863680867319876))) (node (node (lf 2617368583) (lf 12322848423588720623630) (lf 3539297) (lf 1107963581577871374)) (node (lf 1279055281669775380) (lf 1135026967093543068) (lf 1080956280485314600) (lf 1107966880113295380)) (node (lf 11879686289) (lf 16846315731) (lf 639585920856735752) (lf 909820588183666730)) (node (lf 12685107381) (lf 3482023) (lf 16778215460) (lf 1108000964973756498))) (node (node (lf 13624270987) (lf 1089990970954113218) (lf 3506553) (lf 882786895388770324)) (node (lf 1315079681179164676) (lf 16443547845) (lf 900818892459933748) (lf 108856349081636)) (node (lf 64324987297813) (lf 136905775308983) (lf 882780298319020040) (lf 9076689890457726533674)) (node (lf 96718788214909369626001440) (lf 3490077) (lf 11409358890) (lf 96718788214909369626001440))) (node (node (lf 1220629) (lf 1761367) (lf 1134996725959720976) (lf 7231889370199221420052)) (node (lf 11812544648) (lf 1925323) (lf 1135009371618508858) (lf 1126015363751493668)) (node (lf 104465954168982) (lf 9372081034555501134042) (lf 9529868302) (lf 1062960569982206002)) (node (lf 1459212463857246212) (lf 3326259) (lf 137452107808836) (lf 1459212463857246212)))) (node (node (node (lf 2483101701) (lf 8634004080183119200394) (lf 3162451) (lf 137454792163436)) (node (lf 84628054252200188107194376) (lf 14698569931) (lf 954852741669879836) (lf 7748524305053594992660)) (node (lf 34637770743847) (lf 139654084772014) (lf 13557047370) (lf 909834881834975270)) (node (lf 11585104751533025091626) (lf 1056893) (lf 135249997512726) (lf 909835983359918150))) (node (node (lf 40134926082057) (lf 5436465229) (lf 3285391) (lf 9224254820455253835790)) (node (lf 1302559) (lf 8523603999) (lf 837764099630121004) (lf 7748515298953851863062)) (node (lf 32439284441139) (lf 66528305913909) (lf 666607514997129224) (lf 1107978974740758570)) (node (lf 12685058205) (lf 3408145) (lf 13288128550) (lf 1108015258624950376))) (node (node (lf 1171471) (lf 46734814781461) (lf 3375485) (lf 1062930883167944724)) (node (lf 3691372583) (lf 974919) (lf 963869287243235380) (lf 891806189405683748)) (node (lf 134152768102548) (lf 2039929) (lf 74773770420232) (lf 8707809052178392956970)) (node (lf 1548473) (lf 3309861) (lf 13153894450) (lf 1548473))) (node (node (lf 46732801187861) (lf 135804116164759) (lf 837759151089598488) (lf 8707628896098669903892)) (node (lf 1342104577746755594) (lf 1941613) (lf 1080976071694614604) (lf 891806189405683750)) (node (lf 8120639541) (lf 68727732084845) (lf 135249460641806) (lf 115455700910130)) (node (lf 8412670172895966150788) (lf 3408193) (lf 129755660517446) (lf 8412670172895966150788)))) (node (node (node (lf 4630814725) (lf 44535388921925) (lf 3342675) (lf 666610817155891214)) (node (lf 101165338624136) (lf 2072795) (lf 1116982328255512604) (lf 909808495569223700)) (node (lf 3288719405) (lf 13577380161131920359472) (lf 9127100424) (lf 1098986069003108390)) (node (lf 1126004373065261226) (lf 3227907) (lf 13153894436) (lf 9224317901636362715206))) (node (node (lf 110512261243017) (lf 7583965201) (lf 3178869) (lf 9224263827654508593166)) (node (lf 104464276177038) (lf 1876163) (lf 981879287706239020) (lf 909809595080851478)) (node (lf 1482805) (lf 136905641074869) (lf 9224047651573859532808) (lf 882798992432857130)) (node (lf 4228341815) (lf 3293461) (lf 15838576678) (lf 4228341815))) (node (node (lf 927828394321764490) (lf 14295916741) (lf 3473789) (lf 81367216209940)) (node (lf 1384489) (lf 7584161833) (lf 1135006073083625524) (lf 891820483057057828)) (node (lf 34638307680295) (lf 136905708437688) (lf 9224254817156718952456) (lf 9003074050948594499626)) (node (lf 1614019) (lf 3244331) (lf 16375513138) (lf 1614019))) (node (node (lf 810733705035423876) (lf 5973401673) (lf 981874339165716504) (lf 909808493555761172)) (node (lf 8633913990596238000266) (lf 68726792233005) (lf 1117009266760155220) (lf 1062942977795899430)) (node (lf 12416639129) (lf 14020102025498824900668) (lf 9932521492) (lf 135247849914418)) (node (lf 117661570228418) (lf 3522881) (lf 13556842570) (lf 117661570228418))))) (node (node (node (node (lf 141837671120900) (lf 13490487432) (lf 3293509) (lf 129756465823826)) (node (lf 100615985504407) (lf 52232909905995) (lf 783715955829489692) (lf 1125981278890770452)) (node (lf 59926403964965) (lf 9298226494919463764140) (lf 1135026963804553306) (lf 115454224252966)) (node (lf 12416524441) (lf 16980549821) (lf 129752305074196) (lf 7453376426261984362564))) (node (node (lf 1543577607) (lf 15906480325) (lf 3408225) (lf 882783596853903374)) (node (lf 1286173) (lf 2072781) (lf 1134996726899245086) (lf 9002956945263654748180)) (node (lf 11879702673) (lf 16443662547) (lf 5460875831733246869512) (lf 1098993765584617510)) (node (lf 4094009373) (lf 3350935) (lf 15838576676) (lf 9224471024023693590598))) (node (node (lf 5033517067) (lf 185823505596499) (lf 3408249) (lf 7748308132271480815636)) (node (lf 1400995) (lf 1089999767986520226) (lf 918829992434565166) (lf 1125982378402840598)) (node (lf 64324987412501) (lf 66528440148023) (lf 1098953083654012936) (lf 7748524317148222898218)) (node (lf 12819325087) (lf 3375389) (lf 107763548586026) (lf 12819325087))) (node (node (lf 9731948680) (lf 14295802005) (lf 810737552788455440) (lf 1062930883167961108)) (node (lf 57727112241161) (lf 16846266603) (lf 918836589504331834) (lf 1098987168514752548)) (node (lf 65425170161703) (lf 69827377979451) (lf 1125974681821446152) (lf 1126007667169984562)) (node (lf 1459212463857270853) (lf 3227955) (lf 13154189380) (lf 1459212463857270853)))) (node (node (node (lf 106663500660868) (lf 1486230763086635018) (lf 3293515) (lf 16509747304)) (node (lf 1253401) (lf 1794259) (lf 900809546141335580) (lf 8707745989688981749780)) (node (lf 129754989961386) (lf 17114685647) (lf 7527046293573482151976) (lf 135247849472038)) (node (lf 67624193450035) (lf 140204578889919) (lf 115458787917846) (lf 8707809066472044118084))) (node (node (lf 2617434119) (lf 13893198023) (lf 3359079) (lf 765690008958222350)) (node (lf 12684861589) (lf 6376087639) (lf 1134999476013858856) (lf 1125981278891212820)) (node (lf 16174686381) (lf 2007157) (lf 9224011622776840503304) (lf 945849385739501610)) (node (lf 12685107373) (lf 3514795) (lf 11408850982) (lf 1126015363751673938))) (node (node (lf 1400971) (lf 1744981) (lf 3187075) (lf 891794094777729044)) (node (lf 1315079681447600132) (lf 974953) (lf 918833290969448500) (lf 129749620146212)) (node (lf 134702859460757) (lf 1144050661371822294) (lf 1062924286098194440) (lf 9224263843047671382058)) (node (lf 1564861) (lf 3359007) (lf 129753781469226) (lf 1564861))) (node (node (lf 29139004497941) (lf 103367511432038939215052822) (lf 734172511369134104) (lf 7453250299084138692628)) (node (lf 12349415560) (lf 1925291) (lf 1144016570873266234) (lf 1126034055449444388)) (node (lf 135252682408119) (lf 9372081034555501134010) (lf 115458251046926) (lf 1098989367538040882)) (node (lf 7822338331541218279556) (lf 3359035) (lf 111063962566726) (lf 7822338331541218279556)))) (node (node (node (lf 4630585349) (lf 8634058123378647646346) (lf 3227987) (lf 137455329034356)) (node (lf 84122774184073) (lf 16846119123) (lf 963859940924637212) (lf 891794097059708948)) (node (lf 25841409253391) (lf 139653681889454) (lf 15838748780) (lf 945863679390810150)) (node (lf 16845873339) (lf 1056889) (lf 311332) (lf 9002920943954426413126))) (node (node (lf 110510650499205) (lf 5436448841) (lf 3408241) (lf 7453376396575170412558)) (node (lf 10551960982613844549646) (lf 12987084340326780502048) (lf 918828892922937388) (lf 9002893895968383074326)) (node (lf 168228903354419) (lf 68727329169461) (lf 666607518621007880) (lf 1125993373518676010)) (node (lf 16980091061) (lf 3457297) (lf 13556596774) (lf 9224471044914414518380))) (node (node (lf 25840603766799) (lf 64327135158293) (lf 3391869) (lf 1098959680723779604)) (node (lf 3154436103) (lf 974887) (lf 981883685752750132) (lf 93465468026916)) (node (lf 134153036538004) (lf 113643749955258445950812216) (lf 1098953083654127624) (lf 9002956957358282653738)) (node (lf 1548465) (lf 3326245) (lf 13556596786) (lf 1548465))) (node (node (lf 10182981059645284720644) (lf 135804116066455) (lf 878304192119652376) (lf 9002776801278559600660)) (node (lf 1342104577880973322) (lf 68727060930637) (lf 1135019267223158860) (lf 909820588183601190)) (node (lf 8120639513) (lf 14020102025499227619436) (lf 9932406804) (lf 1098993765584617522)) (node (lf 1630279) (lf 3440961) (lf 134153707094086) (lf 1630279)))) (node (node (node (lf 10000343173) (lf 59928551710789) (lf 3424597) (lf 9002677718788222386190)) (node (lf 14698373279) (lf 1794205) (lf 1134996726765027356) (lf 9002920916466635718676)) (node (lf 7583703087) (lf 16175177905) (lf 9127116808) (lf 1126007667169984550)) (node (lf 1548349) (lf 3260675) (lf 13288128548) (lf 1062958370959196230))) (node (node (lf 900812294652502148) (lf 1728595) (lf 3277173) (lf 909805197034340366)) (node (lf 270367) (lf 1876131) (lf 1080958479508570156) (lf 945838392099880982)) (node (lf 64325255864371) (lf 9298276040563618513108) (lf 74769341120520) (lf 8707746001783609655338)) (node (lf 4228341807) (lf 3277079) (lf 16375513126) (lf 4228341807))) (node (node (lf 927837190414786698) (lf 16443416787) (lf 3506557) (lf 882786895388786708)) (node (lf 26940786663461) (lf 8121032777) (lf 1144013272338382900) (lf 945863679390810148)) (node (lf 65425170161715) (lf 16712122552) (lf 909801898499457032) (lf 9224471008630530801706)) (node (lf 1630403) (lf 3260715) (lf 16509747250) (lf 1630403))) (node (node (lf 954848893111279748) (lf 5973401625) (lf 1134996726496591896) (lf 945837291111596052)) (node (lf 8633913991695749628042) (lf 1639371844329504812) (lf 1135023665269669972) (lf 1107978974740693030)) (node (lf 16711622839) (lf 139105067245805) (lf 107762072190996) (lf 137447141605426)) (node (lf 1646665) (lf 3547567) (lf 129755928952906) (lf 1646665))))) (node (node (node (node (lf 1138821) (lf 1663051) (lf 3342661) (lf 135254024044626)) (node (lf 118208171548823) (lf 67626072694859) (lf 810737553593761820) (lf 7305793440084505690132)) (node (lf 59926672416805) (lf 16175161551) (lf 1135039058432458864) (lf 6979731494)) (node (lf 16711622825) (lf 1139548161054703804) (lf 134150351650836) (lf 891820485338775620))) (node (node (lf 2617319431) (lf 129756131049668) (lf 3440993) (lf 891790796242862094)) (node (lf 1279055281669775380) (lf 1679517) (lf 810740302842593320) (lf 1062930883168501780)) (node (lf 16174686383) (lf 16846348531) (lf 5534662808028219293704) (lf 129749620686886)) (node (lf 8389107757) (lf 3416479) (lf 16375513124) (lf 945866979402203210))) (node (node (lf 1171595) (lf 1089988771796639938) (lf 3424633) (lf 9002686729286012026900)) (node (lf 29140078370853) (lf 16443613413) (lf 1135002774548742190) (lf 93461307244580)) (node (lf 64325255864357) (lf 140204444672215) (lf 765686706262556680) (lf 891806191687614506)) (node (lf 17114325179) (lf 3391773) (lf 111062083518506) (lf 17114325179))) (node (node (lf 11812348046) (lf 16443416725) (lf 918823943845543952) (lf 1098959680723795988)) (node (lf 57727112224777) (lf 15906726059) (lf 954865386523361338) (lf 115455700910116)) (node (lf 135802102669463) (lf 68727731871803) (lf 82472901722126) (lf 1098987168514752562)) (node (lf 1459208065542299652) (lf 3277107) (lf 129755526299716) (lf 1459208065542299652)))) (node (node (node (lf 1089541) (lf 1486237360156401674) (lf 3342667) (lf 16778215528)) (node (lf 84628054252200188107210772) (lf 1794251) (lf 918823944650850332) (lf 9002893894868871446548)) (node (lf 129754989985965) (lf 15772278959) (lf 11408850977) (lf 137447141163046)) (node (lf 67624193450027) (lf 17114816703) (lf 10067181590) (lf 1126007667170279492))) (node (node (lf 4765048839) (lf 13893197967) (lf 3244397) (lf 1098956382189010958)) (node (lf 1286293) (lf 6376087631) (lf 783720904101576748) (lf 9003074038853966594068)) (node (lf 16174686377) (lf 68727597867093) (lf 666607514057605128) (lf 1062942977795964970)) (node (lf 16980091067) (lf 3547567) (lf 409638) (lf 9003074072938827055186))) (node (node (lf 1663115) (lf 48933972369477) (lf 3244411) (lf 945837291111481364)) (node (lf 3691323431) (lf 860231) (lf 927840490224205876) (lf 134148203528228)) (node (lf 103366442524820) (lf 1117028513516011702) (lf 1125974681820905480) (lf 9002920928561263624234)) (node (lf 1564857) (lf 3178789) (lf 134151828045866) (lf 1564857))) (node (node (lf 46731190542357) (lf 135804116164807) (lf 774708756306296856) (lf 7748398204264028389396)) (node (lf 1400875) (lf 16846250155) (lf 954875282128011340) (lf 93461844148262)) (node (lf 1515577) (lf 9298289549712696230074) (lf 9530310670) (lf 1107996566926999602)) (node (lf 8412634141899923931268) (lf 3350935) (lf 115462009143366) (lf 8412634141899923931268)))) (node (node (node (lf 2483200005) (lf 8634058124478159274122) (lf 3277139) (lf 5534689832924518449166)) (node (lf 101165338640532) (lf 1794261) (lf 981874339434151964) (lf 9002902902068126203924)) (node (lf 11745452175) (lf 13577380161132188991536) (lf 93467146256426) (lf 107759119400998)) (node (lf 16845889723) (lf 1056881) (lf 11408850980) (lf 9076707920249398837318))) (node (node (lf 92919001391241) (lf 7583965261) (lf 3457393) (lf 7748524301755060109326)) (node (lf 10671546511) (lf 1925349) (lf 927836092177694764) (lf 9224254824853300346902)) (node (lf 168229171789875) (lf 1675405039931916340) (lf 9002677715489687502856) (lf 7453367404769078444074)) (node (lf 12684992669) (lf 3178773) (lf 14093533222) (lf 12684992669))) (node (node (lf 81605370723245044522893318) (lf 64327135043605) (lf 3416479) (lf 1125981278890655764)) (node (lf 3691307015) (lf 581671) (lf 1080962877555081268) (lf 108856349179940)) (node (lf 1499191) (lf 113643749955258445145505848) (lf 7453367386077380771848) (lf 1098971775352242218)) (node (lf 1515697) (lf 3309863) (lf 852018) (lf 1515697))) (node (node (lf 10182981059645553156100) (lf 135254360342678) (lf 918823944382414872) (lf 882786895388885012)) (node (lf 8633913991695816810658) (lf 68727060930605) (lf 1144026466477916236) (lf 945849385739436070)) (node (lf 12416639157) (lf 14020102025499227619388) (lf 9932423188) (lf 129749620686898)) (node (lf 113263121064130) (lf 3473729) (lf 135253218738246) (lf 113263121064130)))) (node (node (node (lf 13221568645) (lf 59928820162629) (lf 3359063) (lf 9224038647673139658766)) (node (lf 102265185861770) (lf 1745101) (lf 1144003926019784732) (lf 9076707892761608142868)) (node (lf 3288703017) (lf 16175169712) (lf 93467615510536) (lf 108858631045158)) (node (lf 4094124077) (lf 3293443) (lf 13556596772) (lf 1098987168515031110))) (node (node (lf 1138699) (lf 50033618231379) (lf 3309941) (lf 1098956382189453326)) (node (lf 270365) (lf 1990891) (lf 1135001675037114412) (lf 9002956946363166375958)) (node (lf 33538661834789) (lf 9298276040563618513076) (lf 765686706262540296) (lf 9002893906963499352106)) (node (lf 8523341855) (lf 3408153) (lf 16509747238) (lf 8523341855))) (node (node (lf 927837191354310794) (lf 14295916693) (lf 3539325) (lf 891794094777745428)) (node (lf 31338833174565) (lf 8121032745) (lf 837769597188259894) (lf 107759119400996)) (node (lf 30239992635415) (lf 16712106168) (lf 9076707886164538376200) (lf 945863679390810162)) (node (lf 1663171) (lf 3309867) (lf 16778215474) (lf 1663171))) (node (node (lf 954862087519248516) (lf 8120901717) (lf 734173611149213724) (lf 81370840186900)) (node (lf 1417261) (lf 1639378441399271468) (lf 1135024764781297750) (lf 107756703334438)) (node (lf 12416622761) (lf 16980599029) (lf 111060607123476) (lf 1099008059235991602)) (node (lf 57729259987013) (lf 3178821) (lf 134153975529546) (lf 57729259987013))))))
set_option maxRecDepth 524288 in
private def p14266 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x93403f47ed818a042c25a4007800e1fb2441c7cd10fd0afe15f82b7067a060c1a048818282033409b80ff031603ea43fc253048521061778117108121f6001843b887604da05ac2b3037e02d20dec1a906ed04360de81ca8217042c0ea810c90f705d41aa47d184821f440f4487985d608bc1094877850e207243ac2ed01f121ce2e985d490e30a1c3eec211048b1f7412247ef8802102c3f7484f85e2213a437c1eb10db1f44121434d87160d32429c06900ca0494429434b869605f2139c2730652091a435c18706bd21a617d8867815210a41bc4085810a025a432c27503f5055614c829f0491054e0aa81d302a50f1e00d83c703d11fc606287f090c70c9c3ed4861852a028242fc2ef033203ea42ec37710b711741e580a8909b0844114884d03f521660af813490af0bbc420485584e2092a424c0171091214e02480f890a3006c0f347c184a207a23dec7c70269109602287bd0f810ec621282fc80af0ec402b484f80a203ea3edc0c50fb5213613582449097006c0f548498296032a1ecc3ff07b10836022820c8813006c20443a5858e0b12106c3a50419211e17182c4908b1f5c07a4437803610da421c03500d12106026819901f920be0f1801b105d20fe01d81850135208614a8820907b008c1cd483b82c204d22e9c21d0ba520e61288666903f08742d841e583ca1004205820d0452207c0fd40838166020a0f2c1e503fa07e440fc26b103d20de120883583fa09ac0fc43a5874a103a409c21d03d50e6e1cd881308161122419c13910631f1c1ce482f905e0054008864a905f150c00c852e82fb05f41ad482d852a0cac124482b84ee07e2414c3db01e5209e00f821903d90f7607983dd026d209610181f89047097c124471f87be101420681e70893112410642d385a60b3438f48218656092a40fc241082a104c20583ff041a11240f248139026079a40ec2110fba090a40dc2e90871206612a824087630ec41ef43a5874a03c23f2c0e10fc9205e00d80130a9520560a1813490270ffc002480d85aa2032408c11501e1201e1cf83e9026920160ca819703b11ff608287f781ce1f9600980c888c30844135822903f5115e3e783d2889b08c40fb444983fa08a40fb444386460dfc1b7443d8036179221dc7cb019910e60ed83230ff910ce13482cb0ff110be05f87e480bf013c02f442d87261fda047c0c1011d0eb605f83ac884702fc21c43ef872e201a01ec01f00790d661c98804815702fc0554357872a0d62061c39506ad0186061806086ab0e541aa40638186018a18bc397062d024e060809281230304048437787260dda1bdc39306f50dd61c9837486f30e4c1bc4319872e0c621d1c3ef07450fae1f783ea8777108c1dd441d88921072210c45708410b6623082d8884f10cc21e43b988660ee2212c443085d0fe6226843a85b310b416c42b5884e0ad21ccc4250569072e1fc81ca800b0e6400243a38746001205ac0bd016919e60d186788ff3076c3fc480f82fe1f820f7c1db03dd084e0ef821281ef031407b41ed83b607b20f9c1db03e5091e0f0824683f307740fc41f783ba07da124c1e10491092e0f0824a842f077c10b421583be085207dc0c501f503f606280fc81f3031407c480d859a16e21fdc13907ba03ca1d7c1cb056a0ebc1fd43f187e2072a1fec1cb07fa0fea1f3c13901ea0f761ee83e6901708c40fd4809808e20223fdc0c50ff5017e0ef8217013a017a1cec39d00090ec621183b0901302dc02f4807823a0c62402c1a906f10226044880382f6025a18ac2e3062919e61c9833506f50ed60a1814b0cf1023e0ba8281056a0ed40474801804200321d6c1a9075910a622e83cb88520f2a3ffc321058900f6101803c8ffb0b2c16247f783520ddc3fb83548ff7012400640a9817e02a2053c0bf014d112e0b980bf050201b404743a781820e9a1e0c44907810f0e2258429078502ae0d480aa876b0f04224842687570eac1da43ad86f611741d683cb014d0f3623083cc8ff300840f947f3803a003221bc1eb078f1fcc06543bf875610da1d3c093077e0e9c1e380a68fef111422ac45708a91fd600d81eb080e0f5406647f387a6101621184048fe3013400647ef8086083220bc245000a105c219839c8fdb02dc05047eb808e00323f4c28704851f9615687e487eb072c1ab83a907e91f963f280aa8fcf0b442c1444f83b60a5c14c81f2888f0c9c227442b85a217920f8c1db03e10ebe1d7842a87530ea422347e5856a0f1c22b84248fc70b9418247e1836205421eec43307b91ef63de80f28fbf0b2416247dd881610523edc2ef058910e60d484388fb30bb416243ed88c20fb2227c2e9058910e61c983f3839602ac1f983f788ae0f1a18dc3970636072c21b843907ed107e221844e8833118420f41fb83ba07ea1d0c41906720e8421f43bd88660ef23e1c7c304210e6e1cd800487c3010408a80f4874b0e941f047d787be0e7e00283a1073d102e221840a8fab006c06643d5874a0f523e9c3cf07b11f461ff84128f6f00143db80cc876f11341db47cf884610623e6c433082d1f2e1f183cf889a0f3a3e4c143026d1f1e21983e68f8b083c3e1c0050816110c1cd47c1808a083a3dfc01b0191102620481e68f7b0f7c206c4230819102620483ff889a0ffa3ddc0cb0f7300143dbc3cf089a0e621edc44307b5) (q (ReplayFast.packedGroup 6 0x17642e680450436006c142828706a6023c30980a3093606540c1815082cb0b0415e8305034a059405cc13b001603142fe85bb0bce16942ec85cd0152011400d83530796164422e80a10172028c1ac81ab06c2066a0b2c1a5017e13d4282847d0bfa14542f386050b4a18442ec80a904360a141d083f704fa0e620aec00b05460a5c46e82f90676099c19682c1057a0a8414f83050546053c0b7817f030205dc279849d0936120423684890726069c1bd811f0182116422f83fd075221ec0b2815d0e1113ce133814f02ee05fc17c832d05820af4150829f060a0694279854590b60dea279c4ad09c6033c2dd42f984ce05d416082bd05420a7c18284f309ea0be418f850689e70a7c150826702ea0b0415e830505f60bdc18f84f28a83127417d848e823b0b0c00482bd04c607cc152833c821b04740864537808a16d2299c5330a8215140a2852e8a6714dc2aa814b0a6514de0a181410a6d0dc619382e906e121561c1834080af00ac08a805684e30ae442a827111d30a5c12348e784de20823cbc2c70f2d21e602588788fbf0b940ed87de909b03fc3db47f78036032a3dec1410f79187600980e10f7511d601187b90fed0bc601382f0881b0c9c30e43918f9e10344264387870e0a6c192434f869e0e42210c20905130e64210828888e711cc23a800c907306dc084412b82560422192c25d06490fbe1df83ee8e371c9438a871b04aa1972392c72510721982392c25704a61c92192c32504911876174861c91cb07140cd48e38336071405048df8016237a1a3c087068e09da470c00b0145237e0c580a291bb06ac05141ef83e20a7c0f748b784a222da44fc25104311a3e44f868e80bf0bac02f48c185aa17da458c2d10b451fce2d187e585a2165237ec8b10be11be637e82cd0df11ea616887a88fc70df41b5462d85a218b23abc2d10ead03ee0c580fb0f6d0146128805085e31ee43f2405185e2014230cc1dd0fe5093e10d824e86a700b4460424384a2050c19b824106a604d210cc41b080e0862028c0510036050c30c841b080e090a3ecc0c50fb11e5e1be87e287db0b543cb419387da064a436c28710d9236e0828287043a1092436c86d1025236617587fe91af11541bd47d986421f6246ac25103f51146228836891a7010c1cf4891912222723edc3230fb523463158340919f0df41a048cd85a2180a408c2d10bf51b5616885bc88c30b4436a41fb902207ea20bc287081f0e8c20b840f08c120de1288836906701140c888328423011410848c985a21af21f0c02b032201041f0481d84a62324408c2870452207230cc3d507d6033430c81368f7b1ef444e43af80822042127c24f075d232e02185689193006412981fa8edf0b543b748c784ce0d023d5c2d50f55084e17582128dcb051437248c584a60792405c2751015204601588108faf0ae413a834e87c31f5c1f048c38032094c45748c182be201a45fc2d10d2922f6168867e8e1b1c1c166870c91770b443d348b9820a03c23a3c2d10e8d22de12b866e8f330b443cc48b5803622d2105c2d10dc507ae00184050f9e082c0f542dd85ba0cda408c39f10210ec61d881ea9167087445948b5846207ea459c04503c922c616885b2843308640f548af8836101c41b42439096086610c8242915b0954121487d910e03fc0c5887c883b064407a4259883a0962455c01b0b3d22a6163860a914f0b442db48a58bca0b2c305477f82961dfa451c0190ae9017e4438117045e017a370c2530dc1228612982510d5d1f2e3e581368ceb050c0a086748dc3094433a468f8d1e005c370489f8036006432a489d802e050406548518026214244dc1410ce520461ef88109133005c0a0888891030694054408d802e220203ac08d00e922561288894912f051403a445187d611423d7c2570f5d0ec61d8840090a300943fec7b90ff91126202840d08922142434c4050f9e20de41b81e88a57038c070852a9063080407383c687f3006c1fc4639830201f2313c8690c72189a317c831026d18761c5836a87ff0ffc30e81410c5d213e06587bd8f7a0f4230cc0ff0316213a1ffc143029618621fcc3cf07fe0fe406581e905c20cda44ac143003609041d08413079e0ffc06682fb109518ae14b829f042918a631582d5059a18a2315c62b05a2190241dc143107518f6168863c91270f3c1f187c88417082c1214891819e04d242cc14310b122260c887d3820a1f4c444435384d6055c1a9834e90d30b5c434422d84a2094c30e421985060862109c22d04260a6410b421984320852447c2d70c730b4431c4869859e18a21fac0c107e9015e0208056811f0e54047485380d2214a1d6c1a710d103b61c983ac81870a0406140eb81da075c075487b850221ea042c17b01090d36193834c910f012444341c983920e4205dc1c9017522360c4835e90bf013442f417583ae07540a740c382ea030a445c27503f10e961df831885c70b8c1d243a182860e84120437187160dc2122c245041d03ee07f80fa87eb05d414083f48fa301ac053410f8242043a221c299088507ee0fb81fb03fa09ac3e8464b8c96195412986e08c97094412a864a902301044084069825601a2444c10510fa03ca443c2ed022e03f23e9c7d3019922160d8814e874b0c841d2405780ae03d220ac2e506460df41b743e587ca105409b82430276) (ReplayFast.packedGroup 6 0xf2c3e840678016031446f84b300ab06ac4714053811e030402a84bf02a2120c0d48053096600cc25a82c1057a0c1400482ab03e604ac196806706c22172033c1a902ca063c14780a9079611741bb819110e5015602982c1057a023c06083050012054401982ab03e6015427a84eb00ce0a3c04fc0c5013a04142e2821d0b8d02762cd821d0b3d019e148816480ab014c16082bd011e0304182806709ca054c0b2815300a6019c0a88033018204ac196808f05820af41828055034e0e4c161833d09ca05fc0da84e502fe063424780bf001603142d685970b86041c054809f079607240e5834902b21382033c0c102a200cc155829102560cb417d813b006603040a8808f05820af418282ab0506014c02a83890c2605942ec8451026d01560d382c305820db402a82fb06f611741e5861300ce05942764067834e0d94054848a80ab139427b836502fe0592029c2c1057a023c06083050012054401982ab03e603140d5815303360a34147809d0372071c0e081c302ba014c24e8493091e127c244847f090a15041c981a7056602f408d85e70bb216ec2fe860502b2093a029c15d035603140a9819b0386071c0e880c100660544155809d05860af4095833d0306053c035832d034a029c1e283cd02d605d428584a5098e02d4029805500ce11aa0bac2fb01d905ae27b84a3098a02d4029805500ce119a0aec1ab018a054c0cd81d1018200cc0a882c3057a04ac19e8183029e01ac160808f060a0cb425a84bf090605ac0764153818200cc0a882910555054616180c100660af4095833d030606cc057814e8257054c0578009058200cc0a9807d030205440d582c3018204ac148836e825700cc0a9800900fa06040a881ab057a002c095844f014504ae0198153001201f40c081510356002c0958299014504ae0ae803302a6002403e818102a206ac0ce806b01820aac0958175039e029c0bf83cb08ba05da0e7c4eb05f613920bbc17709ea063c0dac105032216620c7c0c50b8a087414785c6831b03140c7818d0b8505de1b9817682ff03142d581050ba105de06283770b9e06442ed417582560b0415e808f01820c14004803302a601f40c0815103aa12d425f816b85ea0c7c25e412b85820af404780c1060a0024019815300fa06040a881ab039a059427386110bce17642dd812b04a20d6c302827302d616440af84de82cb031430985d9032217320aec15d00660024060808f057a0b04241849709260a6422783050a820a3430885e704a218120aec03302a6002403e818102a206ac0058283014504ae27584e9065e139a060c033001206d415480c102a618e40a840c18536002c15480c10142071405140c185360dfc0da82a90181047601d80ea823308742be40b9818a042a03cc2bd0582031403c810a81230bcc085408f83620af416080c5021604ac08482f303a204640eb812d02a20cb41c18301054e0a6404880b90a02141423481a90476023c1bd40b983620314095810b05e604240e88119025a075c0a8832d07060b0415e8301054e0a6404880bf006605d4004807d0586055419e806b001603b427e846b0a0e08ec1cb80a10146066c1b580b9068e13fa05cc2ad047e09e412c82b48123125c24e8463093202e411d8375011f0e9422d4079860204b4084403380f20a5c0b2815d05460a8414f82c1057a023c019830506020cb4133833b110a06c40e7816f02fe06040bb811d092e127423684810936122405c828106ea11641d483c110f60d5c1a1834505c212542468277040a02040188090823b0cb416182c1018a02fc08e81a109ea141428483950502238410f819a83430cb4055411d88fa02ae0d4854480f30314179810b023900ce0a9807900d60a5c0ae82a305420a7c160800b00120af4062808f060a0c040d887e1101e073c0b78183006609f40d0847b08fa02ac1e5845d06b20d841b3819b08e509f606285030a1202ac1e5845d06b20d841b3819b09d1068605f82c305820e5414081a109ea1414060821f86c20dac10f830909f1030600580c50181068600580c501560f2c22e835906c203060cd80a280670b0c16080c5092e1274247846d0902126c1c980c1050202e4019845906f20684245819b06d6087c1848490843f0abc119842080670a041e08093006200cc102848c817303141b083670336122a047c2a3018a042c05c808f090502e614b815d05460a84160800b0c560314085808f097e06a405c41658586208c192815282bb098c1328152823b023c150829f096a0b0400582970c5604ec0ae81530676047412e8165043e167a0b2c4bf05ea12f425d82c30582087410485e3096e0a1c0b2421f85860b0406285e10b8e175445588890fa618040c5836e82bb0a8c0478483054212fc0d48393052e12ec14f84b500160b04315806b04ce099412f807908de087c0ae859e843f12fc17a84bd09760b0c160821d041217a425b837302cb17ac184836a82bb17fc2f085f90baa225410f827d085d023e00582a3053e0a5c15082c10c56093409d815d02a601ac132825f00f2023c2a080c502ca16842cd859f0b2e165410e804505f30794142c2d70b3905960d280c5020a16b42e385c90b8a170c2e7821d086e225423b80df01c209f41d3408f82a601ac16082bd060a002c09d80c502ca125c247846d0bfa16ec2f386050b4a))) (q (ReplayFast.packedGroup 6 0xec097805900a60af416080e9063e074c0c38185012603b41988335011213ea049c2bd058201b4039847901130a7c044407180e205040a5877880e3041c3544061835a047202cc03b00c20164038829f015204bc15e82c1063e022603c830480e312740978033090e0b0c15e8341092621ac33c849b08b205cc13f83c101d203ac0c2803108da01c40494059807601840548033090e0024005829b054201fc02c8088815304bc091406180760af400582c1018a018405480df86020c0c14c812901820422054c033090e018401d80df053e02a40ea812383a603a206fc2c300120af41a0807f00ad02a6019848700c212740d1849900760024054807b00fe099c0c28297092e037c08e848b06ce1e040a187b481bf123c11b849d05860b041b0836f06d60de40e380df08b502a624c848f046e00cc2438061093a068c01d82c3057a0b0402b832d06820cfc1bd8297030e116c054836f06d6071c06fc1d902460fbc24240a9852e02a2030c03300c2121a033c385011100ee01d805380ce014a059c68d11421a8a054c00b0113047405140678066018600482a100fe0a6c02c8061035e0472030c29b11c101661bf838100af015c0a0877e80af1a040a186ae80a7002c14d80a300660a84268800900fe0b0c14d8249035e04741bf83810b0a184412a8604807700cc15e800b0582014c033862b053e0a5c044818b0076136c24384a7099a13540d480bf01ba037c07080e3024e047405081ad01660c142fe80a904120f2402b84cf075601842b8805908c9049e01984db07260b0c160836106d60de422d845f077e0ff408984c306160c5c26b403b8112019c14b829f0582002c3158053057a00ec06e80df01c6031c01c8305097e120c25a84bb017e049c25d84bf05860b04260836b06c61e040a0814301d9049e0d18393024e12f41858309095e12dc08a8113055e08cc10483fd082208aa093c1a3046e0c5c18d843502261154257837b0622050c25b82090ed500ee2568481034600ec08d81ad023a0d84433411d80160314471411b857a0b0418285d88113019c040c29711c100ee0a081430075019e0298033001201fc0338081011212a426880e3020f050c33f40898102019c019800900fe0b0c0448681011e19dc128867d01570a34124408f80120af411281f2811302040338033001201fc16182bd0682014c0a184db090e129c1c981a9065e037406f80e109b20224264834b02fa0d2426984dd04f202fc01980a7074e0f2c23881cb010a06fc250408981be037405f81a90726056c1f9408180ce00cc16182bd0682052c26d811b090d019e029803300ce0204253848100e612a2040c033001201fc06e80df01c6023c04084db00e613f2040c0bf00660e4c0d4837b08a6117c20c83fd037202ac0a0815b09a213240378471011205ec042880305ae134c0b684a101020ac413c834304d902ae16182bd06821de2047c0e300660b0c15e8341090e05043bc40678066002403f8053007600cc16182bd0682038c35440538066019c25384ad0902014c2548073066a0252029c03300ce129c25681a30902151414b829f0016052c029808e80cf00cc03380ab0296136c2438107065a00cc08dc4d1065e01bc26c888d08e1041e005829f052e041c0518297053e00cc24380b5801603140d680a1016a2392083c2bd05820c142dd40b58066133426d8361032a0eb403c84b08157019c00b82c3057a002c16080c5016a0934315829f052e02ac06381410e161c243818263014602841828301008a1bfc0c581ad038a03cc0cd83df06d6101438381e9061207fc0fe81f70e0102ae01984db0156121a060c1ad014502d6035803305860af41a087290e16050426880b502aa089438d40b580660b0c15e8341001207cc155828d0e3502561618009057a0d0403f866680cf002c0628067011e042c04a8079035a02d405dc297014502d6196803300120af403f81f30556196c32e828d02861c942684095865a00cc1618009053e0554112807f0e36196c0a184d0811f00cc00482bd058216ec2bb8305053e01fa033c06700660024332872904ce01fa033c03305860af400582c1011e199c0338340811f00cc00482bd00160b0403f8067853e0a5c02ac30500a7028c01cc1ad00f100ce16182bd058200cc04780c102560cf40c1805305320154221836b0356071c0ec81070236019c01c810502a2014c160812b00aa110c0d580c1058600cc00482bd067a060c0a7807d00d6062c196813b0b76176409b83e3079e025401d87f70bce04740f8409581c6182201dc4ad01da120201cc2c101820af404780c5007200ec18185cc807700e40628053058204ac02a844303560b0c0608033057a0cf40c1829906d6071c0ec831d0b9900e606285ad02360544005805305320b040958055088606ac06082c306d6071c050803300120af419e8183029e01f40ec818b00ce04ec2e1813707c60f3c0ae87f70196171400981f10a3e00ec01c809502a602ec09380b482bb038c2e54153895a0bdc255411b80a601542ca80c10532103416a85a8820f0c74181405580a60a640a8800b00aa028a05ac30900b9019e029829902a2023c05a8066817b10a40de40558016031402a40b5811e030425f8151090606a402982c300660af4095833d03060cb41608361088606f40d5845d029e) (q (ReplayFast.packedGroup 6 0x50c01982c300120af400582c1018a018c035862b042a0d0414e807f0ce901ae01982c3057a031433688c70e9d018e029803b00660b0c00482bd018a0a9c14f807f068219d2029c03b0282050c01b80330586002415e800b058204140298299054a0a9c14f807f012a0d04031869d0442085c34783af045e0ffa031c03b02820b0c0298155054a00cc15e829f0682050c00482a700fe1a9414c8037020a04fc17980c5021612fc24184bb050e015e05e80a680ab0a8c05d4053806e041401d814102860bcc01982c3057a1fb4029805500ae0d04019800900160b042ff8587042a0a7403f405780160b04315857f04ce17fa02ac0c5006e0bcc08581050fda00ec0a08053097e0bd425e813f028600cc10e8055052e0a8c25d84830412029c25b83cb08ba06f41b18309098101561618009057a07cc1a085e880a700dc0198009057a002c160829b05420aa410a81f300fe04642bf403b806e0bcc019800900160b04062803b00ae014c152829b05420aa410a807f02161cac33d810500a9015e01b82f300660314031805700b3041402c4063807600dc179803300160b04062806305360854085872b020a12c2031c033099a018601b82f3018a136c17d8059821612c201dc0c50076170a02bc0330586002415e80c502aa0a94153829f0e5a0d04268807f0e620954334403b807600dc019810509620314048403b806e0bcc00482bd018a00ec2e181050fda174c0f9826304ca176c0a5857a807700dc179803305860af406282a5054e0a7c01d834102961cc4082810b00ab12e4039848280a700ec0a5803305860af400582c10bb623442ea403b806e00cc1618009057a002c160803b0682014c03f80b1054e0a7403c81f3042a21cc06284f509de12d419a81050e61014e01982c3057a00ec1a0803705e603143348683020a014c19a810b0971014e17980c5021612fa01dc03700160b04062824d0c560a7c14b803b00aa19a433d80530cee096c02b867d06e60a1c2824053808a041410e805309ea13c42008367105101561b0829705460a7c160800b0c5600dc062826704ca097c02a837309ea141402c872b020a12fc03080a280b30874143875e80ab1d843b68775043a0a1c278403b8582002c315803b00aa1db4133867a80ab015c14b824d006e0b0c16080c500b2099c398876100aa1e0a02cc2c30582031433486850cee0156082805480af098c1328682807705240a3803b117a196a029c01b102500ee01b803b052e0a8c14f82c1001618ac126826500a501561b780450036062c07983d91025014e02987030ee210343b7405380a61d94406840d0ec5014e02281050036087440983b1091e10041cb80bf014e0f6c1e580f3021a03c201dc297018a16b439a82d5081a1cca01bc2bd00160b0406280370076014c315829f05420a8c14b805704ce097c02c814300aa1cba02cc06b018a1d3c3aa80590eba0a1c031405985820af4062875b060a0c0409682c300f60dba02bc053052e0a8c150829f058200dc01d82bd00ae0c1402c807880c7125c076850480b3002c0604053806e00ec062805300ae016433a8731029619a202cc03305860af442a4057818a226c3974053806e00ec01982c300120af416080c500fe02c415382a900f20d04182872f02861d6a01dc03300120af416080c500ae00ec03f80b1054e0aa403c8052807700cc02b84d10586002415e80c500b200ec1a0838306fe0a941c28673070e07cc3a982530e79016602b82c3015600cc02b84d1018a0164047875304aa19ca02cc8b70e720954335405780660af416080c5053e0a841518297090e238405a8053860a173201dc2c3018a1d6c01d875502aa0a3412482a30066121c15e800b05820a8414b8305016a028a01dc0c50eb600cc16182bd00160b0401d862b053e0a8415182970e9e0c1424384d5050e02d41b7875c807700cc06284d1011e1b8439f4037857a0b040628037054e0aa401d8301060a04b441c403b806e0b0c15182bd00660aa41a0803b015e015a01dc037054e0a7416182a304920af400481f300660aa41a084d10076014c05988a10f5d014e057803680771e343c88255015e1a3201bc0c500c6042c019806d006e018c02c8053006601b426d81a90076036c00582c10c560a7c14b84cd09aa23840c580b5096204040d0811b0c2217f410484cf01020f241e583bf08ba0d6414383630c0a137412d85e70612086c18c84d68103029c449884880c701b402c8053057a0b04031829f052e0c1405a808100c700ec06280630252048c0844063806601b401bc4d105860af402c80530682136c01d803710d611c426c806f065e03b201bc03300da00ec004807f107e132c0c2809b006e119411c803109a20b0c15e805900a60d0426d81a9096221ac08084d900c60cbc46b83b280f703140d6810880db014c01d806d01260024019808900f617640a08584811301b4029803305860af4160808901520d04133829f06021612054c06d00a600ec04985d902861842049c2bd00160b0406280de811301b40a0803b030a014c15e82c101d204a418185d880db00ec097806d030a03a2036c03b025e03a402c809300a611f40368171001200cc03d803b05860af40e98179030e138c284833f0502015c04486830cce057c0b0844b07860d52044c2bd05820ccc04484fc8127) (ReplayFast.packedGroup 6 0x183416a85b8805f00bc07e80db0b46205406b85b8805f168c30482c90bca006c06d814307c61f1c1e787f7005e012c2fd8045073a03442dc404b805e046c2b78609059217942d180db07d6006c15b804b00c500be2d180db0c120b242f285cb005e01442fd402f8b96168c06d81430c120b242f283e3079e1f5407f83e900360adc017839f007e010c09180f8805f168c30482c90bca006c06d802f0be216e405a802d0c0609c42c740fd8b46182416485e50036036c0a182b7026e062c08e83d3073e00fc09085cb01fa04242fd80430247045c2b741098c120b242f285a301b6014602881088243182416485e50b46006c1e9839f007e0f5406d82b7008a17ec031c063113e180a08ec0db0b4620540a18609059204742f2411b8b46182416485e50036036c0a1804102360e7c40383d3023b1fdc06785b8823700ac2dc411985ae17c2089c009088d043e0a18002821b0af415d87ea8213018c301406184de0182017c02f0b71041e3e587d482070adc080c2530431036e454860880eb1184363403d802e2094135803c805300a40168100805300a431080270a4d00a60158029020500f612a814b1032041c20980db076e01d401e41079092115c40c408b84ea1f5c446808a8207008c29c41018052009429440f58406222a001c10500062222078c0e3002e1ee444e40ed83160a0c1b840e9808a1072072c1df11b1037e00d81e8818b0ca402c40c183b6200205fc2870f8902f616b82d50e95029e1ca83f480af015c3b383b50dad026e2c9815f0bb9024e16885be8123064c1f8405780ae05040a1869680af1b94326403786460df404982c7067a060c04881b101360df4163809306460cf40c1835d01260c8c163837d067a060c04882e500ae06c40ec838d032e0db2019c033014e00da02bc0910242015a04dc2e506fa0c8c09681d9071e20141b640918f2e0a6417282c706fa0c0c191833d0126060c0488415038e06ac04d40bb80120b1205cc0970ab2038c2a540b5880a1f3c41b40b384ca1fe2058c19906e102ae02088b88153008415281ec814f038407386628143028432386b504a61afa050c0a10c8a095c35940a184aa0944321409f85ae1e1a04dc31d03b1025e2a186df01ca1b22019c535006614ba04ac2d10b95024e19182c7119d024619182e50fc5023e10e8409041d022602782128077006c01d4003800606441ee4087905e15f4008852080b309bc02c40858b66020616785b880f716e403cc2cd0b7d01ce1e987f680df0134416829503320a8c051406d83221eb2035c0e30fed019e130882c80c70ae415b8293009e18ac124406185720166474824a80af0e2c174831280ab05844034053821e215c0854007800e1faa01dc0150a3500e61b480f50712044418a40378c920394328403381c614c2005c1050419002615e800b058200dc004829f054218ac0198039060a015401d84f50b4a014c04e40558582002415082bd053e00cc01c8305054600dc24185410b4900ee160800905420af414f803300720c14005862b049a00dc06285970b2a167c2d2804500a6166c04e803b0b4e097417c85a0807700dc0058009053e00cc01c80c50b2e0b0415082bd060a16943158053013a1fb4081859f008a16642ca818b0076051409e84230226056c1f34053801200dc131826500b100e600482a1053e00e2019c00b00aa00260298037001200cc154807f00b2014c14d800b0552015a029c03305860af41a080370b4e00cc004806100fe014a030c2c3057a00cc1a08037015e01662d38053807600dc2ba81450b3100ee01d803700660b0c00482bd00160a9414d82a1055207cc12484d100fe014c02bc37f00cd00ee01b80330586002415e803b0682134402b82a7053a07cc12480af00a5015e019803b09a20b0c15e8341006e002403f805900ae0184227828b00a5018601d805900ae0d84019800900fe121c26882c3057a0d0426d803700161354124857500de11c405080370066021403084c902de062426c832f04fe10b436781610db1018601b8033012e021c269823f0b41015e019800900fe134416182bd0682136c01b800b00ae135412482ab023a028402981cd03a6089403086570dda095437540618066002403f848709a200dc161836309ba0184238806f0caa0dcc3294061812e0214043835f069d015e01b8009057a015a02cc033001200ec03f84d105860af41a0803711c2015e227828d00a7192c36e86e904ae193a01dc2970546238401982a3090e0a7c14b84db057a0b0401d80b5060900ee019829f099a00dc05c84b105f6169201bc033018a00dc179803b00ae01640294057807600dc179803300120af400582c1018a0a9414d82a1099a08540f9810b013e12c2029c0c50b5a00ec01982c3057a136c02984cd053e0d0426885cf065e1364435815d094d014e0198061007700ec01982c3057a03140a1805300da015c1a085ce80af01cc036806300d6014c01d8141027e050c01b80c5049a0a8c132826704be1cfc02b875480e701b4031806b00a600ec0a0813f028600dc01982c3057a031433a834104c6097412682a30cd619bc02bc01b043a21b427a8057091d01b6029803b028200cc00480c505420aa403f857880d7014c01d81410066002400582c1018a01ac152829b05420aa410a807f0cd901ae029803b0282)))) (q (q (ReplayFast.packedGroup 6 0x4c3684039845200e2028c22903fa1fbc0f34049818a012a023c0ef01b500ee00d88a2806b00ec07e400785da001a005c01d028d001e0ee87fb04621134024811700ba03e401a8068800b0b4400280170036014430185e500ce160a002c00505a2001c03785ca800f00141688051001621043a8400585ae001416881790f2601443d3832b00b20602002c2d7000a0b44028815d0c05001616880510016001430181e1000d001602282d1011a001401682d5014900160ba82d1008a02340058047008a160c1ce83bd000a0edc416824d104209ac0a0805500ee020c052c6b911ce1b0a046c2d102ea014435e818d0d4101c603887ba800f0a54003882c80a30b5c168800b011a0294024816705de01442f840a585a202340bc85fb014a076c2e5804502de012c1658112814b002c052808d811a002c42082d10bca0b5c0ba80f10b96037c0a180cd008a17c400585830c160c8c07a85230172041405b40f5808e0542071c14104a620c205bc5f10c1200bc0a440518092045c1188050814b011c0b34083814a057c0418860800f0a8c0034009816e002206fc045025d03360a0812d01bd02ae06880de8123050c096405b82860332028c85300b9002e0b982d70156024402d8179022a004c00b881105a217c42c185230242080c0fb80510452002c13288268157024402d81db002e003c055809501bb013406040ab8fe215e2048c05b011b0b4421e406b83ba044a02dc091011a01ac0ba888f05aa02ac022805b004e00b42b9856701ea146202dc1db073e0fa41688629031e0ba40aa805b0c7e216431140ab82f2023431e4091811a0b5431682d1033202340c38640811b0b5c035808d01220104015839f07be0fa416a82d10156183409282e90279024616a80410056076c1cf83df05a202ac3ce81830f4102360788043005601ac0ba812307a60fa416a809105de01340cc82d101f6065406e818705de158c0a8808c81bb076c3cf82cb0fb50246021812307d200ac1b0850f024e1d5c0a188150f6e1eec0ac80dd01c6145c04840f182f22042068c0d701a21ef2035c06b02e5037e129814102fe07ac1e983e91121024609a813702b60242035c02b02ea0464035804301e2037c06385e481bf05d4015811900d6010c078812307a6050406f87d501fe217c04a40df82661cea035c17502320504015817901be01041cf85e107a601ac2fd40df86c202542f085130a220bbc026806f0bf2055c129841b080e21fc120884b01be0ab413d8235051104ce426885e823305d40bc8119102210ac063c115008200ac09183af108a0f5c09580c70266036208cc7e702f20254026885f05a203fc2fd80430172148c0a88118832b217c07f80b882cf076c0b341938d161a540908534831f044c320418d82820d4a0aec32b02b906261688552830f0e2c19382e906e20a6c1b6418585a20b543bd41838592044a0c0c2d50f5104f60ee813d030105be30585d702de148a0c0c7770f6220ec42c87b30d82016c0894125864e04920bfc141025505f632680190db505ee16b879882f30b5c044817082ef094c0a087f482eb0b442eb408d811a1aaa07dc39f07d2050c07d87c882e70b442b740ab822a02aa0b8c2d10be105be0a18152819b224c066416d87a60fa4046416b8092045c43a4091833e02420b4c28700861f0a0b3c01f001905260ee814882cb0a1c3e1416380460586021840e82bb0a2c411415787aa0fac046415583b6053e165814e82a7009c30e408b828204d202dc27501160d340b3835e8013002402d40c180120302003c009000d039600480e482a3002430c414f80121ffa0a5c00905c505260048846828f00243f5413d801210e2006c009001904be095812d81a2035c427412b803604a63dd80cf100d049e004881a824b00243ef40f7831603fc07b41238056234a039c2510036050c43480728243007c10181ee823b004c070815f109d04360b481d880c3018438940e791060e7206dc605021a168202dc7eb008e202402d8125108502e600982f0812f02e404b80db01ce1c5a08dc2d10c35043608285c88213046c3d5872281fb166c009852081b7038404b40cb81c21fda05ac04500261ff204dc21d05fd018638e82870e29012e030804a80c7018c049c2d71181018e16985be805f014401782d10b5d01861668092805f018c164802f00c2036c00d809a80c30184031802f0592026e16885b080c30184031802f058e1b5203cc01d0219018606d802f028603f406580e3013620541f183f904a216cc2db806100f1026e031802f01b6032c07180fd02860b1c15c80b507f20934128809b048e16da05ac0fd005e036c06580e302ae16cc15c83e3082604240b185bf00c216dc05a843f0485042607e8063005e036c06580e3059a0b1c2df8589011616ca065c109049a032a084c06301b603f40a1884f05720b1c084823d0136091a084c063005e036c07e810903fa050c42782c7019609442f7809b03f1032e031802f01b603f4084814301960f4421382dc82370b343034109858e050c42780cb07a610143e083c7049a0ae404d8247114d026e04d815f02c616cc2db826f0b7d026e0ab809b0bde16dc2c681610116181a04dc09b04e209cc2d981610bed026e2c4858b02c209bc04d40fd859e00ba06dc7e5005d018e2dd82d10c11014601785d68097) (q (ReplayFast.packedGroup 6 0x105a007c04b00da000c28e85b9059e16cc001806b011216d400685ad0a6e004c00780b50b75003e0018125001d01b6001808e8093012437e82d700d9014e44c854c809b0b5c040400d81020032007c4170b8100363f985b303ba01bc026800d00a6003c0484053809a023c02a85b505060a1c2e0885f0332014c05680a280df013405485c110be066404d828300de028a04dc0550b6a16cc04780070ad2010c176800b03ba0034007809a815301542da85b3011e001c2b4804305da002c0ee800d001e0a1c04dc163072215240b68530812301542d9800b011e16d428e816301b1023e03685b680df06dc029406d8092021202ac0810151005602a801480cf01ec0be4053805e014a030c3e101810006000809080a300040964039802e034420b4031811216d2012c2f3040e002c0258817006203bc022881f020a042c11380eb0a1a025c063871f011e00942a780ed01e500c60188039008e01b42b440398096081c0058817009207d437880d302c6026c03040258096011c1cd8569004a019a018c04b040e002c40b85470a96001c10e856900860144014839a804700c40098045004600e42dc40238092202c43287090e0a15a4114802302ca00bc387403981aa162400981dd008a00941d1840700721bfc3848125082e1c3a01cc01304021f0401c4031820a00c40228707017601bc405856881771ac42a488510e0d023600d821d017d00be04681f500fa00ba046c08d010200be17282f30b6607740258327005e02ea047c21d048a20d4047405190ca014444540dd802e004c29840db85ae02243a440d9800e15a204fc09f0181035e43e816a806f093401b871a81a71c440038624815302242d940838286020a046c005050900b60b5808d110d00260048089001602a2004c089001600240164083910e020c0b540cd8dc600143d140c98da600143a640c78322236a01cc0390b7503160ee814e8183008416880890ed2008445882d1018203140098027000a011420782870ef90316024877281830084044800b0311010602280410c69024e3ec8092817320bc2ab882f00221a22059c02b004e1492057c2d7117d00b6013802d0a750176057805d0e6d02c614388ac801307742268231001102be02285e0815300ac013852c813f01140c880c90322011441980d31089013e027800a81330b4404f407f808615ba001c00300fb00143f9400381ba0264001406585ae0fb2001c00300430b5c0b84003811202543f982d10c120b44057800b0042076c0548433054e051c307806504d203ac010807f0276000c03e8184815f00fc06040a98016183c2eb8105021e02e42b040a585ae1d1a037c01308e901a60378068813b081c00540198032040a04cc2c9013901f621982690042077419081550296042c05782a500fa01fc15f814d013209d4432830f060e0c34098810d06a1027611280b281370a0c058405580360152046c0ff0316041a041c0ff031610ea00ac53f002a1b42027c04f02a101ee00d80170d0d011e10e804680f30224005407584aa225a036c0070b5901ae01280230ad2019e4058588808f006c021883c807b0f5c06c811100cd00ee024860305a20352005c00b02ea002c2d7401f808615aa005c00b1022002c2da401d84a621a2005c00b04060074445804a803b007401d800b003e080c01e804503ee2094114826b10e21f74035828305a201b40f682a5008d01b61508047881a183a01ec01d0076002c00f820303ba07dc412822904d6003401f804d10e20b4403a80050eb100760058203009200744458108803b002c01d8049018a0074022812111920b240af804707f60b44036403b807603540058203007a222c03d403d808a080c2ca806b024220940fb82cb005e09ac11485bd021e1f7401e85c1050615dc20682a1015101ae1018049105500ee005801f03ba003402685ac803b002c00f804903ba003402685c88017007403c803b010601ac046800b003203342d1400b83ba15bc0058582811b168c00d80c68107029400e403b810601e400e8095009a0544168803b0b4603342c1408380f20074041804d02a2023400380490ad902360158043009216840bf8580810701ac024875080f31794035c2d1003b01e42d8808d00f6035403580450b820a1c0c8801d010616ec0f2842504a6041404d8576803b03540ee806b0b82011400e85770032235401cc14b0b7900760c8828703ba011400e814b015e16f41f2825107b6107c01c8876811b16c403c81dd011a03542d6804d10c605440ee800d001e15dc2e080d704a60a1c173808310dd02362d8808d013a1be402682ed01af035c2ca409d82a2013437c409b803a01142d58287032202bc1f283db0816107c074820f04220da4088809d04520e2418a85a480f30354025834301b600bc40f85b10b2a01e4022810503ca05dc128809a80f301e4003806f118a196206dc343005e232c40f85b103ca09441298595013707d400d84490e3e0f4c218809b0b5a01340a88576813704143ea80f30f7e026c17e813f03220ddc16d82d908a5035e2bb81571185035602485b68193035c06a83e6818b0b4400286e6814b0124466408d80920422041c81f0b7501be02285ac80d314dc37a405d808a171202cc05902820172033c3d307d2032407b813880bb051436740598c92050c33340558aa2) (ReplayFast.packedGroup 5 0xb44000888b03fa1a6c3f980150112002c00081e3017200760a08253003a0f1c1f48024804f1fcc044800b05a2009c35d814105a204742ae402785a2000434d4025819e022a010c0cb003a0f4a00ac089009222ea004c03b0012022440880028023000430b811d0a49002600187f30096001404e82d1000200242b286ad028204740a986c510160052004c00900061fcc025809d05a2000400885350066009c009809f0ce2001c176861b018a010c03840118fe60b4400b809f0022005400385ca802b0b4403f401180721fca004c0030fe602741688001010e002404f873b0d16025c00380d102821eec0218630801302740008087009600142ad8691001203840a087bb023a010c35b880b0c65000e00185b10042021401880110b8200540428045103a00ea010c00d0b5900560008576802300042bb808f0006021402a85b5001a00bc00886fb004a1b1a008c085002a023c02a800b005e16d400888b30a9a1b340718726802b023c001808500aa16d43648025005e1c62008c049011e000c000808500aa16d401b80110e320094364401184a615da001c04d0b661fcc00080890b6a002c01d8015000601642de804b01ba0d0c00887b70f760e7c1ce88070c5e067c019811f087e0ee40dd8255066e01d416f80a680230224025800b00d61472001c0490002000c165804d0cbe04842988661001a196432480130112049c2da85c1008a01b4025400380060134008802100c6076c0a5872111321b2a008c0210596076c025814b024200ec00880530a79004604485b5002a004403640218596003402686f30242151c00881270b8200c4024804d001a1bcc00a81210a8e1bdc20b806b0df10056103800d00d1000e09385c080031fcc00a801f0006000400d800505a2204404f860e8003000404a8003809200542ca801b0002003c00185b7009e14742d780890b6a01a402580250b7600bc037401f8112003a00ac0030b62000c00780150112178200ac2070006003c000803b0016007c03e8741002a15441438027040e0174207401f801e081c00582d1000600d404f86df000a17aa000c049001e000c00682d100021e2c044800d0fe60b440018007004210f400f4021801a00ac318401f801a0b440018789001a1fcc00282d10006007c143878e803f0584003800d05a2000c3184001801e00ec000800f011220440064001801e0224003800d0fe60b440008005009601fc2b7802b0c1607d4190860f011a02da000c00b00360034002801f0286000409580430a5601ca00fc01f11aa177a007c0210109000e00180810b6601e4007408180060202007c00f0fe501be2e0806d80d6))) (q (q (ReplayFast.packedGroup 4 0xc008841308360f3c00dc3eb002b009444e4011809a001c0088015016217d200ac04d000e000400180570012001434c87a5002e004c02280430192020c31d40138012005c001805102510046001804d000e0b440668009000e000c1438011002600040018007009a019c00482d1014a02bc3c380d10282039c01680430c4d004e00180070012004416581db01260292008c2d1009a000404f807b0036004c00b82cb0325002602680070416000a003c7f30006002400a803b0156000c002800105a21ab402480030012005401d8001013a20bc010801d0096078c0ee82d1013e009c00382ed005200440158533014208b4070815f11a600f2015c14b0d4e186c021808c804f0b4400086708043002401d88b5004100460958043002100860018009002a0014000809d105e00ec1688021008607ec35640218002046a00ec01500960014000809d105e00ec44581fd003a202c01080b3115e07a41d1840300861f343f4861e804300840a1801d002a012c4328229000a000404e882f00760774168880b0166009c0a586a70c36011c29a40278c2a05a41164021803a000400a804b05a2014409580431016186a00ec0150096222c0fe8001013a20bc00e803a802b1fcc00a8089001600040f180b905aa009c34f855f02820082013c0270112) (ReplayFast.packedGroup 3 0x17cc08082230131006600a83bb0f9e006c220801d002200240a08013007e005c002804d000e000c00c802100821d0a010c2eb0202026401080610c4d008617580bd02aa036a00dc00900060f5400d40158012000c1e983e90029006600880090282004c01f8005009a001c00182d105da055c0b6841b08820eec031801d00421e4c00c88a4804317b407285f4803b00440048141002e000c16882d504aa22b403a8077066e0ce40618367088a016c1fb888080230124001800702f500160248003001200140268001000e0044349879b002e0504009809f00861d1406b8636802300040268007002222fc00140118012)) (q (ReplayFast.packedGroup 2 0x340028003003e16d4007800b0e1a008c2a4400580061bba000c04d0002000c16880070d2a000c026800705a2033400d8441002a1f3c1dd80090282001402680070006007400c8011014a017c176802d00ca1e540aa87848023006400d801100120504009803f002e00140268007000622642f682eb10f2) (ReplayFast.packedGroup 0 0x81750fe6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14266 : (runProg 6 (evenMask 217) (s14266,get4 s14266 0) p14266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h89 h110 h116 h119
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s14266 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1834,Z3635,(R (R Z7015 u6 6) u70 70)⟩,⟨Z512,(R u48 Z2261 48),Z4126,(R Z7243 u89 89)⟩,⟨Z1096,Z2781,Z4694,(R (R Z7579 u83 83) u89 89)⟩,⟨(R u96 Z1451 96),(R u110 Z3192 110),(R (R Z6910 u6 6) u70 70),(R Z7726 u89 89)⟩⟩,⟨⟨(R u65 Z70 65),(R u110 Z1955 110),Z3735,(R Z7055 u83 83)⟩,⟨(R u77 (R Z666 u73 73) 77),(R u112 (R u110 Z2386 110) 112),Z4202,(R Z7272 u116 116)⟩,⟨(R u96 Z1229 96),(R u113 Z2921 113),(R (R Z6721 u6 6) u70 70),(R Z7600 u83 83)⟩,⟨(R u32 Z1523 32),Z3326,(R (R (R Z6952 u6 6) u70 70) u82 82),(R Z7785 u116 116)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3849,(R Z7161 u116 116)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u113 Z2517 113),Z4366,(R Z7383 u116 116)⟩,⟨Z1315,Z2997,(R (R Z6795 u82 82) u89 89),Z7651⟩,⟨(R u96 Z1599 96),Z3434,(R (R (R Z6970 u6 6) u70 70) u83 83),(R u96 Z1599 96)⟩⟩,⟨⟨(R Z374 u6 6),Z2171,Z3881,(R Z7220 u83 83)⟩,⟨Z992,Z2648,Z4478,(R Z7528 u82 82)⟩,⟨Z1375,Z3105,(R Z6871 u116 116),(R Z7694 u89 89)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3525,(R (R Z6993 u6 6) u70 70),(R u113 (R u65 Z1705 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1873,Z3661,(R (R (R Z7022 u6 6) u70 70) u116 116)⟩,⟨Z548,(R (R Z2319 u13 13) u46 46),Z4142,Z7249⟩,⟨(R (R Z1142 u70 70) u82 82),(R u119 Z2821 119),Z4722,(R (R Z7583 u83 83) u89 89)⟩,⟨(R u96 Z1458 96),Z3211,(R (R (R Z6919 u6 6) u70 70) u83 83),(R Z7742 u116 116)⟩⟩,⟨⟨(R u1 Z99 1),Z1977,Z3763,(R (R Z7101 u83 83) u116 116)⟩,⟨(R (R (R Z695 u6 6) u13 13) u46 46),(R u112 (R u110 Z2390 110) 112),Z4286,(R Z7280 u116 116)⟩,⟨(R u96 Z1238 96),(R u113 Z2933 113),(R Z6735 u83 83),(R Z7624 u83 83)⟩,⟨(R u32 Z1535 32),Z3333,(R (R (R Z6957 u6 6) u70 70) u82 82),(R Z7806 u116 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z2134 u73 73),Z3861,(R (R Z7202 u82 82) u83 83)⟩,⟨(R (R Z906 u17 17) u50 50),(R u113 Z2554 113),Z4422,(R (R Z7491 u82 82) u83 83)⟩,⟨Z1325,Z3032,(R (R Z6807 u83 83) u89 89),Z7657⟩,⟨(R u96 Z1608 96),Z3455,(R (R Z6975 u6 6) u70 70),(R u96 Z1608 96)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z2182,Z4030,(R Z7227 u89 89)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R u119 (R u113 Z2718 113) 119),Z4542,(R Z7549 u82 82)⟩,⟨Z1405,(R (R Z3131 u53 53) u57 57),(R (R (R Z6888 u6 6) u70 70) u83 83),(R (R Z7706 u89 89) u116 116)⟩,⟨(R (R Z1736 u33 33) u50 50),Z3560,(R (R Z6998 u6 6) u70 70),(R (R Z1736 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1897 u33 33) u53 53),Z3688,(R (R Z7028 u6 6) u70 70)⟩,⟨Z590,(R u110 (R u77 Z2331 77) 110),Z4158,Z7256⟩,⟨Z1148,(R u119 Z2833 119),(R (R Z6069 u6 6) u70 70),(R Z7588 u83 83)⟩,⟨Z1484,(R (R Z3260 u111 111) u128 128),(R (R Z6927 u6 6) u70 70),Z7760⟩⟩,⟨⟨Z141,(R u119 Z2022 119),Z3816,(R Z7131 u116 116)⟩,⟨(R u110 Z716 110),(R u48 Z2408 48),Z4318,(R (R Z7321 u83 83) u89 89)⟩,⟨Z1250,Z2959,(R Z6751 u83 83),(R Z7640 u89 89)⟩,⟨(R u96 Z1556 96),Z3388,(R (R (R Z6961 u6 6) u70 70) u83 83),(R Z7834 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z2144,Z3872,(R (R Z7209 u82 82) u116 116)⟩,⟨(R u51 Z946 51),(R u51 (R u49 Z2579 49) 51),Z4442,(R Z7502 u82 82)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z3051 u115 115),Z6819,(R Z7667 u116 116)⟩,⟨(R u96 Z1645 96),Z3493,(R (R Z6981 u6 6) u70 70),(R u96 Z1645 96)⟩⟩,⟨⟨Z475,Z2230,Z4070,(R Z7232 u116 116)⟩,⟨(R (R Z1065 u17 17) u53 53),(R u113 Z2726 113),Z4602,(R Z7568 u83 83)⟩,⟨(R u32 Z1425 32),Z3157,(R (R Z6896 u6 6) u70 70),(R Z7711 u89 89)⟩,⟨Z1762,Z3614,(R (R (R Z7003 u6 6) u70 70) u116 116),Z1762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1924,Z3704,(R Z7042 u89 89)⟩,⟨(R (R Z616 u80 80) u108 108),(R u112 (R u110 Z2376 110) 112),Z4174,Z7264⟩,⟨Z1201,(R Z2864 u55 55),(R (R Z6713 u6 6) u70 70),(R Z7592 u83 83)⟩,⟨(R u77 Z1512 77),Z3317,(R (R (R (R Z6948 u6 6) u70 70) u82 82) u89 89),(R Z7776 u116 116)⟩⟩,⟨⟨Z185,(R u48 Z2048 48),Z3830,(R Z7139 u116 116)⟩,⟨(R u77 Z762 77),(R u113 Z2508 113),Z4342,(R Z7364 u116 116)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z2971 u50 50) u57 57),(R Z6766 u83 83),Z7645⟩,⟨Z1572,Z3417,(R (R (R (R Z6965 u6 6) u70 70) u83 83) u116 116),Z1572⟩⟩,⟨⟨Z335,(R Z2159 u46 46),Z3876,(R Z7215 u83 83)⟩,⟨(R Z957 u17 17),(R (R u51 Z2600 51) u55 55),Z4458,(R (R Z7519 u82 82) u89 89)⟩,⟨Z1362,Z3078,(R Z6842 u116 116),(R Z7677 u116 116)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3517,(R (R (R Z6987 u6 6) u70 70) u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨Z501,(R u48 Z2243 48),Z4094,(R Z7239 u89 89)⟩,⟨Z1091,Z2750,Z4642,(R (R Z7572 u83 83) u116 116)⟩,⟨(R u96 Z1444 96),(R Z3182 u46 46),(R (R Z6905 u6 6) u70 70),(R (R Z7720 u89 89) u116 116)⟩,⟨(R (R Z1815 u67 67) u115 115),Z3618,(R (R Z7009 u6 6) u70 70),(R (R Z1815 u67 67) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1848,Z3637,(R (R (R Z7016 u6 6) u70 70) u116 116)⟩,⟨(R Z538 u9 9),Z2295,Z4130,(R Z7245 u89 89)⟩,⟨Z1099,Z2782,Z4698,(R (R Z7580 u83 83) u89 89)⟩,⟨(R u96 Z1452 96),(R u110 Z3201 110),(R (R (R Z6911 u6 6) u70 70) u116 116),(R Z7731 u89 89)⟩⟩,⟨⟨(R u1 Z89 1),Z1956,Z3756,(R Z7062 u116 116)⟩,⟨(R u77 (R Z669 u73 73) 77),(R u112 (R u110 Z2387 110) 112),Z4218,Z7273⟩,⟨(R u96 Z1232 96),(R u113 Z2924 113),(R (R (R Z6725 u6 6) u70 70) u116 116),(R (R Z7612 u83 83) u116 116)⟩,⟨(R u32 Z1532 32),Z3327,(R (R (R (R Z6953 u6 6) u70 70) u82 82) u116 116),(R Z7786 u116 116)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3854,Z7178⟩,⟨(R u48 (R u32 Z797 32) 48),(R u113 Z2519 113),Z4370,(R Z7386 u116 116)⟩,⟨Z1316,Z2999,(R Z6796 u82 82),Z7652⟩,⟨(R u96 Z1600 96),Z3437,(R (R (R Z6971 u6 6) u70 70) u89 89),(R u96 Z1600 96)⟩⟩,⟨⟨(R Z379 u6 6),(R u110 Z2179 110),Z3978,(R (R Z7221 u83 83) u116 116)⟩,⟨Z993,(R u119 (R u113 Z2708 113) 119),Z4506,(R (R Z7533 u82 82) u116 116)⟩,⟨Z1376,Z3108,(R Z6872 u116 116),(R Z7695 u89 89)⟩,⟨Z1712,Z3553,(R (R Z6994 u6 6) u70 70),Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1880,Z3665,(R (R (R Z7024 u6 6) u70 70) u116 116)⟩,⟨(R (R Z562 u67 67) u73 73),(R u110 Z2327 110),Z4146,(R Z7251 u116 116)⟩,⟨(R (R Z1144 u70 70) u82 82),(R u119 Z2822 119),Z4730,(R (R Z7585 u83 83) u89 89)⟩,⟨Z1466,(R u119 Z3248 119),(R (R Z6923 u6 6) u70 70),(R Z7748 u116 116)⟩⟩,⟨⟨(R u1 Z100 1),(R Z2001 u55 55),Z3764,(R Z7105 u83 83)⟩,⟨(R (R Z697 u6 6) u46 46),(R u110 Z2399 110),Z4298,(R Z7281 u116 116)⟩,⟨(R u96 Z1241 96),(R u113 Z2936 113),(R Z6742 u116 116),(R Z7635 u89 89)⟩,⟨(R u96 Z1546 96),Z3335,(R (R (R Z6958 u6 6) u70 70) u82 82),(R Z7821 u116 116)⟩⟩,⟨⟨(R u65 Z233 65),(R Z2135 u73 73),Z3863,(R Z7205 u82 82)⟩,⟨(R (R Z907 u17 17) u50 50),(R u113 Z2556 113),Z4430,(R (R Z7492 u82 82) u83 83)⟩,⟨Z1327,Z3035,(R Z6808 u83 83),Z7658⟩,⟨(R u32 Z1642 32),Z3456,(R (R (R Z6976 u6 6) u70 70) u116 116),(R u32 Z1642 32)⟩⟩,⟨⟨Z459,Z2189,Z4042,Z7228⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R u119 (R u113 Z2719 113) 119),Z4546,(R Z7551 u82 82)⟩,⟨(R (R Z1407 u83 83) u89 89),Z3152,(R (R (R Z6890 u6 6) u70 70) u89 89),(R Z7707 u89 89)⟩,⟨(R (R Z1737 u33 33) u50 50),Z3561,(R (R Z7000 u6 6) u70 70),(R (R Z1737 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1920,Z3697,(R (R Z7030 u6 6) u70 70)⟩,⟨Z591,(R u77 Z2339 77),Z4162,Z7258⟩,⟨Z1159,(R u119 (R Z2835 u115 115) 119),(R (R Z6071 u6 6) u70 70),(R Z7589 u83 83)⟩,⟨(R Z1490 u13 13),(R u48 (R u32 Z3280 32) 48),(R (R Z6930 u6 6) u70 70),(R Z7770 u116 116)⟩⟩,⟨⟨Z161,(R u48 Z2032 48),Z3823,Z7136⟩,⟨Z724,(R u48 Z2411 48),Z4326,Z7355⟩,⟨Z1255,Z2962,(R Z6753 u89 89),(R Z7641 u89 89)⟩,⟨(R u96 Z1557 96),Z3393,(R (R (R Z6962 u6 6) u70 70) u83 83),(R Z7835 u116 116)⟩⟩,⟨⟨Z300,Z2145,Z3873,(R Z7210 u82 82)⟩,⟨(R u51 Z954 51),(R u51 (R u49 Z2589 49) 51),Z4446,(R Z7503 u82 82)⟩,⟨(R (R Z1357 u82 82) u89 89),Z3052,(R (R Z6833 u89 89) u116 116),Z7668⟩,⟨(R u96 Z1648 96),Z3495,(R (R (R Z6982 u6 6) u70 70) u89 89),(R u96 Z1648 96)⟩⟩,⟨⟨Z478,Z2231,Z4078,Z7233⟩,⟨(R (R Z1067 u17 17) u53 53),Z2734,Z4606,(R Z7569 u83 83)⟩,⟨(R u32 Z1426 32),Z3163,(R (R Z6899 u6 6) u70 70),(R (R Z7712 u89 89) u116 116)⟩,⟨Z1763,Z3615,(R (R Z7004 u6 6) u70 70),Z1763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1925,Z3706,(R Z7047 u116 116)⟩,⟨(R (R Z617 u80 80) u108 108),(R u112 (R u110 Z2377 110) 112),Z4178,(R Z7266 u116 116)⟩,⟨(R u32 Z1203 32),(R Z2865 u55 55),(R (R (R Z6717 u6 6) u70 70) u82 82),(R Z7594 u83 83)⟩,⟨(R Z1514 u89 89),Z3321,(R (R (R Z6949 u6 6) u70 70) u82 82),Z7781⟩⟩,⟨⟨Z187,(R u48 Z2050 48),Z3842,Z7144⟩,⟨(R (R Z775 u80 80) u111 111),(R u113 Z2509 113),Z4350,(R Z7371 u116 116)⟩,⟨Z1307,Z2988,Z6778,(R Z7646 u116 116)⟩,⟨(R u32 Z1573 32),Z3418,(R (R (R Z6966 u6 6) u70 70) u83 83),(R u32 Z1573 32)⟩⟩,⟨⟨(R Z348 u67 67),(R u110 Z2167 110),Z3877,(R (R Z7216 u83 83) u89 89)⟩,⟨Z989,(R u51 Z2635 51),Z4462,(R Z7522 u82 82)⟩,⟨Z1371,(R (R Z3101 u108 108) u128 128),Z6847,Z7679⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3521,(R (R (R Z6989 u6 6) u70 70) u89 89),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R Z506 u73 73),(R u48 Z2247 48),Z4102,(R Z7240 u89 89)⟩,⟨Z1093,Z2754,Z4662,(R Z7573 u83 83)⟩,⟨(R u96 Z1445 96),(R Z3184 u46 46),(R (R (R Z6906 u6 6) u70 70) u89 89),(R (R Z7721 u89 89) u116 116)⟩,⟨(R (R Z1817 u67 67) u115 115),Z3619,(R (R (R Z7010 u6 6) u70 70) u116 116),(R (R Z1817 u67 67) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R Z1870 u104 104) u108 108) u116 116),Z3639,(R (R Z7017 u6 6) u70 70)⟩,⟨Z544,Z2306,Z4134,(R Z7247 u89 89)⟩,⟨Z1102,Z2785,Z4702,(R (R Z7581 u83 83) u89 89)⟩,⟨(R u96 Z1456 96),(R u110 Z3203 110),(R (R Z6912 u6 6) u70 70),Z7733⟩⟩,⟨⟨(R u1 Z90 1),(R u110 Z1967 110),Z3759,(R Z7097 u83 83)⟩,⟨Z671,(R u112 (R u110 Z2388 110) 112),Z4246,Z7275⟩,⟨(R u96 Z1235 96),(R u113 Z2927 113),Z6731,(R Z7615 u83 83)⟩,⟨(R u32 Z1533 32),Z3328,(R (R (R Z6954 u6 6) u70 70) u82 82),Z7795⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3859,Z7181⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R u113 Z2521 113) u115 115),Z4386,(R Z7387 u116 116)⟩,⟨Z1317,Z3009,(R Z6803 u82 82),Z7653⟩,⟨(R u96 Z1601 96),Z3451,(R (R Z6972 u6 6) u70 70),(R u96 Z1601 96)⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R u110 Z2180 110),Z3998,(R Z7222 u83 83)⟩,⟨Z999,(R u113 Z2712 113),Z4518,(R Z7536 u82 82)⟩,⟨Z1378,Z3109,(R Z6873 u116 116),(R Z7696 u89 89)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3557,(R (R (R Z6995 u6 6) u70 70) u116 116),(R (R Z1733 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R (R Z1894 u33 33) u53 53),Z3668,(R (R (R Z7025 u6 6) u70 70) u116 116)⟩,⟨Z565,(R u110 (R u77 Z2328 77) 110),Z4150,Z7252⟩,⟨(R (R Z1146 u70 70) u82 82),(R u119 Z2827 119),Z5318,(R (R Z7586 u83 83) u89 89)⟩,⟨Z1479,Z3250,(R (R Z6925 u6 6) u70 70),Z7749⟩⟩,⟨⟨(R u1 Z102 1),(R u119 Z2015 119),Z3784,(R Z7112 u116 116)⟩,⟨(R u77 Z703 77),(R u48 Z2402 48),Z4306,(R Z7282 u116 116)⟩,⟨(R u96 Z1242 96),Z2946,Z6747,(R Z7636 u89 89)⟩,⟨(R u96 Z1547 96),Z3337,(R (R (R Z6959 u6 6) u70 70) u83 83),(R Z7822 u116 116)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z2136,Z3866,(R Z7206 u82 82)⟩,⟨(R (R Z908 u17 17) u50 50),(R u51 (R u49 Z2577 49) 51),Z4434,(R (R Z7496 u82 82) u83 83)⟩,⟨Z1352,(R Z3046 u115 115),(R Z6813 u83 83),Z7659⟩,⟨(R u96 Z1643 96),Z3460,(R (R Z6977 u6 6) u70 70),(R u96 Z1643 96)⟩⟩,⟨⟨Z471,Z2214,Z4050,Z7230⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R u119 (R u113 Z2720 113) 119),Z4550,(R Z7565 u82 82)⟩,⟨(R (R Z1408 u83 83) u89 89),Z3153,(R (R Z6894 u6 6) u70 70),(R Z7709 u89 89)⟩,⟨Z1760,Z3589,(R (R Z7001 u6 6) u70 70),Z1760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1922,Z3701,(R (R Z7035 u6 6) u70 70)⟩,⟨Z593,(R u77 Z2340 77),Z4166,(R Z7259 u116 116)⟩,⟨Z1160,(R u119 (R Z2839 u115 115) 119),(R (R Z6083 u6 6) u70 70),(R Z7590 u83 83)⟩,⟨(R u77 Z1502 77),(R u48 (R u32 Z3283 32) 48),(R (R (R (R Z6946 u6 6) u70 70) u82 82) u83 83),Z7773⟩⟩,⟨⟨Z180,(R u48 Z2041 48),Z3827,Z7137⟩,⟨(R Z748 u13 13),(R u48 (R Z2471 u46 46) 48),Z4334,Z7359⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2965,(R Z6758 u116 116),(R Z7642 u89 89)⟩,⟨(R u96 Z1558 96),Z3395,(R (R (R Z6963 u6 6) u70 70) u83 83),Z7847⟩⟩,⟨⟨Z308,Z2146,Z3874,(R Z7212 u82 82)⟩,⟨(R u51 Z955 51),(R u51 (R u49 Z2590 49) 51),Z4450,(R (R Z7506 u82 82) u116 116)⟩,⟨(R (R Z1358 u82 82) u89 89),Z3075,(R Z6836 u89 89),Z7670⟩,⟨(R u96 Z1649 96),Z3496,(R (R (R Z6984 u6 6) u70 70) u89 89),(R u96 Z1649 96)⟩⟩,⟨⟨(R Z483 u9 9),Z2235,Z4080,Z7235⟩,⟨(R (R Z1068 u17 17) u53 53),Z2748,Z4614,(R Z7570 u83 83)⟩,⟨(R u32 Z1432 32),(R Z3179 u46 46),(R (R (R Z6903 u6 6) u70 70) u82 82),(R Z7715 u89 89)⟩,⟨Z1765,Z3616,(R (R Z7006 u6 6) u70 70),Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1930,Z3710,Z7050⟩,⟨(R u77 Z660 77),(R u112 (R u110 Z2378 110) 112),Z4182,Z7269⟩,⟨(R u32 Z1210 32),(R u119 Z2870 119),(R (R (R Z6718 u6 6) u70 70) u83 83),(R Z7596 u83 83)⟩,⟨Z1519,Z3323,(R (R (R Z6950 u6 6) u70 70) u82 82),(R Z7782 u116 116)⟩⟩,⟨⟨(R Z191 u67 67),Z2083,Z3847,(R Z7146 u116 116)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u113 Z2510 113),Z4354,(R Z7377 u116 116)⟩,⟨Z1311,Z2993,(R (R Z6793 u82 82) u83 83),Z7647⟩,⟨(R u32 Z1574 32),Z3427,(R (R (R Z6968 u6 6) u70 70) u83 83),(R u32 Z1574 32)⟩⟩,⟨⟨(R Z349 u67 67),(R u110 Z2168 110),Z3878,(R Z7217 u83 83)⟩,⟨Z990,(R u51 Z2636 51),Z4466,(R Z7524 u82 82)⟩,⟨Z1373,(R (R (R Z3103 u108 108) u116 116) u128 128),(R Z6857 u116 116),Z7686⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3522,(R (R (R Z6990 u6 6) u70 70) u89 89),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R Z507 u73 73),(R u48 Z2249 48),Z4114,(R Z7241 u89 89)⟩,⟨Z1094,(R (R Z2757 u50 50) u53 53),Z4666,(R Z7576 u83 83)⟩,⟨(R u96 Z1446 96),Z3189,(R (R Z6907 u6 6) u70 70),(R (R Z7722 u89 89) u116 116)⟩,⟨Z1818,Z3620,(R (R Z7011 u6 6) u70 70),Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1871,Z3641,(R (R Z7020 u6 6) u70 70)⟩,⟨Z545,Z2312,Z4138,Z7248⟩,⟨Z1108,(R u119 Z2816 119),Z4714,(R (R (R Z7582 u83 83) u89 89) u116 116)⟩,⟨(R u96 Z1457 96),(R Z3206 u128 128),(R (R Z6914 u6 6) u70 70),(R Z7735 u116 116)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1973 u70 70) u104 104),Z3760,(R Z7098 u83 83)⟩,⟨(R (R Z694 u13 13) u46 46),(R u112 (R u110 Z2389 110) 112),Z4262,(R Z7278 u116 116)⟩,⟨(R u96 Z1236 96),(R u113 Z2930 113),Z6732,(R (R Z7618 u83 83) u116 116)⟩,⟨(R u32 Z1534 32),Z3331,(R (R (R Z6956 u6 6) u70 70) u82 82),(R Z7797 u116 116)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),(R Z2133 u73 73),Z3860,Z7185⟩,⟨Z894,(R u113 Z2553 113),Z4414,(R (R Z7489 u82 82) u83 83)⟩,⟨Z1322,Z3031,(R Z6806 u83 83),(R Z7654 u116 116)⟩,⟨(R u96 Z1602 96),Z3452,(R (R Z6974 u6 6) u70 70),(R u96 Z1602 96)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),(R u110 Z2181 110),Z4014,(R Z7224 u83 83)⟩,⟨Z1005,(R u113 Z2714 113),Z4526,(R (R Z7546 u82 82) u116 116)⟩,⟨Z1396,Z3115,(R (R Z6885 u6 6) u70 70),(R Z7702 u89 89)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3559,(R (R Z6996 u6 6) u70 70),(R (R Z1735 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1896 u33 33) u53 53),Z3670,(R (R (R Z7026 u6 6) u70 70) u116 116)⟩,⟨Z588,(R u110 (R u77 Z2330 77) 110),Z4154,Z7254⟩,⟨(R (R Z1147 u70 70) u82 82),(R u119 Z2829 119),(R (R Z6053 u6 6) u70 70),(R (R Z7587 u83 83) u89 89)⟩,⟨Z1481,(R u119 Z3252 119),(R (R (R Z6926 u6 6) u70 70) u116 116),(R Z7758 u116 116)⟩⟩,⟨⟨(R u1 Z104 1),(R u119 Z2019 119),Z3813,(R Z7125 u89 89)⟩,⟨(R u110 (R u77 Z704 77) 110),(R u48 Z2403 48),Z4314,Z7284⟩,⟨(R u96 Z1245 96),Z2958,(R Z6750 u82 82),(R Z7638 u89 89)⟩,⟨(R u96 Z1549 96),Z3339,(R (R (R (R Z6960 u6 6) u70 70) u83 83) u89 89),Z7824⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z2138,Z3869,(R Z7208 u82 82)⟩,⟨(R u51 Z945 51),(R u51 (R u49 Z2578 49) 51),Z4438,(R (R Z7498 u82 82) u83 83)⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z3049 u115 115),(R Z6817 u83 83),Z7664⟩,⟨(R u96 Z1644 96),Z3488,(R (R Z6979 u6 6) u70 70),(R u96 Z1644 96)⟩⟩,⟨⟨Z472,Z2229,Z4062,Z7231⟩,⟨Z1042,(R u113 Z2725 113),Z4594,(R (R Z7567 u83 83) u89 89)⟩,⟨Z1413,Z3156,(R (R (R Z6895 u6 6) u70 70) u116 116),(R Z7710 u89 89)⟩,⟨Z1761,Z3613,(R (R Z7002 u6 6) u70 70),Z1761⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1923,Z3703,Z7037⟩,⟨(R (R Z614 u80 80) u108 108),(R u112 (R u110 Z2375 110) 112),Z4170,Z7262⟩,⟨(R u119 Z1190 119),(R Z2862 u55 55),(R Z6471 u116 116),(R (R Z7591 u83 83) u116 116)⟩,⟨(R u77 Z1508 77),(R u48 (R u32 Z3284 32) 48),(R (R (R Z6947 u6 6) u70 70) u82 82),Z7774⟩⟩,⟨⟨Z184,(R u48 Z2044 48),Z3829,Z7138⟩,⟨(R u77 Z761 77),(R u113 Z2507 113),Z4338,Z7361⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z2970 u50 50) u57 57),Z6761,Z7644⟩,⟨(R u96 Z1559 96),Z3412,(R (R (R Z6964 u6 6) u70 70) u83 83),(R u96 Z1559 96)⟩⟩,⟨⟨Z326,Z2156,Z3875,(R Z7214 u82 82)⟩,⟨(R u51 Z956 51),(R u51 (R u49 Z2591 49) 51),Z4454,(R (R Z7513 u82 82) u89 89)⟩,⟨Z1360,Z3077,Z6840,(R Z7675 u116 116)⟩,⟨(R u96 Z1652 96),Z3505,(R (R (R (R Z6986 u6 6) u70 70) u89 89) u116 116),(R u96 Z1652 96)⟩⟩,⟨⟨(R Z484 u9 9),(R (R Z2238 u108 108) u111 111),Z4086,(R Z7238 u89 89)⟩,⟨Z1090,Z2749,Z4618,(R Z7571 u83 83)⟩,⟨(R u96 Z1440 96),(R Z3181 u46 46),(R (R (R Z6904 u6 6) u70 70) u83 83),(R (R Z7718 u89 89) u116 116)⟩,⟨(R (R Z1814 u67 67) u115 115),Z3617,(R (R Z7007 u6 6) u70 70),(R (R Z1814 u67 67) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1936,Z3716,Z7052⟩,⟨(R u77 (R Z665 u73 73) 77),(R u112 (R u110 Z2385 110) 112),Z4186,Z7270⟩,⟨(R u32 Z1212 32),(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R Z6719 u6 6) u70 70),(R (R Z7599 u83 83) u116 116)⟩,⟨(R u32 Z1521 32),Z3325,(R (R (R Z6951 u6 6) u70 70) u82 82),(R Z7784 u116 116)⟩⟩,⟨⟨Z194,Z2084,Z3848,(R Z7160 u116 116)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u113 Z2515 113),Z4362,Z7380⟩,⟨Z1312,Z2994,(R Z6794 u82 82),Z7649⟩,⟨(R u32 Z1582 32),Z3433,(R (R (R Z6969 u6 6) u70 70) u83 83),(R u32 Z1582 32)⟩⟩,⟨⟨(R Z352 u67 67),(R u110 Z2169 110),Z3879,(R Z7218 u83 83)⟩,⟨Z991,(R u51 Z2637 51),Z4470,(R (R Z7525 u82 82) u116 116)⟩,⟨Z1374,(R (R (R Z3104 u108 108) u116 116) u128 128),Z6861,(R Z7690 u89 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3524,(R (R (R Z6991 u6 6) u70 70) u89 89),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R Z510 u73 73),(R u48 Z2254 48),Z4122,(R (R Z7242 u89 89) u116 116)⟩,⟨Z1095,(R (R Z2759 u50 50) u53 53),Z4686,(R (R Z7578 u83 83) u89 89)⟩,⟨(R u96 Z1450 96),(R u110 Z3190 110),(R (R Z6909 u6 6) u70 70),(R Z7724 u89 89)⟩,⟨Z1821,Z3632,(R (R Z7013 u6 6) u70 70),Z1821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14266 ok14266)
