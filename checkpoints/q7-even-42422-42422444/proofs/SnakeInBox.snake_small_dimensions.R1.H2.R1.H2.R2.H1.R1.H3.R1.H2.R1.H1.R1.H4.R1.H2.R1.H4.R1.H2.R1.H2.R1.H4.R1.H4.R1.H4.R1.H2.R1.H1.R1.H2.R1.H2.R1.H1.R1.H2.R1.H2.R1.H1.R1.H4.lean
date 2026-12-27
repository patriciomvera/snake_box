import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s40916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506473) (lf 135249862737940) (lf 57349)) (node (lf 11879653513) (lf 7822131139562495524888) (lf 11879653513) (lf 11879653513)) (node (lf 59929625469003) (lf 9298113875234985246772) (lf 59929625469003) (lf 59929625469003)) (node (lf 1827025) (lf 141303754604618) (lf 1827025) (lf 1827025))) (node (node (lf 918828892453732493) (lf 3359063) (lf 9224470997635414523926) (lf 918828892453732493)) (node (lf 11363716799950966136852) (lf 8855148809891132719132) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027432137) (lf 9150666034429723279432) (lf 14027432137) (lf 14027432137)) (node (lf 131957100495022) (lf 91268592320520) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 86321931657363) (lf 878304192119652376) (lf 909835989533933636) (lf 86321931657363)) (node (lf 4094074925) (lf 9150341752166807830558) (lf 4094074925) (lf 4094074925)) (node (lf 12617996333166656897046) (lf 1157562552315494408) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 68727731871803) (lf 7231799293808627335180) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 155037179789340) (lf 1144052856904466556) (lf 155037179789340) (lf 155037179789340)) (node (lf 1515681) (lf 9371846801737359360040) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029675210) (lf 141303754178582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 882796795959738382) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271623) (lf 3227955) (lf 9224281845351552991252) (lf 13745036271623)) (node (lf 15906250925) (lf 7379508360984463310872) (lf 15906250925) (lf 15906250925)) (node (lf 130305886871693) (lf 8855274924974350483510) (lf 130305886871693) (lf 130305886871693)) (node (lf 16242262210) (lf 1157562559026380908) (lf 16242262210) (lf 16242262210))) (node (node (lf 113811198713999) (lf 3342701) (lf 111063963320394) (lf 113811198713999)) (node (lf 135801968320663) (lf 7379508363183486566428) (lf 135801968320663) (lf 135801968320663)) (node (lf 133604958691475) (lf 9372081008709192351820) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880275) (lf 1125974681821003784) (lf 16577880275) (lf 16577880275))) (node (node (lf 17044108140551) (lf 1135014318951071772) (lf 1108019661906018372) (lf 17044108140551)) (node (lf 9298010295745849426076) (lf 7822230222052832739358) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135804653068439) (lf 1098966829160628236) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372081034555501134010) (lf 108861046800396) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 990895282853224588) (lf 6420178585559972954128) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1459212463588810756) (lf 7527172396562072010796) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8389369885) (lf 17248993446) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 891820487888896014) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92369178460297) (lf 3506497) (lf 1125991176375058454) (lf 92369178460297)) (node (lf 855780697969049742) (lf 7600959361861928157208) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12322848423588720623630) (lf 8043699252721969889338) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16846250187) (lf 5460875831733246869512) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175837705) (lf 3219847) (lf 135255769268332) (lf 26939175837705)) (node (lf 8120639513) (lf 9297996768450533867548) (lf 8120639513) (lf 8120639513)) (node (lf 64327135043605) (lf 9372081014206750490710) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 9002920909869565952008) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118207768879251) (lf 918841538447507508) (lf 137455463874682) (lf 118207768879251)) (node (lf 12819292335) (lf 9150422816960100646942) (lf 12819292335) (lf 12819292335)) (node (lf 8120901705) (lf 725162013311025172) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245757) (lf 135253218918412) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 999887088878010510) (lf 8855247882485865283600) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 114912455614661) (lf 7527091336166825705524) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376054863) (lf 17248993330) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 9224281842053018107918) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9887797121270329483268) (lf 3391821) (lf 909835986446925846) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 9371909843336049639448) (lf 16174686381) (lf 16174686381)) (node (lf 13893165199) (lf 9298140900131284402234) (lf 13893165199) (lf 13893165199)) (node (lf 139104127393965) (lf 7453151213295266594824) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 16510402610) (lf 7674638256168252833928)) (node (lf 8254906427) (lf 8043744272225569259548) (lf 8254906427) (lf 8254906427)) (node (lf 134704738771093) (lf 137449759055994) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144050661371822294) (lf 7748272099076415275020) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 84628054252200188107210760) (lf 954875284275494988) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 466993) (lf 8043735266125826129950) (lf 466993) (lf 466993)) (node (lf 8255152219) (lf 1157559254585868308) (lf 8255152219) (lf 8255152219)) (node (lf 17114816735) (lf 7453151216593801478158) (lf 17114816735) (lf 17114816735))) (node (node (lf 1409192) (lf 7526974227183351070744) (lf 1409192) (lf 1409192)) (node (lf 181425459003467) (lf 9371846808334429126708) (lf 181425459003467) (lf 181425459003467)) (node (lf 778333) (lf 111063962566689) (lf 778333) (lf 778333)) (node (lf 3195163) (lf 1107967981637517332) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597587) (lf 3260715) (lf 7748515297854340235284) (lf 1597587)) (node (lf 163831125229612) (lf 9150296712871999160344) (lf 163831125229612) (lf 163831125229612)) (node (lf 100344827939109294114947140) (lf 9371909858729212428340) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1810641) (lf 1062964968028782625) (lf 1810641) (lf 1810641))) (node (node (lf 25840603766799) (lf 3490139) (lf 111061815083058) (lf 25840603766799)) (node (lf 16443220149) (lf 6346436651858344083484) (lf 16443220149) (lf 16443220149)) (node (lf 14027399313) (lf 9372081006510169096264) (lf 14027399313) (lf 14027399313)) (node (lf 7584194641) (lf 945847190340386824) (lf 7584194641) (lf 7584194641))) (node (node (lf 117108525670547) (lf 963877532842246168) (lf 135253219377220) (lf 117108525670547)) (node (lf 8389107757) (lf 8043555122140730982430) (lf 8389107757) (lf 8389107757)) (node (lf 119311441748119) (lf 1157506477490077708) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140467) (lf 9002686724887965515788) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 4093878293) (lf 6420151563962208682000) (lf 4093878293) (lf 4093878293)) (node (lf 2105505) (lf 9371927866530652176424) (lf 2105505) (lf 2105505)) (node (lf 1126020867820241098) (lf 17248337970) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227907) (lf 1062940781054885902) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541129293829) (lf 3391797) (lf 9224434967738883866644) (lf 22541129293829)) (node (lf 15906218125) (lf 7896017195049270280216) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 9150539923744552026166) (lf 121509793800333) (lf 121509793800333)) (node (lf 991305) (lf 5460866824533992112136) (lf 991305) (lf 991305))) (node (node (lf 113811198828687) (lf 3506545) (lf 16510402726) (lf 113811198828687)) (node (lf 1107986675685179542) (lf 8043591149838238384156) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 133605361344659) (lf 9150566958536455831630) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867093) (lf 8707745983091911983112) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47830433718279) (lf 878304192522305566) (lf 1062960576022282314) (lf 47830433718279)) (node (lf 4228341791) (lf 9297969747952281223198) (lf 4228341791) (lf 4228341791)) (node (lf 9076798002144061571222) (lf 725160913396727822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 135249325867020) (lf 2072701) (lf 2072701))) (node (node (lf 4228112407) (lf 7526983229984559317008) (lf 4228112407) (lf 4228112407)) (node (lf 112163609419970) (lf 9371864818334892130348) (lf 112163609419970) (lf 112163609419970)) (node (lf 14832853149) (lf 13287964705) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 1107993270002679822) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597722763) (lf 3227973) (lf 945838390623223830) (lf 9597722763)) (node (lf 3288719377) (lf 7822338305145354944536) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 8043708259921224646714) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722466349) (lf 7231763262812585050120) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072136) (lf 3342715) (lf 137455463612538) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 8043681221830785957916) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726246480931749908) (lf 9298276025712291807322) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1117027414004367540) (lf 9002956938666584981512) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 100615985488019) (lf 1135014320695902262) (lf 1108019662308671562) (lf 100615985488019)) (node (lf 17114325167) (lf 7822320294045380313118) (lf 17114325167) (lf 17114325167)) (node (lf 14564384969) (lf 81372517908500) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131228) (lf 8707809035685718540300) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1318945) (lf 8855274904083629555728) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 7896044232040197341236) (lf 119310502125705) (lf 119310502125705)) (node (lf 6375989279) (lf 141300533329988) (lf 6375989279) (lf 6375989279)) (node (lf 3277077) (lf 9224317870850037137422) (lf 3277077) (lf 3277077)))) (node (node (node (lf 112709673787531) (lf 3457359) (lf 135253219000342) (lf 112709673787531)) (node (lf 32439284441139) (lf 9372026936926361485336) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 9372026955618059157562) (lf 5436465229) (lf 5436465229)) (node (lf 1135037413930401964) (lf 1107966881320566792) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 115458788458643) (lf 878287698908119056) (lf 1098989367538040882) (lf 115458788458643)) (node (lf 1007675) (lf 9298140883638609985564) (lf 1007675) (lf 1007675)) (node (lf 134704470204565) (lf 725160912994074632) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050111280234678) (lf 5534689831825006821388) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 119307280507017) (lf 1144026468625399884) (lf 119307280507017) (lf 119307280507017)) (node (lf 1056817) (lf 9150566932148176764958) (lf 1056817) (lf 1056817)) (node (lf 67626072694859) (lf 91270270861334) (lf 67626072694859) (lf 67626072694859)) (node (lf 17114783935) (lf 1107966881723219982) (lf 17114783935) (lf 17114783935))) (node (node (lf 100067236446375) (lf 8043483061248158040088) (lf 100067236446375) (lf 100067236446375)) (node (lf 129207314784459) (lf 9150503893848021368884) (lf 129207314784459) (lf 129207314784459)) (node (lf 761945) (lf 115462009790546) (lf 761945) (lf 761945)) (node (lf 3326235) (lf 909818394126663700) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 4630585349) (lf 3440941) (lf 945864783331737620) (lf 4630585349)) (node (lf 19998916654) (lf 8043537104443686584344) (lf 19998916654) (lf 19998916654)) (node (lf 114912724082885) (lf 9371927873127721943092) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105561) (lf 141303754670162) (lf 2105561) (lf 2105561))) (node (node (lf 9961448981879765196806) (lf 3440993) (lf 16510140466) (lf 9961448981879765196806)) (node (lf 31339772796951) (lf 6862963500321660567580) (lf 31339772796951) (lf 31339772796951)) (node (lf 1522266157846528083) (lf 9298122895628379537484) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16175177937) (lf 1125991175435534344) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136316053) (lf 878288799225069596) (lf 1107996572161491012) (lf 117110136316053)) (node (lf 12685107357) (lf 7379481342685233922078) (lf 12685107357) (lf 12685107357)) (node (lf 122609976631495) (lf 88520081686540) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 108862792368140) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736230924) (lf 6420169578360718196752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 9297942734051098345516) (lf 1663171) (lf 1663171)) (node (lf 6241869901) (lf 13288915105) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 882783596854001678) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 91269531844630) (lf 79790579942186610048679940)) (node (lf 4228243471) (lf 7379535382582227583000) (lf 4228243471) (lf 4228243471)) (node (lf 8117504253868195217548) (lf 9372062982216054931510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121098281) (lf 7231754255613330292744) (lf 8121098281) (lf 8121098281))) (node (node (lf 927837191354318991) (lf 3252619) (lf 1098989370893828170) (lf 927837191354318991)) (node (lf 3825655849) (lf 7379535384781250838556) (lf 3825655849) (lf 3825655849)) (node (lf 8929206032956583854226) (lf 9150566961834990714964) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1675405039931916340) (lf 909835985507401736) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47832447049751) (lf 963877533244899358) (lf 1062964974068793426) (lf 47832447049751)) (node (lf 8523341879) (lf 9297978755151535980574) (lf 8523341879) (lf 8523341879)) (node (lf 1777753) (lf 88520215904270) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 8707745985290935238668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6375858207) (lf 8043492064049366286352) (lf 6375858207) (lf 6375858207)) (node (lf 963883583378350274) (lf 9372026947921477763116) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16980353229) (lf 111061479538738) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 1062958373240930318) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155085) (lf 3424585) (lf 1125982378402398230) (lf 1155085)) (node (lf 3288670225) (lf 9371864807339775852568) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 8043735281518988918842) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441399271468) (lf 8707502788712033533960) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 97316511015049) (lf 3441021) (lf 1062957271447273522) (lf 97316511015049)) (node (lf 12416524441) (lf 8043699236229295472668) (lf 12416524441) (lf 12416524441)) (node (lf 119311307530389) (lf 9372063014101892137072) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775538359) (lf 9224434961141814099976) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 819742003801809042) (lf 981891933633462330) (lf 1108019662845542482) (lf 819742003801809042)) (node (lf 516153) (lf 9150485867354883948574) (lf 516153) (lf 516153)) (node (lf 16711885013) (lf 108862456889364) (lf 16711885013) (lf 16711885013)) (node (lf 9445872510601273245884) (lf 9224434963340837355532) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270353) (lf 9371864802941729341456) (lf 270353) (lf 270353)) (node (lf 7969930299079227113608) (lf 9297996781644673400884) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114587355) (lf 945863682545041476) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 747680011447877652) (lf 3277079) (lf 3277079)))) (node (node (node (lf 95118293082253) (lf 3227987) (lf 9002920917566147346454) (lf 95118293082253)) (node (lf 168229171806259) (lf 6641539521041959993372) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448841) (lf 9150503904843137646664) (lf 5436448841) (lf 5436448841)) (node (lf 17114734767) (lf 7231799291609604079624) (lf 17114734767) (lf 17114734767))) (node (node (lf 46731190542357) (lf 963877532305375248) (lf 1098993765584617522) (lf 46731190542357)) (node (lf 137451705696443) (lf 6346436652957855711262) (lf 137451705696443) (lf 137451705696443)) (node (lf 9002984002601856041108) (lf 882794046778015752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641107641) (lf 891794099475218444) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7969822190145161576584) (lf 1117009268907638868) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564849) (lf 9372026940224896368670) (lf 1564849) (lf 1564849)) (node (lf 104576584825608357357961290) (lf 108862456905750) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056895) (lf 891795199121080334) (lf 1056895) (lf 1056895))) (node (node (lf 12215238823) (lf 6346391613663047041048) (lf 12215238823) (lf 12215238823)) (node (lf 8043708269824413548682) (lf 8043708256622689763380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 729169) (lf 16510402721) (lf 729169) (lf 729169)) (node (lf 3473693) (lf 135251071500308) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1006706695) (lf 3506479) (lf 1126008768426885140) (lf 1006706695)) (node (lf 7315365933) (lf 7379481339386699038744) (lf 7315365933) (lf 7315365933)) (node (lf 130305886871749) (lf 9372080995515052818484) (lf 130305886871749) (lf 130305886871749)) (node (lf 9445732885817342951584) (lf 1157559260491448428) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96216999387275) (lf 3539297) (lf 945863685028069444) (lf 96216999387275)) (node (lf 135802102669479) (lf 6862972507520915324956) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410953392339) (lf 9150666036628746534988) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 945830694041829384) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087250813074) (lf 918841536836894748) (lf 1108000970208067652) (lf 954862087250813074)) (node (lf 16980091061) (lf 9297942726354516951070) (lf 16980091061) (lf 16980091061)) (node (lf 118211661586583) (lf 141300532871180) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 1098969577939697676) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 121508719730829) (lf 7822122127965194256400) (lf 121508719730829) (lf 121508719730829)) (node (lf 42336097181701) (lf 8855274919476792344620) (lf 42336097181701) (lf 42336097181701)) (node (lf 8389369941) (lf 115459862306898) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 1062927584633176078) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001391241) (lf 3375425) (lf 945847191279910934) (lf 92919001391241)) (node (lf 105015105872015) (lf 7896044216647034552344) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 8855337977568157040698) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846266603) (lf 8707493781512778776584) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854093) (lf 3449251) (lf 1098993768940339282) (lf 26939175854093)) (node (lf 3825639449) (lf 7896044218846057807900) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158341) (lf 9298140915524447191126) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 135253218885640) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256777044238889312262) (lf 954870334929666092) (lf 135255769530476) (lf 10256777044238889312262)) (node (lf 12819325111) (lf 7822257243650597011486) (lf 12819325111) (lf 12819325111)) (node (lf 5973401625) (lf 1098966829294845966) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672121417788) (lf 909835985775837196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014031999119) (lf 6862963493724590800912) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 8855274920576303972398) (lf 1646665) (lf 1646665)) (node (lf 6376087639) (lf 129753177489458) (lf 6376087639) (lf 6376087639)) (node (lf 3375377) (lf 7748542316153569624078) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42334217707533) (lf 3244363) (lf 8707745990788493377558) (lf 42334217707533)) (node (lf 11879702673) (lf 8043735262827291246616) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 8043744288718243676218) (lf 122609439694991) (lf 122609439694991)) (node (lf 130307900154029) (lf 747678911130927112) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6493974569610265067656) (lf 3359103) (lf 111063962566706) (lf 6493974569610265067656)) (node (lf 499771) (lf 7896161312436369653788) (lf 499771) (lf 499771)) (node (lf 117112149942421) (lf 88520216551438) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310421719) (lf 747675612864430092) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851410) (lf 963880284506996808) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499769) (lf 8855355976573503766558) (lf 499769) (lf 499769)) (node (lf 16711884953) (lf 945844442366623764) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893577273406) (lf 747678911533580302) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1319057) (lf 6420169582758764707864) (lf 1319057) (lf 1319057)) (node (lf 972891882211803272) (lf 8043681235024925491252) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 14967038111) (lf 1098986072023400516) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 7453160227091591118868) (lf 3473689) (lf 3473689)))) (node (node (node (lf 774704907479523466) (lf 3391829) (lf 9002956946363166375958) (lf 774704907479523466)) (node (lf 11363464596172608782356) (lf 7600770212876601507868) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027448525) (lf 9298113886230101524552) (lf 14027448525) (lf 14027448525)) (node (lf 15772278959) (lf 8707538817509052563464) (lf 15772278959) (lf 15772278959))) (node (node (lf 46732801187861) (lf 878287699444989976) (lf 1126029657402867762) (lf 46732801187861)) (node (lf 4094124085) (lf 7379454321087469649950) (lf 4094124085) (lf 4094124085)) (node (lf 48934106587159) (lf 141300532838408) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410180837560) (lf 1107966881589002252) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 6107389981) (lf 1144031966183538774) (lf 6107389981) (lf 6107389981)) (node (lf 1548465) (lf 8855274917277769089064) (lf 1548465) (lf 1548465)) (node (lf 122610245066955) (lf 1157554856673509398) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 9002686725987477143566) (lf 2105599) (lf 2105599))) (node (node (lf 12416524455) (lf 6862900447727854010392) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 7896161325630509187124) (lf 1679437) (lf 1679437)) (node (lf 663585) (lf 1157540566511796298) (lf 663585) (lf 663585)) (node (lf 3490079) (lf 909808493555761172) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 17314136068) (lf 3162411) (lf 1125981278890770452) (lf 17314136068)) (node (lf 12416524425) (lf 7895918115857467949080) (lf 12416524425) (lf 12416524425)) (node (lf 59928551710733) (lf 9371900851529957670964) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105567) (lf 1126010965704917025) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 3424599) (lf 1126035156840169494) (lf 1171471)) (node (lf 12416622741) (lf 9150296715071022415900) (lf 12416622741) (lf 12416622741)) (node (lf 16174948557) (lf 9298239987019668127816) (lf 16174948557) (lf 16174948557)) (node (lf 139654084542638) (lf 882796795557085192) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 99516071190675) (lf 918841536568459288) (lf 945864786552963140) (lf 99516071190675)) (node (lf 4094074909) (lf 6862963501421172195358) (lf 4094074909) (lf 4094074909)) (node (lf 1540282755513507862) (lf 725157614727577612) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 69827243499579) (lf 891795198986862604) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 155037179789342) (lf 5756068777307456864272) (lf 155037179789342) (lf 155037179789342)) (node (lf 2105529) (lf 9150503887250951602216) (lf 2105529) (lf 2105529)) (node (lf 999920078253867210) (lf 1125988427595989014) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3187075) (lf 108862792384526) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133315338247) (lf 3277107) (lf 8707809040083765051412) (lf 40133315338247)) (node (lf 130304007577741) (lf 7527082313574408159256) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 9297996782744185028662) (lf 114912724033677) (lf 114912724033677)) (node (lf 991345) (lf 1157562559563251828) (lf 991345) (lf 991345))) (node (node (lf 96217938911371) (lf 3285391) (lf 115462009831506) (lf 96217938911371)) (node (lf 855785096552431766) (lf 7527082315773431414812) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 133605361377491) (lf 8043735292514105196622) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 891820487486242824) (lf 16846315731) (lf 16846315731))) (node (node (lf 30238650343447) (lf 1144021518205829148) (lf 9224471022924181962820) (lf 30238650343447)) (node (lf 1564735) (lf 7896017198347805163550) (lf 1564735) (lf 1564735)) (node (lf 135804116066455) (lf 1157559254048997388) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034554964132026) (lf 945832893065084940) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8117414157133615890572) (lf 6641539514444890226704) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459212463857246212) (lf 9150485875051465343020) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832853205) (lf 137450094862458) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 7453367389375915655182) (lf 3178761) (lf 3178761)))) (node (node (node (lf 109961364504713) (lf 3522881) (lf 882787994900512790) (lf 109961364504713)) (node (lf 1450033) (lf 7822320290746845429784) (lf 1450033) (lf 1450033)) (node (lf 1504253957957607438) (lf 8855355991966666555450) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1941613) (lf 5534662808028219293704) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3244411) (lf 1126029660355772524) (lf 44531361882121)) (node (lf 12416639157) (lf 9371783744745506291740) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400632900) (lf 9150666044325327929434) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 1107996568134959112) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985504407) (lf 1135014320561684532) (lf 9002956974950468698186) (lf 100615985504407)) (node (lf 12819292319) (lf 9297996769550045495326) (lf 12819292319) (lf 12819292319)) (node (lf 5973286937) (lf 91270270844948) (lf 5973286937) (lf 5973286937)) (node (lf 139105067180253) (lf 1126008767890014220) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 999903581619609750) (lf 7527109330774125920272) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 119310502125765) (lf 7600878312461798129716) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523604055) (lf 137449758998578) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 8707809036785230168078) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9887797121271134789636) (lf 3457357) (lf 945864783465955350) (lf 9887797121271134789636)) (node (lf 11879653521) (lf 9298140881439586730008) (lf 11879653521) (lf 11879653521)) (node (lf 14966972559) (lf 9371927876426256826426) (lf 14966972559) (lf 14966972559)) (node (lf 1135039063399416012) (lf 7748299118475156291592) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10134659219) (lf 3506559) (lf 137452242026546) (lf 10134659219)) (node (lf 483379) (lf 9298122869240100470812) (lf 483379) (lf 483379)) (node (lf 134705007206597) (lf 725156514947497992) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050661371822262) (lf 8707502790911056789516) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 84628054252200188107194376) (lf 963882483530252364) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 466977) (lf 9298113863140357341214) (lf 466977) (lf 466977)) (node (lf 52232909905995) (lf 135250735955988) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114816703) (lf 7748299121773691174926) (lf 17114816703) (lf 17114816703))) (node (node (lf 1474728) (lf 7600761203478323494936) (lf 1474728) (lf 1474728)) (node (lf 181425459019851) (lf 7822338320538517733428) (lf 181425459019851) (lf 181425459019851)) (node (lf 778329) (lf 111063963279434) (lf 778329) (lf 778329)) (node (lf 3244315) (lf 91269397626900) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 13020315786) (lf 3309867) (lf 1107993270405333012) (lf 13020315786)) (node (lf 163831125229612) (lf 9297870665461944008728) (lf 163831125229612) (lf 163831125229612)) (node (lf 100344237589254090412032012) (lf 8855419039062914973748) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2105565) (lf 1098993765584617505) (lf 2105565) (lf 2105565))) (node (node (lf 43432789811215) (lf 3318163) (lf 115459861659698) (lf 43432789811215)) (node (lf 16443154581) (lf 6862945485923151052828) (lf 16443154581) (lf 16443154581)) (node (lf 16174948497) (lf 8043735291414593568844) (lf 16174948497) (lf 16174948497)) (node (lf 7584194609) (lf 1062940780652232712) (lf 7584194609) (lf 7584194609))) (node (node (lf 117110136283283) (lf 981891931351760920) (lf 1126008771648110660) (lf 117110136283283)) (node (lf 8389107741) (lf 8855211861385427648542) (lf 8389107741) (lf 8389107741)) (node (lf 135804250415303) (lf 725162012774154252) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140459) (lf 9224047653772882788364) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 6241361941) (lf 6862873421732043227152) (lf 6241361941) (lf 6241361941)) (node (lf 9445588753034933305504) (lf 9150666016837537234984) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1126021967331868874) (lf 107763280150561) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260675) (lf 1098969578073915406) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133315338245) (lf 3424565) (lf 1108019658684792852) (lf 40133315338245)) (node (lf 130304812884109) (lf 8043591147639215128600) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 9371900852629469298742) (lf 130305886822541) (lf 130305886822541)) (node (lf 991273) (lf 5534653800828964536328) (lf 991273) (lf 991273))) (node (node (lf 783713206245908618) (lf 3539313) (lf 137452242387066) (lf 783713206245908618)) (node (lf 1107989974220062870) (lf 9371756723147742019612) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8929206034056162730178) (lf 9298140911126400680014) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867061) (lf 9002893888271801679880) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832447000599) (lf 900827138461597726) (lf 1098989373041311818) (lf 47832447000599)) (node (lf 8523341883) (lf 6863008537417445982238) (lf 8523341883) (lf 8523341883)) (node (lf 9076770979996205891734) (lf 725162012908371982) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084845) (lf 1125976880844259340) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6375596055) (lf 7600770206279531741200) (lf 6375596055) (lf 6375596055)) (node (lf 116561655931074) (lf 8043735273822407524396) (lf 116561655931074) (lf 116561655931074)) (node (lf 14832804045) (lf 13288874034) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 9224254820455253835790) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13624254603) (lf 3260741) (lf 1062931982679687190) (lf 13624254603)) (node (lf 3288703017) (lf 8043699234030272217112) (lf 3288703017) (lf 3288703017)) (node (lf 14027448519) (lf 8855364999165921312826) (lf 14027448519) (lf 14027448519)) (node (lf 68726792233005) (lf 891790800671850504) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849055752) (lf 3375485) (lf 108864805044274) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 9371846795140289593372) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400518164) (lf 9372063002007264231514) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513849524) (lf 1108000966181535752) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532435) (lf 1144021519950659638) (lf 1126035160329830474) (lf 118208171532435)) (node (lf 17114325151) (lf 7896107270340352737310) (lf 17114325151) (lf 17114325151)) (node (lf 16711885015) (lf 141297176690708) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131196) (lf 9002956940865608237068) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270367) (lf 9150485859658302554128) (lf 270367) (lf 270367)) (node (lf 114912455598217) (lf 8043618184630142189620) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523603999) (lf 909834887673495620) (lf 8523603999) (lf 8523603999)) (node (lf 3293461) (lf 1108019658282139662) (lf 3293461) (lf 3293461)))) (node (node (node (lf 95118293049483) (lf 3539279) (lf 1126008768561102870) (lf 95118293049483)) (node (lf 1378133375436881971) (lf 9298275989428408090648) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465225) (lf 9298276008120105762874) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399170220) (lf 9224038644374604775432) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1220629) (lf 878288798419763216) (lf 135253486813234) (lf 1220629)) (node (lf 12752224443) (lf 9371927859933582409756) (lf 12752224443) (lf 12752224443)) (node (lf 9003002018649834406084) (lf 1157506477221642248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872528070710125068344) (lf 747678911399362572) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 6789122479188201341064) (lf 981897981551394894) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96718788214909369626001440) (lf 9298140884738121613342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6107586635) (lf 141298385469462) (lf 6107586635) (lf 6107586635)) (node (lf 140204310257855) (lf 747680011045224462) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 100067236446375) (lf 9297861658262689251352) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410282221707) (lf 9298077846437966217268) (lf 120410282221707) (lf 120410282221707)) (node (lf 761937) (lf 141303083483244) (lf 761937) (lf 761937)) (node (lf 3375389) (lf 945847191145693204) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1409392645) (lf 3457325) (lf 1062958373643583508) (lf 1409392645)) (node (lf 1417261) (lf 6641611576436974796824) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 9150666023434607001652) (lf 130306155323595) (lf 130306155323595)) (node (lf 1777825) (lf 1126015363751493665) (lf 1777825) (lf 1777825))) (node (node (lf 9961593105863934074886) (lf 3473761) (lf 137450094542898) (lf 9961593105863934074886)) (node (lf 11437260579666835947542) (lf 7527046286976412385308) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 185823237144659) (lf 8855419052257054507084) (lf 185823237144659) (lf 185823237144659)) (node (lf 16175177905) (lf 882780298319118344) (lf 16175177905) (lf 16175177905))) (node (node (lf 117110136348821) (lf 878300893853155356) (lf 9224281871739832057924) (lf 117110136348821)) (node (lf 16980091067) (lf 7822203200455068467230) (lf 16980091067) (lf 16980091067)) (node (lf 135804653068499) (lf 141296639819788) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578857179) (lf 909818393589792780) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 103914386137229) (lf 6641530507245635469328) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 9371729710346070769708) (lf 1728707) (lf 1728707)) (node (lf 8389369947) (lf 17248600230) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 108861181018126) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79791760533807327459983364) (lf 3506487) (lf 882796796496609302) (lf 79791760533807327459983364)) (node (lf 1360121175547961358) (lf 7527109335172172431384) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8707800064226900869260) (lf 7527172404258653405242) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7583899689) (lf 891789701160206344) (lf 7583899689) (lf 7583899689))) (node (node (lf 927837191354310794) (lf 3375481) (lf 135253487566922) (lf 927837191354310794)) (node (lf 3825655833) (lf 7527109337371195686940) (lf 3825655833) (lf 3825655833)) (node (lf 8929206034056095482002) (lf 9298239993616737894484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675407238955171892) (lf 945864782526431240) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47832446984199) (lf 981891931754414110) (lf 1098993771087822930) (lf 47832446984199)) (node (lf 4228243487) (lf 7379535385880762466334) (lf 4228243487) (lf 4228243487)) (node (lf 5973401685) (lf 882794047180668942) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419804) (lf 9002893890470824935436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 34636696838159) (lf 8855148803294062952464) (lf 34636696838159) (lf 34636696838159)) (node (lf 113263121064130) (lf 9372080991117006307372) (lf 113263121064130) (lf 113263121064130)) (node (lf 14832738461) (lf 141300800766002) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 1098987170259959822) (lf 3162383) (lf 3162383)))) (node (node (node (lf 24740152582149) (lf 3457353) (lf 891820488425766934) (lf 24740152582149)) (node (lf 7583703057) (lf 8043708241229526974488) (lf 7583703057) (lf 7583703057)) (node (lf 13893198023) (lf 8855392020763685584954) (lf 13893198023) (lf 13893198023)) (node (lf 139104396091627) (lf 9002650693891923230728) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114908697059465) (lf 3473789) (lf 1098986069003108402) (lf 114908697059465)) (node (lf 16711622825) (lf 9298077833243826683932) (lf 16711622825) (lf 16711622825)) (node (lf 121510330785989) (lf 9372081028500401651824) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672215) (lf 1108019657879486472) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 963857191877664914) (lf 1080971125435793466) (lf 1126035160866701394) (lf 963857191877664914)) (node (lf 516145) (lf 9298059819944828796958) (lf 516145) (lf 516145)) (node (lf 14564368537) (lf 909808493555621908) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 1108019658147921932) (lf 2089087) (lf 2089087))) (node (node (lf 1319071) (lf 9372026932528314974224) (lf 1319071) (lf 1319071)) (node (lf 936859236700815496) (lf 7527172400960118521908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 14967070879) (lf 1062957271447273505) (lf 14967070879) (lf 14967070879)) (node (lf 3375385) (lf 675621311321653268) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112710479126669) (lf 3277139) (lf 1107996569074483222) (lf 112710479126669)) (node (lf 1482805) (lf 6862900449926877265948) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 9298077857433082495048) (lf 5436448785) (lf 5436448785)) (node (lf 16174932143) (lf 891795198718427144) (lf 16174932143) (lf 16174932143))) (node (node (lf 29138736029701) (lf 981891930814890000) (lf 135254023749682) (lf 29138736029701)) (node (lf 16778756283) (lf 6641584558137745408030) (lf 16778756283) (lf 16778756283)) (node (lf 9003002017000365523092) (lf 108860778225672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284664) (lf 7453151215494289850380) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7969822190145161560200) (lf 1135023667417153620) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564833) (lf 9298275992726942973982) (lf 1564833) (lf 1564833)) (node (lf 121510733439179) (lf 909815645481811990) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 7453160223793056235534) (lf 1056893) (lf 1056893))) (node (node (lf 1384489) (lf 6420178589958019465240) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 8855364995867386429492) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1056857) (lf 17248993478) (lf 1056857) (lf 1056857)) (node (lf 3490077) (lf 1125991176240840724) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1543577607) (lf 3522863) (lf 7748542319452104507412) (lf 1543577607)) (node (lf 7315234829) (lf 8043564126041450856472) (lf 7315234829) (lf 7315234829)) (node (lf 112713566560397) (lf 7600896327959819272246) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990891) (lf 141303754883180) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431691) (lf 3178861) (lf 1098986072358944836) (lf 113809185431691)) (node (lf 105015642742935) (lf 7822203199355556839452) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211795902611) (lf 9372026965513663807564) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 1062924286098292744) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087519248530) (lf 954870333855924252) (lf 9224317900536851087428) (lf 954862087519248530)) (node (lf 12684992669) (lf 6862999530218191224862) (lf 12684992669) (lf 12684992669)) (node (lf 135804116164759) (lf 945844441829752844) (lf 135804116164759) (lf 135804116164759)) (node (lf 138005018534075) (lf 135251071434764) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 846764701413179532) (lf 7895909104260166680592) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 46734412128261) (lf 9150422824656682041388) (lf 46734412128261) (lf 46734412128261)) (node (lf 6241820701) (lf 141303083221100) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 1098956382189010958) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187435657) (lf 3408193) (lf 1062940781591756822) (lf 110511187435657)) (node (lf 12819226791) (lf 8043618169236979400728) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 9298059835337991585850) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 9002641686692668473352) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 3506553) (lf 135254024437842) (lf 44531361898509)) (node (lf 8120639541) (lf 8043618171436002656284) (lf 8120639541) (lf 8120639541)) (node (lf 46734814781461) (lf 9150666042126304673878) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706483601589) (lf 1126008767621578760) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777044239291965446) (lf 954870335063883822) (lf 1126029662503256172) (lf 10256777044239291965446)) (node (lf 12819325103) (lf 7896044219945569435678) (lf 12819325103) (lf 12819325103)) (node (lf 5973385289) (lf 1157559254183215118) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792886373586534460) (lf 945864782794866700) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122608365592727) (lf 9150359758868735950864) (lf 122608365592727) (lf 122608365592727)) (node (lf 5973286981) (lf 9298239972726016966702) (lf 5973286981) (lf 5973286981)) (node (lf 6376087631) (lf 134148203626529) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 8707773007988211138574) (lf 3408145) (lf 3408145)))) (node (node (node (lf 24740957888517) (lf 3260747) (lf 9002893895968383074326) (lf 24740957888517)) (node (lf 16174686383) (lf 9371900836136794882072) (lf 16174686383) (lf 16174686383)) (node (lf 13893197967) (lf 8855401027962940342330) (lf 13893197967) (lf 13893197967)) (node (lf 139104396091597) (lf 666607514997129224) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674566190327676371080) (lf 3383707) (lf 115462009143346) (lf 7674566190327676371080)) (node (lf 8254890043) (lf 8043735265026314502172) (lf 8254890043) (lf 8254890043)) (node (lf 134704470319253) (lf 141303619682337) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310421687) (lf 639588116256112652) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1253401) (lf 981894683016511560) (lf 1253401) (lf 1253401)) (node (lf 499761) (lf 9298077834343338311710) (lf 499761) (lf 499761)) (node (lf 1794139) (lf 1062930883167920148) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577273406) (lf 666610813532012558) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12148121769) (lf 6641530511643681980440) (lf 12148121769) (lf 12148121769)) (node (lf 1663051) (lf 8855337974269622157364) (lf 1663051) (lf 1663051)) (node (lf 17114587343) (lf 1157559257807093828) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 7748308132271480815636) (lf 3490073) (lf 3490073)))) (node (node (node (lf 918820095555379338) (lf 3424597) (lf 1108000967121059862) (lf 918820095555379338)) (node (lf 11363716799950966136882) (lf 7822131141761518780444) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448521) (lf 8855419050058031251528) (lf 14027448521) (lf 14027448521)) (node (lf 17114456239) (lf 9002686722688942260232) (lf 17114456239) (lf 17114456239))) (node (node (lf 10182981046451145187332) (lf 878288798956634136) (lf 135256305729586) (lf 10182981046451145187332)) (node (lf 4094124077) (lf 7527028273677414498334) (lf 4094124077) (lf 4094124077)) (node (lf 52232641470487) (lf 945844441561317384) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056315) (lf 9224038646573628030988) (lf 2056315) (lf 2056315))) (node (node (lf 6107389983) (lf 1135026965952036954) (lf 6107389983) (lf 6107389983)) (node (lf 1548449) (lf 9297996775047603634216) (lf 1548449) (lf 1548449)) (node (lf 138003676356819) (lf 1098966829831716886) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 1107967981234864142) (lf 2105597) (lf 2105597))) (node (node (lf 11342766217) (lf 7379409281792660979736) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162635) (lf 8043735278220454035508) (lf 59928820162635) (lf 59928820162635)) (node (lf 106390194915959185433296928) (lf 1062960569982205985) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522847) (lf 945837291111596052) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1204363) (lf 3195179) (lf 891820488291549204) (lf 1204363)) (node (lf 828759099802173576) (lf 8043492068447412797464) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 44535388872717) (lf 8043744285419708792884) (lf 44535388872717) (lf 44535388872717)) (node (lf 1826977) (lf 1126010968322555978) (lf 1826977) (lf 1826977))) (node (node (lf 17043571204103) (lf 3539287) (lf 107763280150578) (lf 17043571204103)) (node (lf 16443187381) (lf 9297870667660967264284) (lf 16443187381) (lf 16443187381)) (node (lf 14027432081) (lf 9372026963314640552008) (lf 14027432081) (lf 14027432081)) (node (lf 139653681889454) (lf 108862792335368) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 117108257235091) (lf 927848735823216664) (lf 1062958376864809028) (lf 117108257235091)) (node (lf 8389107765) (lf 7379472335485979164702) (lf 8389107765) (lf 8389107765)) (node (lf 119311441748167) (lf 725160913262510092) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702428837122097210) (lf 7453160222693544607756) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1286173) (lf 5829855753602429288464) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 9371864816135868874792) (lf 1450145) (lf 1450145)) (node (lf 1126021967399051474) (lf 1157562553255018518) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3195139) (lf 909818393724010510) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133852209159) (lf 3309875) (lf 1108000966986842132) (lf 40133852209159)) (node (lf 12684992653) (lf 7600869289869380583448) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323533) (lf 9298077847537477845046) (lf 130306155323533) (lf 130306155323533)) (node (lf 925769) (lf 141304023400570) (lf 925769) (lf 925769))) (node (node (lf 113810124955787) (lf 3457393) (lf 129755660992620) (lf 113810124955787)) (node (lf 1107989974287311014) (lf 7822230220953321111580) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410953375891) (lf 9150539936938691559502) (lf 120410953375891) (lf 120410953375891)) (node (lf 1126035163149394130) (lf 7453367386077380771848) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 47830836387863) (lf 878296495940796446) (lf 1126035159927177284) (lf 47830836387863)) (node (lf 4228341815) (lf 8043591150937750011934) (lf 4228341815) (lf 4228341815)) (node (lf 9076798002144061571270) (lf 1125988426924900364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 1062926485121548300) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1302559) (lf 6862900443329807499280) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 8043699245025388494892) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 141304022745210) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 7748515294555805351950) (lf 3211529) (lf 3211529)))) (node (node (node (lf 109962438246537) (lf 3547567) (lf 108861717889046) (lf 109962438246537)) (node (lf 3288719405) (lf 9298059816646293913624) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 9150503897146556252218) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930637) (lf 747675612595994632) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44533509398537) (lf 3277179) (lf 135256306139252) (lf 44533509398537)) (node (lf 12416639145) (lf 7822320292945868685340) (lf 12416639145) (lf 12416639145)) (node (lf 102762089264516544363790356) (lf 9298239996915272777818) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135043461982863572) (lf 9224281838754483224584) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 118208171548823) (lf 1144021519816441908) (lf 1108000970610720842) (lf 118208171548823)) (node (lf 17114325175) (lf 9371783745845017919518) (lf 17114325175) (lf 17114325175)) (node (lf 8120901657) (lf 141298385453076) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180221) (lf 9002920912068589207564) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 999903581619609742) (lf 7822257235954015617040) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 110514274869385) (lf 7600896326860307644468) (lf 110514274869385) (lf 110514274869385)) (node (lf 6376054815) (lf 141304022384690) (lf 6376054815) (lf 6376054815)) (node (lf 3178773) (lf 9002956941965119864846) (lf 3178773) (lf 3178773)))) (node (node (node (lf 86321394720907) (lf 3490125) (lf 1062958373777801238) (lf 86321394720907)) (node (lf 16174686377) (lf 9371927857734559154200) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 9150666026733141884986) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399415980) (lf 8707529810309797806088) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14161191059) (lf 3539327) (lf 945866977925742642) (lf 14161191059)) (node (lf 8254873651) (lf 8855419025868775440412) (lf 8254873651) (lf 8254873651)) (node (lf 121510330671253) (lf 1157502079175065608) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117028513516011702) (lf 9002650696090946486284) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 84122774184073) (lf 981896882039767116) (lf 84122774184073) (lf 84122774184073)) (node (lf 1056825) (lf 8043744273325080887326) (lf 1056825) (lf 1056825)) (node (lf 67626341195859) (lf 1125988427461771284) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578693311) (lf 8707529813608332689422) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1474732) (lf 7822122132363240767512) (lf 1474732) (lf 1474732)) (node (lf 120410416455883) (lf 7896125296833490157620) (lf 120410416455883) (lf 120410416455883)) (node (lf 778321) (lf 141300801781834) (lf 778321) (lf 778321)) (node (lf 3277083) (lf 882796796362391572) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 872488965) (lf 3326251) (lf 9224254823753788719124) (lf 872488965)) (node (lf 19998818348) (lf 9371657641756916432920) (lf 19998818348) (lf 19998818348)) (node (lf 100344827939109294114947084) (lf 9150566944242804670516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1810593) (lf 1157559258746617938) (lf 1810593) (lf 1810593))) (node (node (lf 43433863553039) (lf 3375457) (lf 129753513033778) (lf 43433863553039)) (node (lf 1098981675520925844) (lf 8043537106642709839900) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1728595) (lf 9298113888429124780108) (lf 1728595) (lf 1728595)) (node (lf 7583965233) (lf 1098969577671262216) (lf 7583965233) (lf 7583965233))) (node (node (lf 99516339658901) (lf 1135014318682636312) (lf 7748542345840383574084) (lf 99516339658901)) (node (lf 12685107381) (lf 9297933719155262193694) (lf 12685107381) (lf 12685107381)) (node (lf 119311441649815) (lf 1157507577001721868) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204713140443) (lf 91268860755980) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 4093878285) (lf 7822104113566684741648) (lf 4093878285) (lf 4093878285)) (node (lf 1614019) (lf 9372026945722454507560) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 107763280912452) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 135251071451150) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 3506485) (lf 9224470996535902896148) (lf 22541666230281)) (node (lf 1062952877965025420) (lf 9371756720948718764056) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306960629901) (lf 9372026953419035902006) (lf 130306960629901) (lf 130306960629901)) (node (lf 598057) (lf 747674513084350472) (lf 598057) (lf 598057))) (node (node (lf 927828394321764490) (lf 3178869) (lf 945866983562952778) (lf 927828394321764490)) (node (lf 1515577) (lf 6863008536317934354460) (lf 1515577) (lf 1515577)) (node (lf 8043744303020015894674) (lf 9372026966613175435342) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528305913909) (lf 1107993269600026632) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30238650327047) (lf 918841536971112478) (lf 135253487829066) (lf 30238650327047)) (node (lf 4228309039) (lf 7600878300367170224158) (lf 4228309039) (lf 4228309039)) (node (lf 9076798002144061472918) (lf 91270270795790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084797) (lf 891820487754678284) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 4228112399) (lf 7822131135164449013776) (lf 4228112399) (lf 4228112399)) (node (lf 116561924366530) (lf 8855419034664868462636) (lf 116561924366530) (lf 116561924366530)) (node (lf 16980353237) (lf 17248600114) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 909835985910054926) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13624270987) (lf 3293509) (lf 1098960780235522070) (lf 13624270987)) (node (lf 3288702993) (lf 9150503878454858579992) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 9298086856935755857978) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441600868428) (lf 7453124191697502322696) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 79724190736521) (lf 3391869) (lf 909834881834975282) (lf 79724190736521)) (node (lf 12416622745) (lf 7822338307344378200092) (lf 12416622745) (lf 12416622745)) (node (lf 119311307530437) (lf 9372081016405773746266) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982617780) (lf 9224317867551502254088) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782145171) (lf 918841538850160698) (lf 1108015264798965842) (lf 118209782145171)) (node (lf 9371806279240076607646) (lf 8043681222930297585694) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14564384921) (lf 882786895388745748) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 1108000966449971212) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270365) (lf 8855355968876922372112) (lf 270365) (lf 270365)) (node (lf 119310502109321) (lf 8855274923874838855732) (lf 119310502109321) (lf 119310502109321)) (node (lf 14967070935) (lf 945863679390810145) (lf 14967070935) (lf 14967070935)) (node (lf 3326229) (lf 9224470993237368012814) (lf 3326229) (lf 3326229)))) (node (node (node (lf 112710479093899) (lf 3162451) (lf 7748542320551616135190) (lf 112710479093899)) (node (lf 168228903354419) (lf 6198817663272125448220) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965263) (lf 9372062984415078187066) (lf 7583965263) (lf 7583965263)) (node (lf 16175161551) (lf 747680010642571272) (lf 16175161551) (lf 16175161551))) (node (node (lf 15944596496389) (lf 878304191582781456) (lf 1126010965704917042) (lf 15944596496389)) (node (lf 137451705696443) (lf 9372026939125384740892) (lf 137451705696443) (lf 137451705696443)) (node (lf 8117540287063797563540) (lf 725162012505718792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775554777) (lf 666609714020384780) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7969714099905612644488) (lf 963886881576763476) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564861) (lf 9371927861033094037534) (lf 1564861) (lf 1564861)) (node (lf 8255135827) (lf 88520752775190) (lf 8255135827) (lf 8255135827)) (node (lf 9445881521099733975230) (lf 675618012786769934) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11678318759) (lf 9371648634557661675544) (lf 11678318759) (lf 11678318759)) (node (lf 129207314800843) (lf 9371864822732938641460) (lf 129207314800843) (lf 129207314800843)) (node (lf 1056861) (lf 134153707462772) (lf 1056861) (lf 1056861)) (node (lf 3391773) (lf 1062940781457539092) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 4630618117) (lf 3506477) (lf 1098987170662613012) (lf 4630618117)) (node (lf 3288702989) (lf 6715398552731947221016) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082829) (lf 9372026952319524274228) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105553) (lf 1126015366369067090) (lf 2105553) (lf 2105553))) (node (node (lf 9961593105864873598982) (lf 3490145) (lf 108864805847108) (lf 9961593105864873598982)) (node (lf 1396149973103861782) (lf 8043555121041219354652) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 185823505580115) (lf 9150566957436944203852) (lf 185823505580115) (lf 185823505580115)) (node (lf 16174948529) (lf 108860778364936) (lf 16174948529) (lf 16174948529))) (node (node (lf 810733705035423890) (lf 878304192388087836) (lf 8707809066472044118084) (lf 810733705035423890)) (node (lf 12685058221) (lf 8043564129339985739806) (lf 12685058221) (lf 12685058221)) (node (lf 122609976631447) (lf 882794047046451212) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578857147) (lf 945847190608822284) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 121506572181645) (lf 6862891436130552741904) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 7527109346167288709164) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 111061815083041) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 909805195020877838) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3522871) (lf 108862792450070) (lf 79791760605864921497911300)) (node (lf 97318524477583) (lf 7600896311467144855576) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 7822320309438543102010) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8120770601) (lf 7453115184498247565320) (lf 8120770601) (lf 8120770601))) (node (node (lf 1187857) (lf 3408249) (lf 1126010968658100298) (lf 1187857)) (node (lf 8120639543) (lf 7600896313666168111132) (lf 8120639543) (lf 8120639543)) (node (lf 1744981) (lf 9372026969911710318676) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 1062958372838277128) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10256632915856673923078) (lf 1135014319085289502) (lf 135254024699986) (lf 10256632915856673923078)) (node (lf 8523341871) (lf 7527109338470707314718) (lf 8523341871) (lf 8523341871)) (node (lf 5973401673) (lf 108862456840206) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419772) (lf 1107993269868462092) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52231030431759) (lf 9297870661063897497616) (lf 52231030431759) (lf 52231030431759)) (node (lf 117661167575234) (lf 7822257252446690033710) (lf 117661167575234) (lf 117661167575234)) (node (lf 16980353181) (lf 115459526115378) (lf 16980353181) (lf 16980353181)) (node (lf 3211535) (lf 135253218934798) (lf 3211535) (lf 3211535)))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 7453367393773962166294) (lf 24740957921293)) (node (lf 11879702701) (lf 9371873814539030609944) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 9150539925943575281722) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873101) (lf 1107963582785634312) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 97316510998665) (lf 3506557) (lf 135253084110898) (lf 97316510998665)) (node (lf 16711622809) (lf 9371864809538799108124) (lf 16711622809) (lf 16711622809)) (node (lf 121510330785941) (lf 9372081032898448162936) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204444672183) (lf 1126035155900645384) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 963870386017198226) (lf 918844288233209928) (lf 1126035162611531884) (lf 963870386017198226)) (node (lf 516129) (lf 7896125284738862252062) (lf 516129) (lf 516129)) (node (lf 16711885001) (lf 909815645347594260) (lf 16711885001) (lf 16711885001)) (node (lf 1720445434923532382) (lf 1126035156169080844) (lf 1720445434923532382) (lf 1720445434923532382))) (node (node (lf 1319069) (lf 5829873772398985314328) (lf 1319069) (lf 1319069)) (node (lf 972888033719779464) (lf 7822320306140008218676) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 14967038159) (lf 1062957275004371012) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 7231799298206673846292) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112711552868493) (lf 3293523) (lf 9224281846451064619030) (lf 112711552868493)) (node (lf 64325255864371) (lf 7379409283991684235292) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 9371864833728054919240) (lf 5436416017) (lf 5436416017)) (node (lf 17114685647) (lf 7453160220494521352200) (lf 17114685647) (lf 17114685647))) (node (node (lf 46732801155093) (lf 1135014318145765392) (lf 1126015363751493682) (lf 46732801155093)) (node (lf 16778772667) (lf 6715371534432717832222) (lf 16778772667) (lf 16778772667)) (node (lf 9003002018649834291348) (lf 108862456791048) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445854497302812229816) (lf 7748299120674179547148) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3959676957) (lf 1144030866671910996) (lf 3959676957) (lf 3959676957)) (node (lf 2105535) (lf 7379535391378320605224) (lf 2105535) (lf 2105535)) (node (lf 138003542139091) (lf 945844442500841494) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056889) (lf 7748308128972945932302) (lf 1056889) (lf 1056889))) (node (node (lf 1333096279248805896) (lf 6641539518842936737816) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 8634058123378647646346) (lf 9150512901047276126260) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 729121) (lf 141304023007354) (lf 729121) (lf 729121)) (node (lf 3359007) (lf 882786895388885012) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1543626759) (lf 3162419) (lf 9002920916466635718676) (lf 1543626759)) (node (lf 11068532865974057410572) (lf 9371729699350954491928) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306960629963) (lf 7822257256844736544822) (lf 130306960629963) (lf 130306960629963)) (node (lf 1925315) (lf 1126029657402867745) (lf 1925315) (lf 1925315))) (node (node (lf 96217938927759) (lf 3244397) (lf 135253084913732) (lf 96217938927759)) (node (lf 135802505322663) (lf 8043564128240474112028) (lf 135802505322663) (lf 135802505322663)) (node (lf 133605361361107) (lf 9298276018015710412876) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 1098953083654127624) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087519273109) (lf 963877533110681628) (lf 1108015263859441732) (lf 954862087519273109)) (node (lf 16980091053) (lf 7379508364282998194206) (lf 16980091053) (lf 16980091053)) (node (lf 135804653068487) (lf 1157540562351046668) (lf 135804653068487) (lf 135804653068487)) (node (lf 138004481663163) (lf 1125991175703969804) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 990879889489035404) (lf 8043483056850111528976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1459212463857270853) (lf 9297996777246626889772) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369933) (lf 134151559979124) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 135249460084750) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261177481) (lf 3440961) (lf 1098969578610786326) (lf 110512261177481)) (node (lf 11745419407) (lf 8855274908481676066840) (lf 11745419407) (lf 11745419407)) (node (lf 1504253957957607498) (lf 9371846811632964010042) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 2056427) (lf 1107962483273990152) (lf 2056427) (lf 2056427))) (node (node (lf 26939175854089) (lf 3539321) (lf 1126015366704611410) (lf 26939175854089)) (node (lf 3825541145) (lf 8855274910680699322396) (lf 3825541145) (lf 3825541145)) (node (lf 64327135158293) (lf 9372026971011221946454) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 7748542312855034740744) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421443301523) (lf 981891932828155950) (lf 135256306401396) (lf 87421443301523)) (node (lf 12819325087) (lf 8043618172535514284062) (lf 12819325087) (lf 12819325087)) (node (lf 8120901717) (lf 1125988427059118094) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245805) (lf 1062958373106712588) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 122608365592719) (lf 9297933711458680799248) (lf 122608365592719) (lf 122608365592719)) (node (lf 4899512329) (lf 9372026949020989390894) (lf 4899512329) (lf 4899512329)) (node (lf 8523604059) (lf 134151224066098) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 9002920913168100835342) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42334217805837) (lf 3293515) (lf 1107993270539550742) (lf 42334217805837)) (node (lf 11879686313) (lf 8043744270026546003992) (lf 11879686313) (lf 11879686313)) (node (lf 14966972615) (lf 8855419042361449857082) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091565) (lf 7231790284410349322248) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 129755660517426) (lf 7674638256168252850316)) (node (lf 67624193450035) (lf 9298113862040845713436) (lf 67624193450035) (lf 67624193450035)) (node (lf 134704738771141) (lf 17248993313) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805995245751) (lf 7231763265011608305676) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13745439023113) (lf 1135017070347386952) (lf 13745439023113) (lf 13745439023113)) (node (lf 499745) (lf 9371864810638310735902) (lf 499745) (lf 499745)) (node (lf 6241869907) (lf 1098959680723755028) (lf 6241869907) (lf 6241869907)) (node (lf 1720445434923302974) (lf 7231790287708884205582) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 12081004712) (lf 6862891440528599253016) (lf 12081004712) (lf 12081004712)) (node (lf 50033081294923) (lf 9150485879449511854132) (lf 50033081294923) (lf 50033081294923)) (node (lf 14966972575) (lf 1126007669787672644) (lf 14966972575) (lf 14966972575)) (node (lf 3522841) (lf 8707538824106122330132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918828891648401546) (lf 3490133) (lf 9224317875248083648534) (lf 918828891648401546)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948559) (lf 9298140907827865796680) (lf 16174948559) (lf 16174948559)) (node (lf 139654084772046) (lf 1107967980832210952) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 10182981059645284720644) (lf 878296495538143256) (lf 1126034055449444402) (lf 10182981059645284720644)) (node (lf 4094124061) (lf 7822176178857304195102) (lf 4094124061) (lf 4094124061)) (node (lf 1540282755513507922) (lf 1098966828892192776) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 69827377979483) (lf 747680010911006732) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 155035032076316) (lf 1144034165206794330) (lf 155035032076316) (lf 155035032076316)) (node (lf 2105533) (lf 9371783751342576058408) (lf 2105533) (lf 2105533)) (node (lf 138003676356811) (lf 1157559254720086038) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105593) (lf 9224047654872394416142) (lf 2105593) (lf 2105593))) (node (node (lf 97318121824393) (lf 7526983234382605828120) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710789) (lf 8855392017465150701620) (lf 59928551710789) (lf 59928551710789)) (node (lf 1827037) (lf 1098989367538040865) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 1062930883168059412) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1597579) (lf 3244331) (lf 7453367392674450538516) (lf 1597579)) (node (lf 3959808045) (lf 8855148807692109463576) (lf 3959808045) (lf 3959808045)) (node (lf 59928551661581) (lf 9150548929844295155764) (lf 59928551661581) (lf 59928551661581)) (node (lf 1810649) (lf 1157562556744679498) (lf 1810649) (lf 1810649))) (node (node (lf 25839664226311) (lf 3359067) (lf 13288914994) (lf 25839664226311)) (node (lf 12685058197) (lf 9371657643955939688476) (lf 12685058197) (lf 12685058197)) (node (lf 16174948553) (lf 9298276015816687157320) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 909818393321357320) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 954870333587488792) (lf 1098987173883838532) (lf 99516339626131)) (node (lf 4094009373) (lf 7527046288075924013086) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415315) (lf 666609719321985036) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936633724986) (lf 7748308127873434304524) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1946329101) (lf 6346364587667236257808) (lf 1946329101) (lf 1946329101)) (node (lf 2105521) (lf 9298140890235679752232) (lf 2105521) (lf 2105521)) (node (lf 1126021967399051466) (lf 11141390386) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3219847) (lf 945847190743040014) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271621) (lf 3326259) (lf 9224317874148572020756) (lf 13745036271621)) (node (lf 15906349229) (lf 7822230218754297856024) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629957) (lf 8043708257722201391158) (lf 130306960629957) (lf 130306960629957)) (node (lf 925737) (lf 5239505895649074839560) (lf 925737) (lf 925737))) (node (node (lf 113811198697611) (lf 3482023) (lf 134153707503732) (lf 113811198697611)) (node (lf 1107989974287310998) (lf 7896017197248293535772) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 133605092909203) (lf 9298113889528636407886) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 7748515291257270468616) (lf 2007157) (lf 2007157))) (node (node (lf 30238247673863) (lf 878297595452440606) (lf 945866985710436426) (lf 30238247673863)) (node (lf 4228341807) (lf 9150395795362336374814) (lf 4228341807) (lf 4228341807)) (node (lf 8191327264458147414166) (lf 1157562552583929868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372076526007534436538) (lf 1098955282677383180) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 2080563215) (lf 7379409277394614468624) (lf 2080563215) (lf 2080563215)) (node (lf 954875284611965122) (lf 9150503889449974857772) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16980353243) (lf 107762944606258) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 9002893891570336563214) (lf 3326217) (lf 3326217)))) (node (node (node (lf 109962438312073) (lf 3178821) (lf 909809593067388950) (lf 109962438312073)) (node (lf 3288719401) (lf 9371846792941266337816) (lf 3288719401) (lf 3288719401)) (node (lf 14027448523) (lf 7822347331036307374138) (lf 14027448523) (lf 14027448523)) (node (lf 68727060930605) (lf 639585917232857096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072140) (lf 3309947) (lf 1126034058402283636) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 7896107269240841109532) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632852) (lf 9372026973210245202010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863540) (lf 8707809033486695284744) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118209782161559) (lf 954870335600754742) (lf 9224434997425697816650) (lf 118209782161559)) (node (lf 12819226783) (lf 7527172388865490616350) (lf 12819226783) (lf 12819226783)) (node (lf 14564384981) (lf 88520618557460) (lf 14564384981) (lf 14564384981)) (node (lf 139104664395965) (lf 1107996568403394572) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140627843072142) (lf 8043618164838932889616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455614601) (lf 7822257255745224917044) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523604047) (lf 108864805806148) (lf 8523604047) (lf 8523604047)) (node (lf 3195157) (lf 1108000966584188942) (lf 3195157) (lf 3195157)))) (node (node (node (lf 95117487743115) (lf 3359055) (lf 1098987170796830742) (lf 95117487743115)) (node (lf 16174686353) (lf 9150666008041444212760) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 9298239979323086733370) (lf 1712209) (lf 1712209)) (node (lf 1080994218401956012) (lf 9002677715489687502856) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14161207443) (lf 878285499884830736) (lf 1062960569982206002) (lf 14161207443)) (node (lf 8254873651) (lf 9150566931048665137180) (lf 8254873651) (lf 8254873651)) (node (lf 134705007206549) (lf 725157614459142152) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144050661371592886) (lf 1107963583054069772) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 119307280507029) (lf 1135019269370642508) (lf 119307280507029) (lf 119307280507029)) (node (lf 401441) (lf 8855419026968287068190) (lf 401441) (lf 401441)) (node (lf 8255168603) (lf 1157562553120800788) (lf 8255168603) (lf 8255168603)) (node (lf 17114783967) (lf 9002677718788222386190) (lf 17114783967) (lf 17114783967))) (node (node (lf 100617059377319) (lf 7895909108658213191704) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813212455051) (lf 8043699249423435006004) (lf 113813212455051) (lf 113813212455051)) (node (lf 778273) (lf 115462009143329) (lf 778273) (lf 778273)) (node (lf 3293467) (lf 108862792433684) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1409359877) (lf 3391789) (lf 909835986312708116) (lf 1409359877)) (node (lf 19998916652) (lf 6862945483724127797272) (lf 19998916652) (lf 19998916652)) (node (lf 100344827939109294114897932) (lf 9298140896832749518900) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1777873) (lf 135254024396882) (lf 1777873) (lf 1777873))) (node (node (lf 43433863536647) (lf 3408225) (lf 134151559610418) (lf 43433863536647)) (node (lf 1499191) (lf 6715389547731715719196) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 9371900864724097204300) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132188794928) (lf 135251071401992) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 117108525703317) (lf 1144021517937393688) (lf 9002920942854914785348) (lf 117108525703317)) (node (lf 12685107373) (lf 6862972508620426952734) (lf 12685107373) (lf 12685107373)) (node (lf 135804250415255) (lf 91270270779404) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067229371) (lf 882796795825520652) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 6241361933) (lf 5829873768000938803216) (lf 6241361933) (lf 6241361933)) (node (lf 1630403) (lf 8855220876281263800364) (lf 1630403) (lf 1630403)) (node (lf 6241869909) (lf 13288914977) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 1125991175838187534) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3359031) (lf 1126035156705951764) (lf 40133852274697)) (node (lf 1433647) (lf 7600878297068635340824) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 9298276005921082507318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121098313) (lf 630578717978099720) (lf 8121098313) (lf 8121098313))) (node (node (lf 927837190414786698) (lf 3309941) (lf 1062960573874798666) (lf 927837190414786698)) (node (lf 3825655861) (lf 8043600157037493141532) (lf 3825655861) (lf 3825655861)) (node (lf 8929188018558074372242) (lf 9298276019115222040654) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 9224254817156718952456) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47830836371463) (lf 954870333990141982) (lf 1126010970805583946) (lf 47830836371463)) (node (lf 4228309023) (lf 8043600158137004769310) (lf 4228309023) (lf 4228309023)) (node (lf 9076798001593970114710) (lf 141298385403918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019261) (lf 7748515293456293724172) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6375596047) (lf 7895918111459421437968) (lf 6375596047) (lf 6375596047)) (node (lf 118211393167559) (lf 9298140892434703007788) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832803997) (lf 111055640870945) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 945864782929084430) (lf 3293453) (lf 3293453)))) (node (node (node (lf 111060205011083) (lf 3342661) (lf 135249996955670) (lf 111060205011083)) (node (lf 7583703085) (lf 9298077831044803428376) (lf 7583703085) (lf 7583703085)) (node (lf 14027448463) (lf 7896161328929044070458) (lf 14027448463) (lf 14027448463)) (node (lf 1639371844329504812) (lf 7748272096877392019464) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114908697059469) (lf 3416479) (lf 945863679390810162) (lf 114908697059469)) (node (lf 16711622837) (lf 7896125283639350624284) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771155) (lf 9298276037806919712880) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672243) (lf 1108015259832909832) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782210711) (lf 954870335869190202) (lf 9224435001823744327762) (lf 118209782210711)) (node (lf 516157) (lf 8855337962174994251806) (lf 516157) (lf 516157)) (node (lf 14564368585) (lf 882794047583322132) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513899808129212) (lf 9224317869750525509644) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270361) (lf 9150503874056812068880) (lf 270361) (lf 270361)) (node (lf 972891882211819716) (lf 9150422829054728552500) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 14967070927) (lf 945863684692525124) (lf 14967070927) (lf 14967070927)) (node (lf 3211543) (lf 1126035156303298574) (lf 3211543) (lf 3211543)))) (node (node (node (lf 112711552835723) (lf 3195219) (lf 8707773012386257649686) (lf 112711552835723)) (node (lf 168229171789875) (lf 6346391615862070296604) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465169) (lf 8855355999663247949896) (lf 5436465169) (lf 5436465169)) (node (lf 17114734799) (lf 675614714251886600) (lf 17114734799) (lf 17114734799))) (node (node (lf 29139004497941) (lf 900827137522073616) (lf 1062964968028782642) (lf 29139004497941)) (node (lf 137451705696443) (lf 9372080982320913285148) (lf 137451705696443) (lf 137451705696443)) (node (lf 9003002018649834406036) (lf 88519813251080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775554745) (lf 7231790286609372577804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7969822190145161576596) (lf 981901280086278228) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564857) (lf 9298239963929923944478) (lf 1564857) (lf 1564857)) (node (lf 8255135819) (lf 882794047717539862) (lf 8255135819) (lf 8255135819)) (node (lf 2105473) (lf 7231799294908138962958) (lf 2105473) (lf 2105473))) (node (node (lf 12215189671) (lf 6198817661073102192664) (lf 12215189671) (lf 12215189671)) (node (lf 8634058124478226456770) (lf 7822347327737772490804) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 761889) (lf 141303620354164) (lf 761889) (lf 761889)) (node (lf 3440925) (lf 1098969578476568596) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 4630683653) (lf 3457327) (lf 135253218983956) (lf 4630683653)) (node (lf 7315267629) (lf 6862972505321892069400) (lf 7315267629) (lf 7315267629)) (node (lf 121509793849541) (lf 9298276004821570879540) (lf 121509793849541) (lf 121509793849541)) (node (lf 1712289) (lf 1157562557281550418) (lf 1712289) (lf 1712289))) (node (node (lf 87420906365067) (lf 3514795) (lf 909834888009039940) (lf 87420906365067)) (node (lf 101717107859607) (lf 9297933718055750565916) (lf 101717107859607) (lf 101717107859607)) (node (lf 185823505596499) (lf 9298140910026889052236) (lf 185823505596499) (lf 185823505596499)) (node (lf 1153054011597390000) (lf 909801896485994504) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 954848893111279762) (lf 900827138327379996) (lf 9002956971651933814852) (lf 954848893111279762)) (node (lf 12685058205) (lf 8855220868584682405918) (lf 12685058205) (lf 12685058205)) (node (lf 135804116164807) (lf 1157532865769537548) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578791643) (lf 1062940780920668172) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 121508719730837) (lf 7600761199080276983824) (lf 121508719730837) (lf 121508719730837)) (node (lf 46734412161093) (lf 8043618180232095678508) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 141300801519690) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 945833992576712718) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 909818394260881430) (lf 79791760605869319544422404)) (node (lf 11879702695) (lf 7822257240352062128152) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 8043681238323460374586) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941739) (lf 7748263089678137262088) (lf 1941739) (lf 1941739))) (node (node (lf 9346855575561) (lf 3424633) (lf 1062964971921309778) (lf 9346855575561)) (node (lf 3825639465) (lf 7822257242551085383708) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 9298276022413756923988) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641320661) (lf 1098987169857306632) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10256777031044749778950) (lf 954870334661230632) (lf 1126015368852095058) (lf 10256777031044749778950)) (node (lf 8523341855) (lf 7600896314765679738910) (lf 8523341855) (lf 8523341855)) (node (lf 8120901719) (lf 945844441963970574) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 9224254819355742208012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550765582) (lf 6715389541134645952528) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661570228418) (lf 8043618181331607306286) (lf 117661570228418) (lf 117661570228418)) (node (lf 1826911) (lf 141301337702450) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 1126008768024231950) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42333143965709) (lf 3195211) (lf 7748515298953851863062) (lf 42333143965709)) (node (lf 11879702697) (lf 7896161310237346398232) (lf 11879702697) (lf 11879702697)) (node (lf 14966972619) (lf 9371900854828492554298) (lf 14966972619) (lf 14966972619)) (node (lf 139104127639725) (lf 5534689829625983565832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697043081) (lf 3539325) (lf 1126007667169984562) (lf 114908697043081)) (node (lf 1531963) (lf 8043708243428550230044) (lf 1531963) (lf 1531963)) (node (lf 134704470319301) (lf 88520082333708) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775308983) (lf 5534662810227242549260) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870386419859607) (lf 954873085252239432) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1056831) (lf 8043699237328807100446) (lf 1056831) (lf 1056831)) (node (lf 14564270233) (lf 945837291111456788) (lf 14564270233) (lf 14564270233)) (node (lf 1720445434923532350) (lf 5534689832924518449166) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 1319065) (lf 6346382606463792283672) (lf 1319065) (lf 1319065)) (node (lf 972891882211819656) (lf 7896107282434980642868) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114587351) (lf 1098986069003108385) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 891795199523733524) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552966797) (lf 3342675) (lf 8707809041183276679190) (lf 112711552966797)) (node (lf 64324987412501) (lf 7526983236581629083676) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965201) (lf 9150539933640156676168) (lf 7583965201) (lf 7583965201)) (node (lf 17114685615) (lf 7748308125674411048968) (lf 17114685615) (lf 17114685615))) (node (node (lf 29139004465157) (lf 1144021517400522768) (lf 135255768793138) (lf 29139004465157)) (node (lf 1548349) (lf 6862945487022662680606) (lf 1548349) (lf 1548349)) (node (lf 1761367) (lf 108860779012104) (lf 1761367) (lf 1761367)) (node (lf 1153058410315055288) (lf 8707529812508821061644) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6107160605) (lf 1135024766928781398) (lf 6107160605) (lf 6107160605)) (node (lf 1548473) (lf 8043618178033072422952) (lf 1548473) (lf 1548473)) (node (lf 138003542139083) (lf 1062938032812687382) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056881) (lf 8707538820807587446798) (lf 1056881) (lf 1056881))) (node (node (lf 11879653543) (lf 6715326495137909162008) (lf 11879653543) (lf 11879653543)) (node (lf 8634058124478159274122) (lf 9298086853637220974644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1056849) (lf 945866977925742625) (lf 1056849) (lf 1056849)) (node (lf 3408159) (lf 108861583671316) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1122313) (lf 3195187) (lf 1107996568940265492) (lf 1122313)) (node (lf 11879686285) (lf 6862999526919656341528) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849485) (lf 8043618185729653817398) (lf 121509793849485) (lf 121509793849485)) (node (lf 1990851) (lf 1126029660020228204) (lf 1990851) (lf 1990851))) (node (node (lf 113810124972175) (lf 3309933) (lf 1126007670123216964) (lf 113810124972175)) (node (lf 135802505322647) (lf 6862999529118679597084) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410819158163) (lf 9372062994310682837068) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846348531) (lf 135249057431560) (lf 16846348531) (lf 16846348531))) (node (node (lf 1237015) (lf 981891931620196380) (lf 9224434994127162933316) (lf 1237015)) (node (lf 16980091037) (lf 7600869293167915466782) (lf 16980091037) (lf 16980091037)) (node (lf 122609976533143) (lf 1157554856002420748) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034555501134042) (lf 882782497342373900) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 990895282853224596) (lf 6346391609265000529936) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1459208065542299652) (lf 9371783753541599313964) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6241755165) (lf 16510140577) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1125977980355887118) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3473729) (lf 135251071516694) (lf 110512261243017)) (node (lf 12819226767) (lf 9150422813661565763608) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720623630) (lf 7822338323837052616762) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1925323) (lf 9224002615577585745928) (lf 1925323) (lf 1925323))) (node (node (lf 44531361898505) (lf 3187075) (lf 1099008062591500396) (lf 44531361898505)) (node (lf 8120639529) (lf 9150422815860589019164) (lf 8120639529) (lf 8120639529)) (node (lf 48933972254741) (lf 9298276023513268551766) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028021) (lf 8707773004689676255240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615582834835) (lf 900827139937992756) (lf 1126034060549767284) (lf 100615582834835)) (node (lf 17114325179) (lf 8855274911780210950174) (lf 17114325179) (lf 17114325179)) (node (lf 5973385241) (lf 1157562552718147598) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245789) (lf 1098987170125742092) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 855771900802154638) (lf 7822230214356251344912) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12101460473106039078920) (lf 7379517383576880857140) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 6376087583) (lf 16510099506) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 1107996568537612302) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9887652997286160605188) (lf 3342667) (lf 9224254824853300346902) (lf 9887652997286160605188)) (node (lf 11879686289) (lf 9298122867041077215256) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 9150566947541339553850) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057627309) (lf 891794099206782984) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252850312) (lf 3441023) (lf 134153707094066) (lf 7674638256168252850312)) (node (lf 516155) (lf 9371900838335818137628) (lf 516155) (lf 516155)) (node (lf 119311307415701) (lf 141304022384673) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310192311) (lf 891790800940285964) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84628054252200188107210772) (lf 1144024269602144328) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1056829) (lf 8043708244528061857822) (lf 1056829) (lf 1056829)) (node (lf 6241869899) (lf 1098966829697499156) (lf 6241869899) (lf 6241869899)) (node (lf 17114816759) (lf 891794099609436174) (lf 17114816759) (lf 17114816759))) (node (node (lf 12081004712) (lf 7379400274593406222360) (lf 12081004712) (lf 12081004712)) (node (lf 181424653697099) (lf 9298059832039456702516) (lf 181424653697099) (lf 181424653697099)) (node (lf 17114587295) (lf 1157562556342026308) (lf 17114587295) (lf 17114587295)) (node (lf 3162395) (lf 9002686729286012026900) (lf 3162395) (lf 3162395)))) (node (node (node (lf 918828892453707914) (lf 3539285) (lf 9224434968838395494422) (lf 918828892453707914)) (node (lf 11363716799950764785684) (lf 8043492070646436053020) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14027448465) (lf 9371927884122838220872) (lf 14027448465) (lf 14027448465)) (node (lf 139654084772014) (lf 9224047651573859532808) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 10182981059645553156100) (lf 878297595049787416) (lf 137455463252018) (lf 10182981059645553156100)) (node (lf 8389107771) (lf 8043537107742221467678) (lf 8389107771) (lf 8389107771)) (node (lf 12617996333166656897046) (lf 1125988426656464904) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 69827377979451) (lf 675616913275142156) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 155037179559964) (lf 1144046259834699888) (lf 155037179559964) (lf 155037179559964)) (node (lf 1515697) (lf 7527172394363048755240) (lf 1515697) (lf 1515697)) (node (lf 138003407855819) (lf 135250735972374) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 91268994973710) (lf 2105585) (lf 2105585))) (node (node (lf 101716168335497) (lf 7600770210677578252312) (lf 101716168335497) (lf 101716168335497)) (node (lf 42336231399437) (lf 9150539922645040398388) (lf 42336231399437) (lf 42336231399437)) (node (lf 1827033) (lf 1157559258209747018) (lf 1827033) (lf 1827033)) (node (lf 3457321) (lf 1098959680723894292) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p40916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x283c6a291cb822e27ec8dfc54f1b1312046a4c3a507b1351608f8111239a153425785ff0c0e155c2c183ab16962ccc5a48b4d05e60ce424791b3223128d631c8620942f04448e6854d095e17fc30385570b060eac5a58b49169a123c84c4a1186e6020c0e0833d068e17fc2ee91cd146a023450b4a0f85d635140df878393f205c459941e9834e047c01580270052020c007801f044a1e0c0f4836f07020bac0df889b23a607e44f78af90aae05b244dcaf705a227e20f4c783043e08940d3811f004e00a4041801f03d2076c44d8d8902d627bc0e0833d0ba6283c0bc8a1083d3003c0f48783043e08940c281a7023e009c05e81d1016a020c008800d003e46fc17e81791a960c8c1b9837502d6474c8f6807b000e472c2cf81910fda1fbc3cb8799107620ac1718ff51a920eb41d4836b0a9e47bc4fa82af04fe0aec4fb86a714120a7437a51ef86860d1c0f851cb93fa472c52551ed80de47841718ff6a3a70b8c7f14d4b85c6351c6a5838aa37f089401380bd03a2020c007800d003e47a4191837302d646fc8e989f913fa27d419c833f0b3e0c0c4fb8a0d03220abc3b887f306d61e7442051d386e6070419e85d30bba28cc51d83dd146946fe00f8083004e08948f48213001e00441fc806f237e472480691d3087618f48f5c23b0ec61a128dfc00f00223f948df8ff2a3d30bac6a281bf02d627e26a2c1d303ae27e25bacd431a8a0e2a3c1c1e907b6087c1128185034e00ac01380290106004400f8783000e01bc42e811f030a2dd40bc91d503b636248f491eb23da07ba8f4c3ad09ca044426c8a1113de479e2e985828f07087c1128185034e047c01580270052020c00f885d23aa1e0c0ed91ed1b11217614181150f230b440f14783816a061403d83f9003e020c01480270056047c0d3822516ea05e40f4821f0452084c8ea81db0f060f8442e87911016479c10651e58b621d426c4c89b037e0e2c4f786112399226e0e981d713dd1e0e05a818500f60fe40bc8d8905c60f84849908d10aa21743c187911136202c327820d0d0e08bc31e91d18ec619fa8e5c5d3038136261718d891b0e0e2a0f4c213030a069c05a800f0022472c0f491e5009601ec20d91d11fe947967fc91d185c646ee0c191d9041d07a610f8225030a069c08f802b004e00a4041801f16ea46ec02591d123ca07a46d8c1f903dd07a68f291d51b62076c0f4834723b546ee00f80830052009c015811f034e06141128b75043e46ec8f491e5a3ca47546d881db23db0d0c8ed51eb85c642128f4c01f010600a4013802b023e069c0c2822516ea47448ef801f010600a4013802b023e069c0c2822516ea47448ea81db03dd479e11781ea9b630b8c6d98db1071547461719088a39708941098185034e047c01580270052020c007801f000205e48e8804b16ea408410788050f0e1f3c09b813509ee407c14791b296eb472c5ba836f07020a0c0df811505a22bda8e5c2eb23960dbc8ea81db23b72be40b889eea3a3061405a807b23a2476a8f2c283058e04528f1c33905d5476e007801123b6478c1c886410c41478e008800f2392401a8e8c0b5030a01ec0bc8225034e047c01580270052020c008801f23c60bcc8e88b7503f20dbc1c081bf15ed478e05a818500f605e42ad8229044a047c01580270052007c8f18391083e105432083f723ca2dd4392872707020e0c14187510bb6046c2708618a3cb0bac1b78375067e475438f828b0ea1478e00891c9220247861c7800a96eb47540ed8a0f02e22dd28efc28323bb07e40f151d5822a475408d4b11962205c44f951dba01a106c81051d98fca475e4518808a3ab154c8e651d387be45a68b4820ea3a342d420d909ea39f07dc1c5417183ae155c0b851cd83ae05c28e5c1d3067a06fa8e4c38d0015471e24a91c587c2470e42c8870a383060c38287e71116231a8dfc38d236946f618591aca3770e4400551b991621eda3aec7710b861d7227dc4fb09f217ea8dbc0e5001546d631e8620a3671d7c37443b1871e0ec28d8c75f0c7a19f28d7c7710eb946b63b985a106d6064441d91ab919e1fb23c6c1830fca1e3442d83e2a35321c4461c8b11185469e00383b6a34b236c440486791b6219a8d1c38f076d21d624a88750d661e4445751a19006467e45f889aa33b200c3c1889b0ca1466e14581e48bdb20a441587970f3220ec3f7836b0bda06423e8c8a30fa145e63509178a2d745ac1f147898f12000a406cbbb0fc51e563ca880ca333202c3c7c0030f221e3a8cbc3e3232b45a410847b591821ed28c9c51902b121664588858908f211c45f881ca2ff1dfc3bd917ea3230e4420d83aca31f4584436518d830e004c03147c5917e1f128c5c1870301462635586a9230f09bc8bd8494a30b222c43a5183914621ca8c0c0e3001545fe20c8662a2fb125c138917b90ea222c41251798efa1de41c183750dc21b8c28d82a2a2ef061c00980fea2e703948b95175820e002a3d4c8bf0f5145ce26c811aa2e31df43bd84db0d8945be4518822a2db0f848b5c00310b22eee4588788971f1dfc3bd8bbb171d458e8b1839ea2d3202c8b3c88b10b945961fe83e0a2c721548b0c8bf108d457e3be87790a2e1b828aec049019a02ba5ddc77f0ef619243258bba971f2e443228b8ea2b7012400548079162201a8acc6490c9633128abc4f70921) (ReplayFast.packedGroup 6 0x60c8e9c8710fc722c43f1478383ca0ba43c1485d803e009c08f8a1b034e00ac0068011001e074405f802903d20edc42e81d1034e047c50d83b706da474a683c37506e20db427284e91a0e1d341858a0aa3a71bec684c2f30f21217600f80271436342442e830d0f21342601381e5044a217257ac60707b1217637d82f10f230ba44fc43b7823e075c8e691d30aae21741b686fb05e60ba459941e9834e047c0158027005202fc0e88083001e004400681e9076e0dbc1bb837f070647b438789ef13f60b2c0fc89f5060606147758f0f1a0e0472387c2cd0f210ede0f481a7023e00ac0138029017a02fc0e8800f0022003400f8a1b15ea0db41b88375076e00248f989ef13f61c3c4f881e5060e479477d8eef23b628041d6859b03221fbc3f887990f3621ec409821d1a121a9c26491f5891a03a28edc36d23b60a328f2c307001203940858a010b3606443f8879b1026218c10e8643051634244fe83ad0816192c797856b141628142d387509a13190c24091e50d2e281c3238a0a8e1f076c0d3811f23e627ec4fa870f13ea0c0c004837506e20db40c280e5023a153c6838f371a120f6430491e98c421a6c2754d0986e20db431c822c9a0f13941d284e913fa167c0c887f10f36218c20786430ea2282c3228a0709f7121c34b43b7803e0034008800f03a202fc05e8029004e00ac0f4811f14362bd41ba836d034e13ec4fd8d0913e2079418383b71df6341c14686a723b628042cd91e8a3b727c48df86c313fa282c3258ef71a2718e433443b7830a079408b854f13e223ec1458d1307aa0f64304847b09d60edc28b8f349a270c1c27283a513fa167c0c887f10f36204c10e86430c961d445054d09804e007c08f8a1b034e00a40068011001e074405f802b03d22bd427d89ef03b6007c013811f1436069c0068011001e074405f8029005607a405e8af509f6061408a89f50e1f3bec77681a711f60dc41b6822d05c618e44fc870f0c4113ee1b98185023e05ac8e685310aa6155c2ac854d02362be45a58b4916a2166c3ba81db160a0c1c27d4af5834e047c0418af523e627bc8ed91f313f6061404181db13ea0c0c6848d13063a282c3b985a103221fcc3ce88d50e6e1a9c35786ab140228242a786f89a2f282c3558a089a1327d43bd877d1a2e34245058a09023a1aac2748d22a3e7075c8e94af5830a047c42e89ef15ea476e0f291cf1a123bb46828eeb03ee0e2c18682e313f1473e1438d13941e344c8ed91cf05c634428edc2e31e19344e1718d129a9718e43334af583b6045477682e30f0521760c2811f239a217429885530aae15642a68b0516962d245a883070b361dd427dc1910fda1fbc3cb8799111e21ec27d84c483d3069c08f802b004e00a405e81d10106003c008800d003e07a457a8d4a8bdb0c0c2f64d4b816a0614002807b00f207440418a1b1a960dcc8e989ef13f60dd41b691db01d212340ed89f5060608a48df8a010b3606443f7879910f6132435386af23ca282a8edc18523b5474e0b591cd23a6040c2ab8303163947c60eb91cd0c220e2a6a5c1850f060bf48e989ef13f6352c8edc1db090204742a78d48a3a7075c0b591cd020604142ab8559163a2d245a882bb0b361ab46c4c19105021fbc415c8b91055351634f862090bb075c42e816a9437020c0e98a1b037d07a60d3811f004e00a405e81d10106003c00681e915eb0ab41b7837723da0bac44d82fd142e27bc16582c513ea17b44fb41e983d206140d3811f0056009c01480bd03a202d4041800f0022003400f8d4506da0dcc57a8a1b13de27ec6c491d303ca0a3434c869b205d474e30f818503b627d438789f902f228148e9807b0096476c1d691f2a3b7153c24e85a30b121a6c27751d38c3e01bc005470f86060db419182f306721c3c4fb8a0b055e46b250dca1102f2286a57ac61f030a05ac8e685ff0c0e183c2a985570382046c57c8b490756166c0ed808100f22c14025830715e935160c2811f23da474c4f789fb1b12352c6a280809a971e0c12e82251a95362608b81150a9e076c6c48080a3a7187c0c281d702d6473442e86070c1e154c2ab808100f22c145a483ab00960c1c2cd8af5885e064432187f3043a1e7440a4a1785fa0ab416682d1058e2bcc57a85ed84d20c942f6827890bb075c8e686110aa6155c08d8af9062a09741c54783a3da283c187878283d306140d3811f0056009c01480bd0106003c008800d003e07a450b836f06ee47b4175889b10ba474c0fc81dd059a27ba50bc185016a01e402580070102069c08f81d10106285c8e58d4506da0dc41ba91db05fa05e450d89fb03ca0a348f891f385c63fd28f8c6a7090210ac1d286971402281c2cd877723d306443f787f30f321e7443d88d509961cdc29e8a0b0d7e28228edc371023e472c0d38a1113de27e419c833b03e208126a2d1cb23da351417e91d313e227bc4fd81f70902352c1be81e50632282c2d081910fe21e6c409821d0c86191c34b8a06a397075c0b54d45a3da47a41bd816b13f2294e18681e4942f06140d3811f010647546a28179142e286c8e58111239a153425785ff0c0e155c2c18b4c94370dcc04181c1068e17fc2e985dd239a286c0468a52942f47b48ed91d523960a1c0eb91cd142e18448e751ed83a606fa6a2c11f23aa0a1c0d38083141e284408f91d5050e)) (q (ReplayFast.packedGroup 6 0x1dd413c889b06ee0baa13cc32504f10d7e084800a837f0e041bb82ad023e003c008801f059a0b4416a8a6d15f22bcc580855702da043c57e86ad0a7a06fc1808af109922bec2cb85ec837f1dd414083b7105105ae0f481a70056009c01480bd017e07440078011001a007c0b581bf13aa27bc4fd81d50f060db41b8837508160d7c0cf85af0b6616d450089fd1416076c4f883090e210d7e205878306ea0dc41b681a7004e007c0068011001e074405f80bd005200ac0f4816b037e27540ea89fb13de044c50081db13e21e444fe871106120d7c50585b503411c462cb8a1d140e121c34b8643142d0d7e05a8791003e0044013802b001e074405f80bd0052069c0f4816b037e27544f787830816076c03e804b032a044c50089fd0b2e27c408f800106be0bec18489f902fa282c19f833b0fc228345888787011a1f3c4ff81370b86131450285cf0e22161a3c8c1a7004e007c008800f03a202f4014802b03d205ac0df89d50f060db4205810703aa23ec50d44c983aa16cc03b81a088171e0c1b681a7004e007c0068011001e074405f80bd005200ac0f4816b037e27540ea89f50992067c2c685a90b5e16cc2da8a0508162802264c01f0022003c0e880bd0052009c01581a703d205ac0df89f503ca1e0c1b681a7004e007c0068011001e074405f80bd005200ac0f4816b037e27540ea8a2514021e440d0858d0b5216cc2da8a05081727f45058a2f0ee61abc52087010e6e234446987990f3621ec43184c90ad6102a3c8c1a7004e06fc00f8011001e074405f80bd005200ac0f4816b144a28044fd811f0f061e44588808d13fe11ec1ba89d503aa00040ca807713fa165c5178a4105ae2954506834d0ee20a3c09a87cf0f0e1f840bf85bd098a280c2a485d50c311316299848f0bf61314582c88f15ef233c43c4a5588f60dd419183450bb627dc30c82790aaa1dd45044a41864600044fc817d06720cfc3f089f7141a1e1c15787710f9e0dac09b88410a66170c44ac79d112a17ea3c8c33b0f2227e2517c5970f060c8c0df801f001a004400781d1017e02f401480270056069c0f4816b023e00041af82f913f205f419f833b0fc228345888787011a1f3c09b85330b8617ec446888f0f421e5c46c88610eb2102c2b7878c944b1e0c1b681a7004e007c008800f03a202f4014802b03d205ac0df89d503aa23ec2d78109034201ac005479186460d041a489f7141a1dc413c4783834e009c00f800d0022003c0e880bf017a00a401581e902d606fc4ea81d513de1e0c18b8791033e16cc2da81db13fa282c4f88811861228623c8c1a7004e007c0068011001e074405f80bd005200ac0f4816b037e27543c1831703aa27bc47d8083020e044c50081db13e21e441c58265140e204450e89fd143716cc50d81a0943b165c3248a16943701b40054a0f8bfe1192408c01f004e00ac08f802913de275418b81db13e20bec50747918ef61df43bf8a0b1412281c2cc83090d5214f432384cb043a21ec45c88108f07007c0068011001e074405f80bd0052009c01581a703d205ac0df89ef13aa27d43c18791143607540cf838b0b6616d412e89fd141627c41828a188f23069c013801f0022003c0e880bd005200ac0f4816b037e27543c88a1b8636079250cc59d0c96285e10e840f102a219644b88648f23074405e8027034e07a400f800d0022003c014802b02d606fc4fa878313aa07544fd89ef023e02d41c5825d04ca095c4f88a0716220c043bb808d13fe285c3c881a10b1a16bc2d985b5140227f450586af0c96087439d8813114e234a3c8c1d5032a1e4250bc777060200042db85db141a0cd450b81350f9e1e1c3f0820702f9285e1578a1386d646bc508c83910bb236c46c479188f627d430c85310aaa153c504811914020aec00280e50d5a17b403e858f140a0f942c14783801e00043b787790ef61df45068a0b14120c1435582bb050220a43cb883b06d60cac198817d026a1f84118c8c10f9d06fe00f8011001e074405e8029004e00ac0d381e902d6047c04181d3037e07041a1834706962844191836d0bfa17fc30085d90bba08c40cf81a110ba284c3b882790f221e0c50c808d14811e0e0898107003e1e0c8d183d08f070e348e4806d075909e617c82af04d20dac3c18278942b233c4144a13943a023452a485d942a0234517479194260234512423193b202344f1416b823e020c0eb816b239a14c42ff86070c22154c2ab855903822be45a48b5114ea1dd40868b1d0d5a0aec11885ed0b2e16645a38b53063e0e2c0d0832300ee2c14180828106d61e0e41488cf107517b63ba84cb10f20ede3cb88b50dd508c612e8257160a2c44180828110521e5c41d823106d507a60d3811f004e00a405e81d10106003c00681e90df60edc156836f06ee47b43c189ef05960b144fa89f70bda0bc444d478386ee0dbc1688a1705e22bda1dbc1e90df6069c08f802b004e00a405e80bf03a2020c0078011001a007c50d83b713de21743c187911a11341e2aa86f68f231e440f2830d1dda0b9c4fc4791861e1e423c1c9fb001e0044006801f0f06473c1ba837106da1bec0c281db13e2479408b8d071e3e3c3c17389f923f30ce48fbc33b03e1473e37d8185022a0474072854f1a0e3cbc2b683d9140a180430485848f07003400f91cf003e1e0a8f9c49523b7) (q (ReplayFast.packedGroup 6 0x1e5c3dd8049003e0e1c1ba806700de274c0d98473019609241288bbd171a07ec12041b58efe1de43bd8cd30b4211d43b78541039a223c2fd85c5197a20ec3dd830b0c220e0c06580c7003e00bc0da8a6906d6473415a8147185949363bf87790c2a182c1c4837d08620fac0268cc703422d24576817716e1492e3218438a4930b04375816311761f6e44b87daa48f18dc3325245809a002a921c77f0ef208f433f52418efe1de431b867ca47f051c8e6523d8616064290cc0e5095d33e63559218993f33e46e44b818efe1de45c0862f193d2e063bf87791702321291dc5fb018e1e6c44952398fea223291bc5fb0f7f1f5c45c88908f371e6c3df47f591b61fd2618cc3110f548ce31b867ea4270e341d64c9b82c648b40c843d18ef60f443be828b0d990f4690989d107a2326c35d922f83f6078a915c77d0ef61de434c86e10dc61b1c27b828f04e6488e249917b04d9326e90986991b41323e0b280e302a92ea634c8df293a30e344e843d18366323c9118cf91936184430a83d1175133e61de8cf897532ea46f55223991e372264dc28b245d2ea63bf877b0ef232243228c8496bb1dfc3bd877916ba2ea46694c8f8366185430883d9241a326c6474c9f8c6a2e3264dc38706ea0df41c191f118ea0e3c35380eb0efa1dec30586030516079436686c7076a136c34c869b028e30b411680510b0a326c2ce8c9f0c8a386a64fc77f0efa1de46688aed182a0ad41858d8899371df43bd877919aa30646668aef056a0c0c2ca8d88991f185430883d9071e1df43bd860b0c060e241be828b03ca1b3436383b509b61a6429480e30016045403581a0970318c45c04c758efa1dec087810d0d992ece29386e0975319245d94b5d8efe1de45ae4b858efe1df43bc8cd1171a18d46424b5d8c8a192c5d84b018efa1dec08481070d99274627483ac8f871e7c3e141b38ef21df464f877f193606cc3188b8483671de43be8c9f0efe326c0d9862f18e906ce91580510ef21dec650877f19362c0400f803d13a20744129847701961eec3cb880f03662fb40ed8ba90c8e488a0d9c779160200fc528803d13a21df464f877b19421aac0d94b01a4561de43be8c9f0ef63284305838906fa2d7435586a917da323c0ed8b01246318541c48387010201fc02480de96bb48ac028877d0ef2327c3bd8ca10c2a18441c4838707062d744e880df009248c456a807f0b420c2c0ed8bed0576362407580ef246536260e68d88a4630e24915920d0ef21dec650877f1936182c1be80711752191c70c923103c92d76915920d0ef21dec650877f1936182c1c4837d016a2d740ed8ba90102191c70c92318516067a5aec77f0ef2326c23b825303a248ac028877d193e1dec650876f0c220e241c18bed060a0aec0d98a5102e603ac14088290f2e1eec41d80c706d6020c3bc8389169206b45ae41b38ef2182c1c4837d036603ac077923083671df43bc8c9f0a8a0aec3bd8ca1060a1dfc64d847704a6074491580510ede180c1c48375050220a43cb87bb0faa20ec063815f06d6020c08f81b3038e2d72915d20d070e0df4116922b0ef21df464f877f193618bc63a8631170a48d44e8920d0ef63284305838906fa2ea43238d1f1c32015456a919b034548ae3bc877d193e1dfc64d862f18ea18c45c2923513a248343bd8ca10c160e241be86ab0d522fb464781db175248ac56a8113034548d630a8389070e00f4070523382e62942918c19f15a948be3bf877d0ef61b1c30d8662a45b1fb446787d4914b1e6c452522b830a084c32380550102347a429c8a710a548a61148664a44b047c912522781ea03c455552258c060e241ba81c2a4470c2410e522180220e7a90fc04b00154876085800aa4371bec1785219860a1cea90bc8cf11992136445884ca42b1a743104c31917223423eec79f0fb930b63bc877d18621dfc3118c2ca4271df43bd828b0d8d1c8e31e8722a4231dfc3be8c950c8a330a907c2e522f948363bf877b0c6e198a905c49710e7000c43988a30f1548264038870a40f0574902c003006e1e043d1c8bf0f45480e1749201834e2cf28ffc519234547f62b48494a3f70b9413751e58ef2176c30c51cf8b520682684c33d03892d4e5a982ff05f62a5a5a9ca9106122b0250dc481143506fe0df819096930dd430181c4943b152450e4b1d83ce0902582c5fb160a132a3acc5fb163a1d625a3c5fb235e2c7642e888c96230c5c0ea8107033d2c06089819e942f07542d48a1695fb1e5c414828095f7095c0f3820491b3236446d88ca95f30c44579c1d5033d2bc60ea831106720e2a50ec47b143929561a082789483226c2c14a2f8d361882512c255045928761d783d694370e941e84a178b9e1862508c54f09dd1c461c6847b0b9e2824388861907ca153c1d644fb8efe13ea506c3a50b5610c234bc77f0d2d28262d185a50759281e34f91b493f70f9423249f790760daa4f7c22503c91c4623d87110c31226e25684af0fc31a8c2c347cf87ca10d23c8c38d07551e1e3ac8a1106d51e0e34c86e28383074c0e04711878611922f6c69f0dc11316172827088171e7c44c427983ce0a8a0f4c799116d06fe2fd87ed119e223a015c58f005505ae467880e805716e4262402983a202f401480270056069c0f4816b0106047c1b791ed037e27bc1698a09001e0b2c4fa82c513ee) (ReplayFast.packedGroup 6 0x4140b740b98efe1de4308838306a6094405c8b8d036e00fc5b88145239922de3bc877f0efa334441e8541190a14dc65e85e30faa052c53482bb10761fdc3bd8cd30616073409e876f1a1a05140a38b71185a0cbc1b581b704a202f45c6803f19c920f63bc877f0efa334415d877b19a61aac45a876f0dd51e8601c803b1701067e926800a82970aec0e6854501de057a09ec77b0ef21dfc669877d19a2052c60a86ab027a29a4160854500a21dbc37588b50f2e1fb40da819f15d906d60e785a101de48f20cfc7790efa1dfc668813d14d20b042a2876f0ef6334c0a58c150d560dd437588b50f2e2334414830512fe182c1c4837d033e03ac13e81b50016042465a85990e6e1bec184c2e724b106d63bd87790efe334c3be8cd102963054355806b00da2ec433581b307a249420a5c7790efe06d45c687a116e204f4534838306fa494c146830903c2052c45b482f9122497a3ecc1f50fb21ffe45387fe8faf05dc6634731839e326a0a5c14b0efe1de40f780eb171a1e845b8877d19a204f45348545039e1dec669897f0ede185430882290e62049465e86dd0c421f5c65a86a924922e0400f802d07b2274c03a83ac8faf052c3bf877903da03ac5c6877d19a204f453482c10a8a01444bf810b001619e4033806f195a274c0d98469005a09448c447318ef61de43bf8cd31afa31d43988d78861303ac3bc877f0f422dc43be8cd1027a29a41608545039e1dec669897f0ede0df41ba811f01c6057c00587d70f320bac41e8c6905fe0ca41b582510496274c0338bb0836b1de43bf87a116e2052c3be8cd1027a29a41608545039e1dec669876f244e03ac0ed8bb1061206d408f80e302be05443eb81e70f322ef441e8333048a0daa0dac7790efe494c0ed8bb1029607ec91387a116e204f4534877b19a620bc0da8cb50b3231d46d09260836b1dec3bc877f19a62ec418480eb0f422dc409e8a69039e01444bf877d19a2042c089800b15da48c403485a103220e944e987ed190a093446781b4916f0e0c1ba82a7185a048c6c0482f8ef21dfc5d8877b19a625fc3be8cd10c2a1844305838306ea0f6445b8c850d52327c65a83b5076613ac4178517054d494e14592278ef21dfc3d08b710c160e241be819f24a62bb23c1c77d0ef21e0a8f8c77d0ef6135c34e86c49b431de43bf814b06fa0dd40f38bbd040e47c245bc77b0ef21dfc6698bb106121e845b8814b0efa334409e8a69058215140e7897f0ede185430883d9190a327c1d9882f03ce2ef4199824506d620f43cc88b70dd520be3bd87790efe334c18487a116e2052c3be8cd1027a29a41608545039e1dbc61681f102460cbc41789d3049a00bc6b5c36b02c220f4697c8b90fad20be30a8389070e028406f47a1905e1dfc3bc897f07060dd43d08d2f054e35860a4800a9a5f1e840a5860307120dd415081c28f4330b441787790efe25fc3d0800a916720f41b5482f871201245a447a18c060e241ba81c3023e1de43be877f19a204f453482c10a8a1dec669876f0c160e241be837501c635840cf86a715da1bac2d0830b116622d43d08797105e233414a8737064a496a0a5c77f0ef225fc3be8d6b1a5e002c9138b710292052c3738da0a44f1de43bf8d6b12fe34bc005813d14d23584353877d19a20b042a2876f076e1dec3bc877f19a60df46b5897f1a5e002c305838901c6067c576830b0b4204f45348d610d4e039c3b78603119a1cdc0bb86fb1b3716146634d2f8efe1dec3bc8389070e0dd40248d2f04822d245de8b710112274c0348067036619ac5ae8d9a9ac31dec3bc877f19a61df466886110c160e241c1837d01c6039c14684ef033e305465a92270d5635826b5c13d1ad61de43bf8a690efe1de4301838907060dd40e182a316e249860918c2c9a5f0124697480f901e233c3dd525f8b3a17ea8c4c1cf02c6032c66dc7d711721ef243ec79d10f931d607587790efa1dfc668813d14d20b042a281cf00a21dec6698d7d02be1aa435587d5196a30543cb81130fda48f4576413d98ea04f466d4e198ef61de43bf8cd30efa334435486ab196a044460a413d823e1dfc3bc877b19a61df4668876f027a38640a0813f01ce2dc45768cbd185a1b9c29b82b5065e38446e0817702ea462437588bd052a20d63cf883499b71dfc3bc897f07120df41ba800b0092336c5a48aed249f493c5b8525d848219fa92dc6fb24b30bc463452538ef21dfc92952579196495646d882ea4a70df41ba924f82ea47c61758c6898eb0e1c1c1837d06ea31d48f84e198c160e241be8101033d336e3bd87790efe334c3be8cd10c160e241be806d00d6067c0d9866b07a22ec4087864b196a1aa470c4c7580a21dfc3bc897f18ea002c1c483830c2205bc075877b0ef21dfc669877d19a21dbc305860306ea039408281030202070c65a8c150d9a2bb45b885990d520c1466d923d0fe605dc3ce8cc711aa161437d873698eb0e241c1861102de03ac3bd87790efe334c3be8cd10c060dd402481c716e2493c576810f18ea01b40358cb5036619ac5d886a924a3192c70c524f839601443bd87790efe334c3be8cd10ede0df42d0830b247a1fb43cb883b249e2ec49288b8d057e092c1b5832f065230b48f18c68a4a31de43be877f19a200fc01c8c8513a609340da524f8ef61de43bf8cd30b42072c028923d0fda)))) (q (q (ReplayFast.packedGroup 6 0x14f40e18b7102ee331c2c385830df6123439b88d10f3221ec26380eb01e205bc53440bb8172047c3bf87790c060e241ba81c316e21f5c3bc877f06ea180c05c811f0712070c5b8837d035605d463480bb196a067c53480f1017d067e3bf8779017632d41ba86030172047c1c481c316e205d463481ab0c220e0c1be816f01d602fe90d80be81771de43bf83750c0602e408f838903862dc40ba8c69017618441c1827b14d205bc3bc877f06ea180c05c811f0712070c5b8817518d202ec13d8a69034e38640cf804d07d60f4469d419f833e1de43bf897f001509ee3bc877f06ea180c05c811f0712070c5b8897f0c2204940918cbd185a126429486dd0c41067e3bc877f06ea180c05c811f0712070c5b8817518d206ac3bd8cd3061616843be8cd10ede0df417786fb0afe03a407580bf196a042c0828c1514d21aac15d85450e6e0edc46640bf8ef61de43bf8cd3061616840e6813d0efa33443b7861507120e1c354853d0e6e233446888d50f2e1e643ce87d5111e21ec3f985fb099648f420281b307ca32b4237846b13a6321407092350076007c5c68a69057e058a05dc37d06ea190417840b9817648343bf87790ef6334c3be8cd1061602e43cb88cd0b421dbc05d86430e761aa465a86a719f2305405f813d12fe184430583a5249a487427a40bb817e02ec05c879710f21dec3bc877f19a6168409e877d19a21854305838706fa067c21c8395074a32d4354853d099603c4534803f045a07820cfc1b3027a0e1c1be827b033e347a13dc13d0efe1de41c3837d00ba08b45d8419f845a2d7205fc0b90f2e23343bd87790efe334c18585a1027a25fc3be8cd10ede18543058c85017e32d4354873b0c860eac21c81b3072e2d746ed86cd03b62e1205fc0b90f2e2334414877b0ef21dfc669830b0b421df4668876f170a02fc60a86ab05761cdc13d86fb0ef21dfc1be8375061102fe05f80eb01721e5c466877b0ef21dfc669830b0b4204f43b786150c16076c3d086a70e6e1cec3218b5d036610e426b86fb0ef61de43bf8cd30c16180c1be837505da31a43808d9a817f02ec05c879710521fb43bd87790efe334c18585a1039a04f44bf877d19a218541c4838706fa0dd491e814b182a02fc4e980dd033e1a9c3d0810b0016025c92747a187060df4146419f8ef21dfc3bd8cd301721e5c3be8cd1061620a40a58c15033e076c5c0419f8ef61de43bf8cd3061602e43cb88cd0b421dbc39d81cd0fda48f410d8bb0817f1dfc3bc80b500aa02fc5d8414b8d560aec14040bf83b6011205dc0b90f2e1fb43bd87790efe334c2d081cd027a1df4668861507120e1c07089d302961a9c3558c15017e48f402a8bb103b62e1409e87790efe18541c3838901c2274c3bd8cd30b42073405c87970fda052c353877d19a21aac60a80bf247a015c0d980bb196a18446a440bf8efe1de405d8cb50c2a0e1c1c4813d01c2274c43087ed0ef6334c2d086110c160e0c07580bf02e613d45348395074a06cc02b8473033e103a0a5c77f0ef202e43cb80bb196a18541c38389027a03844e988cd0fda1dec669830b0b421dbc30883830e6e1cec321814b01d605cc53480ef182a02fc1ec83a50366015c0cfcb5d19ca076c0168b8c817f1de43bf838907061844075817314d203bc60a8615070e04f407089d3190a2e1405f81db00aa2ec20a5c6fb0ef21dfc30a8387071204f407089d30ef6334c2d081cd0c16180c91e8057036610e41d28c85029613a426c85851c1a15b4663414b8ef21dfc30a8387071204f407089d30c220e0c0b98ceb005e29a205dc7790efe18541c38389027a03844e988cd10f21fb43bd8cd3061616840e6877d19a21dbc30586a90a7a1cec32180bb247a132c02b8395087206ca05dc77f0ef218441c4838301d603c405d40bf8ef21dfc30a8387071204f407089d30ef6334c18585a1039a18441c1819119ca03ac01780bb82e629a205cc77b0ef21dfc669830b039a04f43be8cd10c2a18441c483870faa02e460a80bb14d21514160816102be007c07880e1196a274c016802f171a32140ed8bb100aa0f641268395074a06cc2398a1881771de43bf80b9182a18441c48383017605bc70c828b1af902ee09e87790efa1dfc668861507120e1c05d89d30f42038205dc7790efa1dfc668814b197a14dc05c8c15111e1fdc3bd8cd30b42073409e876f033e20f41a882bf056a2e34616883b028605945b885c50bf606dc05f80bb19c920f645a87790efe02e460a877d19a2052c65e85370ede20f470c86ea907b22d41c187790efa1dfc66885370ede0df414686a70dd520ee1c483830c2205cc00f87790efa1dfc6688537111e1eec3bd8cd30b4207343b7803f190a11d42fd80c90b8a020c5a48b7082971de43bf80b9182a20ec3bd8cd30616073409e877d19a21dbc30a8389070e05140a38b71185a0ad4197836b107a0594070814b13a520f63bc877f017230543be8cd10c220e241c18173033e1e844e9419f8efe1de40a5c251049a2e340ed8bb0817320ec3fb87d50ef61de43bf8cd30616073409e877d19a21dbc30a8389070e1aac15d814b14d220f42f185370a7a150465e8cb5190a2ef40cf8145028e2dc4616832f06d606dc04180dd13a602e445b419f827a1dfc3bc897f0c220e241c1816f1afa0f44274819e977b18441c483830282) (q (ReplayFast.packedGroup 6 0x79293dc7090c4149e63b0867ca4ef08dc93ac1f703d92246448881ca43307ec90c52738852484a938c00f0f1d48861fe9220a4df02dc030526d88fa099434b4e0d87fa12ec706526b851e07c2934c4f724cf10ec8d152658ad60ecc1da843b09ee498e1f191c3119d49862b5925fa38a233a92dc23d009d496621d925390b20f8a928c01b0f1d493e11e81eca49b11841d95249863a1d4291ec56b119e0b8c438917d100e0a3c91cc211045e07c291ac3b908760eca913c69b0e7e1c926c4c4bb1b11486e00c80b7001a1e243d68060a43308bc0f65211871a28ba8ebc2e3239f09bc10791bd84e646b610981e4a2ff18f41c78a2ea2e3059408b515f912a238a70cc233102e1e02706c0170745376e10d84030ca1362600b8cf9892630568c783a2977b100c1ef4b5d8d021a1c3274a698ad60b8c1f18a5584e2236e413885e919f15ac24b48c18d1e229444748bf8b4a16120dfc1cd037d22e623a8bbc8f7f073c3df4797839a1e5a458c3031b1122b63ba9248914f0b1452a489b8726226a451c1cd23591fce29f87f2913b07348de48998a7e30521d6c38d0759052e182814a912f165c534488b8ee62d72444c77519f121160e6923c84f30b1413c4191839a06423adc7710eb51d563b887548eaf1dc43ab46eb8eea1baa39ac7730e69032e0e880ca818f07440634163839e058a0afc1cf02bd05860e781608e6f1dcc39b473b8ee61cea399c7730e651ce63b987388d1f1ddc347481b908a206a41bc89711111fe644b87f88f2720dc3c94827906e209a3f4c8370fd11f3641b87cc8f6320dc3d847a7906e1e9a3f3c88b0fcd1f2e44587ca8f5f222c3d74869914e21a2431c8a710c5205e45388169027229c40948839172220a43dc8b910f5214645c8850906322e44184861919e2182443c8db110d1f9645187e48f93228c3e44893916222723d6c8b10f591e9646087a4912322fc45645fb913217ea447c8930bf5223644885fa9083223c2fd483f911a17ea1b5c84106d51e0641f836a80071e0400147938f26000a3c2c785000536861c6915a8193074406441b7839606da4fdc5cf13f52e063bd8b809a0f1df46834bb183b22ec25c2c1d9170920f60eb883c90f30e4443c48b7860a22da3f6c1d10fd9366e1c9921894130e345044a1b8a9e286a6c0c1d5239d34260e98d08941b120450640e183b2038206dc1d901b503660ec80d881bf076406f43a9871a0ea206ec1d901b906760ea819c833707540cd41a183aa06821f9c39107e5071e0e981c68387074c0e144af872612ba256c393095912ae1c984aa874f0e341d343b5871e0ed21d9c38f076512c61c984b089670e4c25943ef87220fba1fbc39107ed05ce0eb817282db075c0b6416f83ae05ba1f8c39107e10fd61c883f49afb18ec8bf47518ef61d4237cc77d0df11bde3be86f68deb1df437a46f38efa1bca0e2c1d303891db63bc876c8e9f1dec3a7474d8ef61d323a5c77b0e951d263bd87489693075c5a44d798b522c42264c31b09911ff645c87fc908709c4411820e88170dac2fd840b108520e641c836a9a770dac42288429a4709c41088823a3ae208a68fc4612345343602480cd00f933ae06680ac99cb0a3c1384bb385422eca3c5c78b000520ee3bd87791075024e05b809299ab0b5c8be4cd389ee0a3c37348c5914623125c4c77d0ef202e466586311711334630586030b0d331e3bf877b0172331437f8c5c997b15bc1f14cb58e0e46a424b4cad8dfe1bf48cb4c9b8e061c043d04c85a42233224dccb951522015c4dc4c758dfa2e72636cb970dfe2eba631cd2708063882616c08b011a2c525ddcc971926191c5d247b7834e007404a800317761eda60ac1cd01e20af40b14bbd805e093402a91888d731ae43104bb184be03721eac5d70a490f4e1e9860f07a927ee23c89fa971b12042d28618970b122406e4b818d8616b43a64b7d8ef60b3c35f86f4834707540d14b7184be08b25aec30b0e711fd63fa87d29693051c163883c95db17f4300843495d715242ea847b0c312b0e31b868494d30e5c238840e943317ec91c81b6875b19841d649d383a2015c2cf819092ff07341838055032123361bd8379090a01cc07048b78ee61664357873a901b000c406817c91031a741c980e509b612c23dfc2c10a8a17ec3df815e90f3012c1f8483d8a9a05ba41dc69f0e41140e46d88810a0520a614681e48ff71a848af47f78836012c03d47f381e2166c39847c1912e1f023f6c25308ee031a3ebc63d0b0d1e863be877b0ef2335431180b88f3f186c36347978b4248f43cb873a8f3b14640a94799871e0f141d4479791aa1c7644b87f28e371a64310440586fa0dd4175419f833e2bac561817b150d067e0cf8b4502ee318a1e8c3a508710ede17482e31b890e263bd87790c16180c2c385830c721a8c39043098f3e1fea15fc77f0ef6199213dc0b90efa1de4636863116f9067e0bc817516d904f6174820e817f1dfc3bc867c81731dfc3bc860b07120df409e80b903422bb205dc3c5008502e63bc877f017e32d405d80b9023e04f43bf87790c2a1844305860307120e0c1ba81c316e205d40bb8c69198e161c2c1871d0e3609ec534816f1c3245c426c8d231bb637fc21883ff036502fe05d80b9023e1dec3bc877f19a60c2c2d0877d19a21dbc308860b0c060e241c183750d52) (ReplayFast.packedGroup 6 0x18543018cc3170e18f433e84651993490c6c94b8799862e1c6fa4cc3970e33246618dc18ff63892661cb871992385c30586030b02381c314877f0efa18942b58cc299930ee46ff8dad0d3e33241da84f71c02384491e8dc09bff1a8c6d6c38f236933263bf87790c7a332433e4d1987f21e645c54cc98efe1de41c3837508c218f492e4cc78d3e14a263ec1fb008d2e2e70383fd1bbd2e1e37d862501722e1c37e86290efe1df430586030b0e330a5c3c6250efe1df43bd8629199d18b627b8496857f346463e82bf24661dfc3be87790c5218943168b871c022e2c6d68d96970f186c68c8c7d057e1dfc3be86290c4a18b46638b8b0d322e1c6d98cc91bfd20ee0fd81e0880b459c1f04389873e458440142bf998e34643058603057e18dc1c48405107631f47038dff199209ec2c08db787261a843104cc99a3248cc3be8779199237e435091791b5b079c3714cc99076346470382e5246608bc3bf877d0ef61de466486e709ee1994109820b101620248c2916f092609bc35786ad18d5332668c923303ce365a63ec6370efe1dec332866304260fe4919822f041a202c8b38c7d07bd0e2631b8cc706fa0dd41c482f10ef61de434f871f0ab60b5c68c9233045e36cc108880b22ce0f8c63ec43b24812e1e1be837505da1a7c9148621071a4dba1c4ccc70c6e20ec6e283891a3248cc3be87790c16180c9208dad170e1fec0f385811b6e1b9c6d98569075e31f21c4cd19071209ea15fc6370efa1dec34c86c5096a1b1c68c9233045e1dfc305860326260afc33183f903b648342ad858110760b5c664922b1b6646541f04cc99a3233246fc520d8efa1dec34c86c5096a1de41be83750e3e0bb413d8e1724563712664c639246608bc3bf877b0ef21a6c15f86630e3e084c1fc855b25460f82663cd19246608bc3bf877b0ef218dc33e920d1c02199421d83f904262e2695183de96f7331c3118cc884f72dec13d4b87a4661dfc3bc838706ea090431b84610cf909ee13d8c9b17112dee3bf877d0ef62e1c64d86fd18ce31ac3188b7a970f1dec6638cc90c622e1c37f8b7699931df43bd8cc90dfe317a315c37d06ea0bc2313c77f0efa18ac3138c80a4531dfc3bd9228a6df34643bf877b0c2a182c2188662a6db18dc3104c3d99361dec3bc8c3c98fb1dec3bc8c3718fe1bfc63e4c3d987a1bf461d5355a6aa1a3a9b4c77f0ef20e1c1ba824108b619f268cc63b26d234646bec37d06ea37cc6fa82eb1075346631d877f0ef6198c9b48d7d246608bc1fc84211a314dae8cc82109a331bec3bf877d06fa0dd468c801505da36b41728211101621341cf86290c4a31926becd7d1b924da631d93678efe1de4229867ca6cb23144045363a30a21349b14491897212429b1c4b907424d869738490a6bf05240e1535d88da4d6e90b8840a6b321341cf53578a461b9a9aac8a511c14d4e0fd81eca6a318e4517479f8f3e1992919c77f0ef248ca9a7c13f02dd4d3631d83f2a6970b2437b40db81ba036c1318046a69306740d0831702314d1e30385ff0aa6153452053458b5e0c440d053438b46161a9a0c1c3038a038c922533f863608b299ec34703894cee01f82d102e54ce62a78547076149ae117926aa66f0f643008528a66b0d04153533383c2078c1098273259d4cc62a68172a65f0bfc39b932da42e27da995c80725c14ca61fe83a307c212d42ad84b0a64f4664107532580224c32991c1ef264308bc1478d22a4e3006c938531f8bba071298ec25d04594c6e3518620a63318f41c98a2ea62f18f498ac6a326270e4c310417f8f161f940bf531185a6341a987c31504aa0e2a986c0192585347639387210b4e4b4a68dcd1d1a360e2a8e8c63d04764742985d19904194c2697b826507524c1e2418696a60b100c1fe8f1ea5db12e47f752bda5da212442c83df08764af48d15303a06612e481e53018a9a149297fc47d07654bf61de9220a5f721641f052f989ee468a97bc4fb04ca09840f052f58506078a979c28503c54bc694992ef901620948eb52ed873a0ee41da92bd89ee4af2975c21b00c14ba624992e7877213dc1da52a3a546217a672cce503e14b961718d22a5c70e8c25a84b0a5c3004400d8788a5bf0ff41d152c38f124ae442c92c2a5bb09c496dd16f0f154b6635184b1095e14142ba52d788964a7296ac7270e3e0c4c3a852d386321d42968c2c90de94abe1d992af07694b3e1078823904609ba155c3c507690aa6155836f05514b361fc83e0a5974a5c1d152c990164b1e4269167258b0e7c961d23507bd15ee243854f079d15d62ba857b0c314b0626b9212a57f1a8c25952bd892621c4436885922c20f7c91a839ca57721c424952b9a52e0e7a95bc01b001e1e2a95ac7af00c5470e1f191c309294ace15381eaa56318f490852af88ba14a2956c0191edd4aae25e8492a4c715ac93152a9a3460ed4953c43b07724a968b183dea5471e5410652a1878a1e4294fc2c108154a761e083b2a5371fe41b5529982ca011a94bd16100054a56009878ea52746148b392918ad60f8424a928f87f212d4909528d83f60772945d22f03f60a240f681ef06820e2a09cc15d001e006c09c87d10f154a2600c878ea50f1e3c412826ca50b0b1415347418d3618f439387250ec61d041c551dd850a4772941c27704d94a0624280dea4ff156408c527d850e))) (q (ReplayFast.packedGroup 6 0x34648e68d01242613e40ae8d6709b2161c70b856b190913e63bf877d0ef6299c3228a6a88030cdc3ad43fb89ee2dec31383fb09f210043fd89cb1c49100670b85ed1c210fee5bd84f7139e2eb43448c830b8609ec20083fb0ede22544718754939f337c66e85ed8efa1de42f649cb9bfe189a345c6110c061a8c663468996b601dc30a860b057e272c2178a3f175a1dfc3be8c99174e2dec3bd8c9d0366337c1c3837d045a01443158c4505fe0cac3be86150c160afc217877f19322eb40d98b7b0ede1844345868907b2007c3ab88e111ca1e6c69d80cb139e00f401d8b83057a293251fc6270efa330c63849cb80ee047c5d68b7b0c4e09ec15f877f0efa1dec30a860b0c060dd45c38a3f076631c46438c81087610d43238ba300ea11844e581c71a7e2e240448b50947f189c1e28b09042618ac08f86110706473408f860306ea070c5bd80770efa37141db8b411086048c51f4b098c5601dc5d68b09076e1dfc3be877b18d6191c6324b0980ee1df41db8b9a90af12e467c48298b960cdc2054077a44a01dc42b882916b62dec3be877919a22c2470b8b0d162e334c5bd8e1719a209ec3138b1709ee468c21d8a691b892c5e13d856b175a2dec3138615070e125c931926110e210ec1fc8d19100e01ec5dd80df19920832586cb7b1c492c265bd8dc10c4d2c1e42e875a96032b445ab8175188120a603b92251612215c665882906fa182c3bd87790c060dd458648298d462c041c3837d057e08b43be877b0706039424f86c51051215e03b922510ae2d6c5844a93972a2a4c0ba8b0696132dec69382bf04f6318c30586030b0e185421a8bad070e0df41ba822d05e22e9410d8b0302f62e5242bc00500ee489408f8b7b0c4e1dfc3be87790c2a18443058603070e0dd40248b5b0c56161c69f801d034e215c30d8b090766468c34184f7045e090458b81e11076079c91883d90dc60e942588528962f2dec3be877904260834402823102760a3c3718e2496132dec5ad860b0c06161c33c8b091b4a2dec10981f1051e37141db884296132eb458b8b19160729bc584817916052c663bf877b040e2cfc3238b42962f2eb413d877f0ef62e3c58c8647162d215e13d8bad16f6189c3bf87790cfe02fc117843b012a1ed44028857041a0f7c10983f91a3248c25adc6270ef61de4305860306fa0dd46d686a3161b0bac2c18722961712642c140778c4e182c3018077160237fc2c14b018ef61de41be837505d61c8a03bcb7b04f6182c301837d15e606842c38b0b00d601dc66580e51602042470b8e23242615ac5c58ddf0972322a585c60b06fa06845798b7b244a2eb43bd8b0b16de2eac665804900da34fc0d38b0d0c922d6a5d5c10703c92dbe585860b0c06161c1be81a115e62dec9128bad04f619143238b6f1996039458081091c2e388c2b586a917552dbe024806d1a7e069c5834b0b8c16180c2c3837d03422bcc5bd9225175a1dfc3bd8c0b009201b469f81a716de2d643258b0a98172dec13d877f0ef6302c6628ccb0ad6039470b4c0b96f609ec3bf8ccb01ca041c5808e171c4615ac3558c0a99cb03340214ccba3c2189a5d7c22f19c92eb615f8e1b16f60afc71092290c4d06ce64181b2974b1dfc3bd8bbb174a2ebc3228bac9777084c3bf877b22b22eea656c00f0036481a5bdc27b0ade1bec30586030b0e2dea316c3e3087618b48d14b7b995a1bec1be837505e22dea656c77d0ef202e43118cca9727230c403820f0c961c125c8c2e904212e3e3bc8b930ef62e4415f877f0cfe1a0c31e843b171232b45c78e2084f709ec3134d97909a0e8213dc77f0ef209ec33f863d1c0e186c6cb81f1051e1a0c3be837d06ea2e1c70087fb0dc237e46d982ed09ee0ebc61e920e84f7365c5c3822f0efa1de4305860306fa0dd470087fb1bf236cc9148e070b020bb4172827b0422079c40586e70dc6461427b861b092e02fc1d78c3ca4531a7c6d64c7b8dfa31ea906c523054947c63be877926ad4656630817515d145e628c84b297170afc5c58e209927188c6494bbb8efe1dec5dd4ba78efa1dec64e8647174d45a63088383269d37ce2b584949bdf12e41d04de5a2de09b26e4d16907c135f69b38d7c9b2715b49074cc9845e02ca64dc8930c9d31d637d82bf0ef60e1c1be837507ea012c178822d18da326c63a4c83817219143d04c73809a02ca637cb3b165604ac4fc4bd38dfa2d125d9c64517292e86025841b07e5193601791888c4f2e8430a86110c06189c1fc83a907ae19342328d930f0708f49a946278c4e19363bc877f0cfa18f46fa861b0d061df4305860306fa0dd46f98d930dc6079c176858704f5189e3138de50f062e1c3be877b0c2a1844301843b08ca0f7c42a919f176637d4395864d0ca2188c1098d93190e20ec1eb4bb38c7a3322313c6271bdd2e865c387830c2a182c15f842f0c220f3c3138de51bde2e841fe8dc897531dfc3bd8ba897431dfc3be877b18de31cc6388b7f0d5618c45d0917917a51e0e15f8dea8c4f0afc6f58b87057e1dfc3bd86150c22182c313878323e210bc1e78b7f175319243258c8296ff1dfc3bd8c6f0c8e31ca3c1cba90f05189e5d48de5170e0afc3be877b0c2a184430586c70f0647c421783cf0c4e37241fe8b7f03b62e823c1c77d0ef218443018df31b262ecc3c1517983b62dfa5c3c77f0ef2) (q (ReplayFast.packedGroup 6 0x4d5e26c9212a69f12d408d534d8bbe1db2664c5a50f221204664531388360fc296ac64125a94c3e1e18790a5ff12ec24a52d98a2e468a968c63f07ed46a624a91a90e094afe3bf85cf07e94a8e30b860d085e4a2e0ec81d500f548361c081d306e6075c0a8920d02a5124625c8e07092149b627b8152a4d307640e980aca4c7116c058525d83b2074c921c455015949060ec81d303aa01ec919c3e501591e760e981d701ce1e72315cd2f11650d3e1a783510c560642918c37b06e60bc2916c30b0e6d365e6cb882484d703bc135522b8a360a92050c47f0141489616582c303dd487630d8315063219a2012c7cb109a1e3c07e80250741483e11481e49617168c2e68b0aa40f15b424b51f18082011c2448bb099b70b0c0f1452f858215140b08cdb019114ae29785ff0a55463e1c9838f07221754232860f0a4945a62a4852495f70b1457d515985821baa712c56d0929388e2a78547076938862c485870b9e386e28891a29c2f089c110820a843f087c112820a9c23124c703d18f07413806226845f07560afc1e183b497030c645c04df9862e01e26fac23901560d0c0f84cc5809a11541f943ab871e0ebc66283a90b560eaa6f5d1a30d021a0c31e87a09bbf13ec97f86969b8b0ecc8d1854907b137063208d44875b0eb43664db38c7e36b622d83f29b4b0a6c0f84d8583f620ec9a9927703c608ec03b8d7d970a31f616381ee970b01045c28c7c9acf0f641da4d3f8696177c0e24d278b4e1d3a57ac48115ea10e268cd28d05860fea680c5550dc1028612c80a101b9337e2aa85510755337639187270d361d42669c5db19a30d143b64ccb8cfa1a1412d86969993173415f85490a8e0eaa662c37d0baa0eac2a382be9987484c1fa83a90a9e173c2d1847b057d32fe1d991a3070f17341c34cbb890a038264fc3ff073d32762ec933c99331cac3594c85a6b61cda0d1c5b30345320e2d781a29903079416581e098f7080c0f047b18f62228263ac20303c531c61de839e98db1fa442f4c63816e00d2622c1fb186530f611e81f0987716ac15f4711850e1c42619c1e1062a078a21bc52302a910ce21b86090865302e01c817297771b8c3748bb38a961be23d3c7a7109d1ece3d187b2975b0b440a84bab82ba00da5d4c57f257d0e1e2a48386974f4d2c3688620974b105c1e182be829f0d0c0a785d9038d2e8e2ee85df0d092e7e12e830f04152e6e26083a0972b1f3443b4b8f890e0f5a5c6c3af08c92e2e6768b8383b2075c5c14b87830e33a25c1c1fb00812dfe8c7849496f70c6432d8b8124252dbe3328667063216c43a64b5b8bb207025a8c3c50f321e441da83b3085211e42a38b198baa0afa58bc75f0dc12c3633f868524da07b23d5c061006a1e943d54b098afe0fd2578c3fd07bd2bae18d8af294d719041fa4a6785921be2526c6d725a128fe2a586f6942f039c28d86a1095d27ee16986f8939f168490b82e90e71272e15d86ab0dd51e862eb87a08ff702c43dac5d9029e0d0c0e147a1868a1b7c3b6477f88324d323bec31d0cc21d3a3bdc55905aa05ca3bcc26701c11dbe2a4855702a91d062ac816e8e23064c08a46898a46468a315d22d02bd18662ac86f88c2b15fc35183f5000a12c2308c42b0751182e2d285ab0961180e03f807b04be037a2bac607032a135409dc11b022e0b348e64095803a1ed4118809524d204ea27cc29903dd01de03b930e894301dc94543e780ee1d021dbc07725b10e2e03b8574870f01dc5c6437d80ee2baa1bac0770e210bd603b8a1685e701dc57842bf80ee1862105c077071506ce179836d05e902e60a0883c80ef01dc05c86410df635f205fd297074102e61db86890c3601dc9b382bf1bd61a2430d877f0ef219fc11784f900ee02e410588031012467c46280bf0f42194438283f90edd02fe1c3837d057e02e4250822d00ee012c344861b0efe1de433f936926ce13e41c886150c220dd417680bf03661bf430183cf07ce327c0fd8c7d001607bc0f1810322d10f9e61c8645186502fe03b86890c361dfc3bc867f26d202fc22d936709f2185430889fb08360f3c3be8c9f187a30da05cc0770d12186c3bf87790cfe4da405f845b26ce13e430a861104260f9c41d83cf193e2ea45bf89fb0c56191c63d80b889431a2430d877f0ef219fc1178077017e116c9b384f906fa0dd410588031012467c46284a107f227ec32882ed173e1bf45cb44a18d12186c03b84f90efe0df41ba81b318ea156c38282ed17662e621f3c0770d12186c3bf87790cfe4da405f936707221854308860b107607941eb83a90f220f9c35d921d00161284277462b8c22185403b86890c361dfc3bc867f26d24d9c1e782bf0ef6182c21c877d193e18ac61d477d907607ec03a80448c0701dc344861b09f2182c301877d242631d424e85848efb01dc344861b017e116c9b384f9057e1dec1c3837d06ea27ec20d822d05da31b23b7c55b18e91d568ca8b6a8d1705dc560468980ee189e1c885ed8c7e188227ccdf500ee18fc9b343fb83f607ba03bcb5b16f601dc6c286271c4a47c41508da484f7086c106407780ee17b43be877b0c4e047c13d83fb09f232fa2f6c27b07f62eb43448077023e189c3bf877d0c8a32ec27cc68b1b590e0e2e583370eb109ee34483f900ee047c5d68b7b0c4e09ec3be877b0c22182c30183831716) (ReplayFast.packedGroup 6 0xdec306830306162f2c9d2919499b3075c51d81d51576074c59e861303920dac4fb87db242e27ec3158c510b3614fc078840b0356057a509c7db0f82150c694462b8d4e1af48ca85a10e6d159e0ec89c704a64e3462e435185c207640e981c903aa457c2b3817505fa26c41a885e30be614fc29c854516c22d945b4862b15ce067c5748aff142634ea57fc61303a60af415c8aff164a1b044fd4ae991ca1d6a573c6130702221636986f68c57074c0ea832506562cbc921819e86a3074c2b3817503b226c417e915f05c207240ea835115fe00b412882bd110a067c5738b670eee11dc3158325165e490c3188b688c570af4128802d06d618ac3e08ae895cf07640e989b1039219bc3388b5f01622c542378c2d064e33649c54885a2be0af40ec81d302ea26c4128802d05fa07243b8832b0c5634ec1b5818711ca1f0406585e50eb50d460e9856702ea07644d8915f05c207240ea837b0c1a2b9c442835105660b0415c8b2f16d22c949c68b6708ee490c0cf93a30dae2d942e1875b11c622549c893a58d7e1d429d1c61307021bda921c61307021b5437b48858ace05d40e981d5110a0c9c192832b162a2cbc0cf81e70ce22d9c92193a187020dcc152524383a61b543118b68910b159c0ba81d903a626c44428a1384a6284a442c56702ea2b9c0e982fd05c2184c0e48d3b11ae2214592924316d227ec35386bf27221cdc5b552438ace05d40e98885164a457c0ec89b103922b9c17e88b31a5e0dac3e08d29271a2d9c38e8d3b10fe235c1bd860d24861d4435386c316c2166c9cf48858392159c0ba8ae705fa22cc697915f01de22140b1539f81e2058c4e984cb0042009c95c52438ace0bf40ba82e103a607549c88b6b11161cdc3558647164a076c5814d29805e11d462cc16315d3061c0654ae783a61ddc509d38d16cd22160e9856702ea185c1c288850eee1a5c5b348858ace074c0ba915f03b226c40178b4d003e03bc13982fd0c2607240ea861706d61c744e98b01110a35245b0488593a607640e981d50c2e18340eb84b50b3604744bf819100a2486c21a8d29009a490c6a8472f90560a02315c02d04a218ac0b145678c1a0dec0ea856715d21d3c3a8869b123e1cbc38586209107007c1eb472f83aa159c574860d06f61d3c3a8869b0c7a1c9a2b3c1d50ace2b9c0ea83850c2e1a5c3118ae48acf0bfc3b981d303aa29fc19481d9133a457c17086130702072430b83850ace067c34b86f915ca1a9c129875711ba239490b8d3b0e6e0ae42cc8aa90d822b6a2b3c7290c2618141c083730ace1db437a863d0d361c922b3c1d303aa29fc8af82e103ae1b543698aaf02ae048c3af8d8285c318141b986fb14261db417086d50da6159c17481d303ae18341bd86fb0e9e07640e481d50c2e0e1459e89c718c22aec51d8c59183e1dcc2d0830b0a721714159832f0d2e317412984770815159e37d860d06f61d3c0e981c903ae15842b6856706ae4e5434587730e5e05dc9cd8c6f167614e4446850191061402397c77303a6075c0ab81d9039207545398995155a2ae409182b3065e14e42808d77110a469439787dd107220fc062816086af074c0ea939e85c3284c306837b0df61d3c0e981d505c20d5c9cfc17b02f21c04542435783b2075455f8357273e4e6c0bb899508ee11bc55e866f15694e7e9ca8545058218341bd86fb0e9e1a2c3b985670ac207640e481d50c2e0e1444a88bb0d2e1bac396840b273a05dc4ca825315794e760ec81d3134a094c59f43578c1a0dec37d874f0d164e549ce8356957f074c0ea8b4102ee2afa345c1d303aa1a2a9cec1d903aa4e6c0bb8333132a2a6423b867115794e6e0ec81d3134a11dc2378b3f0cde2cda9cac1d303aa075c4ee817713f10d5e1a9835106ae159c2b081d30392075430b83850a8a225445d88a90d2e1bac395868f167e05dc55e42e18df618341bd874f03b2074c0e48617070a075c34b939905c22cf44e38c611476317c62e877306160b042a2825308ee4e543e187dd1a7606b40d493978fda061c0af42e183b2074c0e482db05c2457c0ba8b6916d626c49cb8b66a73307640e481d503ae2aec5748ae7133a27a457282db05c24e5e3b982c10a8a094c23b8d3b272b22f445586eb0e561a3a9c9cae702ea2da29c8c1750b422daa8afc1d303aa075c502817513d1284e306837b0df61d3c0ec81d303aa185c1c2819f27124e1c4e38a1304a64e3a509c1d5157618341bd86fb0e9e31842d0830b03a62cf42e583370ee207248af8a12a71f1a5c62e515f83a62cf42e5833703ae28ec0ec89c70ee2184c1c081c905660b0415c8c1f18be2f2c9c68c5d08ee1bdc9bd86d718a246bc62c853322bd4e3630b83850d2d4e2e064879b0f014a6e09182b3253606da9c4c1d303aa1c0c37f8754a70f074c0ea86fd0d171a2c5a15385820a05ba5d9c75f0dc62ecc8d9538388362e841fa8cc506ea0ea2913c5a5244d38461d991a3077213dc7085253a4a621c26b3d3731acd29d60e681d10396263c01d8a74a7031734293537f859a04449bec55302e54dee16786c10df14de612f80e089bb137427182bea6ef10641fa5375854230f29b9c3b508f6468a9b8c69f0c721c9a8edd2070ada476a9b7c3f508f20fda9b4c6390d361cf439253678436100c6e44b7b8452483c215866716f619a290ac3932429))))) (q (q (q (ReplayFast.packedGroup 6 0x28ec1c0837b0fe2274c0da80eb051a2f2a44cc77303b2271c0eb8a3b03a62cf43098381039222649bdc6f9165506360c481d9138e075c51d82e10cba198462e8c4100ae167c0c687f1032203ac18180ef17950c0e1c0837b051906360ec89c708ee094c1708643114a1a3a0c4c2e106b20d6c183818d060606241858b971796318432e8c5d271607644e3847703ae28ec30991890a7e1514628937b16554e2e5cb8bcb03b2271c0eb938b1475355643d84ca94331cec239935a90ff07540ec899d15760b841268253152a197457247358cb64e1a061c735272a0b849b486a70c8607640e981c903aa075c48a899514e64e3c2df819f0ee24e8435e86bf023a2adc54f858f0a7e0ae407a8d650ade15b46aa84c70c76286443f8af71a0a1f7442080c302c54e860e981d514e60cdc2df868b270e164c9d387328e6b0b849b486a70c86074c0ea817902f624449c7819f0e0616f419593a1150a0bfc39a93a7960e232a9d0c1d303ae07544ea86bd0d7e047453d8a71273f03d46b2539783a607541709369123e4e3c0cf8a7f0652457c35381c905b64e2417386bd0d7e2b6c55482b901ea27dc50a827c95cb074c0ea8ae502ea2d9a9c9d29f27454e3e30283730eda4a7e31b871a96572cac62f475583a607543aa52698c260e041bd860d01d603c4077828d09de2f1a595c1d303aa4e4a556c1d303aa307c5958177155948b602583f49c3f1d7c3934da38c7249ea6c1c6a10a2e12ca694c45b25a1339622d83f699bb094c34748c184a611dc4604bd38a8a4a7a5b6c63b1433012c21083f48d73185c3068391071a10ba323c1d503b21fdc309861703ae49741e78ce48c63013422d926887a30f4438086ff16d90f465e98b3c86a3012493442e18c260e040ec81d3039207541bd860d03ae0b841a883d102f605e44ea898f271a2a043bb84770d7218c40cf8a1906561d3c3ad8a8511ba21742c982ff242e20fc39b85450d4e1be4541463186a20f440bd817919ba1ae40ea81d903a6263c9c68a8108ee1ddc1708613070207241bd860d1a521d7c3a78e1f150a164c17f864710822234581921703d21cdc35386f9150618c44e58a6d03b629c2694c1d503a6184c1c086f70c462a0a66ec1d503a6075c4ea85390a8a29f45738a828d730f441a8817b02f2074c0ea85bd033e16e453e8ae715064e343118a8087a3185c1c2869703a61ae41a883d1157e188c59f4c598fba1f0c62c48a38db21882385c1d3075e18bc59943d19146074c35c835103aa34a41e8870b0b7216f459d8ae7033d228e0e986b90c2e0e143bb8cdc87a3074c35c81d514e60d449ca8613070214fc29c854316722cec5998ae7033e4e349ce83d10dee1be49bd86d70d7a2c6c595868b060a03bc15c833111450f460e981d9134a075453986170c1a014402b83d1166934a60e981d9134a185c1c2847719b91c2e1a881d303aa1ae453985950392185c1c28895108217ec46a91ab15ee1f0c3ee870b19bb1a5c59f470b86a2074c0ea86b914e616540ec89a5272a0b84309838104a61c2c55cc6a70df11c2e0e981d9134a0754539837b0c1a48b45a187510d7a1afc59c8b1b05720c0c694939e8d7307640ea835102ee26549c68abd08ee074c35c819f0ee2368c2df939505c2184c1c081c906f618343ad88e314321d3c3458593112a151455f870b0df128661bd860d0c7a3372385c6a711ba485c47181c903aa164c39b8895060a14fc54f86c1156d1ae60ea835102ee185c1c286b90d2e2af235ccda303aa0d440bb939505c2184c1c081d303ae1c2c35c8abf24862b9c55681570246360c40cc75f0ded1ae60ec81d502ee265454c808908ee094c3bb85bf272a07242a286b9112a206411946b983aa0dec306859315821ae43a7470b9b4628641a846b98e161ae250cc1d903aa05dc4ca84770eee16fc9ca81c90cee19ec55a808b0d724e3c55f924315ce2ab455c81230a7228629c7c545271d1ae60ea891506f618342c9858f15822adc35c8750a71f07640ea899508ee1ddc0e4883f10ce110a6d1c1d903aa0d440bb8995272a0b840e98353066e06b40d48333065e067c54c8aad0ce2490c55e8abf08ee14bc0168a8b03ce368c3af93a08acf0cdc199819f0ce22eda1a8c3510c2e0e142b3938ea32b31243398bb68c57172c200456783ae0d4451d856718be1514160862b03aa2aec0ec89c703a62cf40e4825308ee46543f68303060e06240c68bcb172e46249c5c02d03b62dda8cac1d7147607644e381d3167a06b40d48333065e14bc5db8c1f19b3007c0168afb16ed1fb666c847704a6102c1b5818b031e1f043ed87ed034e057a66cc25319b12266129854505820c2c44c8cd9836206bc0d5836b0f821f6c9cb48998616168423b82530a8a0b0420585fb035a06a43e187ed030e1efa2b3c62b06a2075c51d81d503b2271c0e98b3d05c2184c9c58567057a0acc15c8b77183e2f2c9c6924318ba067c23b85cb13f6075c51d81d51576074c59e81c90d4e1b0435f8c51232a166c29f8c848c570d4430b83850eee4e3a2b3c351274a4e2c2b381d71476075455d81d9138e074c59e82e10c260e040e4836b13ee1f6c90b8cd916ee00b444c8c510c561be266cc351274a4e2c2b381d9138e0b849c68cd908ee31729d2c1d3167a075419b832f033e490c60f538b83aa0d4455d81d3167a) (ReplayFast.packedGroup 6 0x75c4f481b5165614bc091812503562abc570875b0dbe067a0dac1ad03aa057c55d81d314fe0ca448f82e1039206c40da836b05f60be454a8aa90cae062c3678620836b07540af891f05c2074c3b88ce11b46067a0d8c1d703aa057c4f482b305722abc5549243031506b60c781d502be2aec0e98a7f065207644ce8755035a17842ce859916022b6c0d881b5033e1c8c0df83af01922c1c3dc43af83ae07544f481d9133a00bc013802115924ae41a7c3a51bb906fe0af81d503a629fc0ec899d01162b5c0448a9d036a067c0d8818f15760b8432186730c564d5457241b583aa074c0af8a7f03b226740da8ad7037e022433d8a9c837f057c0ea81b515ae1d540d6859915b6074c2ce8b010bc22aec17f8773031e29fc19481d713d207644ce81c925362abc9218b2b05821e041b5879b0ff203240db801f005e04945648ae1075e286a0dac1d502be1d540d6859915b6074c2ce8b010bc22aec17f8773031e29fc19481d713d207644ce81c901164a6c557924316560b043c0879b10d20324063802f00a22b2450683db087d06c60ea815f05d22aea0d6c1d502be2aec3aa82ff0ee6063c0e98a7f0652075c4f481d9133a07240d686ff033e063456b808b0b924a6c5e98aaf24862caa0c6c6fb0c0a0dcc0e981d50eaa057c55d86ff033e1db448f86130702063433a871b0df24e620d6c1d502be2aec17f877303a629fc19481d713d20b8432181c90e72232c46b885d1a760acc1608aaf1656490c0cf85cb0eb5063e0ea815f1576074c53f832903ae27a40ec899d123e0b843218613039217dc2f5847308ee11bc5808ae515ae197c32a865b0eaa2d4c0c6873911ae34ec15982c1155e2e9c595418d83a6075437f81898cde067a0afc15f031a063c16f8188831f07640e9815f02ea26c417081d50eee1dcc5728b6b0cb619745ab808100ae335a0c6c1d903a6057c0ba89b10492094c58a8ae50ce207640e9815f02ea26c41298ae505c207541268b030cba1d5439183d105c6370a0c4c1d302be05d417e915f039207541bd860d0312178c29c853f0a8a2d945b08b2b15ce2bfc0cf8d3b15d21bec9c486bd0e9906260e9815f02ea457c170864303aa062415982c105722cbc5958b252486067c0c5875527224e2444588cb10ba1d6c2e18b650dae4e8a0c5c2e10c260dec3068b7d0d7e4dc43a6418983b2074c0af817513620bf48af86130392075430b87811a7627dc1b58813114a235c3ed8a13169a06240c6818f0816167c0c5859b1602058c0df8b60831f057c0ba81d303b226c417e82e10c8617843478ae5031e1d5439c83d10cde19c46168b5e831f07640e9815f02ea26c417e82e10c86075432e8b0300aa08720c6c1c902be0bf44fb81890f0222943cd81d903a605d44d882e10c860754063805500ae2c0c580865f19ba2b920c4c1d903a6057c0ba89b105fa0b8432181d508e611dc5808ae50cb6273c3aa415f85c207640e981c903aa075c4a88b3d1476271c0c481b1069e2cac3ba8545031a4da49c7819f066e1fb462e815f189219cc5db8249011238620afc1c903a62cf40ec89c703ae28ec1a78b2b0eea15140d8818903aa0b840c6895126d24e3c0cf83370fda31742e5815f0c8611bc045818f049a2e5c32e87550b42225446a873a831f1e04205879b031e031a0c6c1d714760d3c59585450eea06c40c481d9138e074c59e81c9031a317412984770fda06b40d48333065e14bc5db8cd9155906360e98b3d03aa159c1a78b2b0eea06c40af818903b2271c1708643039207540c68d3b036a235c5cb80551a42020432d875506cb168439d418d83ae28ec1a78b2b0a8a1dd40af818903b2271c0e98b3d05c2190c0e481d5049a09245cb8bb7031a197c33887551882067c2d0873b08e6172c9ad434f8c260e0437c82e112a24e4a0d8c15f031207644e381d71476074c59e82e10c8607240ea836505660b0415c8aad16562f2c921819f0b9606c435f86c10eaa31442d0853f01e21cec3cb88d500aa015c44a8b97160211dc32f8c5c8363075c51d82c116560acc556861314cd057e0eb8a3b0c261a9c0af82b305822ab45338b2a82bf0b841bd860d0d4e06c4630874d0c72075c51d89510c26057c07580f118a24c6c277415f83b2271c44c8b97049a06240eb8a3b0392057c2f985e90a8a25fc595871d274a0daa0afc1d9138e22645cb8055049a075c51d861303a6075430b88b9186e057c2f5859f0b3646245808c51037f007c6a4415f83b2271c0eb8a3b11322e5c02a824d0d4e06240e98b3d0c2607244bf87310fde1c740168d2f16ee057c4fd81a916561dd41b541b183b2271c44c8b9700aa09340eb8a3b03a62cf42d081bf1656151416081b101d622740d4834e836306fc59586a918a2075c51d82c1036207644e38899172e015412686a703120b8432186130c1a13d41d2821d186e284c40a41bf8d4e184c1c086f883631a9c309838118824dec0ec89c708e622645cb8055049a1a9c0c481d71476074c59e86130c1a1aa42a282c118a206c407584f5072a20420d8c5a10ee622740d881be91331a9c0ec89c70c260e040c68755036a09445bb86f916561aac0ed8bca836b06343aa81d9138e074c59e82e11132317432f8c4108e6015c0da879b018e02240459194836b07644e382e1031a1d5444c8c5d0cbe310402b818903ae)) (q (ReplayFast.packedGroup 6 0x185c00f802700424ae406283d9116a0e9457b8b3901e2132a016c2e102be4da405e939503b207544ca80c1005e009c0108ab1005a16442c7856115664ae41a78ab6805b02f40e981d514e607644ca939505c2057c9b48915271e067c19b85bf0d4e030c16085450eea072401680c5117622f444a8d3b08e611dc5598abd0cbe196c5a940c58a8a4562016c1d503b2265405e9395018200b454581d314e60b840af9369122a4e3c0cf83370b7e030c2a287750c860724129824d0492031455e8a91153220fc44a865d24aa23543458889035903060e981d505c2057c9b48915271e067c05e8a730b7e07644ca86a701864e5416085450eea190c0e4818903622af4060835b049a2a4432f865d1566286434540c183aa07249ca81d9132a074c53985bf03622af419b80c108e606bc39a8ab28363094c23b80c08313074c0ea8a7305c2057c9b48915271e067c19b80bd03b226549ca80c30eea07242c985910b1e157c2b0855d036a1a2c5598ab71c0a385455e86610d861064440825315222a7c6ee8d65060203cc1d181bf109e04843c9415f83aa02f40af817703122af431180c2835b075405e817703b2265406193950582007c013802115f61e3c5568825024609bc149418983b2075405e815f02ee26542df80c3272a0b042a2877505c2190c0e981c9036a062454581ad0bf6223c44a87c310c6235413c8a91049a0944559865b03621a2c5a986fd0816067c1998671153109e60da81d50c861974345888903b62a7a128c1d903aa26543098617049a0164065840f003e00bc1ca83d9156106c60da864303aa197c32d8b530e721a2a0d6c0bd02be05dc0ea81d9132a030c9ca82c10eea0b840e9847308de2acc55a865f152219bc126819f066e06b40d7418985c202f40bb81b503b207544ca85bf01864e5416085450eea074c0e481b108e611bc5598ab50cb61a2c12886fd031109460bb81d503b226540e493950b7e06d40d884731566196c345865f16a600b41288643035e1ce40d488d11a5e05820dac1d50b261644345865b156506c60168251018303042fd87c3019106be0ec81d5132a190c0e485eb08e62acc32f865b16a61a2c69d88d70e71057e0e981d9134a0b840ea815f273a09341248b03161e197c59a84730ce206ba0afc0bd03a60754539859503b22694061939505821dd417086430392057c0cf81ad035e11cc23b846f166a2cfc59b865f0cb619cc581868b161e0c1c39c8335265906be05e81d303aa067c0d685bd14e6165406193950a8a1dd417086430c2618141c081c906f618341b981d7112a2354445868b0e9a18e49b887270d4649a43df811f054e14a463741ad86f6183437d874d270d06ae0178475031f31642fd415f817a074c0ea8a730b2a030c9ca85450eea0b840af81d303b226940e4818f167e19bc9cd8671166e20fc5878867011a110a0c7c643039223020afc1d3017a4e5406182e10c8617942dd85b9166e2cec3378b3f03a6075453981d9134a0b042a286130c2e1c2c66e88a91156284c62c88831665030e05e86130702074c061817702f22d0437c80c3017a05e40bb81d316820b840e989292725030e05e86130702057c06186f8831b148c1da415f83a6075455f817b150502f61708613070207540af891f017a2cac37c818ba53e1bda05ec2e102be062c0ea81d9133a02f41288a8d04922a741b081d314fe075c4f483730a8a06340b0811f024609e4557418d82be062c43f875503aa07644ce824d152a0b8455d825315ca197c568859d08e60d6c1b481d314fe190c0e487d51a5e485c44687390b92063456b40c1834e06bc91b8160817b07540ec899d04a22a341248a9d049a2a541c08385003e030405e8205045208f4681418b83a607540af8a7f03ae27a40ec899d157606b40c781a70112022c54e8ad70cf606ac1ac82fb05f22a54554818b165615140d88161005a076c54641b183aa057c0c781d314fe07644ce8089153a022c56b867b1576067c0da81af06522c1c3e941ab83a607540af81ad031e29fc0ec899d01122a740458ad70cf6067c3b881b5035e069c55d832903ae27a40e481ab037e2cac0d88786837f15141608d6a835706d40ea815f03a629fc0ec899d031e06bc0d68abb0652075c4f4891f05c207240168a8d03562cac3ba82c1107222cc42e81e9037e18e43ad927b033d06d60ea815f03a629fc0d68abb0652075c4f4891f05c207241bd860d0369063e0d681d502be2aec0e98a7f0652075c4f4891f05c207241bd860d031e06d637d82db0e9a1a9c9c7819f0ee24e5c5958545058222cc0f49158831f07540af8abb05b2075c0ea815f13d206b40ec899d031e00b454681ab16560b043ba8abb03a629fc194891f05c207241b588b30ff207a40df863924f60b840ea815f1576074c53f832903ae27a41c081c906e6067c9b885cb036e4a6c08f81b4837f075c0ea815f13d22a340d58b2b0a8a0dec306874d0d4e45620d5c1d703aa057c4f482e10c2627ec9b486bf0d7a2aa456d811d273d063e0d6818f03aa057c55d81d314fe0ca40ec899d05c2184c1c081c901921f040d581bf16561bd40d88b7d26d22aa467082f906d506fe0ea81d902be26740c781d314fe075c4f4838106e614bc08f8123036b0a9c55741ab83aa07640af899d031e03243dc885d0f822aec0e98a7f0652) (q (ReplayFast.packedGroup 6 0x4c8a53bc27714ed35f65d782109af30b8c86b4d6b8eda2c326a4d17b092d338617391da98b331647ff4cdf819a01e266ec2030506077266dc2e3041d336607580e899af07bc99081ec999340c40718fe299873fb4071903a99373ff4071904a98df39ec0718e6698b3038c8264c2d825a45f25e9c2a103dd2f2e13b80fc979312ec1d04bb78ad61c0a5cacb9501f92eb65a98040974b326c4244b8584b2082a3d3c01b02ba0ef413c87a7006d2d960028b6496fb12e425d901496ef09e400d929696cb03348ae80ad16bf0d1c0e14b57a5f621225a9d1cb02de155c0224b4d8a8e13b259dc5fd0c0e149a216c42d057d2cae2e79342963b037c0404b19a4b2468a58bc84d230a2c5697483a0961f14641da4b098096105415f844507e52c1e1fe92c2917f0fdc1f985cd117d2c0e2288414960301e4940807e95ff0b3c37c4ae9859a15348e64ae783aa076403c4ae5830a060254cc317062a2a641bc8317062a037c03c4ae18a8e13d2361c1cb0d852b5e3958704959335e403f4abf885a065403f4ab585c6209c3c9813304e12ace96d826e95633ecc25c8fae955f0a74556c23b03e12a761a486e2953301fc2428078883f0ce41054415882a107a54ac4511c351eae0f8928503d91df63be87aa87930f241da4a8d85c609ba545c3f726de2c6253bcd9704dd293614b8bad03dd28668f191f705d5284e2fe85ff09e9274e304860f09e9273e3af871e932b07fc0f7497f97922c6c0928a1e9183174c0e048b9858e05ba459c07b063601f2452c4af114a12ca456c0e509aa065408d48ab88961a446f548a983ae075408a48a58b4613d244ec2e3042122662d38748845708ac111820a9123065427546b391221aca445c56b11070b8c8c3487f8ad60f82422c72b235120e62d185ab07e920a63c98877119d20460258447082a0fca3f6c7ed23451fe62b5916c89e721cc71244f189e6181c27847ef84e21c1c14787530dd11fb633d86e8883f107c15f47c38b0a009a3dfc2e70ada461a3d5cf6309823f123cbc54d07611e1e2ff85848efb12e425d8f668e83156c3a0477988a60fcc3acccbf07ed1d562298e108e830fe41fa4735830a1c2e109807e8e0721cc24a46c38ee220a2360c1fb17091af600687aa818314fc06041bf839e06fa1c1c1cb07051aee1c893408d1f012c9c1468b83f635f2330c38d1991195e5c18d848cab0f045d2462b99860fca1f3c02707cd188e18587968c33073c4564615858a336a2fbc419257d17ce00292408bd70034937418f8d7e063a0afc2d302bd17a62a993848bc718ec9bb458b89d21e422c4c0e722f1159e02593128ac31904584452f8c8218521e8c69f23650ebe34f8b1686d316844224357809a49721a7c34b26990c062aa89fa85f70b5430c42f9871a337a170c54b14990b7e245877885b70b543a042d98b621df2159c557267509e600883bd0741094623f80dc84930c742d6874e836b0e3c31041b189ae1e420d7c58b0bfa16220d6c23703e106ae15081f0831f0c64167874d0c0e1be20c4c2550481057e2a886f88187073c15c89f6817b08a40f0402d84ae0d0458e402783a607541708643017a009c0bc817b02be067c0c4802d0bc217942dd8a7901862a1417f873911a622940ea81d903a6263c3378cdd1501030e0e981d502be067c05e802702f605e417089111b460dec30680c28313074c0ea817902f624441bd860d0df60d5c061d38f0e9900b601382df03a6075406180bd004e05e40eb817b13aa15140ec898f0eea0b8432181891156063c58182fb049a00b42f585930b222a1453b865b0d1e2a02016c8d70c86074c0e481d50bf61ce40168a84831f07540ec81d3131e07240c785fb08e611dc53b865f1501063e0e981d50355062606180bd004e05e40e981d703aa05ec4ea82c103b2263c3ba82e10392063c58181890357164c2c88a850cc229da0c4c1d503a602f4013817b0392030c3ba817903b2263c0eb89d50582063c581854505c2190c0c48a850cba2304540418f85f6093469d4189818602f4013817903a6075c0ea817b13aa0b042a281d9131e1dd4170864303920bfc39c8d3b11aa094c126889515022c0c239865f14ed057e06180bd004e05e40e981d703aa05ec4ea82c10a8a07644c7877505c2190c0e487030b7a0cac0af8a850b260bfc39c88d511ae225469d847308ee093453b8a810cbe2c0a0afc027065602f42de8703018605e40e981d703aa05ec4ea82c103b2263c3ba82e10392057c2c88a770cb619845408b0304a60bec3c3415f85c202f4013817902f600b419585bd0e06030c0e981d703aa27542a2877503921d62016c1d503b2074c4c7847308ee29dc32d8a80804f030c3ba80bd05c2190c0ec81d3039207549ca85450582057c3539369005a05dc2ca89a512524e3c0cf85bd004e00bc23a81ab031222541ad824d11aa1cec581865d0d15009e05e81d303aa0b840af9369005a05dc494938f033e16f40ec89a50b2a1a9c06193950a8a1dd40e4802708e6015644a88bb22b1009e05e802d02ee074c0ea82e102be4da4494938f033e16f40ec89a50b2a1a9c0619395058215143ba8b35004e062432f865516060c1c02a873101de2c6c3f986210d762ce20c4c1d303b226940e48b3f273a11dc0c740c181e2058c2658af70fa9009e0e98b35166607644d285450c26) (ReplayFast.packedGroup 6 0x331aa02c43b0d11500e71292c790e24b1c43b54018d321b2a9ffc009140e43aa9feca0720e54fee2308fc0a7f311847df53f78d3e43b2988c28b2336078c10986510e521b2c366869926214fc600b9386a7df45fc87453ed8ade0f82992c6c904930924363473f8d921b1c39f84eca62731149a981fb107607bc0f182550682489410552c587fa4b1264cc277193146ce2408dc4a0db060c096827080ef489403b4d01a2de202c8eb4135826a34049f6839527124fb43218005072a41b48d9931327a20ff40fd93c51d3141b69f68643000a0e549f780e326e24f440fd93f120da3dd473b83fd26494fc617193f127eb00449f9c01b25c21e2c403916f23ad4fc60048ebd1d96393c1fe8a07034e3b342b793b4a7df03a4812937127971a240d593cb08ba4cf29f6c009000a422c6cc90bb04d6281c85690bd07fa15bc1f093e990b6217c8b7879523ad340609a83951a024e2407280051a8609aa680c13527d2039c0728643000a0e549e881fb1a0239a480f8fe127d7004400d8b069a031a8428b81b5076a468c6b386751a014fa607280091fc63fa49378ff10a2e281c8d18d1f1fe610ec7ac856f05ce069c3c65389800a09ac22993889757006c5d553e788c208f46f58c3ca7b70a240f253bd80364ef29e8c1e303c230cc0f781ed244a095411683412546087a964c6cb0d8a1de61678a3e826b1de409a8005072a09ac31f938b1b312c0e3208b02a4334d3481c489d80321e4a3bcc779026a43949ed90f28ef304d407580e9002e1de41fe93db25524b2485d814d113a07c23bcd0ad228a129e9e581ab27a21a242ee933c84d718fc3bc413584d604d400b8009094e18849f3863d21d643fc1fe92190ade217c1f053e7801218841ca851727b60ed48d186790cea1b842aa908926a6359a253c017094e1a8495490ea826b04d4135c63f04d54b1e4039205904e475a841c1f3080b006c0ae83bd240909ae0048621094e4eea09ac0e7002e00241358135258e1884839863d07fa420c96491d70ade101441252c781ce005c25392a920e504d600b813507fa4b248eb92c7104904d68599371026a3efa954c3fd255129de1738a7684d7039c00483950d42145c31083b523464f6c13586750dc20b8c2aa8d671b0a40da135c0090d4218849ed8517076a468c00b839504d619e433a93530dc215546b353e58012281a135cd1f0cea3e1437482e3003a09aa9edc3fd27b54f8639493e0a4331e5407390ff209e1e4c00d8b911d3e486484853e38c824c6a9f0c2730d954f7e6e4821323354f769b88e4ea7b7005c07592a90a46145c07453d9a7b2038c0739010a7b3418c0728fd6a7af15b439582e923514f562b593d387fa4eca9e8c689279602a40d551978a46347a0dfc775037d29a6171856b247a13dc8d1843b14d249ac8cb4995852e26523aac01709761d529e7ce6101c639d26bec2e31af94f2e1508523279606329e6cfe901c640da9e5c1ef0566055a9e4c0051ad21de29e3c01709764e1204ac09504e14f1600883bd00364ae2135c28f25b904d60d3801d0f161f443c7882510160b8c108880d045e07c4147826b02694f0e55f82bea78315bc59e442d884a10b29dfc5171a3d4ef61de8baa913b08bc44e53bb88a6468a25fc51d08be468a1ddc3bb097e0e829dcc3b924c94ede2ec80aca76b0f8463681829c0b381413853b396ae0e8a093c277024d494e9299240a75b15ac9d653b18ad64ebe3c993ad90ee217c31653ab8ad6494c97f412781fa049c13653a98a3a4e9e22e91a2a74b09cc0c2848f023a056c09b538789764e1a3a0c87725961d0497f5361863a1c821ced36107392d961fe92bc9613347c230851d16c92c0e581857d0aee2c229d1c01d2571205e27b8d1e8fe3205c3f853a18df60b940d781b304e204c459e539f9a3e118411e8c3d249e1fec01e83b2a73b060c0988270a7371f940c15399851e4b9204ac095103d4e5e6c28e4c96070fdc58183f4a7270d041205391a2f238ca9c7c84d230a4dde9bb83a2a6ab0b8c6c293711d823ef400893548eb30d5c3ac538b800a114c3bc93898c2e2e0c6e253878f264e1643b884f16294e0e07e812b09254dee08f8cd8a6ef1d0424a5355834e0074171878f0f12203440588250fc6336c138826f0306086c9aa5371800a347c11e8c3d08c21ed4059535585221574458534d803a1e4a9a0c2e517261e2299dc50b0769331628583c88eb3331422a8758a6432e8c0e15313a1ca03947fc51658ad6459297dc5830e4d4ba625e8494a5b7005c26092caa57f0ff4921529ba09a039c8785285a08e038c7fc51b3a366039c0728fd2a503072c44a527b84ee2aca220c83f10ce1102937d26f01ce038c7f5526fa07203947e852699a5e058a675c1a519d549761728210a4b30b8c9934fdd9fba039407190769fbb408c0738fdca4ab21ec26352438ad647168e29241897237ca91bc21b00c547de13b826ea3b7086c10751b3a092038c7fd51959e46039c77f5189a3123c1c0718ef4a313039c0728ee8a2f717740e1517985c6361240ec7c510393c06780801500263f52780cf01002e3ba277dcefb002a004c8064efb9e6e005c77d515f847a2c328acc27722ed20de41b88d49ecf098434b4e1b823e03a270ac7dd11ad38160c187e71049368e1718ab29b2f09dc5464a77898229da6c2d35303f6)))) (q (q (ReplayFast.packedGroup 6 0x4d413a93f30c333b1ca0890b68a1715ac8e3442d801218841ca856b24ca4904438885907c610ec8d1850b0db219f434883d8820b002413a811f000a22fc7688011002a002483786210d3e06cc1718df90d3209d408f80e9035e186421684b9020a504485a8f1321da483a216d36327523314013926514d23c642168cc28c330024310869f03660b8c34c86190972317c7438105897215ac92091f318a221dc08288271476048c1384c5f85c600249b88a691c9918667608e3b0ad6499405e920f0602040c62f8a3b0a8a1862768c00920de188434c8275023e002400288bf1da23f749b184b9240a4e129b1d41121613f7608f9265276229a41dc801d0f863e2c5848d1f1e3213dc1ff92609da33b449fa8ec11d0e12e49b894189da349947ee8a6907721f0c7464df99bf209d408f8009000a22fc09a94111c2242ba6fcc0090c421a7c13a811f000a22fc09a8ed1002237e2768c1351da23a2c7ee90aea0df41bc31b8011002a4e7413a811f0012001445f863d035e18f40d9813528224d8c171856b2752047c78b8b0924023e229cec275023e04d40048005117e37e66fc8ebea0df18fc8374ed19afa1f9c8c2878f0036506c768506fa7ca18dc8374d7d904a202c6be52e185ce15b48e1506f84ea04d483792e126c63afa900c1c124014d8e09a9411215d4b862b593af0ad64eb43f4882705c641b2837c275026a3f748379146a387006c970878b241646263f1916f273941be2b682e700364b843c5920b0fc645bc9d081829fbb15ac3f94e11a40a4eb26fcca691d15330e0028229017a00f403e4abf957e2b9c15f4c6fa386384258cc4b9270929de1ff92bc906715a49d747f38036482c97084f716311c7625c8b1485830b9496e4275826a00240028a77002a005c008827523123f7411480bd241e3204160871b0e3a038c0c68e63051a00f46fc471d9cee504493742c194ee005c09a82750c6e3f7214acc5f060e0b043f9427594ee005400b80110012330c310869f0d3231bc25c827527d2038c2538ff284eb0b9c2b687bf1c4a47cc13a887110ee1f8c413818104e20cbc14a88330e3a0da48d44c6fa7e250446374cc3826a330c34484a70876114c9b14cc394ee005c09a906f19854fa682094111cfd4f361729186a77300249c5c69f146941d69dc87c2a0e30ffc6e44fef8f2a4eb2703d3e919791f0e25c8e0724810bbe1b9860d06f60bbc3e14a77a7ca0024838907501c61a240c6843b07724e2c31086991fde42f49378a7721713fbe21d84531fdd4f262b590b49fdf3fbc25d93ab216a42c4929c2770f7d3fbe7f98fe91fde15b4929538b826a4e2c31b90b6a71704d431f936399864eac31b90ae998718dc6615075a0e24f9409a800901d240ec81c904101d618dc38d93f10972389470888710876216465e93c9279941c683884a7282239dc9b88e0d1ee941c69f284a720de41c41ca938aa0e300243108699094e29a483a90710ada4d8c977506f8c3604d4004863f283e04d431b8a6920dd507e9b69076a83b12eca0391c38ad210ec8e144a781c6129a962c84f10be4b12a0dc56d05d2481ca09c12f0305503e22a91a2a7fb4ff407280e71fc14ff683d80e320494fc67f780e320794fbe2b693eb85ce4e6e00e81a727361e2a9e8d00101c6413a9e7c7dd11c94f2e00a878e998f068408e4755a03e038c839439d9fe2038c81f4135873a04d43aa8cc6a6ab16ac301c5af0c054d068eb8f7e998f04d4246839d1926331a74bc64107ed350e403821319b5331e004800504d6331c0718d429c1b00646804c958c121804240858507e1324e1ca9388873b04d474b856b22ca0ff442d9183073a50442468643000a0e549e881f71bbe499446784f726e6359c30385ff0aaa10bc2c18c9319290e7609a8e97073a459442a885b10be45848b787951c1a475c6644e97873a4d541ca80050c864f440fb8ddf2822002474b9285279e00441de93cb01c64ff483a93e70ada3dcc00c934125714f2e7ec901f27ce4f2a74bc395000a190c9e881f71bbe50449888e9727e200649f38f94a6ab0e749e6908926234f1c902c795240943b613987be873b43b49aa941107fa047c246856b257e45949f580e910aa216c8b0919f23060e7425a926526224f5e5348e9ca6ab0ff408f848d0ad64afc8b280e910aa216c42f9161233e45bc8c18795073a12d4932931123ae423a876d40f27ae50449aa8e9700224b849e28b7709724fbc87682e90ada2e4a9aad41128264dc408f848d01d20e54002864327a207e4a08941909720b8c9aa917f233606cc0d78213004e336c421880b100e0a3c3c792e103e2005471a823b043d506617180091c9a505e0088b769c9b393476181a7140e47cc2b68ec49a031e2c3c78d00a7af00247f4908927ae42d450390b2a7af0b8c24693d70ada42c48cd821319b6202c40487e7230a45bc0c19207274306949d0541585de009aa08cb832625503ea0783fd09764af2a07c643000a0e54a03940f27a207cc0fd9410a827007400d93711c99504625d80170f4e1184a048e4ca81f501c00b846128123e12a06c63d21691e9e00b87a6a81718f45175409a69a4f1a9ebc4b927ad0c260db830911c9501e00b84bb1c21331e229863f04d6468c3108373070a18143098357048214a436c8684917f114c31f826b2346188445f86050c26) (q (ReplayFast.packedGroup 6 0x18fc38d8fcd097241c44388877100e209c9a69340917f0e4402688be99870b8c1c88dc10c7e1c6c85590a70ada04b425c8cc31c491f4600e878b22de1f4425a81a72509364e026826a825b15b46c9812d24153f3686393ef1f15344e6898fcca5bf0b8c96752cd9f9e4b8472a5285a73620349d2826ea29329a43c98b19229149461179398a407012c13551c3a39a181c0d04cf990ee213c9bb4ab5874633e455a884ea0e3114c24a84930ab613dc768d1a725a11e1e83687869a270b9c2b691c31ca51d661c89244896f01343ac442d8e7a344a1cec39d096e41c42168ed1002e12ec9ea90d8896f10b483884b7001243745bbc6390fe735148704741800a1fca1ced203085a2ddc8389201096e1904002839d0e82116ca088f9300323a52901c42d20e2421a3a0c4bb002e12dc32080050f261d02900d04501c63fda8e9c1fb017941c625b863d096e00246a290711da210b4896856b258e4bfa838ced10976005c25b864120e24bba8e3d1851af93b465bb842d1da246a683480e3202d43e683280e3202543b61fe90a49da3002450384b696ef12dc31e842d1da22ddc00890a921cf37c49898eb896ef3b4425b842d16ee12e460a913c96ef10b476890a928222ddc75c5071800a4e3a768c4b7001235126fcc699227d361e403916f239d03ee0e681cf01f5348e0f181e503f2087a61bc29d047207c2436c56910d92dfe2b483fd1b9121b65bf92de896f10b425b886d20d6038c80c84bb21c642ac6be9411109a09e475d486d896e10b487190ab05c636149fa8eba8fe318fc38d4787802a1e4a25bc42d000a21b417484b71fee038c82290870f0e12e486f919b2822084c6fc47878ada38948f98871034a069c42c8f93047a02cc21d845b197a436225bc42d05d206cc436856d091a3b448388d7d0fce46140c08495030a12d418384b701c6361c80b44b7872a03a48ef828b2822047473983d3239a0ef461b86070f0d0c1e2b69185092a12dc90387e703060604a0d81a7035204c49e58d231086091418382330fe20642838c56d085a35f48c284950972504475b8b7d27ea038c8334ed1885a21b48388ed101c63f9a6c3c56d085a002494f86992026188431f900f22ca0ff442d8d870a153b4624680e9085a0024854919b253e1a6410990a50c423b4409e5071885a429c7eec4b928053b4631f880b2142459c8b24df9827a4cac74a4d87896a2e4e8b788c504de4f84382486d8ada10b4002801709764bfc438886d22c22e4c1d14cc58cee07c2661c87110ee1f8ca09879297270fe440387e305d246a48c58181041e2e4c3948185042601fc79e8c6f8c6e19a25cac56d225d10b6246842c96db08a48cd4ac9897231ba407c80f04391fce5b6842104522b24907475584c6037a216c755023e001400488bf020610b48448755023e001400488bf026a040c2168df90c6e18841ca8ecd1f2a069c8758005001222fc50393a927ee06cc0d781c10ada3b42216c75507b6040c2b592650fe63f7408f80e921ce005421680051b0e3a047869091198a0f1c11493a9278510b61ca875507b6040c2b592650fe63f7476690e7002a4eb43f48b9524860fe42168e9f19863ca2216c637282210b25cad071034e060c17490ed21fe2e5487d50ed8012281c94f90fca1cf4eb40049075269a41c49b8908f253e4242838c0091f3641be94f8f9c8fe715ac00887f29fbb047c08181350012423487b9371140e4ea47cc90f9036606bc0e092029da30ba459e4ecd88c2347c61e823d273e0ecc2a488ab07b133261178b90993712241ec4c599a8e038c6b6475582063164a0384530eaa411c84484a721d51d563aa940698b3040c6648103072a31649c4928498b3040c64d8c5901c6129c8004c59a82218dc0048e6f002241d462c871b27a1326e0818c9a9bf300146dc826b21cd326e09a8c9b280e10ec22993ab21cd324e00e878e84eb005c9de4103992609d408190ba99274dc4649801704ea040ca088ecb1f8e367e9448d7c99b304144124c93992609d408190bb28224fd47654c9384ea040c9fe43c98a1a0f2260ac009281504b60968ce0972f3b149cf8fc0972b00249a84847908e4a0a584d1d323150e7625d801707e60fdc1fc855b07392aee39e86ca84eb09d408180051926367c135439d982a4bfa13ac275020642cc1ce8275023e040c0748135218249942b582e327ea3a3c55d90c520ea490c00a83f919863c6a55dc28b2336483c10990711e350e761ce82750206501c859875588764eaa1cec103073a09d613a810314d250449fa8ec28c33160c0134275a622040c5348754820709d408f8cd902050a565ca92fe8217207407e410384ea047c0048005117e040a082c01124a1040e13a8105161200540088619277237e48568275020a047c0748b09002a186400893b91bf20b8c76681b3035e3a2466290bd0ade3c54114920f172e041c081810b15fe2aec51d829518a13b36145920f1e2937e608f8df901d139360d381829bf30014a088ecd1c6e3af42b78229241e35f40839167259a01fa30ccb090022041409a861898bf209c8364c1f8f1e35f2584cc5f277206bc0d982e3020a09d408f800927e637e474490bd215a15bc9b693a9161248047c34b09823e2c2468f8f150dba0ffc60f92c3025a4ed26fcc27527e604146be94110f1e00749ee4c5f820a) (ReplayFast.packedGroup 6 0x6549f0cdd702dd4f760e881cb11d62bcc9e8c1010015478e0e881cb033636040d080eb021a043c4d885b5134626b44da93c923c626929e4c6af0bde0d8c1ae87010e6e234441582e304f934660e781d10396261468c93c3863601c49de8609034134660e881cb039e26140e489f1272227e410389f3068209641208d1904160c5c94653bd80e22ec29a2c19b268a0462942c07325094e8606693a0a7730d0c2e98d610385380e1ee8e02a74b0104162938ea7430d0c6b091eca73b0e5c9a047df83da0a8a133c48b04cd03ee3ef87c501f5375e09f800a9abb04fc5a94d5796920b1c0ce86070b5205bc09f84ac9a9b35346e68d570982382a6a6cd5d1a9a12f46eb4d5d897212ec6ae53998ab24d2a9c7c31b041609749c7533f84ba4cfa9cbc5af09dd4e4618891e2a71f097c0205389863601ac0cd4d17839e072c68b89f4a47f0b1c91f537780261e1220fc2c3083d042e25e827702164a0a93ac23524e9494e25e9252a6df08ec6d25363822a04642d781a0a47f153491f5341a68215ac2b69112a683446c2b7910ca64342bc84b84071e254c4e98990bd0ade42b2989c56d27912a2e41c8a8aa62316941f28586a5db4b8484c909b097a3f92970d2e125da3faa970c4c1097642e296ec52b0a5215241d952cd815645ee8bd80aea50b16cc0d05279821a2bca472c81b11c9099e13380dca3731a7425851898682096c105514988ba49e207ec15d001e03f2816c50d02e605422d6c6670cc60c742d6874ca0571a7426b84ae9517151c54549cf8c7a273a7e6c5a30a8e173415f4b9385ce2e4a64acc950f213f0618f8af29d9b49fc3644ec587fe0f826e0c4870cc51bc6378855902aa054c1a182a499c34dbc8f283f699b3156416a86f6992b484c1c384b098771e441d4854718752eae20d83a8812746e40494b978516078a45fc47b192903062cd80c087071dc41c144a197061282408c39127c51e5e0078baa8c8f012c323468b86fe1a2a330c661242515d607285748c471dcc31145f78c7617da25bc63f1021009600b8024860f155c3cb412d809a339204ac4b7117e29a45cb812d00220b8c1ca838f073a002c5be8c2d272e069c04a8ec3002e4bbc50383071d8902560fd935303de08bc1478094972f12dc1c7812d073a22fc0058011002a047c24683950eb2012c8bc8e27034e114c9dd83b31b8a13dc2a48601090e338429491b11c7d2df6414804e917f04b45be81a7117e2e5c85982e3096e0e3c00b92ef140e0c1c85a4b7d896e2e5c1ce8b7d185a3e149d68795104e4d02616c38f22b52e5e5be84b7071e0e7490f4b7d896e04b400a8b7d1c223c4a5bec12d002a12dc1c7839d0016013476c81a7277613dc6708f1d140e3c6a55ac0cd0092347c23080ad22ba17645af44b7825a004425b8b7d156a45e475848bf85c615ac45f4b7d896e04b48508ab58ad64bbc9639167092a0e6c43f48bfa76a0e6c8f944b7825a004400a84b71f9a012c9c844b7896e42a438fc3911b8112de1c8839d248a3e0c85581a705c615b40c181338fce4bba096c4b70e3e04cc534812c90534f9c9278ecd025f09946ef412d871e04b431e8a2f025e20a40998fbf003a4522414c133105220369f392771bbd1ede34d88be825b04bc09687b71f7d04b6099812f0106203409684f727f2468a097c38f140e04ba558c69f117f0e3c51a4829872a3b32097c12f269a4fbc9c293c715624082097c1b3091a06bc08f88291f8204bc9d481c0905304cc0d9848d035e047c25f8c37038604bc406c395172e4fec00f83b31b8a121c9f3412f8ada0b9c0968b3d025e04c496e47b7a7de452a099c13321660e3c3db93ef140e42d23e8c5ff0b051ede3db869f0df60e3ca068620861f0c3c17547b7a16a3e1440b812c8e3f04cc38f84b722591c7e09987b70fa200743c5916f27de12dc08f848d225e1a7c171939b04e2156c147863d0ebe1c9c38f86e90dc60c4c2a582eb0a4e08ec2ea86848fd31cf438f47d182661edc25b8fad05c608f461e9353051e3ac466c82708f6f12dc850813385c615ac09988290f1246243c541338ad61edc0c187e3104221c41388133119d1ede0978c2c896f22fc40687b7096e4d341c893c7270a12e43e88641145e2ac481547d1a7de2ac481744b7872a12341ce811f096e1f441c8863f145e504496647d1873a0e54246811f096e3f2c25c863f0fd112de1c884b7009a1154a0786410c760ecc2a48c950a5217f42e6915b08720fc23dbc80d07222ad4041801d27de450432082e30f6e28bc3e88b7c9a2719045174ab5901a0e743ac8fb4901b22fc406863f1a2618fc55a934d278e4e1425c93ef07220b8c3e88d4520592ad631f8ab51a270e4438d4ab5873a1d641c887e9097234e46a293131a251fa61719385156a1fa4413879307f241b42ad845307dd3f361c8839d0015330e22983b295630b8c3e8480d8c7e330c9428391091a0b8c3db84bb09722ac43e88fcc8f6f1e2c8b782e304e20a3c3c488070f2621dc45f92cb092a124c1fc855b026248b41f7880d087607c411787b70412017476f5285917e007400d8d352626392a838c4bb0f4d3f3638d9014998718fc45f8c37023e013411e845b264202ca558c71b156122fe45f8cc31b263e349a682e310ee41c425d87d11fe1364e1ab8d92998742a445fccc30722370408f848d117e))) (q (ReplayFast.packedGroup 6 0x50c8f640478136073c0e681cb13aa0d0c06891ed013603440e681cf039627541a181d1130623e40a4800b008e275c12f8067114d011e0e781cd0136072c4ea80d103a2260c023848900d2099c06e825913b2081c4ee8d090bbe0b22034c1cd039e074404d8983008e00f447c81cb13aa0524068800b06860a3c034804b038a27842e985dd13d2278c1ee80d525ca36ba06ac22f03da3652023c1cf039a026c47c81cb13aa0524068814f001607444c1804704c600b44ec820713ba342430085d30bba03744f489e3076201a402589e107ba3782068c1cd039e026c0e889830396275447c80971ac218540e681cf0136072c4ea834303a2260c04e82f28137035404d80d1068605240e185fd03420c5c18d837707e1034606a809b068607242f782c3062e082c08680d1038a17f40d0410d821a026c18b81cf03a24e441a181c90586082c397938f0e0117be324928d021a03542fa88870c92043404d81cf03a20c442f788e70e02028c00545ef8c92043404d81cf013a025c2f748878c92043406a809b0686073c0e8888706f20c449c98701114f037430081c4910f043406a85f48e5f095c02045f5a6c6066a2f7c5ef0bea002a380c989130e081c4c54649821a026c1a181c90c2a4e3a086c09b01aa0d0c1638143038617f40ce81a1021a0c6c1f842f3854607ec3ef4255813a1f7a06ac09b01aa050c1a181c3013603540a182c7068607242ff85dd117204340c991ed0416457412a81e481ab026c1a181cf03a20354066804911ce0104005814903861774453915c81ab026c1a181c905e601c403280d500e61924105831f038a174c2ee88792742073c30e8903121623f448689050cd2192c1ee8dfa8c93026c179939100ca01c406a8343039e47b40a48297272617bc9d085f591fa081c47f45ef9202002a179c09b0686073c0e481d1274a01044c382c5005a2624103898b05e634fc0e2826505931774341419586822e12080c3971b99026e0e881cb032a026c16485ef020217d406680ab133e08bc12a831b124d17d604d82c90bde040416381cb0336067418d8607124a4f82080c101021a17d401c81e28bdf0b2404d8195039e07440e588fb130a27c403880d10636066c6c081a101d628142d785b50c2a002c5008a0b05e6041c4fc93c913e90b2604d8195039e07440e5821305920c5c2f788fb130a03348ba819a8bdf0c5c0869279033616cc68642c9813606540e781d103960b240668985015617d4163813f0202229c5a942c981360b24324819d020217bc2fac1d1039617d2324c2c90c92065c2f7872e8c93181c16482c7013607440e5816f027e17bc2fac8eb001517be109803903b90d76497800a8593026c0ca81cf03a2072c4c289f501a24e444fc820713e60d0405082c90bde16bc2d98a0106ba27f22f7c09b032a07440e581cf130a03449c889f9040e27cc1a080a105920ddc47d8213033a46041f8d28d05450d760e581cf063e282c35788fb0bea17bc32588b711962344469888710f6218c1ae819d001603ac263839d09950d761fc81cb039e0c7c50589ff0bf217bc2f381970b520fc450283dd0e02354c2b884bb08110b260e581cf13fe07444c281c9250a36040d0820b13fa0fc450285af0b6a0b241ee86cd1a2e37f204dc195039e07240e881cb000a012404d835d130a034404c89f3040e27e4188841f26890d7604d8213032a01241ae80390c9238240cd464981360d7401c821327850d7604d8213032a01240e881cb0e5e0c4418b89a5040e26841ae89a90b6606740b288a703b90d760e581d1032a026c024872f0622269410389a1014e26ac18f89b5062e0134325835d169206744d785af0b5226b46ab89b1091e0f746fb435d839607444d1836306ba03ac087864913591cbe1b1835d03a2072c0cd81a101d6043408785b30b6a268c4d689a9136a192c324c6af116e0f9e39788d08137065402481cf03a2072c04d8985133e0c6c8f1409b832a013402481cf0392072c068809b07ce0c6c26493891b02068430a85b505e6082c1a287230c9227fc4fe8a05141627e43808e028c9300e408681e287cf073c0e589f1007207820cacd19032a0f9c01c93c30c91269e242928506f20372324cd1907ce00e40ca82c70396192403280d505e6269c57c836d15e6181c0b7813f1252081c492800a925324a40054af9858e0724704820a934f0f9c32480d500ca3464493831707ce346401c819503b9249e16381c903962bcc1058607068205bc4938dd68c93066c0ce83790c1203721f3cd19058e07440e58649134e2d240cd819d135e0de4188831f062e16bc2d489a5136a268c4d68d5713621abc24787011c260f9c70549a78c9207440e58195133e3464163810d021e077401689a1040e269418882f30342269c2d989a88c9307440e588eb1a3219244d4806d27a207440e58649135201b42d98195133e23ac68c82c715f2269410389a1005a3574005464983a2072c32493911349269e0e881cb135a0fe401f81fd134e0e9c1cb8d8a8c9306541fc807d000a07440e5899f1a32081c4d0802d0c924f0e08681dc8c93072c0e8899f040e268401682c716921924704c31703b919260e581d1135e0fe44cf81c923122bcc4d985af0b5216d432489ad095a26c4335848f1c11065668c82c703a2072c18d93c311d6478c03593dd0c0e) (q (ReplayFast.packedGroup 6 0x184c0ea860d03ae260e08e84eb01ca22a2493c69f0dc924060428d33273635ba05dc013017500d647d80348f3b0e746da4085810a20f205dc78b0fca462a042c08503b207543ce88b90176012c3fb8da700df07640ea8ae700de01ea05dc0bb010a36aa05dc0850176369c3ce8db5073a48344808dbe81770214688879d1b6a181430685851172156c08f81d903a607540eb89271b560d5c05d8d3119de006400680b70f261e2443b87ad00be061c6a38c59022e054c25a9156924f1904109821b1b7210640f292130cd209cc25a87290e7a21d46de479d810a1e746d5463586f60dcc2bf87b4810b02143ce80e703a6075c31a8151054237c231ac08501ce0e040e9837303ae18d40a9490d84e64a1a485c1d503ae136408b490588320ea231ad22b02a11866177871f1171021604282ef22fe1864485839d010a18d46e346198c320e440428d1305dd1866482828f0c3124160e981d702a1186630c890b03a6075c9368de30c0a18342c1856b19aa009a30cc085071e0bbc2548d130c3118d648282ee810b242c0ea81d7010a038c08b88a9096a09cc0e981d702a2054c14784f724450216485838106f60a340428d51121a0e040ec838503ae0e746a780bb03c618d4102490da41a18d64808d6281e7006490540858c1a184c277890b03a60dec1b981d7121a09dc6f6808501de03e4500817505d628da042c2770c1a184c27781d506f60dcc0eb863513ca03cc04289258ab61ed2042c1d503a629ec0ec89990c0a183456d84950b0621dc1ab8793010a34e231ac37b07020a34306861309de18140ec81d303aa0e140eb84bb01ea37644c189d524261e440f18635124a27a42c183e506ae278c0458d38924b075c0ea81d313aa0dec0bd8a19272924361bd8381051a183430984ef03b2074c0ea81d7121a12ec25e8dd91bda02ec67e800f124a276c4c98a710042484c493817b1565249e30281d50c1a2aa42c183e525f2482a492c60503b2074c0ea860d03ae03c40c389f51a4205dc3fb8583145524360e981d5154a2c840bb8175230d242e6f48d991202383a482d2110c8222e2177c60505dd1866302860d0c31240e50388a69203074c0eb84a70a46054a47fc51724cd23f6453863d262a22e247dc7a50f0923e63518a3491cf07640ea800500f522e6302860d0b0620f2453c6050c1a161c474481b803a35a232cc69f139d021e1ca837b0c2e18341b9806f0862021c1f287b4810f021c1bd838500de08b432c860d0c2e0e54218821307f20e040ec81d306e6206c002839d07ee02b4453857f19f634dc90d8d1a914f156c302860d0b0a039407388a71172339c69e8d2b265604f245cc887243633fc67693eb19dd221e6888d0b05c64e6a40dc60d0c2e0e54037843107220dec1b9800b07d61ed2178c0152571021e043806f06f60e1411686590c1a185c1ca84310c2607640eb8043079e0bc41ce921510350bc61c8837b06e6002c1f5802726a20bc2043c06f0c1a185c1ca843107f2221c309860d072a13d445c8b830426074c30b837311ce23ac1dc839f257221243d683cf06ae06246ce84c11a1e34b40308085010e2c4a475c1d903ae010a473cb8307020dec1c2837316e922e600b80151a09221e5c18887073a03946cc488783b2075c45486b983b60102254c37b06e60baa037c8b900de0e5411492a3110e1ae425488e691d348c401348e780160e746cc48e18c26075430681d71152045c14584ea917301bc11488b9072a4a8c309861717061ae41ec8cc300160e746f448b980de0e5411492a3110e1ae4254c00b09521882453c011002e33a2443c37b06e60fa4320941490d7156c16b80268fc31814306883d0fc218143068582907b0dec1b987b49037040c6da44a986f60dcc25487b585d6009a316d18522ce18b2397c70124e64c3c15f470189be139415f46ff85a619b612e82048c930be41808aff03c518d61e282048c6716ac27746158c120f5a2fcc2f90ded17be2a8927e8bd306b40f883470415179e1ff93b28887154c0ab43f18dee28fc2a884ae86bf15342a984ae84c7098c070435583b61b2a179c37106de121c37b86f905934a7c34b427d8096161a12fc34302aa070212cc3190e990956157826904f903562e186ff01a31d6c46c8736815316bc18d806b06be2bca051c3a909d9026e087883c80d301a45ca912680d315ac2b79136808f011c16380d10686050c151804701a2050c1a18069058e026c01c82548137011c0688143058e07440e6809b068601a406a80a3001617a44cc825916a61f7c07280a90f6a070c8d1899b0ba626742478de684b3011c0688143068601a405181e722f5028e06880690106026c2fc836706aa179c0e681d10146029404b8991132e04362218233103621aa06ac8e9007202740f640d18396073404d804714ea07444c7803914da18cc54080d114f2043406a8a870daa18d454140d1839a072c488863501a1043603480830bf20d542f391af11c221a422140d58c6a4e645414069808e01a406a8343028617740e340d580d2011c04d81cd03a2072c4c7891114ea00e453686330c6a2a04068ca830ab219b45d34069808e026c0e681d10396034406a803b076601a206ac98f029e266a068c4f7234601a6034804703a2026c0e581cd131e00e4068828f25ca36a2068c22f03da363a034c0470686) (ReplayFast.packedGroup 6 0x10c41a880c107362404090c2e31b4d0306060848d1171030668a85f30242009c16b805b0842123410481d903a607541bd860d03ae4e3431a8a05136229fc5b3847704a6032c3dd91ab0e5a03ac1b48b6b0ea21a9c6d38e0523e60a44060472d83aa074c53f81d7140a184c3068d4f09da03c45b0463586a234cc0d382088be70d44090849f9a66009c16b820903b2074c4808381834e00a44d8435186ae371a090c39106a2048469985f322b5048610481d903a60dec1b9812119e200a46d382eb034e0b8c4d2435180b60f941c083511a650e0602d83e50412007490584f72346371a02dc05b11fa262c1bd8373124a016c6d3838107370034099438180b60e041718900870305fc47e4303841200743c587e5073508561c988f880b7016c47e406f9706343a02dc05b0c6a085400b8811042a00541c0837b070a0dcc181806f11c10856104837b06e623f410a849f003a1e243f1872d05d6009c2ad8e4d0126061c40888e105c61e72408c2091a8e02546ac472d9022016a252c55b1079127e02d88fd0412127c02686351a6e0254698449f91fa016c32083f308a623f40bf8d34842b23f424f8215010a20f42ad8886893f265c47e439b834e05f4435809285db006c00e8ce6842b05fc68141c98ade4e6a0bfc04d1b6504c61748ddc812700740d3817e80df0e7468d405d81261e2202dc61307020dec306837305da260c177849f00b60a3427a806f026207540eb82e300ba357c0c38ab713ba03d454f405d85c6075402e8d65030e130455b413183aa37646a7827705c6061c54f406f914e262c45389830c26183402d84f506f60e04146849f05de0dcc1768131042a013403781c91a4104c60ec81d51a0a359404082e5042604c210ac8a706f60dcc17680270ab6005c4cb8085110e340a0e4c9911a4904ce67881219706363202dc49f02660bbc1c9837b06e60bb4453805b06063494172802707360844117898925dd016e4538209093e04cc306837b13061d341b982ed004e156c0908dd91bba0b8c02d8ad71baa18ec454866904e6084c96f4121914e08241bd837305da009c2ad801502420b8c9cd87591a71048645382ef06f60dcc17680150412009c2ad82e3273601743ac8d3c80bb005410480270ab6075c4c2813100b64e6c3b9872d042a1c1c0e487e7279606040c1812100ba28ca0e4c2090392202c4128211098a0cd41488e18893f0dec1b982ed004e156c1048da71b86229c4c382e9002a4e6c69883571b5504ce4c1837b06e60bb4013838111ce0bbc07284a5093e0a344c981331b7a370c6888d4709820ba440d8c3e82670b8c0998d65235a04c2099c0270ab608240e981d705c625fc13b8d210266462a4c9c37b07020bbc072828d06e60bb401384a50412074c0eb8da71bb2353c171827712fd264617284c104ee2f1a4c1c98305dd1e763ce8da6931f49ac262498b860634524c4c55b041207640e987e71c9a498c681439b8412009c2ad880b0fce39349228d0282630824013855b03ae04f4421880b10121f9c8b7818320da048c098878f146628e41cd8499146d261e4538da7132e344202dc8c711921f9c3ca88270302083c836805b0f1d261638288c711921f9c62f93ca9307229c485c69d072617b240dc1d903aa271402b8ab68607012c9454209810a0c0c6b9863f010a0c0c6b98391041235ec38d80851afd1fde0038ae686070f6c47e4209810a08246858303009623f2181c08503b2075403787f71add0826042881b1ae60c0c028820904e607640ea837b0c2e18341b981d71ada0bac45c82e325be0394485826f022e35bc2188825096a0ffc4e1884d00a60e8a40dc085103618c4695481b9306082413980851ada368c04280191035260e042898a86070824353830284131a9c042861303a60754306838506e608244c789891a56260c4c88d0b130a13d44c38057016e29ec5c5808904822a6a4c3c0850c2618346a084f5130d26461048983132202144cb8d6e932302146b78d7307fe0ff4685920f1aed260e042898f04121a9c30986170c1a260c4c88d4109ea264c217920f0861264610486a71309260e10486a70c26075430681d71306263c04282091ade350400b83a3109e26446858997809601ba4c8c0851a82263c35386130c1a082427a89871ade005c4c48d2b016e206c3c94989931e021410486a70c26185c306898900a226146a084f51322264c21883571ae1264e0ea81d717c62b340778a48932302141048d6f13120fe41ff84071ae635dc026863b1b59263e04282091ade07540eb84b5098204746a04989810a08246b78d0b009201ba254c08715cd082604282091322342a104c085131e08246a08013095212d40ec81d503ae45dc0c387c91326276c3c58021131126460ea81d90fed12a64c88085041235040e981d71ada09dc254899701e227d40ba8a1e932f075454f808505c635b24c8c98f0952074c59081d5154a05d45e3498f810a08246a082771ad926361dc8790930f07640ea81d7137e2664077898c8fef1fdc47e4209810a07541bd837303ae047445484b509b200146ba8d6d03ca084c4c38209124a1252104c08503b2074c4388877100e1e4c4c78d2b015608bc1718208931f021444e881b9716206a4c3c08503ae075408e84d9130e342c4c5c00d13132e2c6b4498783b207543fb88b8930b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16cc3b9921715ee22dc39b86430dfa31a40ec85df0bae312c59f8c5b130a123c21c8395098522f64c384810b660c4418f8c67062e2f340eb85570aaa153c51e8c6518a603d43cf814a916b161462e479f942a22d406245ed86220d4462d8441130e0c7c633877306362e6418b8bcd06ee0bdc2db85ff0ba2174c2e78c69167e312c0e583370bda314c2cc879f18ca20dc5bc82b704961b0c4fb846f142a272414088cd007603d451e48378602500437b479f88820c4418f8c670ee60c6c5cc8317179a0bdc15d89cb117622f444a8d3b08de092c4e48b79007a23322f6c31f062e0c6c29c897f0f3e260a29cc9890b6612042a781d7074a0c444a98377130610bc29c86b70bd915c62c98737106e15c24c4c31b063e491a29cc4f509d614e437a4987890216cc188831f18ce0c5c5e683770d4e1aac3578c6518a6154437a83a512fe075c27a84eb0a730424289c6a10a2612ca014c311062e0bdc18d8b9918860c7c633801f0052272401e81dc8053192c12680288a6705ac10e4473803e00fc01d8b791392092c239802888830c6c1888b99063e319c1bb82f70a6217c429985350a72314c61c8a3d021e05cc0b7803f0076007c5bc89c904961104621864b0053016401444418a66314c29c8a3d021e16bc29a8c390a6213dc4a98441090213b427a81d70d3a039c00584b300da15e4506412d86221bf4634831b1732164c3b9855b06ee04b2220c5330a6a314c1d28c38825b177c59f81cb0bb6312c2eb8c5b0bfe16dc3b386f718ca14dc4c28aed07b604b44d389c9011611bc22049858396014403989c9049a022c237923a930716cc24081d7074a10bc21c8579032613b24bfc5b30902075c1d284f509d6064c2bc843092ab11e417a49258df2081412e919a92070c3419d81d4920345bc8c188c504de125435787048ff711843fd8d1e91fb37ac0f848eb83da07bc0f181e111d30d0403b48e783ae14449d348e18efe178c10489048acf46441db8566917318fc454c41b0521229e23f82628e0f1c1c1088753045e2b0a32ac593039e03d43578654910f1554435c47b03ad20f639393129037175c33e48119d2a203e1de90ca8fef414c1de8e728fc340148088fd7012a3fda3ebc86311a51ed62ea85d70d091e762a784ae8e5f127c3c8444b8896075a015c48f1ba200aa12fc25f03891cb61a7834b0a36070a380c2610d011ae607a81628d1f16f43ad466185d20b8c79546558b72123c29992551119191e1bc837f051918d616691ca8c63039426c80268c57468c9b985cf03ad17d60028165022a01ac18d85f48c33001c8da4617809a012c771406f82a605642a9806e83ff038c0b2815283fb07f40ff81d48b6b16d47e046138d3e18f470f460d8baa0ea423c84a48c0b12bc59584b28be71a7426b802685970ddc16593628bd3151c2924027804e12ba26ec47b090e46c2254c9550c41009e0138c9480ef009c03b4195804e0652252c0271875127e013870088ef009c8c44421804e1cba20fc027151510560138ce0876f009c7e643ab804e107a1cdc0270bd10e2e0138d22870f009c5814385804e10521bec027240509ae013826a8457009c115437b804e13721bac027197d0dce013868e86d3009c700421f804e087a1abc0271c2d0d4601383868607009c33042f1804e0eaa177c027173d0bb60138b50857f009c32a4291804e18aa129c027076d0886013838a8417009c1be4209804e0dd20ecc02723c9075e01382be83ab009c10541d389724eca099c419242504c62b4925e825b0134694412180ea4de2060c22104ca0782043c04d0bed02160a9806f858e05ca02dc3c5161d009e02d8df106f60dcc3da8027071a1814306806f010a161c98d8582810b021c30280850c26016c2bf85292775021e037837300b6009c1c686050c2e0e14177876d08a619f48d1869709464db2037c63f0c0a18343eb405b804e0e3430c86a10c4218fc013838d120500a640780ca804f0824014805b024210840608357004e0fe49e2806f077223ac6718ce7002a0c0c5c3802901820d5c03783b911d6021c104802700b60fe49e280290242108406081d503ae338c00a92cb096a045c67780e5020501be0378209004e016c1fc93c50052048421080c106ae338c04382f080df00a40608357041201bc00e8b831a5901be014805b0242108401383f9257200540374121804e00a4306861700b610e402584a88183016c104802707f203045c18d9081834f1467a408785da0822014c60d0c2e016c21880270fc2021c3fb842f146a229a013c4a511fa04b468a80271a66012401480c10c823392060c8e90053009c699812d1a2a012402d81d903a648ca013c0290182373c041802704120074014805b07f245b46e54029824200a46994121825a345447e81211a9e003c3238cf0824323f40608dcf01ca1d62014c05b07f208240d381311a9e00a46e58121276904c60078132805304b468a805b0842375404180c11b9e08240ec81d303aa0dec30681d701ca045c26d8dd90ea204c46788029093e26d42bf872b1bb904c60608dcf03ae0394454812d1a2a012c57381d90d7104b61cd812c804f240416b81310afe009a096c2530182373c306861700b6014421884390c7615fc01382d7025a2402129c60d0c2e016c0288431026218c448040c18c1a185c02d80c100a2) (ReplayFast.packedGroup 6 0x2f3417b836d0b3214cc51e83dd01d6032c01188b711aa22542db80c702ce15340e180d198b6171459f40c78b6e0ddc1b680d103ae020c23c80c91896007c2e085c9239a316c0a28b3e80470bdc188831f18ce07440148c3908ea0c6c5cc809b00b2310c2d98317179a1abc2998a3d07ba03ac06380cb0b32014c028824d0ee60db43218281029609fc1578c650ab211cc39b88d5112a0344041827101922094011878e88e716cc23a81d10df6131c4208af709960e541388439104a11cc3c780230191131e2d985b70ae2075c23c8c4a818f16643b9882d105621f444a88d1018e131a299c6af057200bc07a816315fa1f521eec31106362e6404d8059188616cc028819c82d711e43e7409b862200a461c847506362e6412681d1063e319c3b98317179a0bdc04d87bb0f821e6c90b85330aca05ac62985990d5e22dc44787370c9616dc37d8c430b6615c4625847903ae0f7451e85590c5231921eec0f507b915c62db85c10b92171c2dd8c5b167e31a462e872d0b0915961bb82f70a6214d42a18c5b147a05bc5a4814518422cfc157832f06d515060928160818b07a42a98551147a319435580c482d716bc299809b0f7a34bc3dd816b0f360c440148c3908ea0c6c5cc824d03a20c7c6338773062e2f3417b836d033a159444785b7043a192c621806d0a8215c40eb85b7070a11e462585c10b7617c662d8b0b18b915962d78533033a026c3de88511a5e1ee48d28311005230e423a831f18ce0c5c5e6837706da17842c9859d18ba310c03685410ae217b42b2848d093213f462d45ed803e00bc0b98a3c8ae317fc2a98547147a316c0178161024a047c0e18b3e8acb16bc2768395077d15064a982af05720aec6108a3d18ca375c16d45398b3a310a1eec47507b914ce04d8311005230e423a831b1732093418f8c67062e2f3417b80eb032e032c629810f147a150c1eec2b90c99032e3dd8af7242e1e6c23a81d10ee614ec2cc86af098e223c063c737091a16dc37d85651169026e1888029187211d418d8b99049a0c7c63380cb005e28f40638193021e14e4629809b1885031e1888317179a0c7c633853318ca0aec0148c390a8211d418d8b99049a032c0178a3d003e031c041837705ee0db40b985ff0aa6314c2cc83dd187211d404580890d86312c5dc853d8cf631a229cc5b306220c5c5e6831f18ce14cc63286ab005230e42a0847506362e6412680cb005e28f406381d10ee60db40758193021e314c366859908e614e42db884115ee0ef426545398106075c0e28167167e069c7844473810611ca299c311005230e423a831b17320934065802f147a007c063808303a20c7c6338773062e2f341b685590ef603ac0c98197021e314c29d85990d5e026c62180d1112a210446a8af7116e132c3218395087211ce3008479038a312c0458b3e81a316dc0eb81c508f22cfc2e48c4a81370fe432583970cd60e9c798402986360c445cc831f18ce0bdc1b6809b1886192c06885f10052180423d84891896272412680590a661eec06384418106022c1eec1c5167d0bd61bb888480530c44068844118b6026c2f880290a620c7c633831b1732310c325866b06f210042ea85cd0bae312c62e8c690e460f7437e914710f203847a8805913910346188831f18ce0c6c5cc809b1886192c18b8bcd05ee034417a8c4b08f614e40eb84010b5e007c2398c53147a22dc15c80f524d2234229cc2f70aae15542a78a3d18ca314c15c80f50d561e7c140440186220c7c633831b1732310c325866b062e2f341bb837903ae06640cb85af01c205cc62989c9147a016407a8ef685eb0344188831f18ce0c6c5cc809b1886192c2ce8773062e2f341bb82f708d200a417a8401116e1cec4448c530d4e31942a786f88a6f043c51e440188d2234c46a879b112a17042e485c70b76316c59f8c6918ba15242d481d71a7e122404189c9049a016406342f586220ddc1bc81d1039e272451e848901c2155c0c9817281a30c4418f809b18860c6c33580d10bfe0c4418f8c6706362e6404d8c430c96167418b8bcd06ee0bdc39d88890d4e1be4632424b8bfe18042fe81d905ea31a4096c6fd18b903462db8c670b3a1dcc90b80d118ba174c2e78b3f1896072c234884081a3319c3b9859d11aa034463488cb10ba485c2db8b990c96156c39186fd1c3a21042348c4b0bba100459f40d18bfe16dc30085fd03b2177c6258b3f08d24a0204dc311063e319c3b9831b17320c5c5e6837705ee16cc2408987117a16dc2ff85ed18ba164c04d853918a603444bf87d5025a316c247824b0dfa31a40ec85df18962cfc0e58841106e11bc5bc89c9056e233400f803b0d7228f2125c593090216cc39b857111a2234c1ed887b1026131c26180eb072a0674217805100e6190c4e4824d043904b604d853906220c7c63388bd0bda31742c985ff130e1dcc18d8b99062e2f341bb82f70bb2175c59f8c6903960cdc37e88370e6e2de409688d681a30c4418f8c67117a17b462e85930b6e261c17b844118b617642eb8b3f18d20cdc37e80d0825b0adc1258d3a813722f42d9831106ee3194096853d0a6e15146298c5b147a0e9404d8515021e2d32096c31118ca0c4418f8c67117a17b462e8593130e0bdc37588d1025a1cea375c311062e2f3415d81e90dd504b639b8643025925fe2c985ff0b6e)) (q (ReplayFast.packedGroup 6 0x16643578d5511a1014e15c86b8805312d44c64023863e0c5c18d8311179a319c5cc80291872008c4e4805318a6015402c86430c96310c2d984850f2210e202cc311062e2f3418f8c6706362e640148c39004627240298c5300aa166429d877312a60bdc1bc836d116e234446a88d7242e1ff402c85b3090a233406e806500e6312c23588950b6e172459f819d012e46040e140738142027c5dc8b3f0666091469d80c3056e28f401c8b7880cb007c0e7836306ce28f401c81f516f101666338c53116e234c43188d110f623545cc8c3900aa1abc2cc853b0ee6310c3358471072e102426584c301d6016444a83a71ba501662b18c5d0b52067202ac05100e6310c32588970fae22da029c311004627240148c3906362e6418f8c67062e2f3417b85af00aa01641b382451772014c02880730326310c325847100ca2cfc04c85c90b9614f462540998b3a1dcc44a884111aa218439d8889081e1a9c63283950aa213d2032c311005230e401189c900a601cc6218471063e319c18d8b990c96167402c824517720d9c02a877305ee0db404d809d112a071469f88d50ba631a4096873880a70c4418d8b9900b209145dc836106ce01542d78023139200a461c831f18ce1dcc1bc836d00a6028451e8c4b08d6031c0328b3f013a037406c84850196310c697882e80cb0db418885af0046272418d8b9900b209145dc80a11896031c0148c3908d60d4c1b38055063e319c3b98953062e2f3417b837900ca316c2a380b901ba075c1db80990bae31740058c690b26042424d86fd112a13bc46a86a70e6d02e624280b91886238c46a859d0c96222463282f5235e31a2032c36d062216bc01189c906362e6402c82451772028462580c7005230e42358053147a0d841a9836700aa0c7c633877306f20494032848518861674062c503107d019609280dd01c2020c00f81b70fea150202cc5af0622008c4e4837906da01642db8065018e312c23f825103ae027c2a380d080cb01642f285e10622008c4e4831b17320c7c63382f700a201cc621864b00ca219420683db01362cfc2e285bf0be1026e1888023139201cc2db831b06da071468680cf013e100462585470b82316a02cc055096a0c4401189c9005230e418f8c670ee60c6c5cc818505ee016402880730326310c335859d0c9611c404d806510ca22542078d5b073203ec0be40659886192c032409b8c9616743b981cb112a019640a821c80b301542d78311004627240148c3906362e6418f8c67062e2f340298a3d00b22cfc062809a80b30de4188802313920c5c5e6831f18ce0c6c5cc8029187216bc02a8053147a019406e82b9039e1dcc4a982f7013e025c04e8c4b177211ac02c87db1a5e0dac446832d0b2630849dc8c5c80b30c440148c39004627241bc8317179a0c7c633831b173216bc02a8053147a0194070801f057201640b140658572073c3b982f706f20db423384850172019462188d50136167459f85fb0fba032c06c809d17720cb419a8c21019231a2065c601003e034c0b0811f038d026e46a81cb0ee60bdc1bc82b906d60cdc197833318d230845dc80a1189611ac06480e1003e026a064c37705ee183c2428c430b3a192c094873b18ca1a9c36a86f4813711ac0e584b50ee60bdc1bc80dd0136020c62d8541024a1f4c6978867234a223421f84ff0b3a142a062c1cb00aa16bc1888023139200a461c831f18ce0c5c5e682f706f21f6c05c80e1003e014c51e82b90a82026c62d40538b5e014a05cc77308ce121429c88948137151c0eb83b70baa175c62e8c4b18d2164c23586c280cb1dcc23384850a72102a02cc0eb033901562d78311004627240148c3912a60ddc29a854318b628f408780b9001601940ce4023862200a461c831b1732026c0288059188616cc011853b0a86314c51e8053821e0672011c31106362e6404d8059188616cc0298051005230e423a824d03a20c7c6338773062e2f341bb82f706da008c62980c5029601540658593112a223c46a879b10a603240b58c4b0bba092c2ed8b3f070631a20b5c5930c0211d40458b3f0bbe31a437e83bf0e720e5492540cb8bfe310c23a8c5d12aa174c6258b3f011605aa02ac377062200a461c802318a6052c1b68317179a0c7c633809b00a20c6c5cc8059188603142d9824d00aa032c6258c65088207a20a5c02f0296154c51e41e988ea03243de81e91395032e1b6831106360c7c18b8bcd005230e404d80511732014c02c8c430b66008c6298c67018a0154625824d0196110423a83770aa2052c0b5c0c90f721ef44338851087e4ecc1df414b805e14dc2f640cb88ea07443b982f70b26225444785fb11c6235442987dd019604a4632814b18b60bd463486fd0e6e1a9c1708c2106621d6a0a5c77303a211d42c9883f234a223c434889511aa0ddc17b814b15721cda0a5c4fd0ad210f2094c773112a22ec4e540cb98a611d42a98547147a316c15c802f02c204a496583be80ab11d40e88c670ee611e40eb85530aa228f463286ab019631742c98054819711e40eb816b07ca10c426686650c721602062c5b30b6e17840638c4b08f2075c2a88547018a319462d88d1111216e4321816b18b9031e2db85c10b9216ec62d8b3f18ba067435d8b0a80470c4418d8b990136016462185b3005230e423a824d03a20c7c6338773062e) (q (ReplayFast.packedGroup 6 0x1884329869706f218f43a647cf86fe0b3c16986970cba077a015c471072e03d4015474d8e9a1d3c35a936c8f83180430785268f7b10440eb47bb8d362aea3dcc69b0c721fa237fc3ef076e468a224c4d723711116222929c810f021c026837b08921dfa364c28b23362e5c37f86c88f3f14443cec4d303ad159e395856681ef0b9c2b783e310b6217c3f2916f20da060413780f70f251e6e30d86c88eb70f040eb472d8c124d5237ac44907e51bae0b281508d8723ec01946bb8096106c1fa46b9809622e234ac45d0895192e2d581d68a671e4c58c4475846204da128c53308ea094400880150c9638dc71780951c564dd40278e330ca3148c9dd464d8ad24f32325c53304a649dc30cc61903e218a611d85948c330a742ca453380223ae423a8251002214cc30c804b1d9629a476146198022178600a8e3c8a67004474f447584a2001400883950c5211d432581f703f218642f086a704a2094c008839505c6193432885330d421654333c769053a2eea299c049000a0e547678e551d720ff4299851916b639f48ea81a7032601b450c8b348ca30b8c0fb81f904a60044139828704de0754977882122ce201c91c8afb053a3b3c75c8af11bbe10ec6f5464d85c607dc907859504e609bc410880724722bec14e829b068a3ae42ba8ac30a6622ac2ea850503ad11d612886190096001400883951d8611d4758464b8c9607bc92881ec8c9709440028011072a18a674f84751d291866008801504a200141ca861908ea38f230cc011002a38ca2f0c251000a094c2f086190516136c440869d0b8e1b2c08d831f1b0118662f08251000a00441ca8eb708ea3b4a2f0c251002200542f08e3b1d92012c76093d71d6d178600880150bc238dc1288011002a38bc129919b0426001c30c8e351c6645fc71e8e3f253e0b945bf8e388c331fc471e45e184a60a2c1c591dd04a200148cd806b26de47522e3c00523360a2c26d806b023514ce02580051ace181c2ff84d1113511d63508517076a1e746b341ad835a0752128c01108ea0e748f08e9508ea02541288475073a47840088e7284a3094c23a839d23c2094435385330016187c2e380111d71171e8ef81ab05422eec0d683490b2916d611c8da48b2b477c2e3447584a6004423a80e50b6911d623a83930015159e0d38b4288eb47840088eb284a314cc12980110ace16542f0919b05162e5c8ee861908ea39dc1288e9888eb094c2f0828b0a664dbc1c54251823e08a40088ec704a608941098395034e0b8c66d880b0fce05f4765818506d6475409a81f107360f4c12884751665186612985e1051614cc8cd822907160e7400585f18c3a17b611d8b0d068a07c22f0c56700223b241ce800b071e3ada2cac5670a6600442ca8e531d920e746168eb68b8f0e2c2e2c28703a91656299825300220a2c1c585c5001616541c78da50472392a2e2c011073a16d674c81031d651656145838b23ba466c8ea80711bea15c67278e43012a391a2b3c253072646da2b2c2e5259d14ce00a801104a638cc1c7800b01ca040c7174253802e004472d80170022397c2b291a30876094c73593bb1c0e3982129c0170022094c1ce85330d46397c0048135146a39922a1d27703a9094e00b80111cb6005c0088e5f0aca150c1ca853d0022005c8d183b523c211ec6b3804b0a9e39841298a690a65159600b80111cbe004400b85430aca0e5429e838f0a2e14cc1ce800b009639845348e5a8acb004400b8e688ac702042da8668890b12143334543802e004472c45418722487a29ec53d002e00540088e288a7b14f472e800d1ddd14f6009800f1c6114e6153836d051914de2998ea7001e4022299c0170022398a281c60f141d13fe8d1929d0acd13f62e9933c89eb069427b8158898f145c261c4b3093712bc8d193730b9e168c71181d688eb0cec177438780960e1a1d5c30d075511ce2e7847903ad0f9e35788b701f20f9a233c5d5094911063209210887f09b421f881f096a1e943c883b90f2d10fe136881d01f9103e1b6837904811036203821b0ca11006309931287cb005c5cd402983ca078413981f301fa00a43cb43dd8d4212c425785730a0e075a1dfc25704820dbc102439988c21fec16f8dea86d70a6414e821e86cf0a2c8cd869905b21b2a1b2c75f0c7a46c46658695260d0d8e1d991a30786147c0eb436185a208121a9c48107ad0cce20c905685e30ecc1da847905e10b8626485b3071a002c0f2806d05c10ca62d9811685eb48740f242e1862e068216ac5770e26075c243867c858b0a840d5933d02b10ae605588a701650ade34081290cf90a062ad93b284ff156c9714251877a3aca126c24d20e61464896424d8a2e146c830424ba692045a119d1a326e6076210ec57f0961026e1a5809a83d3099416281d4838f099416489fa83871d7c31e867e836f1dcc194932e82d746bc4728232829701240e2412d878a0eca094c3490ed904861b8876c8213134c90940fb88a64a7426984cd152a075a070c61904d5034e02b80ef1c51034600a92ca819f1a7426d8d9a81970c2c1b240c98a760e5c58240c7839a165444a40c385ca442a05cc5d30389028605080b9159a163c56840b98b22165c56d40a18b36167c2ca8c8a8137177c0e140998b56025e24081d680e7121409040658ab20b5437a40598da628fa02ac8b701ea) (ReplayFast.packedGroup 6 0x315c19a8bb481972b7c0e8832b156d015601787bb036500be35b936c80570b4c132869702ea0b4c04f818f04ca1a5c25a86cb0d321bdc2ff86070f7600ac668802f008f0c6c087402f831e099434b809f096a1b2c34c82d3147e00ac3dd86f70bfe181c34e8cd90b0a197c1d386370c8600bc11381d5008e08149b780550201011e25a811d0942011c154900b204a0e7437840a1844e11da017c4b5023a0bfc1ed817f07de0fd491680db08a60014021901704be032c06a802f235e237490b8861014203d445b89ea81432a8c0508aa08197073406e4047896a031c00f80470196037607c80f102be28a2065c4b5018e035406e85c3019646bc46f8d2f037a11c455180f513c100ae169809f031e099434b84b50d961a6437b85ff0c0e28fc66c869d0f76197c1d3863700561db4337834f06da055c029858100aa0b4c37b86070bfe160466c8101021f483c0d04101896a0474051810101ea27a44f0939d13bd04065518aa9273a2a8202ac4b5030a047405180f901e20152051d00b204a400404a8fe080ab288c515939d1441014e2c283ee805717fc30382650d2e197c25a83a70b0a190c087801f05fe09540298055014600ac095405580aa04042de88b711b246ba02ac12b05de302402a8be0825729845238055891e0e5c88c405385fe095417d805314ca304402a8c7e80a7040445b88cb11a2217469791af00a604aa17dc2ff0146333204fc2650d2e027416982fb0de64db434f86cf0da2027a17fc58f0b32165c64b412b8b862972080c12b145228ac510848f0202057a095c1cf05fe179423891af17ae2efc5ec88df091e04ac28042ff8ee2032c5a385bd1809028e17f91af11be34bc05181cf00a61f4c2388bde8147297c0518a63148a123c08080ca85ff16f42e18cb8805730646448cc1039e00aa12ac25517da29441778ca084ab09545f58c91149e3094329805284ab09545f38a4b05df014c70a88b684ab16f437e91af11ba237c90b8d2f0e7222dc1ac8be514462f04095816083a32b3456c8adf0e9a2b120dec9df00a62a820bac32306ad05160a28325065630aa0a2cc570662307204fc2650d2e05149078bb106ae08fc561809f03660d320afca2314421d34516414584ca010c087c205155a0d5a06ecaa7159e2b8c4f38055158d035656a89ed15962aac5778055872e0152069c1d1039a35344cc40a188e20282065c5c30fa5031e06380cb0b32166c56940cb818e2b342d08c8c818f165c2ce859f15b9028e5278471148900be2e185cb14062c8c5aa89af14fa2d2c01780d281430e5c204409d84ca1a5c169818f0722187c1c981e50cbe027436582fb0de61be418081bd0c0e17fc298854b0d6a160c004811915d6002408c861f0d960e4c1c68643014205140518d4d018e25e44af8981128a25a44be890f0ee611c432a40c78012001c17f80c7235e1f4c46e9217019622dc4ae847112cd032e49f84711281031e191832b066e0bbc49440a38012001c4ab896112e625d44b7835d08e21bf41c1409d84ca1a5c0f2865f071a0e3c169818f0aa215ec0af86f7021e028c2c684e70b4606f404e80c7053e0d5a063c2d30dee051436b86a70c860b6c0ba8323155e0ce4102804301ba09543b882ff235e23744719217018e244c490891d01aa2452063c0cb12ee25744b3897b08e214d406342ff8b7a172c4994255928a248c077890e82eb0b4c1ab414586860d5a04ec2650d2e079416985510dee06f40af80a309ce17f41c980090c3e0e3c31b86e916760514605815102ea1a141a3809d04562ec20bac38f0722027c23241458726028c1c782d30aa21bdc30f82650d2e07940de86e91676063c2d186590cbe0e342bd810f07220d5c5578205008605140d9931312a2247c0ba8932837b0b4c3b4835681bb0b4c37b865907260e341c782d304520d5c06e8769047e2b0c04f81b3069a0a7c3f040d5860a0352051c2d304ca079434b865f0aa20e3c1c6857b0dee043c0af86a7072600240c781d7014603ac08a81bd0072483c13141bd8cbe18dc32182d3037a089c3b385b70c3e190c13281d5064612a423b834706761ba42e685af04aa252447a894312420abc02b859f116109562ce825511da245402b862284ab0bfc39d88cb11a2217441591af128a09544a544a986461d9c2db861f0c6e190c5d18ac30baa173c3748339053a081402384a90b5f24b44b2817b129912a62548913123e248448e8923122a0c142c880d4895311c42cf84a900ae188c4bb89810a6a1f4a254c8f511da23c447b830b01a906f630f84a9122e1f5402b88ee821f0e4c18d85af03aa075c051810f037a4ef40218aaf040906f60038463037a08fc05947d5922e188c4ae46b58c3e2eec379418f831e07940e3c2610cba1a5a0c7c1c706320b3c0c786bf0d6a1be4303854b25a619743ea81e08faf1a4c0ea47d58bfe181c1c9861f0c3a0e4413281d50ebe0f4419c92fa8fa71dc45a3453f88ae332a029c53f00a50326238859701911ad616786bf0de50b269819038838f071c50386b4838f1ad40c781c70d320b2432e81e48f9f3fec7ff84b91fe91d760e68a4314b6292451b84710ee2170c2cf832b168d1d363b885c308e22d1a329d3cf06621d720e3c1c70592194c31042c98d2e0de43a541c7831e1ad437682c9038e09840ef46b58f9e1bdc37986070d6a)))) (q (q (ReplayFast.packedGroup 6 0x106c8c88bab06e621e43cc8e2307821154228860303ad0dce1b983ed09fd1166002919117562e8441c854f08b2075a283c4cf0a0e12aa2dbc21b243516be1e18505076916862b4862d101620944c7925c8b2f115c0eb40fd8f9603f22bdc57b1ed600742cb459d87864cea0e0cb5b038217748d1459b85a231f22cbc0191cd915ee00e801b1c89156621483a68a970b8c726453f8a92326a29dc36b03dd14e67f7813c8a6b15ac974452b803a1e4c3c5928710ee1f249c14501a56e1f2407e44e7800a09aa265c00523464edc05044c189920472254d37f0c6a0a0c0b88790894315cc0eb448b880e4ae2244c5230d1207fc0b285dd04bd1216816815888ef0d0c9af4473814a4c7a233c5d51719112e150815884cb0b94395826488630aac1e292d708ce0eca204c3ff278906de0e581b687cf1384766432b80360caa149c32505250b6e35382da879f0b0c29c43bb86160f9a1d8c2d312490cc619881e483d30b0c0f44383802e2f221aec3910fe10bce2aa82f286b31e0c32b410f8722043a10ec6a304390cfe31e9148867b005c1dd43378b4a11ca04cc54f01310cd634d873e824f0004093403d891200f43aa4331a4262e04637432b802e057436140db8eb20e4400580430096036a187c6e90dc62cec3e085d9061b152c0eb4309800a08f405943058b9e4c42149c26905250bfe171936a85f711f434242ef89161212176c5490912075a175c54b0a9a1b8c0a892dc85bb175440d42db8f9e12f426090ce84c31d7c96e4223a03e15ac812416b8b3a1ddc322935b0e7103c63b081d681930cec20782ea808b1a6c31c86210f760b7418a869b0e7a1b14167863907220e3c1c68393019203c402284f702d609841118663061a066c32c86f68337181c307843082d70b3c34d81d507560cfc3dc86e90dee181c3e840f18c721c9439085d10b06181c40c40c985fe12046e0404585ba011419e830e808b1a6c39e87bb0d8a0b3c16e83150c72190c35386fb060a08a40ed832b0336198c063826103aa0eac4818323067e47e4064877b05b6011408f8267010605ac07882ef05f626044af82ed12d10bee2e583090ead05ae4ba892f127624dc2e5824702d503c60788911122e248c48c853b08e20e0a078c18707260e3478784bb1e290326004869b0e7a1b14353815105f603244b6891d01e22422195c2cf04520e4c1c68391061a1ee419f8356861b16942c1860108610c1614587ba85df24bc49a892d12560bb629d839705dd0326498896312ee25b44ac89790396172c3b980c885bb1a6c39e8639085a4d441c8839305da0c142ef82dd0e4a489c2c142dd85da10b49a8839107260c141a586390e7a199434d86c50f760b3c16e43058f7216948f342ed8d361cf4362842d0c7219942419351071e0e4c18280090f760b3c19582ed03d21c841a286d5054d07a6186833908ee07a43ef432b8c721cf434d815902a6156419587210d260eaa195c6d526950c162a583050f721b4c1ea43058b4a17340eb42ed8d361cf4362935105da0bee1c9838f0a56152c9c086d30f710bb617d82ec85ff15541e742eda6a20e4c1c8842d05da16942c142ed8c721cf4332869b0d8a1eec16782ec85f71cf434d86c50f760b3c2ff87610dd21bda177c599099630c439942ed8f724da419f82dd861a1f5a164c21b0bd50aa628b83b084cb1acc13742558b9a14b4303858683a70a7414c81d483a319042bf83ee839f1064482854f242506f620c877f0bee05120c7c4670769062e42691850e3905fe35084b282eb15b45848e24828b484c1d4847b093d04ae095903305da40d2095c12b206e051481d920f04e640fc31b839501ea027c38d903120720b244454145a06a04ac81b83fd02024aa427b9261028a40e2095c04b04d640d2087c04b0e82002a080c10f020240ec8189035207e478404f8102821f005c7e880151dfa040481d920f20620a2c81e804b206e4b1c9209039013e40fa080c0151dfa03d48188101009640dc1fe92ef22ce4fb481f8a072081040600b810124de043a080c39d002a3bf409580171fa2040414592bf2079057e1fe91c4828b145c81f4101802e3f4400a8efd002239b40f281e3020240e493788ad206a4784035811b022a388c01f83b5076614442254101802a3bf40f2839d020204ae81b804b021f478481a4101802a3bf41ce80171fa20ff481a91e1257a01ac9a740f5871e40d2077c3ff03a50376145811a81ab180431f853e8197012406692cc815f0e3c081800a80e701cc13184890751028e0b28042814302b45af80ae813f0e4c350936c813b00142f940558f52458403183a3030a4d3a023c0471fbe416c25d9078808f011c7ed84c120ad011e25e84b91fa900ae01581e4805f0b4c023402b813a099434b82d3005e00ac2988047831627ea017c2d31a0e4a7c180402b84ca1a5c32f809d0c860b4c0c7809f0d4e00ac01786cb0f761a6434e86f7147e181c2ff8cd9008e015408e80c7014230045f18a2717aa2fe4552877306161cec0e7847111aa22542e185c1180619bc5f740a184ca1a5c32f83a70c6e0284337834f19a2014c0ab85810146032c0778a7b156e05ec56d40cb940228dc0bd8a588143197c05089e50eba295a050c65f018e073c06580ef205e400405080d505ce315a06ac1cf05ce30fc627874d186902860a282dd0142) (q (ReplayFast.packedGroup 6 0x168c90940e18046114c31f8d93229e44547e18ba11e9203841f7812d0ab63b1c00685ca81c3114c31f9115088a332c1d993bb0bae0afa064c33320ed008e31f8391145e008a063c1d7087217341f7402388a60ecc9dd85490c7e364c07080c707de1204011841d0832075c1ec833f0f6a175c32d872328220322011c453076618fc07080c707de12040118ccb0ec20afa063c45307664eec2a4863f0afa0b52011c45307660df431f8d9309022bd40118f670282504430140238046079202bc38904f5008e07084530766139c011863f1b26191c27d86810cfa1d8c389818904820fbc0f081fb2365008e22980f11b2618fc1f983b307de15dc2be93bb0a92075c243867d0ec61a0401183c103a213742948c9d0e320e4438681890cd6066c120837f0486012c2078d81078e0efc3bc84f705da0ee42ad86fb054a054408880c7145e015c78d80f3213242dc7448f87002a006424540f3833a3e040798e82833b005424840579ea6015c10d90be80af06744dc81a100ae2a4a0d0c9bb133e26dc4de82b5036d06765488a8f14de2a5c54482b1036d066e11b8a4d0b89062603b818881e315040cd80f10046114c9dd819d15d20ca4125419b81e2114c1d991a30a3e143424082bf07b103c601184530c7e0df41d993bb06ea152424083c5033a087407881d7083a16cc1b2811702ca14a2078c5fd067e1ed42eb824b08721a4c32d8723059a240a011c45303360db41bc83770342046408d830706220c7c0cb802307660dd424080f10e45025e1d991a30a3e025a011c453060e18fc6c983ef0afa0ecc9dd81d7090e0f1c26e86810cfa473491f82410e26008c0f741a188a618fc1c89339070e0ecc9dd819d03a20fbc37f85a3078247a20cec3b3074a06720cdc19b08a618fc1d981a1088a0e9437f41a18336114c99c8387277618fc1c8819d03a20fbc2d191e881e70034079419d87664ce42408375013216ac28885d708721ee4275419b88a618fc08c811b060e0e1c0d08d810b660fba0b5c4530c7e0b742e88ed082832894380822c81a700140ea8a990715021e0fb81f903a901960fb81f907160a240ea4059809a10640e785e32426282404384ee804708f438b85d10046079c31081b5072613f40a8930102b1008e004865700461c5c38986208047177c32b86fb01ce0024002811f04ae0d240ea82f70cf6079c74b82230a6219dc11e8671182a188438a870908860164032816b04d2008c069814117de2fd45f88bc3163e2fcc5fb858f056a16fc0db868d190905060028e970df60bdc0a08ca31952309c65582bb0526166492b87368283194c874856b2535034e1348c4718922cdc5e28c1b189631342c785bf055e0cbc39b8c850d1a4cb2011c269000a3a5c0b585310df60bdc0a0819b0b92067417180d302ee008c23681cb0aba157c8a1402380462af20e5c26905ee32146358ac11846319c15d831b065e102c1278b9c81a731446308c5d0b32034a0ced29b073a434c98790de833709a40cd81cb066a16ec0ce846d08d611bc4d9803d169d0cd65b48b6b165e0aec39b92570525072e0e58b610b322daa134c7770ee61dd4667419d990a067415d8b728397163c2c98b62833b32144468b3110620a4a0cdcb39167a2d045a18b3f0b3216ec3ba80d282d7072c6dd8dfd1c160b8c2b58b3c828305043ba819d02d6072c6dd82e3163505ae0b58269033632120cec46d08d611bc5ed803d1381066e2cc859317f505ae2e485bb164905065ff8c0d164e305c60985990b76072c3b980d3a6ba1cda032c4430a62183c30380e301ce047c0ea82f7066a18bc2ab814102d21e4406f838b0336067406980650bf62ffc6038635182e304c5f48d4d0b8211ac0b5462f888614c407180e7023e055c68b854900ca17ec6068bcf02f62c9a2fdc2690d522f543178bfc84d32f44594817b181d01963c880650d5a1aac63c862f1965019631a846b00ca32dc6358c2f04d20b6a032c7730d5e30a46588c55055e0a4c2dd8593106a17ea02cc05900ca055a221c54708850cd619a8bef17ea1aa45fb43358c660cd465246338d5a1abc65743358d56329a111c65701c6039c002867b0c660e541ce82230caa468c37b8335226519561ca85d700b2149419a80af21e118ce31982238bbe195c07180e70cf60d240f38257045e088c1ea86548447038c073811f234613dc1119145203e4aac43b88271b2e4ffa111c1d5071607941138213041a202c40487af230a45bc34d862d2556088a34dd0251b2e46541f690ee8c67177c32b80e301ce0d240f3822f0c660acc0ab84f70bae149411e8c150d36443c88b8a6921a51a6e1dc81f3078a0e2c0f282131f961a6c25a921307f21acc7a28ec1016e006435e46b3a4c2454234dd1510cdf4aec331c8070419177e2ef823d267918ce073867b0766038c60a91070f2218cc1d4465781c60d240f3876d069e17fc2eb865582ae07ec0b9465382f62c7c1348b2c88a349dc1da91a327520e3c34c871b08a219d40e986e105121bb44438d670e8e138c365464583c2078c10982730ac918d663b8bdd0d5e321a311c1131905180e20786808bef08cc37045eb86de07122f2c7a119a6468a2e5c2e92735170e3c4879310b2213c99445bd80720542293c5490a4d07f60fe81ec89ff0ef463144518fda07c21f6c403030e004c91b4373800a) (ReplayFast.packedGroup 6 0x364c9dd84f70126056c0bd812d0132125c7d5905f10de069c00e847482f705ec9dd40938ab6025c017848d0046139c229863f1b2613dc2e685850b52168c08b817b025a026479b900d1df602640c38fab0126417a0bdc02f091a008c2e685850c12181c22983b307b2008c017848d0b9a16142d1830282ef1b6c66840c7802a0044713409788a6008c31f802f277613dc04b80c7025f15b404c40c7802a3c2c04a8f2a812f00bc22980230c7e0e549dd83b3077213dc6c9812f0ab615b41f783f910ae025c0c88453004618fc017848d27760ecc2ad83ef090215742b685491b262d6c1c8871b019214a40d985fd0bae1ed4063825b0c86197c32d83d91076466c207824103460c8c0cf868f11ba485c399817702f205ec542412f88a6008c31f802f277613dc6c98099025e025e04b8f7c825f0e54229863f025e0fbc1d993bb090215240be4191a74642020bec02f00460f64a08920b003a4102097c02f091a008c09785850b9a4eea097c02f091a008c229863f072217f41d993bb07724b74248871b2102025487e409985d2481c65a88710ea6201c6648684812f02547cf402f88a600bc968804b012e02640be812f002a3c52097c4530c7e00bc1f792d1076612049dd804b012e0e540118391025e10e466585fd11460442097c4530c7e00bc1f783b3012e4eec2a4812f02fa0ee41fc80991b2603cc28e903927463e320bec453005e0ecc9dd85490c7e0fbc2408097072a072a097c453005e0ecc9dd85490c7e0fbc24080230ca2147c0798110805f025c04c83950046139c229863f0ab609ac02583eb07664eec2e685490b0a18242d485a30b4e04bc1ec86692822084c017852922e2454c174813d10161f9c78d918b204900be097802f03c609cc31f802304d6025c04c93bb0b9a16142d383eb0cd2084c304839508a60ecc2a483d92822012c2ad8d930ca23c5400a90bd05d24b7c7cb939b209100be097863f004609ac04b8099277617342c285a707d619a4304839508a60ecc2a483d928220e449b685a30096364c01781db0d9a1a9432886d90d0a08bc78a801520723e1c8458141803a0bfa097c26b08a6012c31f817d025e0784619814082d7005410d816a82fb008c135809701324eec2e685850c12114c1d985490772012c1ca863f0d0219f411787a107b20fec85b8f1500af0054203805682d7101c5d2839e8253174406a40c98046114c31f86810cfa05ac09440998132032413540e18eda090434240c988a6469c1d9850502fa03c204ccd93004618fc22980c90132139c8dc91ff095a2d6c968804b07de0fe4282851101e60ecc1dc817d03ae16c407085b30b1a360c0c88015073e4e8c424884f100e209c7e782e704e20a3c91c8f8c83234b4402581b30cc23d540bb863f07de0fe4968804b07b6064430b872b1dc906469d181a7002e29cc5a18b37167a0c2c0c886fd0b761fac5a28867025210f4340846f04ce2692070c1b301c219847928edb1e4e159c79540e1802a0e7c9d18f9f1092213c403934d027a086c7cc40c98132114c8ff863f0046139c135804b234e0ecc2888505077205f407881d707de46e420e85b307f203841cf8849109a224c97780c881f7086c66d40e1872a00540088f011e163bfc7158117007e1912064d05120963bfc826872b0819025e07080970132032409980fa8193114c06483b302fb180401184530c7e120424383f30d0219f48d3851702510326064845323fe18fc011905f09ce364c25683ef237214442828b5b036604dc079905b03ae416439585b30b6205de5a18ac102ee3182078c5790941032622985790ae6075c28291a2812f038401184e708a618fc04b83f307de012c2ad83b3277615242e680530c1216a42d180c902660f6482b911b1e5e0ba48b89009033a462a064c4530c7e025c1f7802307e64eec2e680530b4616a42ad804b09ce484c88a911b1e5e086c174820f10161f9c8c59009023609cc96f90ce812f4eec04b80e108a6032482b819b0765032604b83f90046114c31f83b30ca2147c1be84810336445488d8f2f04360ba4078409781c2114c321841d0192468c286809681c3114c8d180e102fa068420c81b701e6147488c41cba8220f620dbc54919850686070817d0046114c31f8d9307de156c9dd85cd00a6168c0998fa52236069c1748183033b1f943f38809118e1c1a0bec02308a618fc1d993bb0a92145c28880f307de15cc0be81d681e7107420981d68133114c31f83b32776144424c809907dd038607080f301f703ec22983b32776066c90940f38046114c31f80f307e60fbc02585790ae60ecc9dd85490a2e031c0bec487056d03ce07993ba8223044466540f388a60ecc2888505070a145c08f8d930c7e114c5ad83f90046139c2408351013210e48dc85b101e604de1748d7881e703cc79b8137223d03ce88e80f3026e3b72079c1b301e604de10d80f081e7159c79940f1841e200c8cf8ccb02522d72070c02309ce114c6c980e101e203cc968804b07664eec24084f703363e9488d84391e5e069c00e82e90b6616ac10d820f100a202c11887e7026e05f40ad8187022e40220cdc2bf0bae0352088c1290eda1a041b8930681e7114c1ba80f181c2008c229863f1b260fcc1f7804b0ab603c47d2911b1e5e069c174821b237503c6229863f07de008c9dd85cd00a6))) (q (ReplayFast.packedGroup 6 0x74155857b23460ed4095843b07723bf41ff92a48393095c3508333074e08cc0d081c9210908ce12b83330466421435083a70393072481942338d42145c12d855b0956388c2698233058d096e3c9885f0a2e45ac1f0843b07f20aa4909825b0c9209a2199c2570d42121c19983ef21190cce35084870f1e0e3c412880b26da139c8614257a122340400c8257213a10c47474257803200741c784ff218240fc74786370a32039c58791ff07924e9c00583b908761a54952825707fe3c6c199825f0452141e01d856289ff0ff481f91ff254e2c3a27dc8251016139a205d1a30b3a102a155c01d0af60aac81944ef887632f2273c2e5239d072684f81c91f0113761ff93ec8267133409940f3899a03ca267c01509fd00c600d803088930e5422443298d3e0ca214ac4190529099e28c826685970b4416540a581c602921bac3752335131e2089212812f094c04b44c1899a1e7a127c5b1049d00fe01f8b9685bb106416e4109882e0422250c0e30dd5126e0088c7088cf11ec2334491862e188a175c5ff05d5015600a805485a70b4c41b448f86de199a068c3ff01a1122e1738a55197912262b7916a890f04d42e141c985ce072223ace7d00323dea239d2ad1ce111be17481c888db11b4723801d1cdd11b600c801b1ed9098631e8d1f0d0a1ed4130444d889a4a72018c15d0061028664d80a088d70ffc9ac40a5814a478222cd01102064022229d0db01ce4112224c7cf05b612ec8784447940e41a2222ca071cd1110e5038eb8883f18f434f875f26c2107a17dc63d0ebe0bec0e1443d8726281a21cc51903fd0f4614f83d0886b11f4232441f8ebe1a7c31e86130e42169c3a8441d976e12d490983f787f21fe2105ca0721c106f6351857f0c8200142b083f7037a105c255820b0f210c8e1048baa82fb12d4247817c837b1a8c20885ab083215fc0de8005064506f62bf84491752072c070c5d725a9016620d80e108b1013602681bd00b110562748044882710ac686440b858e19d431043fb80364eba1f7c38f26d90f9631e875f22bd0f7600c93ae879b12ec13c42bf871e0a8415f42c185ca0b04935936a86a3146c1a840c9872603221e5c20f26ca2b5a110c42b2425076635086070bfe161c283418f8342145c35085af076a4dcc8d182c70442063c08481d8878f174416343c58c12161a1dfc87323f90ebe09a833484634d5c1c68519046247fa1d6c38d26d906860d08336874f14642c480e709350e960a88c9d02a90e2631b8b7a858b09cc8fd42bf83e2129c3448523057e002c05385dd05890bc617883a8870f0a2c8cd858b02e20dd21c2c28b233613a41d6437d837202aa01fc28b2336162c01f837486f30f141da92d70a3a12921bac4e90982484a1b2c84707c90d46350839301ce285c150817f0dd218842e8871726850a9664781ff06860a9414185f519b90cfe94b8278866f088c96085af066e468a0d0c5170a22141426b81a10322075a19ac6a1098d02962918689091202940ff4333991e07fc1a1847323450cbe26782ba82f70f340bd43298ebe0ebc2a882c686471a8c21c843509ae1334320841525a90c7e23c864a8623146407384ac861b1734186430b8ba6161a12fc25f02a50c1e35084b1083e05fa179c5db02ed0bb61ce8135020643ba0b6c35f02d9017e05b805e858f1b8453386e8850305cc0b682c7050109a6269826885bb18ec33442d5a5ee0ea215fc52302b10aee35083dd0af212c215ac63f07de0ac6223859683b311ec0ec42958c7616b2149c3a9242650442a783d68503039c8c9426584ee0992079c4d301e2075c1fa80f3000a12ca135c61b0d0109a635085f684cf039c03785dd23fd096e26683c3074d02160428158831f1a8423c84ab074a063a118c23109b203942d285cf1481095e2d285ab0959093e16c874f06320792121c2e305d2438a120c315045908c626c80e50959088e26b869d0955074625984ad0d3a284a0e5c5470f3906de26c92a083431a7496485b1258106760eb83d70339067e21183a8833b134c2ac419b89a649ca0c8c3c1074e11e494e417d95ca046a0bdc3cb03ad04ce09784d303a221ac1d4412f882e1ef2096c2e91722476472641219d7a02dc7dc40f38b9a17541f740e1809a1bd2064c69d26d9026650b851b096a0a040bf40938d4218c2017c4c103c9008e31f84530046024c1d986512346147c0648487005e377c0908cca805f114c04991a30a1a147c1d986510192121c0eb84f7005e008c31f841d0dfe04cc0bd8023005e024c32884e708a6468c286851f0766032424381d70c7e10741f785a90dfe04cc1ec917109ee0df404c812f1df5026627384530126468c286851f07661944064848703ae18fc20e83ef0b521bfc09983d922e2169c2ad8d9306fa099c0178023072213dc349848d26da504433480e105e6026413981db0082056c0798d49151a04bc80140f389760a5204cc6cd0d49024e1be8092812f3d740078e48812700bc01184530c7e025c04983ef07664eec2a484f7013204b4079851d02f704bc892412d805e18fc2298023012e024c9dd84f7013204b41f783b3090212346c984390bfa16c42d592dd06ba04bc96e81c122463eac0d38ccb0da604dc0d98b4116861aa459c412d825e417a04cc45327760ecc31f83ef0832066a049c55b012e00bc01184530c7e) (q (ReplayFast.packedGroup 6 0x21d478683f90e5208a43344367892203bc096843928220d9c84692bf211d0d9e02d917f035e06cc2b5908d21260ff4174850b188212d425d83671fc504b6077908501de3e4486a9353057e08bc8219229025a435a248c0ef00b6504484540ef9c22016c2489179098203bc7c3838f00b6040c00584ab04e64e2c02d90bd26260b9c8fd88250fce459c7268cbd280a40e2077c05b1f0e016c1c790b707fa03bc00b8feb014a40e40d382e3276a281c98940ef80b603ba260c05b22f242ea255d20f009d12468bc848780b6426223ad08f253e4232205c05b2115096e93280150772096a077d2a9258a148c90c40a1802a03ba02dc0a10a32347c02d40a180b64efc05043d98ade0ba49b343c98ade0ba48c543af880e4baa19bc01504b50c0607291c881430284180909081434c5c180903f05c6008c02d8d1f0a22141486490b30ade028496b84fb0982459c19a92128143008c859924d08c242741528f1b00922ad4050433587f24fb2014c21300510c4600a85e6840308040f0430180b6118461e880d262e08f42f28ac2854b3b1442d885f0fca45bc3c3425b87fe458c762424d85fe20945d741c99a7e47b41a186e88343124411841018b36473202dc02300b604047df825b0392016c0808fbf03423e120e4c05b02023efc3508517071e28d415284c280b70724126805b0202096c83941c98202093498b825b21d610c4761914b00b642cc27d81c924e2407a126c101071e093484b90b30d424db4188424da62e0684080914b22220cd4126830120e50cd687594111d86094400e82e5020a4dac412898e86230ebc857430181ce0ed49b993a728220f64303854f11350aae0de8ba8854b3e8c09a8fba83b30e3c027800a833f0f040cf41b787920c420c7c18f001e004c717418f9cb600347764101a62e040428b86a1036e468c0c7825b08765044152909f03b24212152d4110a2e468c21d833501ca005c09a8fe301ca1a840ec809f205106de080825b0d42145c0c781b7054a0aa447f81d88553094c749800f1fe90a961298eaf001e4032134c2531ce2003c7ea426784a63a0c0078fe484b71a8428b838f066e102a0dbc10101ca0cd2080c18f02020f6c02d81b728224274a08838f01ce002c28c8017054a3fc20dbc25b020306dc21881b7060206dc080818f04ce07241558e5484cf39140068ed8836f04040db94111f1906de080818f04ce06da063c0c71dba00347244267831e09447d441b79c8a00447c0410184ce09a40809411025504061348267031e0aa477e8101002606dc7e8426984ce063c134903f1cfa07240078fe084d3063c080825120b90406080903284cf09a41338439a8224242133c269031e099c750800f0022400c86b81c921250f2600880151c5d099e134818f04ce0f248488e9f0392003c80043c9831e0f6c1d382511d26070400781a70ade3fd42ba81b3026e388459e43a79d0200448424267831e099c188833303920aac74f43339d02003478643119d26003478f4281850217847564281801a004479a426984d210c413482810603066c17885af0782239a140c18f05020724170c2ab1c7a004c73442ab801a003c77c41c981ca0722140c18f1d1e003478d426984d20a04a0890c88503063c892801104a23a42133c01104cd09a60c78281055609a484e818f002e3fc40d382e70ade03948f091c11c9a1e342e387e50fce10ec8628809118e1cac38390c085570aa484e80151e350aa60fd868b26a64cd40f74281831e0a0475682511d1d0a060c783db001a003c008900b1e6a15d40e08e21036604dc0d393c084cf00541288e2c825b15bc096405b8a324e9c02d425783c619b40f24233823608c60f1933f03c9016e073851900b616bc12f8231050217ac0b941fd83aa08dc0fe422b896a09cc28041c9886216bc0e442098476021a0e4d1df09b24d5c8e682e1022d063e6ff818e811b2ef4201827b011a4baa0c7c18f07b606840e441d98ade32f4173885b22de23143f741a18a2e4dcc1da9411041206840ec83d884131a841c786210a2e0ed496c86750cf21b8418081ec8393063c0e48f9d1f9e0f6c16082e51b0a395400d8f7b0a32039c587820904ad07260c781c904660064133822b1d3e016c86a422b9d3e26548ff843b161e0ee41d3861b01ce146495283f907fe0ff479490f726de11740e2822b04be10e42834267803a413a119c1c90032063c1ed8233055250447568209a82247fc58780e70a3216bc475820903f208c4188817304ce097a154c01d282211d2119c1c9031e006411994111da908ce1ca801d055214640739373161e504411983d8855311d4134d35303f60b94991425b8a32039c58782579ace08ce2ff855704bd07260c781c91a0208cc0d090d4846743fc00187a30f1e227c119941121aa3a7c47582f1071207cc1dc8c631e5108ce1ed90f721f643543958ddb1e52066c71081b30e9215bc1748c608393063c12b869d090e08cc34e84870391095e6808257160e43da12bd411071e4b0c1fc83ff1e524db431b920f017a08a4640921d0cd2021c1468259047636942ba42338d3a0e3c9b690f683931a741c782c126da45520c7c38f0392095c119851727163e240c792a91f01095e0e48f7f1f1e08cc28b86a1074e3dac19a91a301ca10ec07b8f5884673e340e4d31704ae1a841d385170392) (ReplayFast.packedGroup 6 0x4c71945e984a617a475246af8c820e4451746a983ca078c12b8377263917a6129800f200d03ce07986a91cc505be307816e8a4f45a42f48790894b1f0429384a48d5b397c355c00d1de11aa607980131c6d1a6e438885b252100a695b8785264e1f243d2802889df0ba44038859118613ba0d1c231062e320c0d192128d270f1c289468f87b2442a060c0c107110cee19d82008d1b003c751420183aa087c10040fd81fa22ba345cf3b00264042340c6811de2005c7964681802a004c802467b96e22eb233cd00f00263ce22c9c3d91e05087655991bd264d06f68bf8e7a81e7003c0068ef481c306f42f986a301e606f4070821c839f10640e789050b26484a33bca07203d19d61098c80852b106414a4671884e138c909466d849e286c362466b8bfe15242c382228ccf18ec20c82908cc30b945594055a3b6086c20380548caf18fc6db45cb84e64b7a25bc1e118662dc40204307896e039418344db8b96105a1aac05b0cad03762838a17078e4d0a067c4db23362e5c44080cf01ba1a741aa831b0b9a36042d48d27021e161a32bc09f2281195602d9069013e4192322c64526c50b2e14182cb03c50f1e2ff85cd078d00ae0158356876312e4279424985162e5c8cd869907ce1b241d882488beb0e442fa9180838f1e2c3c482e51b0d00ae31b86990ed22b0c33f847d038e00ac3634653896a500a328c28713dd192e17289008c930ba42b78dc8862315a41884645a386475202ac055100509fe426916704fd037607284db01b909fe00a83ff04fe3b1231ac023219918ce2a080a08c5f00540088e3683b3040c0ec4623843e078230bc02d0b451856907822726c50b1e3af869f05f61a1428184650baa0b1a1bec23f06f9107e3af869f0c7a347420f81e48c073ee425c8fa28bf7137c98745f78ec2332a060c42b045202f46408d4b018208122f5c04b0bcf190445445e5844210ac114920f022601fa2d8c113007a0202264d35703ca13248b9459da7da236c8fd444d8f6a1b9a1c2c59d27524b5c0eb42d9889a12fc2d842d389d2466c2c58b9713a20a2c1c282d905a50d8e96b83631c464c3a2f1c0231f05105e17291da882300fc12e4361a2ce46141f0928f23f909768cd8b9706ea09741b0417b88220ea490984e502f5104620b841102f61cba2f0c2f90df10b5698382d48bbf044c580433f80220cfa0cec05b0339133e00c84ce8647016c9574035801a00d2096c05b025900c60078030815f016c057405980b20c8a1bac28b06e90bb602d82ec8aab0f6c050410380b6040a04cc0e701310b4e2aa82d289a70ba426945d7897a151a0e4cb5b0391172e8d08dda8b8f109c27292128aff09ec8d0840c81ab1d9c06a44d3834e4702225c05b1f690fce17484ee856b016c8a041298ce63712088c63f25a20fcc094841102210a5690983a9039e2e3c14a42ab81ce112a099c1cf05690386269857f0556038409945c5813e3ed215ac419242612d415a44c385d215b41e5430789860c1a2e0d2971bdd16fe02583008b771f9c2b7918a8b6316740eb45af83560a841d24563807a158a2d6d137073a442a22cc459073a40122c9c615142113d62c9913284e30b9c2b6920709ea09c201ac019006913d627a81828b4f003404642b5892a13942ad82b486c71a541b1433f80320cfa2d1c69f176500d605b80348b3309dc25e852a8b2f3e5c1ce8f9087eb3a641ce8e92864700145d0841b06460fd22c9c39d220d163e01180a08b1b007400d8e4a8b1318dc1d685858cfe0bcc34044ef8ade13ba2c0c56f15ad15f602d912c88b7116c3ac45778bda1eaa2b9c04521bd159e2b58045096a142c24a83f910e2350c2164561896a0114224413d8ade4fb41fc813c86130694184413d800a0ba409e8735030111de71292090279116e11e8c3d08b618fc6398ba308ed13be27787068abf459c6be40b5816a00d22aec5a50b01156606680408a230e442884551897638922a7d2fd07fa2d5a283c0e70a0d151e13b85008a6315bc7628c6d2315017600c805c8a5f1e449879273097e1d6a291c01b0a09147607c81808a330e4c07392448a2f17fc0b944fd85ce3932225c51b0356141c27e844a8a2318ec38d45078a3605fa27ac28f09e90176006805c8a0b476c27fc00d233103ce20c863b0d4614bc07986010265139e173856d2315134625e8c98809b001402688e082eb0ba40ba40bb8ada02ea197c63f009612dc183832f01e1130e07884a789a20aea21bc4a7054210da239ce41003a395a235ce49003a11ca0c6c46b031913067a587b71e9d12ae94f8eca8923016c83e87b720f109363c7824c88eb20a47d2446ba54e1a22230c4bb162d08ce1458232887315a476241318ad20ffc19b92e70261102e0e98aac81df15a4316408d803a4d34649800310be202c3d4808c814310c407780a128224222130c4bb05ce05d2077c0ef0142016c1c78261012a504481b92c7216602947f48a0726264bfa130d411212d04b6230826081df016c05094112159028621880a101de49349cf83b9025a42141ce8c2d0ad60cdc786412d81424e7c20580ef814204b40774367802a327a096cd1f09ee4b1c46740ef81425044243805b282249341dc8103185a3c54977801508d502861c780ef09220d9ca08812d073a002c255827308720e3c31b86430ad611d425c80a12486))))) (q (q (q (ReplayFast.packedGroup 6 0x33406580ab04da026c187429587fa42da142c3170d6909b60038341068602aa12cc01d02bd058e15e873102c60d6c3ec41d98b3604040b8933a836b3ddc5b28f7282df07ec29d928c824f359c99b832280ef28fc68383b480cb18ac1db83028057504403281d91c9600ac30b81ab1f6900ae03285c500ca504472581b51ebe003c03b802b082607640f981271f5e12f40b78fb51f4206ac3d38f7082df3edc36b83bf1f5900ae03b806500560a240b780868057076403b80651f6a07e401581e483b301dc0fc823b06ae07940328fb5036a01dc11d80870512027c209812700ca3e4c7d78fb724a63d7a03bc1d903c2078c03b81ec83b3019411d81d8836b06d40a641d983d60a747da41b580ca05be5578fb4829b477c1ab86d303c104a6a0882d3052a0eb48ef88eb0da608ec0f88589053a0d1434886a51586136428183d70f2103be8d983b280cb016c093941100ca393c7e38fc91f2e03bc7d282bf04a21c047ba40ef80b63e5c0938fc92822393c11080971dc21c1c7ba4065a4ee18dc0da805b024e019431688eb03f2031e3528385084e0cc4113835703a60e6c8fc876904760d3204bc38f06c6109c168406580460e3ca08806520de104c7c882511c8e1b847ca406580460e3c093863700ca025c38d8fcf1f7e3ea40988ee6812f504431b81b50046016c09386a5057e025c01181d8812f031c7d58e491f463dbc2b483fa80cb008c02d81270c6e483c139806503e20a3c1368825104e025c09484130972180c0778faa82530e3c38d828b1f524f1c7b44097a41e09cc093806503e20a3c1368825230a21340119411244613dc6b384950c0e025c2288fcf0ad23efa04bd20f045249dc0118637036a016c09394110d4a096414e86690b2a0fe404b83a32681019605e8229241e18dc0da94110476021c032921d16de10940944127a8224c5c0b787b700462ac42098fc7024e39547d48fbf04a21b82093d3170c6e05bc5588fc71f3a1edc209838f28220bc411086ef11d605341dc81f3050a207c3e38ee71ed21adc25e812726ed05be0b78fb4850b1e9472a8f690f2e1ada0b7c6370e3e2abc93b86ed244a0d5c0ea81e1051213e4163415f850a3e040af85e31f0a05bc7c1415f9f06057c7c787b70589057e1428f810bc63e140af8f82858b0a147c08f890bc63e141fe8f830142391400892fd22c23e34001818d0af50a167bf86f11f0e0a147c785e306c23e12142d2b10826178c7c28f830d4e05bc7c08f7f071e3e343788f87140e0d847c7416f8aaa391420986f11f0e0044370415f82be104c3788f87073a15a40b78ed9002a0ffc762885510b61ea48c192ff1eb20a2c8cd821300c606149a7849482df057c20986f11f0e3dfc2aa8e45002205bc7ac828b2336483c1098f8905ca2dfa0b7c6f11f0e15a425d92ff10da21dc7c48827058a483a0afc6f11f0e15a425c815f06223e2476c920f04e61bc47c387bf1efd019e34e931700b6019c002816f050a135c960879109020f5c30382f90cd6199c336428580ce039c98b80cf02de016c37b80971f6e071c7c9416fa8221bc2033d317019e1bc41c9844b07a648bc41d81fb050a002c0b7806717590f4e22585f3262e033c34e805b02da0f4c7d08fb71ebe3e4c7b88e4b077a057417381b31461112e37882ab0895104e37f870d1f8a1c249788f9a8443104c90780bd0c2210ac11485b104411c3602d8fb28e133ef40118fb28e0f0034380c01b038d1bfe7c586fd9f963ecc7d3805b1f8a0afc7bc80951f351be600b85c28def16347b846f58692021a378c05b1f051bbe17883c3078223ac0fc85c70da6075c3b2823b0d2a2b0a376c1e303ca089c04346eba53e42a2372c05b262e44ba28bc5170389143607183d3143a11742868d668dc30ef43e142f5a6de1acc3698c3285a31acc9b6822705e90b360a8815926620b3416846b3a4ee4dbc0ea82970d651b6e00c8da28dab0a5c36a46b3a6de021c0f7450d82ce143412f420584ae1acc146820518651b6600c8fac8c2f006c00c8f708c1f183c300812f052103fe0bc80fe81c317ac07043ab955e17d41638237075613e60fc861687572abc2fa84f90ebe1a7c2d1821f03ba0eac68e45f5a3ba019431142ef81ea40c206dc01724f5028e0b280a32532036c17781db0be905be5d691f102de2ec236bc02305291b5614d83568da7021c1ab927c8ce309dc00b9286829b4dbc475836303f2109c3a183570cd104b64148d1f187a08f40968399029a3682316c67123ba18dc17892d7078649dc0eb93a70f6a08ec1ab93db03a9144e5c89092894f492496981e486c313ec2b4836081eb129c82080f5140e40fa253d035004640dc81a805b207215a431684fa8577007481a40f181ca0aec25384d503ae03c428946d1871e1c6a022d0a7008a42aa367c56b066d0c1e02583068a1f05cc3bd850f0dc91b2e20e8f46860f18fc18346c98096106c5d5803d00f91b1e2b1821f27b60802362d0d1073a43ba35ecde510b514be25f837b0a5d16e61a08a9c818b16e406246998d32079435e82568053003c01446c386f649ca35ec6ef2649158e10192f28a3b12e453b44f385ce15b4279878b15661f9428e42d185a2077a209c0bd04520e2421586110c72158a060c2290826030235bca071ef51ad60248cde8d670dfc323825689b71cac26d4013801e) (q (ReplayFast.packedGroup 6 0x7c209ac42d0c72483c3348c810e8a0a32095c0130d5903fe00986aa81db196c39140db8032003463140d786da0d0c1cd40cd80b63fac09a838f07fa0f6c96180a11cb200640af915b1dd602762b5825a80533a5401490448117016c26b809d2582022c3c8854901b6421a045d2c112160274066869d09ae016c07687910a921e441fc80db01ae022a076d2c1013a135c02d87910a920d4a06bc56f01d902fe02d9086813b135c1119213017e135c90982230b4a033437d81b100b619ac04e80db0075027606684d72426088c1fc855b01ae0272076d3ed1726216a06bc3e122ce13ea04ec0cd2056039c26b921307f2088c37d85a50b0e174c0d8866b0ab60c1404e805b27da216c42f87e50f2a036c818851305d208bc72680b300cd033606684d700b61e4496080d701b71204a0883d681af135c3c8890b2562181c33540cda562032e02d90aa817f0fa490a40ad8dd6429204dca07215101c610d83ca8083026c84d8071214e155474683bd0082057c00c90c50136426c03890a70aaa3a34008908f038e087486382d71562107a020c0710136426c02090b9073a30b43678f188137429c02d8023217200ec978908e80e301c401d4079a75a00ea038c023214d010602d90a6807701e4012c025212e4284859803b216202840388025212e0e3450390b5211212342b681af03664bbc9638041240e192c99987e7096a13dc40481830322347c5c8875502be02244e34071804a425c1c68a07216a0b9c844402580e212e401290b080e342840508e87002209e4427884b2306124c27b8d1f113a057a012c02501424282012c39d21420e3c859917f253e09240128fe8807700ec045809b1e26422412e8fe905c64bbc3f380712315026e85090b32112026c27492730709026e02d90ad0da2022c7438fe925ae003c297815f003213cca06408b8862428203dc01902bd01e601d90ac80eb12ec05f40438bbe0792012d0890142016c856802504ee42c41ca8043215e09cc9078f13071e4d4413090b4804b016c85680a11d0e422425d8025104a2a32021d0970c860e7474390a1071e010c8ad9321102e3622021c4bb0022057c02180192162000c381827701b61f1407f4071a5624c4a021c15f003e01c484b807500863fa203ac0190f2601c484b884f079901c600c878f09f64ac485a40439d0e057c00c80112336084c92c4041940e500c85a403b80b64282003c00722b500e614a90ac800f014400f838d07265044003836f055a080c38792f518f6158c63a85590082084c038807509e24bb416182cf0312246c49d8947120e258449b8971039a167c19682470eea15140fa816310021ffc07687db0f02058417e8259264d001ea0882bd000e00ec04d803b047e00e201dc03907265044003861d0c3e0e3c1c8803b06060d242dc83410dd21f0459d830d0e4e20f41218950807700e43b4941102be001c095861d0c3e0e3c1c886850cfe11f423287b50dd2069c0e44039872650441c686c7043e0804151828503ca0a1c20784f125da24ec4a782071271001e1c99411071a001c00f811f019600ec3638623043e0804151828503ca0bdc143840f062e1bcc27892ed00f224ec4a7893912e200e41938245037e241a01dc0cb0c3a02b401d81bb068e0d2c021807b0d09010e30e918f0d0900ee065839300120e3c162808b00860e4ca0880cb015a1874004838d0c3e0e3c06681590b7a054425082eb03c200ec29280750bfa173427680d706061a1206bc393071a187c30e83910e4e20f44a8896f12ca256c1cb8136819b0db430e81950d09022e02180d7019602b430e8393282200241c6861f071e0e44281918f08ca05640a981ff0bfa173c2ed8339007200ec2768727107a02f44ad895112de10bc09b839712c9010e1c99411019602b40af80090c3e0e3c30e8391008605641a083450672022c33f847d08ca173c41e893d12660224479408b8c3a1a12021c0cb011605a42a480428117463c1c9941102be187c1c7861d07220f5429285cd011620f418187b4811725ac499808b11e502b600480cd037209b40ac80ad0a9a0542065c007019603341be8285843e080414281e481970b1c1c9861f000e0e4417c829f0d8e087c10081e5062e032c1e3855d00fd0a7e30f838f0c3a0e4414f87690dd21a1433f87b508690a8e10f8a530401032e17c82c7072650441c882a30d8e087c10081e5050e032a151c61f0c3a0a7c3b486e905461a1217cc2c7072650440af861d0012187c1c8840f04020dc41a48347053e1ba417c82a3262619f44b58933011623cc06b85bd017a1a5a17cc393072206ba163c61f0c3a1d7c17c8303058e1c9a17cc75f071e18741c882f905f61a14309865908ca0c4c3da83d104010c0ea08840f06750b1e16382f9871e18741c8875f05f61a142e78464858f156c1c994110c3a187c1c7822f081e1d7c10087210b720a7c37484f717761afc85181e50426125c3318870858b0d14162815902d20f52162c34b068a054203dc009071e001c1c8846504be182423f847900f50a8e1c780070722148423384650c1211fc23c804300f701ec459816515e5072630f81c907260e3c30e839105460d1419c867f08fa11942e7840112650af61c790a881974c4c1c9838d25da13c44b740ad872600241c78007015a05642ea852481370e4c30f838f000e) (ReplayFast.packedGroup 6 0xb2c07f82c51f263d7c76f82c725dd0b2e74a8e5f1c664bbc00982c7830e086c95a42c581fe00643c7878925de1eb41648f20848f190c0ab807f00b204fc06380e3048e4bbc9788eb10cf244b494493750589091e9008f21048e436203fc0c700b2039c002825d0d664dbc93b8377188a08942fa838b01a60c5c9ba912d00fe15ac1fc83e110b64bc48c192010a6a437a0abc0c700b2038c002843105e223ac96b83c3056607e40fb82c726e2055a163d37100b20afc16380231f3a29a47df42c780b2031c47581f305e20ee401182c7003200d421882bf01c60b8436542c780b20afc063843100463b0c5348e9e858b3e4c9788fac82af034c14d80d702ae147c0eb872d24e5097600285e704b90af628590d8855f3a5401a8f20855b3d2476380351f850a8e7328f65006a3bda14fce9b1f3200d4792425b86fe0ddc1168c80827f07ec41d8c45096e289409f81ea818f0164063825b050b432c15f90d484b7016407380c7073a436c15f90f2818f5044063839d00b2039c08193d9002e3acc0c2c05901ce0b8c10e8019226a03e69ba8fae818f016406380f9057e06140739118830b0afc0c0ca69222103e607180e7000a1164881910125de4b1c2b58df305c61f9c8b3918b030221fc796818501f20fe438592de818f016407380e30046116497782e3266607ec751800f0f1e006422d8fa080b3096c0639053073a418c177805920c2504473993170caa41ac2b7854e84b70bbc02c80c704b6040c82a805b14d2415a12dc0c720860e7412b40c784b6123412b825b0116016c83382e3018e001412d830100b6016497787af0fce459c8308fd723ee0fb44108f03262e201c09e906a818f096c02d80c720c9096e12d907b04b6016483992f105090a5631e823d0aed0a16827825ba7ca0bbc06380592822096c17888eb07820ee40f98285208e41248288e6f0ad24ea44068f6d006a0f7477f800f08423f4a142c0c704b623ac0f982f107720f04a08828525e239dc83e93a9101a13ec7ba9289006a003c78384211fb50a1606388eb03e60bc41dc83c12822016473a93a9101a3dcc01a8f05084203a212dc25b00b2418212dd04520c60d84835424fa8220dd42c58557020100be0179212825b17742ec91a280cb0bc41e083c314120192076c637029a08ec3b191d123d606c40f8846505260ce42e780ec818f031c0048a0705de4c5c07480eb0dde46a2063c24f0442096c063812c84db031c47581f906da08ec14681f10b120794348865f0525031e004936d11d607e493b805b0c5a031a12dc059007640c48208efd09f60d843f383c924dd02ae0048a07000a5044927823d262e07e43d580e901ae47442f282df0155093e02c800905de4db40579061208a04b435192f120c504b602c9061208a0e248358f0306c213ec17285bb27b102be11e8c3d282204b41c4839880b301640578023000a199c83241118c7e0a4430792b10512093c08886cd08ae0dea02cc05904b640fa02cc0af0c7e0164011800508b60d6414883f91ce63c0c2db8f7084c3311441d81fb0cf5096e057825b013e013212ec00508362eac45f82928407080c37b425b815e00240028a070c7e008c1ae805905220fe412d903120963bfc22d941104363db490d8e9484b702bc002863f05220fe402c802304b6116ca088f0304c209748334261a0fe3df42db8e7e84bb0964832425ba082010481d8efd04b31cac10d919d082d02be057825d073a03d412b40af84b2096c057825d8046414a057c005073a095c05793d9002e340212dc083000a006412d839d04ae02bc8bc820284b75044235425984b23dbc829845523460ecc26594110a7d0966002839d04ae02bc22d8f7084af412402d90448493504412842478ad60fb420187a910aa0f8211fc023007501e60118078844712d45e54207a32e057a101c0830b1a006473940f180323a8a051c6fb05d2421c977933322ce028c139828b03b647ec02088211186080c382872903fe428416e80f1212a3f7485141ff83fe4fb2078c28b0c762dbc334848301e242a2051c0a3040715bc2b690a121460e4431d81f50c41028e17481e50426083c40488c522de421c9678843055e483c78892ef22ce21343f3864303021c141dd94032146039426482cb212a005426e93cb0742428483683b90c7640d4051825683ff0fe40bc90a505d207fc84a83ff1e22483c139908704de13bc41041ff8df60cc49ab92130426428c25a847682f305e437d81ff214e033c85182011016466c109820e8403459c8c29165252242520ffc56f02f22b5c4639167230a0f841fc83fd212a4d5c94890a282f30b9c8434063862201161ff80152156018c0bc885522c20e8c25a804509720854851417990fe06ec8514063a1560ffc00a90a503fe0f8410d8201113e22843d7879500c605e48ed420187fe0f842ad8ddb0e52196485441ffa14a0ffc42a9161233e0d9c10d86250c9d07d635090a8839b0f6c0e4c1c90076030484a8041248221c443b8807104e475c84341c9a10e030484a810f16da483c01d8fe704e612ec44541bb813e42a2060c0c1044106e6845839d210906c634891d0832b14f43c941918b6a05320c4c1f703c105a6015836d156250440f282730d6608ec0f8828f02d20a0494341698032007473e4163a2323ab480591210bae41720b0c1ef0412))) (q (ReplayFast.packedGroup 6 0x97479e407d8012281c89c4059803e00a41ce848d00b24254026814880b318dc00f848d0026047c00488eb03f2016438d807d007e03a203ec01f073a442202cc009003e12349b6839d00b21a94884801f091a004c08f80e9009a02ac0764059803e123447581f3282200a40098009140e01f406b804d00b209b43768273087e3aec1b08eb081af00a400f839d091a004c22c8ea309ea0574007810a80fb002450388eb03f20534032c1b3053a08ec3b480d7069901660048a07003e00a4246804d00b240641b0900e80b304a461b814c806312f41324029803e0e7401490cb0c6a004c00f848d00520e740dc90cb28220fd400d88eb03ee00c4032882900b101969d8801e80b3001415481b70452483c0838b008063007c1ce8029091a06e486588eb03ee07e4a0883f500261b1441485970b4e3c7c069823b03e20a7486a4029805200c411f9086806300a40188023005e43aa018c01f091a00a4009811f00124364026825d21ba3c8412d821b00623fdc01f90df0986438c32087f280633c8412d8013023e03ac1308e950026006c9bb87a511d607cc01880b708b63e4a014c01f002600240148059282223ac74a81f300ca32b495b83b923061e4425a91fd0416438a032c0130052016400f94111d2a006c08f80091fee093c2b590df083a4a4c00688c704163c8412190e307122b5c86e4059803e004c08f941111d60bc403281f7078200bc74f801b083a15ac9b88f9d01be07041c0402f803e12340174029a10e004c2aa8e810036007c004909127524b5c503909310660ccc00784211fc5007e02c80e500b601f47fb9087262e090c00f94111d29007e009811f003e006c00793270052084c8658017002620ec0f090831d2902d625a857280fb039402d807d1fce016c072801305c64bbc9029333119207ec72f801b020a1e3c80280ff0116405498b86b920320e248078581202501f603e80b500b606ea03ec07d016b504498b82e300b6004c97787e724e23aec75c86571d6215bc07b854b030610ec1848e4a80fb016c0098005214a0b8c97787e724e23a1498b90a92156195c01d856f01ee0f642a5818308763c44675815e80b3016485d80592146016405a90bd00fa04d400981030b1e4ea484c8e8925ae1c1c2108f14816b01640048a07217501f6845805980fa0164009811f0012001486d813523be00fc17191332666481497781fb11923acc89a801b140e1e3c89b800d1e7609742f2806915ae44c201fc03f070d01f602c913500b2436c03e941104a2016400980091d66281c00d81c70b5901f6881805980fa01649f281ea80fb008c0099411030a044400d8005219e43941768251077a102496188eb1e460fe40f98229016a01f20f5c1850206446c0c2810300265044088801b00b20b943838f2f19ae071c0fb86190a6d061602c802f91d607dca088013023e07641c2813509ca00bc143813d8816021a09ace1b00250166879810300b24462088ce9902063a9a073c1710a9a0ed202cd0f30026016414781f1045e10c44758ecb003607dc0fc82ff001a4dc411d80d31e9901662188ecb002601648a98707098a3d34412882106e61f9c8b38807027a451202cc013023e016481292e5045e1eac377863d0bd9038e1dc8cac818f076c0f788e903d901fe8ee800506ba17e40884059a6f6004e009807f00b2039c8518013047e016403f801301ce422c93785551d12003c680801902be465c02c80e700fe004c85d407f80fe004c11f81350026016403f80c701c63f8c2aa8e812122003c20e81578032081a0a4d2f1007504d609a801300764bc4063413f8fc61f9434d4135804601fa063c01300b2039c0dc807f00f3481403c4097897a211203fc07f0026421c1ce90a125e2425203fc013210e0e74171805901c6039c00292ef212a3f9c3d787e7009a429403f8f110436139c8c5918d2156156c1fc8a6a80ff0e7484a9087000a179c8c886532155004e009809700fe0164063815721b9031e0c28059012e031c03f8135027e039c07182e325de4ccc0fd8149009a43e47d88eb51e7a006494a41858026016403f809701ce44c40abc2270d65004e02c80c700fe025c09a813f01ce038c41d80130056055c229868b1c1a3aca0abc135002600ac02c80e7018e01340f081f31076025c03f813f01c6052415790d91d2a063c1dc801907ee0ea20a4d2f125de3ac433c86d90f1d004e02c81e504e620ec063807f012e04d409f90f921ba3ec475a80130db504fe073822104ba44c486e92f1225104d6063805901c604fc0a48389045210ac09a414980b2039c063813f009a025c0a481e103c6084c36a827303d608bc0ab820d25be202c94990d882af025c96f8452829301640fd8005047a30f40a482b8827f025c03f80c700b2039c89890dd25e2116c894409780fe031c02c813f11d607dc0fc81f305e20ee421880e326de008c9b8809701a60a7c151818502ae4bc47dd418594d23afa0abc00f1c1904fe02c80e7018e23ac0fb81f903e60bc41dc843100fe4dbc9b8809701a60ab203fc05901ce031c09f88eb03ee07e40f982f1077210c415f807f01c64dbc9b880d301e6055c8ca8e99006a3e5a0abc2e3043a3f1c00c8eca827f01fc02c80e727b2114c3598c451d66003c0c2407f80b2055c321807f018e038c09f8005048e18fc22d829107f2) (q (ReplayFast.packedGroup 6 0x16c04d8083212a40d40678e85000e3c4405f81eb00b60e4c40580fb0159033e045805b212a1a741c980110036058c14a40838136019c041808b00b60e4c0648783262e0464067810d20ca164c835410d82da0ba4086416da2163aec2048f42821b04ac086801b1cbe3a8c2988e32821b15bc9b5878b0f12122499387e510b209140c193ed0b9206a4234810c8137019c02d83930076418437280c90f060ba489481191d62148c79c40678d3a016c12f806700763eb483086e5262e069c17494110366033c758816d0546403a033c69d04be016c04d80c9262e504410180672822033c02d8269048606cc34e816d0116016c10482ac84d31a74045805b20a64194134816284131a74045805b034e27e40ae8ea304123ad2156cfd7200a4064129846e8137016c1c986f1206a0ab47f3809b019d0ab602d808b212a005c2379319003d0a8e0ae89f8853f4c5c06742978576057a14ad36d21490a4602d8f9284ff0a5c14d81d484f7145407e42718036418a0dacf75097606d20eec1f9244a0772136c00d1d750986300869684bf2d6c46080e684bb0e34005424f802e12ec9ea40638972018a125c03b257e072485240dd8a36285c19480dc848f15bc0224233869e02c2114c2e70a61089e02d90a8800b00141664209800a1be2103c005046507ae002827e83a300143224055800a01520e0c0050d2504ee002813a83730014319416d800a05b20c2c00504e105fe00285ae82fb00141974171800a097a0b4c00502f9058e00285c282b300141d24085800a02120aac00503a1054e002848482a300140bf4137800a092a09ac0050c0901be002806e825300142f74027800a009a093c0050e210496002835e824700148ea411d800a0f9a08dc00507e10466002915a822f00146164115800a1d62088c0051149001e0028006821700143b74107800a182a082c005268d040e002932881ff001444d40fd800a055207bc005023103b600284ae81d7001425640e9800a12c2073c0050965037e002815281a700140a840cd800a0562065c005022d02960028114809b001408d400b800a002a01bc00503ca078c0f9803702b6185200fc0cb0027013401d90bd0026427c85e801f215502760028540803f424c04a9041003e08fa03fc50f239501d600b807480fb1d9c2264079882a0b4a032c4312155013601190aa808700146d04029800a478200fd0ab003e027478e401f803e3fcc9d5843b21561a24864401f872a42ac0028c2d24ca432434480a50a19004e9789092801303347f64005803e00140268079005100160268023000a013400f8a69005100160098009009a5044761801b00ca01fc03e81f1051e23ac0fb8029000a4bbc171878f108600349b882131e8e010c0f28b0124e62c42032c04d1052019203bd20f0f361b34517874e80cb004c08f804d003e1234a0888eb03f2002409380e700fa1eac0fb802300ee377c8e8806480ef013400f848d0026047ca088009024e388c069807711d607e4073860700fa1eac1b68029073a483c663816280ef0794009811f009a002403e87ab03e20d1447581f900ee1e6c3668b0d0cba19fa069c01f091a013406380230026047ca0888eb03f2002409380e70c0e01f43d581f1068a07dc014800516222c04032863d02d22c3203fc013023e47d400f407d803e123403f8013023e01f414380e880ff23ac104801f091a013447581f903ca084ca088013023e0c6c03f82f1078205c4074811d096a127c026822f003e4e9c27b866e80ff007c24681e506360c7402688eb03f2002403b941100520e74009811f024e388c07386cd023a058a03ec20911d500be2f485991f450026017804d0026047ca0881d90012008c503882900cb0134014801f073a1234009811f035e4d0409b81b3038228ec59e8123024a45f202cc56d09f900be017804d803e00a41ce804d00ca425402c90ab215201f4020802586ba0d84012407d803e0e7484a8029000a0d8401d86b90c7e0a4406f8f1080b30164032c0092822019403e84431d7501f600f848d11d60134321807d26120194014800900fe281c0698f4304ba0396978912e81a7004c00d82430a0901fe009801b11d607e4a0892770c86047c8a091d1052a1eac069822f1e8213fc13d407d80ca007c1ce80092216281c8844065803e123447581f924ee01343218029073a004c37d807f0e560394383807d01d64424796806508b103ae37d801f11d607e493b802906c203ac8968f39201e0196032859481d7007c246801304ba116c76f856d09a5039600f848d282200a41ce80051d460d84758825d0c7e0a4471980df87f2096203fc01f282200a41ce801300fe1c1c7518eb71d720d841ae8eb080ff007c246839d00fe037c27a910901ca3cb206fc01f091a00a41b080df04ba44b489580e5853a17d206fcf3f1e820d7479c407f803e23ac0fc941124ee00a41ce8c3d03e208ec06980871e5a3cfc03f83611e71035e55785f480fb00a400f801304ee12f407e84d080b3002404d404d809a0a3c02c404d809a23ac0fc9277282230f40f8823b01a600a400980d700fa3ad479e87072275035e00f848d03e208ec009811f029a03a2026c01f00520e742468009212a4294026803b06c202ae8548a072155016600f848d00520e740098059214a4414a088eb500fa44ec1b087072252) (ReplayFast.packedGroup 6 0x226402d83930b9a128c065800b04fa06cc12a85a90d6608941908287004d032e02d81110726002c07584990b9a016c2c3804f0b5230f414781470196055600281e504264384121884281d703ac251862681d715e431f80eb045e0432075c5790c7e03ac086414b8c7e043604785ed1ad503aea08810d15f603aa086c2370476023c0f08c3303c628942ca800481d715e422d933d0c4e1274a08805b0726002c04e80cd01d6001c10181b704864daa04fc08f00b63ed48a08019013e38ca081c1f1011e186c13582f3161900160868c3d2822034c9b781f1018e48940818004824b4c5c02d82c12281040e28b8158804f009c069c00700b64382013c099021a30f498b94110c4e040c013825d26de4dfc13d80d30296016c095912d1e824384047805b1f6a450489e84fb09b64a2475a4103a822043461e8099024a4dbc08180c7038a0012092c00728220aa402d810d187a080c31390d9000e023c02d90f702c6432a088c00721c1043604c82c3051a0c5404793172822043430d811103c24c2457d85848223043430d9411262e023c4758afb161a05dc3d085d102a9043604c931728220b0c1468315079e191c1478273011e078457d811101ce03a43d085150236274c34b86830876189c98b857d021a15bc15a411b811e4c240e5868308f61832088c099079e189ca0893170222009c504937f09320c2c06f4111a82202641e782c3051a0c540f08afb0c4e4c5c147864704e6023c0818cd102221a0c1e28696822310ec2ad8627021b016c2be90e10d7a0f8a081c5ff0a2a044204cc69d0c4e026207dc0b10166012413140eb80b61e4490984c707d603ac1eb40f5824a4732047c05b037603d410a805b011e001c04d8393056a44b49b782d10dda0fe4139859c811f016c10a82431b0a085402d824308b600ac087808f01f63cb475180ff81e2003410e40fb800e085402d82430056026c124821d00323ae206ed1df05e9033e2da804e811f033c07a80dd000e085404586d706a20e2402d83930d660b449b7927706ee30cc1fc8cbb0da61bb40958273225a023c10a8354811f0b9427d81c704de459c41083df100e10ec92e822f011e2b0c119802a81eb016c31b8db721c10376a0880cf80b607d41d640c980b60374854406f810a01bc30385ff01fd019e043862280cb05f4033402184b607840f18c33048228941b892b2800f001c07a845b00b6019407d80071dbe5044032805b01f603d4003802104a204ac0648f2c8043008400e80ce81f7027407ac00700ca03d4010805b01f63cb4a08805b1c66006c02d82e3043a04ac0498f4081f7001c08680fb262e008402d81031d764504045805b0d42123c0498027071608ac80c4103800e040c0868393023203ec04582e509f64ccc8b381f9023613340b686a1091e07041c58087043e067418b8423010200f41d4416d821a040c07d84fb22ce046c26682e526664c5c0cd805b02da186c19a83a907ae180429680e704fa09720b6c11b099a0e4c08c82212612016c0b68335075105b61eb860108f60ada08dc05b0f22484c1fc842307c20f5c2ad80eb8a9203aa086c05b01ea0e4c08c8fa10206008402d82e325de1f9c98b8e4d0ade442a081c00722f2016c07a910100420e4c08c8fad003a3ac437281c7001e403c049912c81eb03d407dd411000d03d603280070042016c1c980f51c6603ec08c858c81f7094402d931705823aea07ac00704a2008400d80cf983e001a032d31700c902ae11a823903a90196003802100b6019405580cf04860874a08826c819f007408a8fb6813f3a8c75b809f1d6902ae003805b00420194a0880cf0cae3ae204fc40704b1019603280ab000e008402d809f0d42504475c80cf80360034160409f813e016c1c9806726da033c88384db2209033e003839326da0b94010805b081207ac405882504de105c10782731d6a084c946409f8116001c010805b28221c1c75b84db1d6a027c75c40ab800e008402d91410d4202ac04594110c62009c89f8ebb203212d42a340ab80a2016ca08816c80cb016c897805b000e0084a0887071d61001e003863f1b6e089a003c0210076001c02d8f1100ca1a8c977801f0fce459c1e481ff1fcd019602d82e31e22019484a82470549019602d808b0c62009c02092ef1fce12d43e59158800f001c680805b0726046414b400780b60e4c00380c1212a005c7f380a311f242aa003c05b0076008417180ab1fce003c00b8e85212a001c0af92ef0fce4c5c726856f00c902ae02d90a500760e4c0bc80aa8193042426c84c90b7e12a409b402180b60084830865720d1008607a805b01923dc483486a10726504408c8e731e06003406787af0f9621348b3878f01f6419410d84030206018482980210116024c013906704463f5a07dc7e700b60e4c08c8f03186e4e2c0a6906b07923f5a067c05b01923dc41c981191e06202c02d8393088e195420b906a8193016c8348393088e41ac17784fb00b65044739928904a2003c82980931fad026e1a8851905550266033809b019200ec067869d00b60e4c854936d21da0262067c29f00b6005c7f340c980ce1a741a880c90d664c5c1bb828902364c940f2409b8116016c880869d07264db4045806700b6026c84a80ada6de17d204dc08b00b63cb488293170d1d020e129868d2009019e033869d0116)))) (q (q (ReplayFast.packedGroup 6 0x1e403e8021261201b4143808723a21a94313806480fb01cc0348053000e016c03c814d000a0eb4352825d0362013c20c829280e701a4029805b23be001c03c9275022a30f411e8073054e0db41a281d1095201f42e38ac3026e113c231849e80fb0db42f6863d00c901ce927823d187a477c13f82f5050e079411880a500e601342a981430162118c18f814480a7001c02d807923be014c93a8c37029a0754143823126ea048a03cc4e900f2081a029c00500fa01a4003838d0116023c046810b07ae1824240847b140e021431f80528123006405b80db0f660242046c005011e001c02d91df0bc201f403484a50dce02641b6808c8133477c0a680930359023e02d91df000e0a74150814d011e024e143806c811f016c14e81d3010e062406381e2811b23ac37a81f0811701f41d4879109be04bc0038085809e097203ec05b00d217fc30083d70b160ea403e890501a901f68ef85e1000e2bb40a6829d0ed61b8c30d823b00f901a602d80070052008c034804f05e20f042fd88eb186e12fc16c82bf010e127c0cb813a80d3016c47581f705e20f042fd8029010a01a422f8369014e127c0a281f10b6604ec026828704fd0216002802300b60bc41e085fb11d600a400391a3010a14a40eb849f242616cc0268287019e021a042c05b23460bc41e088eb23be001c096851f00d203ec0558239050e0534036c231024501a60118029000e013a02dc05b0046104402d800721521c7c843801f0dae0b94354827304de20844038f11082e429202dc03b00b601a4978909080d301b401d800700b60e340348e810666281c00f8071906601be00c801b02be465c1774069800a0e34034406d800a00ec02d838d2152421c034c361140e004a033c023009d016e0028e89000a001c78a800d071a42ec01f8a072116007c38381c702ae40e201fc0052145001e1c6803f140e001c20880410182194400f874b0d7200140d9803b035e4c4c02d800505ca0d84630872b216d016e0029313035e016a01fc005000e104402080c1215242ec0cf8023084200ec2fe845d094e00fc00f81af26260d8402dc1b305d23184395908c807f18f42fb40078ca2010c8ef8221005a016c01f806706e2001c35c806505aa4742032c005227a06cc3a581af00d2090c8a08c610e5644e2003d1df00b65044328825d000e031c0f081890279016e32886b2805b1944475819f010e10848f7802d0a3e0a6c066402d808623ac178803d0bf600a48ef9411000e031c016813b237e0202016c11300da484a003c1e500d6048a002c065005a0014047805b214a42547f38017010a421c0038507142e156c25a93d3007618fc21e9215003e09940204065800a022c03280bf011a001a032c08b011e0424253800501c2007c01686b90346010402d81b305d201943958ac11fce061c788402d80b600b400290a8805b0014047802d000a0a7c020805b00de001c283855b012600ec183843d003e0b8c0388f1081270f6c003829f011b001402d90a90d420322042c005044d01be00280be80cb0014047802d80b64292002c39300de0464002809b00de01943508393011a0a741b581c1013e504405c81f7005a021c04e800b0132032c2c3809302a2021407440cb80de0274002808f00b618f41d540b9800a01bc0468299053a188a04fc005011a0a6414e806f013e05bc14381fc813f0014037809b0d42023414c829d01ea049c2a1408d800a026c03780650d4207bc0fc808d1775024e037800504fa024c0a8409980de001435086090332041c58e4093800a026c03780650d4209f457080e8811b00146628db6810b1b7c08d406f80de001404d845b000e023c02d90dd1e42436404283d921c50216002808f07c901be98b80050136001c047805b091a095c86e82911e4201bca0880930cae063c04690d880df023c002809b000e016c86e90e30132437c3958f2100de432c9a9822f0afd01be047805b21c63c8474a90df21ba0a4486584070e560b243d8840c800b4c5c0024027909a35f2002d41101a61acc0028085004e0a1c264402781a600143598c33004e142403783770726002c0b9804f01a6009c28a806f0296079c0ac4005a6de1acc32880050715021602d90e1013201bc140809f0249009e01380e701a623ac04281e700de4dbc066861b069e071404786010bba332a042c61b24ee023c042406fa4ee009c047823d00de039c30d808582060984086406f8726046411e8c3d249e034c35980270132023c28a87a1028e043430d80e90342046c03789d3050e0292037c23d187a034c28a810d004e186c0748509051e016c0eb84d502a9009e01380eb011e0e4c00580850172032c027823d0f061eac037834f0ba62c349a1861b01d902e604292770172037c3c181650d81037e05c8085004e03ac06f81f103da1acc14383930016023c0278231014a01340a1849d268604d430080fa81bf02141c9800b01d6496a05cc0b9010a0e4c00580eb24b61eaa05cc05b26de0442042d277004e03ac0478099113206cc0429411017215d42c386010b9e174434b86290d0502e607580270172032c04388ea8197026404785ed0476186c0f681f101da04d41a293430d064c2450940b9800a0db41c5408587260464359936f044a02e406f81050196001494680848197089414381930641009e075808f0132) (q (ReplayFast.packedGroup 6 0xe3c7f88ac9253e0102009c00b002600ec0108025006e29dc0508b6500723a2c78b8117067e057a01cc0130076002c05080070002099c0108037071e4d4483a8040806f001c00592292139009600280070002002c8bf92ec80430014003800100164264010917f25c1008600280010016004c0508e89000e426413390bb156200e403792ca8027008c005c00500023f9c8518007212a12ec0059403003d002e0028007212a428c0008fe7001609dc02086af0076093c2b390a48017001417180011fce428c00390950976005c445826f0076209441386410f9633e48bb804b1e21001e0028001000e01040058fe7214609dc25e8021007600942ad87bf1b2e004c41286410f9645dc35d8f10804b001400590a3000e01040008fe7097a09dc4414021800a001c005800100823f9c13b90a3097a222a005c0070082002c13b8431071a0004011803b0042281c00f85650cea0812010c00525e242ea005c00500020e347f5802300760d840098a071fe1001e0028001000e3fac7f380230291001e0028007001642a4002802521450046011803b001e01c2005c005071a10c4005929f004600ec37d83610d323a24139800f00de1982005c005004600ec1b090ba800f4ac40094001800a00040228037000e002c08a8011220618bc7598faf0032340486d40118022002c08a803700020114029804904a23c8474a80211f2602dc00c87890f5a01541d790dc80ab0e449c5851121c60ec486f4053801604540008045006e001c17180531d463cb407f8fa080a7000402280370022025402a8e331ce6014c06e8eb480ab0154022801104a2367a02ac0110016045400080371dbe00ac0298fb08017001402a803700020114003800b22063cec75983ff21b64bbc426849a801701540008045006e001c2b5800b00923c8474a880f066d002e02a80370002004400382e300b23cb404a8f03001635f48e3923d050e1f9c0b48df280b30b8c02a856b006e0044022800726ce01647519105001a053410e836d0036002c82940598ad600442af8ec480ab001400080370022001c88091271e72436404a805320c20374894404d80363e849ba9052809300dc00390ca804300dc870400180021944005c6b3002100060028045006e0044003804d0c0e17fc02a806900160004101809d24ea046402485830c3a187c8ef8595015647bc61b91f900b207c4059912d051e0d1421d80210e4e122c8a0406986ee0a1c0c9812280170044005838b00220a0c2a1400b8022013402a836f06e2002c139806c80170dbc022812300d20794035800a80d30dc41b78011009a015430e806d04e6483c2f640558c0e17d414584e106da04a408e861f00ed01360228011009a049c03481f9010e0154145919b16da048c07b80110be202a202ac011009a049c034808703f207dc0228037000e015413981db00da080c8f78119009202ac30e80b3089e118c55f85ec80db001c0088037008a01641288da30043001482288111d2a436c01090de80b3001401b80070022440c865905325de1f9c88481d30b4630dc88580591f4101a600881ed0022001c0268b9700aa0a0c09380690682150a034c01100bb08ec0d64055800a03dc44880a4809b01140808010808b504400840378b1e004402a80050022045c01b804d013a001c02290d503024462026c0050022001c05686b324ee049c1438193044a059c02684eb0c1216ac58e40378022027408b805d006e01b40348a691f7e0064761406d802201741288c1e806f004402e8251022e01b401b8c1e80db00140348eca80bb001408b801100ca01748798069857e0112032c46d057e3e7400c8e9e80bb0044128809d0a661e4c9d690eb21d202b4022d27703b201741b681270089017693b81d302c101160a680450126075201ac1ef03e607c4117805d246a00d202dc823042101560148007009f008c5be404586ee08b40ee403f837a39fa01bc0050022006400d8f75057e3f1a008c03f047e001c01f8045009e004402a80370aaa016c7408f0d0ff2018e08b807a80b700fc022804f1c22004202ac5551c220e9a01bc03f008a013c008803702be045c7088f0c806f011401f804f07fa00442aa907500820a2c8cd8213006e38b45b68e8a806f0ff400c8003176e49643d18397006e4232008c0050aaa422c7448f150022045c706815e809f0014022803f002a013c01d83ff00aa4b0c00d82ef031a42ec002851d026201048bf801280ab001401f804f014200ec7408e111d11013e011803e808b001c8428007007e008c01d8e11090d00fe843803f1e22027400290a300760724852820125dd00fe00290872146001c84a804f007600fc1ff804500820b942b493de809f00148438007212a0e4402990a50146013c009405385c6086c2e58054809f4e2c854403f800a00ec84a90a300c6092c788402180361702003c00728220e34218803f2152421c503801f09f60d848c2803b02f604cc06a400780b6477c003806900a601cc01086b305ea09741438c3303ca08c49848213009a139426f8065009e189c158826a80cb00143598c3326123ed411781e7041a200c8cf80650c7e0ac433e83d51a7e0332032c0050d6630cc0f980650a4e03340d2806d07720ea41fc86250c9e44e2036cf4101223ae2032c60115da0a4a010c00500d2014c02d91df000e) (ReplayFast.packedGroup 6 0x414a01cc00d1066168400d8e92806720a40064017802e001c84240178066012c01d8017007100ee01d8039800e00e201dc4bb001a155453b80071d023c340318bb6806700cc01d404b800a00da024c033219901160028ec707fa3af2020c67301dd00e60008fe2806f001c845403380460036020800d00163c82006c03900165044002800d00a600dc86d90d921960ffc022803310aa458424d4045800a00dc86c90db008a0af492180b4801b0014029800d008a00dc1c6800b21b6436420e813f0032006c7c9904516ee00dc86c804521c60f240c88ff6808b0134020804b008a002c8659305000a436c01b804909760af2022c0370089012e0058041006e4364790821b0806012c32490e280970e34105404180960014020404b806e012c022404d80164372025c0490096003c02a404b8096002c02690dd23a63a5202ac04b009a002c86e80bd03e6015402cc0430441015686584bb080a0cfc870904526ea3e4a025c04d0092012c021941100aa003c20e801925e23e4a02ad2f11d29012e024824f0095013600290a3006e00ec0e690a500023f9c127909525e2421a024c001009900de00280370083002c86d4037806e0104024811500163a547c98019000211047fb824321c602ec04e8f208093012c020804900a7002c74a4049800200dc024887700161abc7fb855121c501360058ff68093010401c82510f26006400580491f2500de00280370082000400584491d2a012419f8f928093002c22d9086806f00dc00590de806f012400080370097002c86540378082012c08a800b1d2a43747fb8f93001e00dc00c90e30f1217ac3d68f210436061c02f404b800a01048088eb3022a003c7d780190f1645bc6cb90da8093000400280410092073c88140498082012400281ce8093012431d83911a8a4422024c10f00821b5c8028f2d097a05d4885404580164362020d4110073002c84340378ada0ba404b4033a1b210e4871402182ba04e49738032802723ac17881f301c5002e002800b0042001c00491350026442425d802704f1004e002800b226a001c0098fb508b64bc48964013800e002c00480130043439c003400b8012001c0058017006e12ec010811f17a607ec01c83a1074601142388cf319ee0cf48e38040808b002c004803700720f32020c00909764bfc2498591018900e60038021035608bc5e981fb03f20a840058009006e12ec00b80011092213c42588070f9a460c108849305ca13dc07e815b0ef601fc5e589271bf1008601c80150016002401b802104060ef403a40218082209401c800b001200dc25d8007187a008414784c5282e41aa020c039002a002c00480370976005c1ca884d24e21fdc1d04039802a002c00480370976005c0038e7300723adc13b852b1c96116c0108eb10c9a3aea01cc015006e002c003835d1d6200e406b8e328073002425d800701a20c4410180211d7500de0028007006e50447594037800a00dc004800b002e001c1388c1e806f0014004800b002e001c9ba8bd303563ebc0fd822f1d66006417f400b800a0024003800b22060e34a088eb3140e003c89b82c1003203e4138400b800e00040058037018600540418ea3049a03c40264037800e5044005800101063a8c00380211c1a3e82010c63d0ebe1a7c9278c3d047a4dd461b915f010e070c376874503d21c82005c38d140e001ca088009001600dc1b084fb00423ac49388807001e41843c493750db100de00580e480430d8427d82e51d620844938822f03564182005c0072822000408a802105ca002c9998809041e0844109822f03ca1b240d582730256080c5594021800e0454a0880091d763edc009c00f1b3d002e8b7800728220024172826f04ee002c1ae8eb68017460c8b787e5000e0454a088009001e0b040c282028013004c0028009001600842c7838f0002398c1b084451cd5004e003800b00420094475800105e20acc0098c1f0002006c00c8f57086e3da2012c0af10190026003800b004223ac00082f10566004c2c7838f0012398433b901f204210dc160801b1fb1008600280130016163c0038009000220a4010901b1cc2401c7b080190a6640748bf82c1204100860028007001620a4009858f000200847318d9f1ec500860038a690015004e002800b0b1e001c004800104a2004c8038a690a6d004e003800b071e00240008013140e00141c7867714d24092009c005000e002c475800105e20acc2c780090026406c7309021001a0b9427d901f1de61f9c21b80431fb23d842b68e4c80270014003800b11d6000417882b30b1e29a481380f309f6010c3f390251ec605fc7ed856f09f9002e002800900024044807800b002a020c0098361203100568bc8006802700040058083071a281c80b400b8002001c0058f5f0f06397c80b93751fae006c60f400b8016001a004c0070002008c22d8f5f0012002e68080010032007472f8fd703f62f4c80b400980460004004809d0d010026011800128221ae409540078002001c0058013003e002401180a104ce3a0c84e806f038d0026005823f000a008400a8013003e0b94004801700165074744811700f60872010c0050012004c00f800b004600eca0e82291e2900562c7800a8013002c00080150042002411f401584a600540dc8eea8043002c11f800500023fac009801f0016))) (q (ReplayFast.packedGroup 6 0x5c74f4013801607c41178013002f0b8c02d4013802a0ee4004800b03e2010ca08800f03de004c0ac81f3209e32b4800401585e20032009c2b326fa1e42007c1f911d500260058c3d0011002e00580250019002e002800d0016002400788eb03ee01646ef802d03ce0bc401e83c3051e23f434a927308524e5c040821305c6210a007c8eb03ee01646ef81e705e20f041e188fd08ba1b0c34a400b8012001400682f111d600b415981f700b2377c01181e703f200f41e1941111fa117434a8a1d24e610a40b884e3272e02042368213043e0dac8e88e9f0016411c0098ff8801700b40058013001e095c4199050801700147fd85392005002600680670051000e0068005002e002c017801b000600c400a8001001200ac010801d003239dc1508eca80430014147825300423bd47fd890d241d0086147800504a61e3c3c9880b118e217c0108f230092043c2b090e507e643d2010c0050f1e20949419287058209cc90784c08013001400b800b005e006c0138031000200541298fc31d8e367c8774003800a009c0188015000200cc0018fc3204602dc1de832b20ee0a848a6400380060004018800500123fea001c001002a00c40138033005602dc00c828f000619c40104003800200541298031004e00cc0158003016e008600283bd0656095c15090f2800702dc00c828f05824a1c00182730f46008424886d503be07cc2674033800a0e3c1478ec71cc600cc01a84ab1d9100d600283651d3100ce1dc83b5000a0fbc36e8eca804f001401880150c86009c1dc83b50766053c21d80350066014410d84072436008c93b8ebd086603646ef8b890c4a27340448b58806b00141de8e4e8067001400080150062009c1dc8033013a0ecc21d8253006a0ff457892c322ce006401c4033800a0ef471b40278062000400a82530066009c01d8023006900ee0028015006200041298033004e0ff41cf884d261a00e66be8e98804f00147278f971dc202747dc8027244100d60188001002a094c0028ebd0032307c8724033800a015c0b5821b080e08bc343839f10921eb442c8061004637ac21d8af1024100c600080150062094c01a93870066019201ac0091eb500c60008015006200241298e5b00321e4c9d680231ff100c6000801504a600c4129803388c235f2018c065270d006e0178017000200540f781f90066003400b800b005e07bc00081f3002a006c0188035007200ec25d8008807700141298f631c9e10147ba4039800a00e47b18e4f0f4e3dd201cc005006a15c413c884b0012460c3d384931ef613dc2284035800a391c7ad8f9720e23db2018c005002e07c4117800b005e07bc00081f300620054129803508da00e43c98785109e1e9401d8045007e12ec12b82751d3100fe7fe8eed1cb6027497e8ff88077002c000801504a61e4c4278877162a012201ac1ef000207cc00a803f006a00ea01fc005002a0004129803103de006c353804103e600fc0f8822f00723b1c10d803a807f07c41178b17270a202c3c9934d04220064172803e8083000400a803103de094c0f8822f008e4c2c02281f3007700ec0204047800a007400c8473097639da020c253008206549a680191c550116002803504363b1c25d8e64808300144278253008a01041de8f0707063ba2022c0051c524f1c71b4041880a002201dc1f1003608ec2fa401b800a07c4117800100620054129803b0082012c00d8141008d006e0f8822f009a0cfc002804f1d8e398c73b821b003a4b6c00d809d0089013e12985331632062c9a684730f9a1e5441388af1cf209dc9418bcb0422085c10c86b1064a06fa026c00504a60cfc73d8e6728123b22025c00504a611242368793109e01242998fff079a3a72024c005067e3a62020c0050076000401880150dfa1df40208e47282e3db2020c009000a09dc024821b008202740da94170ae1012672885011eed010671385011dad00ee002800103e208bc00a825300721df4002820d1016213458b82791c9d00e600282532616083400e801908e6202c2308e76806700340a9812d23de0712018cdb100620fbc006403183de005430d8aad06ae021c376921d063219940f88041001900be01980168037001478394171c6d00562c7800c8017000400280170016003423a8005002a00342aa85371d4e367c867400b801600247fa400b802e006c142800b050a29a400a401b802e005401780312086003400d800f276100c600b801514d2002a017c017007200541ed803b005e00547498ea900623aac00585a10da218f475740318062002c9148eae8077005c00a83db1d5a00be050800c802b012401d8049002a00bca0890551d4a006ca088001001617a48bf82c12225012600a90cd06ba435200ac04900760054017c00b057e444200ac0050076443488790550002002c0048015105200ba01dc023001500e600b8039001a504401d80231d4900ee0148023282200042f490cd05c608740278019022e00aa01cc017007200ec00290cf0002001401594111d4e00641718537043900ee0028c3d2232001486782e3186e0a84a08814d20ae3a9c29b801b043900e600b803b14d200e201dc00b0073504401d803905522db40db4039801a4354a088ab1057e00e486b403b800a4354a088e9321a6000416d82a9176e006c00682bf208500e601c90430b42) (q (ReplayFast.packedGroup 1 0x140018009006d002e0018009000e4242004c001001a00540048043001607bc01e81f12822003c117805d047608941c58273062e020421483850026) (ReplayFast.packedGroup 0 0x1838d0012002c0028001000e00341bc8e811fc6281c008801e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40916 : (runProg 6 (evenMask 217) (s40916,get4 s40916 0) p40916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h21 h50 h51 h52 h57 h66 h67 h77 h82 h85 h89 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s40916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3514,(R (R Z7246 u59 59) u89 89),(R u1 Z3 1)⟩,⟨(R u82 Z1027 82),Z4930,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1932,Z5636,Z1932,Z1932⟩,⟨(R u112 Z2474 112),(R Z6624 u59 59),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3716,Z7396,(R Z299 u66 66)⟩,⟨(R Z1333 u18 18),Z5069,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u112 Z2067 112),Z5783,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z6807 u19 19) u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z486,Z4080,(R Z7733 u35 35),Z486⟩,⟨(R u32 Z1530 32),Z5205,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2212 u59 59),Z6028,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3115,Z6922,Z3115,Z3115⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4732,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1653 96),Z5381,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2342,(R Z6288 u59 59),Z2342,Z2342⟩,⟨Z3317,(R Z7097 u19 19),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z146,Z3557,Z7271,Z146⟩,⟨(R u82 Z1134 82),Z4981,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1960,Z5659,Z1960,Z1960⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6688,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z336,Z3817,(R (R Z7597 u19 19) u35 35),Z336⟩,⟨Z1406,Z5117,Z1406,Z1406⟩,⟨Z2119,Z5816,Z2119,Z2119⟩,⟨(R u113 Z2933 113),(R Z6838 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z517,Z4184,(R Z7766 u59 59),Z517⟩,⟨Z1570,Z5240,Z1570,Z1570⟩,⟨Z2234,Z6090,Z2234,Z2234⟩,⟨Z3153,(R (R Z6983 u35 35) u89 89),Z3153,Z3153⟩⟩,⟨⟨(R Z721 u77 77),Z4770,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5464,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2364 48),(R (R Z6444 u19 19) u59 59),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,(R Z7128 u35 35),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3618,(R Z7331 u19 19),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1195 u85 85),Z5013,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2001 u55 55),Z5720,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u113 Z2724 113),Z6731,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z365,Z3868,(R (R Z7625 u19 19) u59 59),Z365⟩,⟨(R u32 Z1432 32),Z5146,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2156,Z5862,Z2156,Z2156⟩,⟨Z2988,Z6860,Z2988,Z2988⟩⟩,⟨⟨Z542,Z4436,(R (R Z7796 u35 35) u59 59),Z542⟩,⟨(R u96 Z1603 96),Z5265,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2259 48),Z6170,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3191,(R (R Z7007 u35 35) u59 59),Z3191,Z3191⟩⟩,⟨⟨(R Z772 u77 77),Z4834,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1845,Z5589,Z1845,Z1845⟩,⟨(R u48 Z2406 48),(R (R Z6528 u59 59) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3397,Z7151,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3672,(R Z7362 u35 35),(R Z270 u5 5)⟩,⟨(R u96 Z1242 96),Z5046,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2022 119),Z5745,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2780,Z6756,Z2780,Z2780⟩⟩,⟨⟨Z405,Z3884,(R (R (R Z7703 u35 35) u59 59) u89 89),Z405⟩,⟨(R u13 Z1482 13),Z5178,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2178,Z5951,Z2178,Z2178⟩,⟨(R Z3046 u115 115),Z6894,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z590,Z4596,Z590,Z590⟩,⟨(R u32 Z1636 32),Z5293,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u13 Z2305 13),Z6224,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R u119 Z3251 119),Z7045,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4912,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5616,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2456 48),(R Z6569 u35 35),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3443,(R Z7186 u59 59),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3522,Z7250,(R u65 Z32 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4934,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1945,Z5642,Z1945,Z1945⟩,⟨(R u112 Z2478 112),Z6633,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z308,Z3739,(R (R Z7580 u19 19) u89 89),Z308⟩,⟨(R u82 Z1351 82),Z5073,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2074 112),Z5788,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u52 Z2852 52),(R Z6811 u19 19),(R u52 Z2852 52),(R u52 Z2852 52)⟩⟩,⟨⟨Z492,Z4100,(R (R Z7739 u35 35) u59 59),Z492⟩,⟨(R u32 Z1534 32),Z5217,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2219,Z6036,Z2219,Z2219⟩,⟨Z3132,Z6929,Z3132,Z3132⟩⟩,⟨⟨(R u13 Z677 13),Z4737,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1657 96),Z5411,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2346 u77 77),(R (R Z6408 u19 19) u89 89),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3321,(R Z7102 u19 19),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z153,Z3564,Z7286,Z153⟩,⟨(R u82 Z1140 82),Z4985,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1968,Z5690,Z1968,Z1968⟩,⟨(R u52 (R u51 Z2636 51) 52),Z6714,(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩⟩,⟨⟨Z346,Z3831,(R (R (R Z7603 u19 19) u35 35) u59 59),Z346⟩,⟨(R Z1410 u89 89),Z5122,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2128,Z5829,Z2128,Z2128⟩,⟨Z2958,Z6843,Z2958,Z2958⟩⟩,⟨⟨Z521,Z4212,(R Z7771 u35 35),Z521⟩,⟨(R u32 Z1575 32),Z5245,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2238,Z6102,Z2238,Z2238⟩,⟨Z3158,(R (R Z6990 u59 59) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u13 Z736 13),Z4775,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5480,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2378 112),(R (R Z6497 u35 35) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,(R Z7135 u59 59),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3635,(R Z7346 u89 89),(R u65 Z221 65)⟩,⟨(R u32 Z1209 32),Z5022,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z5727,Z2007,Z2007⟩,⟨Z2750,Z6738,Z2750,Z2750⟩⟩,⟨⟨Z378,Z3872,(R (R Z7632 u19 19) u59 59),Z378⟩,⟨(R u96 Z1446 96),Z5152,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2161,Z5866,Z2161,Z2161⟩,⟨(R Z2996 u114 114),Z6866,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z550,Z4508,(R Z7815 u59 59),Z550⟩,⟨(R u96 Z1607 96),Z5270,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2273 112),(R Z6191 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3205,Z7017,Z3205,Z3205⟩⟩,⟨⟨Z777,Z4855,Z777,Z777⟩,⟨Z1853,Z5602,Z1853,Z1853⟩,⟨(R u48 Z2410 48),(R Z6536 u35 35),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3417,Z7157,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z277,Z3684,(R (R Z7368 u35 35) u59 59),Z277⟩,⟨Z1255,Z5053,Z1255,Z1255⟩,⟨(R u48 Z2032 48),Z5749,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2785 u114 114),(R Z6762 u59 59),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3980,(R Z7709 u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5185,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2182,Z5962,Z2182,Z2182⟩,⟨(R Z3051 u115 115),Z6901,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z600,Z4620,Z600,Z600⟩,⟨(R u32 Z1640 32),Z5304,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2312,(R Z6242 u19 19),Z2312,Z2312⟩,⟨(R u119 Z3255 119),(R Z7051 u59 59),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4916,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1905,Z5622,Z1905,Z1905⟩,⟨(R u48 Z2461 48),(R Z6574 u35 35),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3449,(R Z7219 u19 19),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3530,(R Z7258 u35 35),(R u1 Z39 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4947,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1951,Z5646,Z1951,Z1951⟩,⟨(R u112 Z2482 112),(R Z6648 u59 59),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z321 u5 5),Z3760,(R (R (R Z7586 u19 19) u59 59) u89 89),(R Z321 u5 5)⟩,⟨Z1363,Z5091,Z1363,Z1363⟩,⟨(R (R Z2105 u9 9) u33 33),Z5805,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2869 119),(R Z6817 u19 19),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z501,Z4124,(R Z7746 u59 59),Z501⟩,⟨(R u96 Z1548 96),Z5225,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2226,(R Z6058 u89 89),Z2226,Z2226⟩,⟨Z3141,(R (R Z6962 u19 19) u35 35),Z3141,Z3141⟩⟩,⟨⟨Z697,Z4754,Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5429,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2350 48),(R (R Z6414 u19 19) u35 35),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,(R Z7118 u89 89),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z162,Z3575,(R (R Z7321 u19 19) u89 89),Z162⟩,⟨(R u21 Z1162 21),Z5002,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1972,Z5706,Z1972,Z1972⟩,⟨(R u52 Z2646 52),Z6721,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨(R Z351 u67 67),Z3854,(R Z7609 u19 19),(R Z351 u67 67)⟩,⟨(R u32 Z1418 32),Z5138,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2134,Z5844,Z2134,Z2134⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6848 u35 35),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z531,Z4232,(R Z7777 u35 35),Z531⟩,⟨(R u32 Z1579 32),Z5256,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2242,(R Z6126 u89 89),Z2242,Z2242⟩,⟨Z3175,Z6996,Z3175,Z3175⟩⟩,⟨⟨(R u13 Z740 13),Z4779,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R Z1812 u115 115),Z5505,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2388 112),(R Z6502 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3380,(R Z7140 u35 35),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z247,Z3654,(R Z7352 u89 89),Z247⟩,⟨(R u32 Z1218 32),Z5028,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z5733,Z2014,Z2014⟩,⟨(R (R Z2759 u50 50) u53 53),Z6743,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z385,Z3876,(R Z7692 u89 89),Z385⟩,⟨(R u96 Z1456 96),Z5160,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2166,Z5870,Z2166,Z2166⟩,⟨Z3029,Z6877,Z3029,Z3029⟩⟩,⟨⟨(R Z559 u67 67),Z4536,(R Z7830 u59 59),(R Z559 u67 67)⟩,⟨(R u32 Z1628 32),Z5274,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2280 112),(R Z6198 u35 35),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3210,Z7030,Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4875,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1866,Z5606,Z1866,Z1866⟩,⟨(R u112 Z2430 112),Z6543,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3427,(R Z7175 u19 19),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z287,Z3701,Z7374,Z287⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5060,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z5758,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2822 119),Z6769,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z472,Z4028,(R Z7715 u89 89),Z472⟩,⟨(R (R Z1516 u77 77) u85 85),Z5193,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2186,Z5990,Z2186,Z2186⟩,⟨Z3094,(R Z6908 u35 35),Z3094,Z3094⟩⟩,⟨⟨Z616,Z4664,Z616,Z616⟩,⟨(R u96 Z1645 96),Z5309,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2316,(R Z6258 u35 35),Z2316,Z2316⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7059 u35 35),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4922,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1919,Z5627,Z1919,Z1919⟩,⟨(R u48 Z2465 48),(R (R Z6594 u35 35) u59 59),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3455,(R (R Z7225 u19 19) u59 59),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3542,(R Z7264 u35 35),(R u1 Z89 1)⟩,⟨(R u21 Z1104 21),Z4969,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1956,Z5652,Z1956,Z1956⟩,⟨(R u112 Z2487 112),Z6680,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z329,Z3764,(R Z7590 u19 19),Z329⟩,⟨Z1395,Z5104,Z1395,Z1395⟩,⟨Z2110,Z5811,Z2110,Z2110⟩,⟨(R u113 Z2921 113),(R Z6832 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z509 u66 66),Z4156,(R Z7752 u59 59),(R Z509 u66 66)⟩,⟨(R u96 Z1558 96),Z5233,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2230,(R Z6068 u35 35),Z2230,Z2230⟩,⟨Z3147,(R Z6968 u19 19),Z3147,Z3147⟩⟩,⟨⟨Z717,Z4761,Z717,Z717⟩,⟨Z1725,Z5460,Z1725,Z1725⟩,⟨(R u48 Z2360 48),(R Z6422 u19 19),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,(R Z7123 u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z184,Z3614,(R Z7325 u19 19),Z184⟩,⟨Z1191,Z5006,Z1191,Z1191⟩,⟨Z1976,Z5713,Z1976,Z1976⟩,⟨(R u113 Z2712 113),Z6726,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z356,Z3861,(R Z7615 u19 19),Z356⟩,⟨(R u32 Z1425 32),Z5142,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2144,Z5855,Z2144,Z2144⟩,⟨Z2978,(R (R Z6854 u35 35) u59 59),Z2978,Z2978⟩⟩,⟨⟨(R Z536 u9 9),Z4344,(R (R Z7789 u35 35) u59 59),(R Z536 u9 9)⟩,⟨(R u96 Z1599 96),Z5261,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2249 48),Z6158,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3182,(R Z7001 u35 35),Z3182,Z3182⟩⟩,⟨⟨Z767,Z4802,Z767,Z767⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨(R u48 Z2402 48),(R Z6514 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3392,Z7145,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z263,Z3665,Z7357,Z263⟩,⟨(R u96 Z1235 96),Z5037,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,Z5738,Z2018,Z2018⟩,⟨Z2770,(R Z6751 u19 19),Z2770,Z2770⟩⟩,⟨⟨Z400,Z3880,(R (R Z7697 u35 35) u89 89),Z400⟩,⟨(R u21 (R u13 Z1474 13) 21),Z5172,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨Z2171,Z5883,Z2171,Z2171⟩,⟨Z3037,(R Z6888 u19 19),Z3037,Z3037⟩⟩,⟨⟨(R Z564 u67 67),Z4568,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1632 32),Z5281,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2287 112),Z6206,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3234 u59 59),(R Z7040 u19 19),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4907,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1870 u116 116),Z5612,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2434 112),Z6558,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,Z7180,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3708,Z7380,(R Z294 u66 66)⟩,⟨(R Z1328 u18 18),Z5065,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u112 Z2058 112),Z5772,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2829 119),Z6774,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z478,Z4052,(R Z7726 u89 89),Z478⟩,⟨(R u32 Z1520 32),Z5198,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2193,(R Z5996 u35 35),Z2193,Z2193⟩,⟨(R Z3104 u116 116),(R Z6915 u59 59),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u13 Z628 13),Z4692,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1649 96),Z5369,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2332,Z6276,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7065,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u82 Z1017 82),Z4926,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1924,Z5632,Z1924,Z1924⟩,⟨(R u48 Z2469 48),Z6604,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3465,(R Z7240 u89 89),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3517,(R Z7247 u89 89),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u82 Z1029 82),Z4931,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1934,Z5637,Z1934,Z1934⟩,⟨(R u112 Z2475 112),Z6625,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z300,Z3719,(R Z7397 u59 59),Z300⟩,⟨(R u82 Z1347 82),Z5070,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u112 Z2070 112),Z5784,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6808 u19 19),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z488,Z4088,(R Z7734 u35 35),Z488⟩,⟨(R u32 Z1531 32),Z5211,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2214 u35 35) u59 59),Z6030,(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨Z3121,(R Z6923 u35 35),Z3121,Z3121⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4733,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1654 96),Z5387,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2343 u77 77),Z6290,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3318,(R (R Z7098 u19 19) u35 35),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z148,Z3559,Z7273,Z148⟩,⟨Z1137,Z4982,Z1137,Z1137⟩,⟨Z1963,Z5661,Z1963,Z1963⟩,⟨(R u52 (R u51 Z2633 51) 52),Z6708,(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩⟩,⟨⟨Z340,Z3823,(R (R Z7598 u19 19) u35 35),Z340⟩,⟨(R Z1407 u89 89),Z5118,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2121,Z5818,Z2121,Z2121⟩,⟨(R u113 Z2936 113),(R Z6839 u35 35),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z518,Z4188,Z7767,Z518⟩,⟨Z1572,Z5241,Z1572,Z1572⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨Z3155,(R Z6985 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z723,Z4771,Z723,Z723⟩,⟨(R (R Z1737 u33 33) u50 50),Z5470,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),(R Z6446 u19 19),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3351,Z7129,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3619,(R Z7343 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨Z1201,Z5014,Z1201,Z1201⟩,⟨(R (R Z2002 u35 35) u55 55),Z5721,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2734,Z6732,Z2734,Z2734⟩⟩,⟨⟨Z366,Z3869,(R Z7626 u19 19),Z366⟩,⟨(R u96 Z1440 96),Z5147,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2157,Z5863,Z2157,Z2157⟩,⟨Z2991,(R Z6861 u59 59),Z2991,Z2991⟩⟩,⟨⟨Z544,Z4464,Z7800,Z544⟩,⟨(R u96 Z1604 96),Z5266,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2260 48),(R Z6182 u19 19),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3192,(R Z7008 u35 35),Z3192,Z3192⟩⟩,⟨⟨(R Z773 u77 77),Z4850,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1846,Z5590,Z1846,Z1846⟩,⟨(R u48 Z2407 48),(R Z6530 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3399,Z7153,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3675,(R Z7363 u35 35),(R Z272 u5 5)⟩,⟨(R u96 Z1244 96),Z5049,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2023 119),Z5746,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2781 u114 114),Z6757,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R (R Z7704 u35 35) u89 89),(R u65 Z434 65)⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5181,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2179,Z5954,Z2179,Z2179⟩,⟨(R Z3047 u115 115),Z6896,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z591,Z4600,Z591,Z591⟩,⟨(R u32 Z1637 32),Z5296,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2306,(R Z6226 u59 59),Z2306,Z2306⟩,⟨(R u119 Z3252 119),Z7046,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4913,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5618,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2457 48),(R Z6570 u35 35),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3445,(R (R Z7216 u19 19) u89 89),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3524,(R Z7255 u59 59),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4935,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1946,Z5643,Z1946,Z1946⟩,⟨(R u112 Z2479 112),Z6641,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z309,Z3756,(R (R Z7581 u19 19) u89 89),Z309⟩,⟨(R u82 Z1353 82),Z5077,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u112 Z2076 112),Z5797,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u52 Z2853 52),(R Z6813 u19 19),(R u52 Z2853 52),(R u52 Z2853 52)⟩⟩,⟨⟨Z495,Z4104,(R Z7740 u35 35),Z495⟩,⟨(R u32 Z1535 32),Z5218,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2223,Z6038,Z2223,Z2223⟩,⟨Z3133,Z6931,Z3133,Z3133⟩⟩,⟨⟨(R u13 Z678 13),Z4740,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1658 96),Z5412,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2347 u77 77),(R Z6409 u19 19),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3323,(R Z7104 u19 19),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z154,Z3566,(R Z7290 u59 59),Z154⟩,⟨Z1141,Z4986,Z1141,Z1141⟩,⟨Z1969,Z5692,Z1969,Z1969⟩,⟨(R u52 (R u51 Z2637 51) 52),Z6715,(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩⟩,⟨⟨(R Z347 u67 67),Z3832,(R (R Z7604 u19 19) u35 35),(R Z347 u67 67)⟩,⟨(R Z1412 u89 89),Z5126,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2130,Z5830,Z2130,Z2130⟩,⟨Z2959,Z6845,Z2959,Z2959⟩⟩,⟨⟨Z522,Z4216,(R Z7773 u35 35),Z522⟩,⟨(R u32 Z1576 32),Z5247,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2239,Z6106,Z2239,Z2239⟩,⟨Z3163,(R Z6991 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u13 Z737 13),Z4776,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5489,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2385 112),(R (R Z6498 u35 35) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3373,Z7136,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3637,(R Z7348 u89 89),(R u65 Z227 65)⟩,⟨(R u32 Z1212 32),Z5024,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2009 119),Z5728,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2754,(R Z6739 u35 35),Z2754,Z2754⟩⟩,⟨⟨Z379,Z3873,(R (R Z7688 u35 35) u89 89),Z379⟩,⟨(R u96 Z1450 96),Z5156,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2162,Z5867,Z2162,Z2162⟩,⟨(R Z2997 u114 114),(R Z6867 u59 59),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z551,Z4512,(R Z7817 u59 59),Z551⟩,⟨(R u96 Z1608 96),Z5271,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2274 112),(R Z6192 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3206,Z7019,Z3206,Z3206⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4865,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1857,Z5603,Z1857,Z1857⟩,⟨(R u48 Z2411 48),Z6538,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3418,(R Z7170 u59 59),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z281,Z3688,(R Z7369 u35 35),Z281⟩,⟨(R (R Z1275 u9 9) u17 17),Z5054,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2035 48),Z5750,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2786 u114 114),Z6763,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z459,Z3984,(R (R Z7710 u59 59) u89 89),Z459⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5186,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2183,Z5964,Z2183,Z2183⟩,⟨(R Z3075 u59 59),(R Z6904 u19 19),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z612,Z4632,Z612,Z612⟩,⟨(R u32 Z1642 32),Z5305,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u13 Z2313 13),(R Z6244 u19 19),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3256,(R Z7055 u19 19),Z3256,Z3256⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4919,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1906,Z5623,Z1906,Z1906⟩,⟨(R u48 Z2462 48),(R Z6584 u35 35),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3451,(R Z7220 u19 19),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3531,(R Z7260 u35 35),(R u1 Z40 1)⟩,⟨Z1095,Z4966,Z1095,Z1095⟩,⟨Z1953,Z5647,Z1953,Z1953⟩,⟨(R u112 Z2483 112),Z6649,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3761,(R (R Z7587 u19 19) u89 89),(R Z323 u5 5)⟩,⟨(R Z1381 u19 19),Z5093,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5807,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2870 119),(R Z6829 u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z504,Z4140,Z7747,Z504⟩,⟨(R u96 Z1549 96),Z5228,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2227,(R Z6060 u89 89),Z2227,Z2227⟩,⟨Z3143,(R Z6963 u19 19),Z3143,Z3143⟩⟩,⟨⟨Z714,Z4755,Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5430,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2351 48),(R (R Z6416 u19 19) u35 35),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,(R (R Z7119 u35 35) u89 89),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z163,Z3578,(R Z7322 u19 19),Z163⟩,⟨(R (R Z1173 u19 19) u55 55),Z5003,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1973,Z5708,Z1973,Z1973⟩,⟨(R u52 Z2647 52),(R Z6722 u35 35),(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨(R Z352 u67 67),Z3858,(R (R Z7610 u19 19) u59 59),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),Z5139,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2135,Z5848,Z2135,Z2135⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6849 u35 35),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z532,Z4236,(R Z7779 u35 35),Z532⟩,⟨(R u32 Z1580 32),Z5258,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2243 48),Z6130,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3179,Z6998,Z3179,Z3179⟩⟩,⟨⟨Z741,Z4780,Z741,Z741⟩,⟨(R (R Z1814 u67 67) u115 115),Z5508,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2389 112),(R Z6504 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3382,(R Z7142 u35 35),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z259,Z3656,(R Z7353 u35 35),Z259⟩,⟨(R u32 Z1221 32),Z5031,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2015 119),Z5734,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2762,Z6745,Z2762,Z2762⟩⟩,⟨⟨Z386,Z3877,(R Z7694 u89 89),Z386⟩,⟨(R u96 Z1457 96),Z5163,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2167,Z5871,Z2167,Z2167⟩,⟨Z3031,(R Z6881 u59 59),Z3031,Z3031⟩⟩,⟨⟨(R Z560 u67 67),Z4540,(R Z7832 u59 59),(R Z560 u67 67)⟩,⟨(R u32 Z1629 32),Z5275,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2281 112),Z6201,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,(R Z7034 u59 59),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4900,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1867 u116 116),Z5608,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2431 112),Z6549,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3432,(R Z7177 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z288,Z3703,(R Z7375 u59 59),Z288⟩,⟨Z1307,Z5062,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z5759,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2823 119),(R Z6770 u35 35),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z473,Z4032,(R (R Z7716 u59 59) u89 89),Z473⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5195,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2187,(R Z5993 u35 35),Z2187,Z2187⟩,⟨(R Z3100 u116 116),Z6909,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z617,Z4668,Z617,Z617⟩,⟨(R u96 Z1646 96),Z5310,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2326,Z6262,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7060,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z989,Z4923,Z989,Z989⟩,⟨Z1920,Z5628,Z1920,Z1920⟩,⟨(R u48 Z2466 48),(R (R Z6596 u35 35) u59 59),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3456,(R Z7226 u19 19),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3543,Z7265,(R u1 Z90 1)⟩,⟨(R u21 Z1105 21),Z4974,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1957,Z5655,Z1957,Z1957⟩,⟨(R u113 Z2515 113),(R Z6684 u59 59),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z330,Z3810,(R Z7594 u19 19),Z330⟩,⟨Z1403,Z5108,Z1403,Z1403⟩,⟨Z2113,Z5813,Z2113,Z2113⟩,⟨(R u113 Z2924 113),(R Z6834 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z510 u66 66),Z4164,Z7753,(R Z510 u66 66)⟩,⟨(R u96 Z1559 96),Z5236,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2231,Z6074,Z2231,Z2231⟩,⟨Z3150,(R (R Z6969 u19 19) u59 59),Z3150,Z3150⟩⟩,⟨⟨(R Z718 u77 77),Z4762,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1730,Z5461,Z1730,Z1730⟩,⟨(R u48 Z2361 48),(R Z6432 u19 19),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,(R Z7125 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z185,Z3615,(R Z7327 u19 19),Z185⟩,⟨(R u119 Z1192 119),Z5007,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1977,Z5715,Z1977,Z1977⟩,⟨(R u113 Z2713 113),Z6728,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z3863,(R (R Z7616 u19 19) u59 59),Z357⟩,⟨(R u32 Z1426 32),Z5143,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2145,Z5857,Z2145,Z2145⟩,⟨Z2982,(R Z6855 u35 35),Z2982,Z2982⟩⟩,⟨⟨(R Z538 u9 9),Z4396,(R Z7790 u35 35),(R Z538 u9 9)⟩,⟨(R u96 Z1600 96),Z5262,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2253 48),Z6160,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3184,(R Z7002 u35 35),Z3184,Z3184⟩⟩,⟨⟨Z769,Z4810,Z769,Z769⟩,⟨(R u52 Z1832 52),Z5582,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u48 Z2403 48),(R Z6521 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,Z7147,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z264,Z3666,Z7359,Z264⟩,⟨(R u96 Z1236 96),Z5041,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2019 119),Z5739,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2774,(R Z6753 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z401,Z3881,(R (R Z7698 u35 35) u89 89),Z401⟩,⟨(R u13 Z1476 13),Z5173,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2172,Z5942,Z2172,Z2172⟩,⟨Z3038,(R Z6890 u89 89),Z3038,Z3038⟩⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨(R u32 Z1633 32),Z5283,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2295,Z6213,Z2295,Z2295⟩,⟨(R Z3235 u55 55),(R Z7042 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u82 Z920 82),Z4908,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1871,Z5613,Z1871,Z1871⟩,⟨(R u112 Z2435 112),Z6560,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,Z7181,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3710,(R Z7381 u59 59),(R Z295 u66 66)⟩,⟨(R Z1329 u18 18),Z5066,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u112 Z2061 112),Z5779,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2833 119),Z6776,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z481 u9 9),Z4056,(R (R Z7730 u59 59) u89 89),(R Z481 u9 9)⟩,⟨(R u32 Z1521 32),Z5199,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2202,Z6002,Z2202,Z2202⟩,⟨Z3105,Z6916,Z3105,Z3105⟩⟩,⟨⟨(R u13 Z634 13),Z4704,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1650 96),Z5371,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2333,Z6282,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7066 u59 59),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u82 Z1018 82),Z4927,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1927,Z5633,Z1927,Z1927⟩,⟨(R u48 Z2471 48),Z6609,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3467,(R Z7241 u89 89),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3519,(R Z7248 u35 35),(R u65 Z28 65)⟩,⟨(R Z1040 u116 116),Z4932,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨(R u112 Z2476 112),Z6626,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z305,Z3724,(R (R Z7578 u19 19) u89 89),Z305⟩,⟨(R u82 Z1348 82),Z5071,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2071 112),Z5785,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z6809 u19 19) u35 35),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z489,Z4092,(R Z7736 u35 35),Z489⟩,⟨(R u32 Z1532 32),Z5212,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2217,Z6034,Z2217,Z2217⟩,⟨(R (R Z3130 u53 53) u57 57),Z6924,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z671,Z4734,Z671,Z671⟩,⟨(R u96 Z1655 96),Z5389,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2344 u77 77),Z6292,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3319,(R Z7099 u19 19),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z150,Z3560,(R Z7276 u59 59),Z150⟩,⟨(R u82 Z1138 82),Z4983,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1966,Z5678,Z1966,Z1966⟩,⟨(R u52 (R u51 Z2634 51) 52),(R Z6712 u59 59),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩⟩,⟨⟨Z341,Z3829,(R (R Z7600 u19 19) u35 35),Z341⟩,⟨(R Z1408 u89 89),Z5120,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2122,Z5820,Z2122,Z2122⟩,⟨(R Z2942 u89 89),Z6840,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z519,Z4196,(R Z7768 u59 59),Z519⟩,⟨(R u32 Z1573 32),Z5242,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2236,Z6098,Z2236,Z2236⟩,⟨Z3156,(R Z6987 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z724,Z4773,Z724,Z724⟩,⟨Z1749,Z5476,Z1749,Z1749⟩,⟨(R u112 Z2376 112),(R Z6448 u19 19),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3352,Z7130,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3620,(R (R Z7344 u35 35) u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z5019,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2004,Z5722,Z2004,Z2004⟩,⟨Z2748,(R Z6735 u19 19),Z2748,Z2748⟩⟩,⟨⟨Z372,Z3870,(R (R Z7630 u19 19) u59 59),Z372⟩,⟨(R u96 Z1444 96),Z5150,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2158,Z5864,Z2158,Z2158⟩,⟨(R Z2993 u114 114),Z6862,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z545,Z4468,(R Z7801 u59 59),Z545⟩,⟨(R u96 Z1605 96),Z5267,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2261 48),(R Z6184 u19 19),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3193,Z7013,Z3193,Z3193⟩⟩,⟨⟨(R Z774 u77 77),Z4852,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1848,Z5600,Z1848,Z1848⟩,⟨(R u48 Z2408 48),(R Z6532 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3412,Z7155,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z275,Z3677,(R Z7365 u35 35),Z275⟩,⟨(R u96 Z1245 96),Z5050,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,Z5747,Z2025,Z2025⟩,⟨(R Z2782 u114 114),Z6759,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R Z7705 u89 89),(R u65 Z441 65)⟩,⟨(R u21 Z1484 21),Z5183,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2180,Z5956,Z2180,Z2180⟩,⟨(R Z3049 u115 115),Z6898,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z593,Z4604,Z593,Z593⟩,⟨(R u32 Z1638 32),Z5298,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2307,Z6230,Z2307,Z2307⟩,⟨Z3253,Z7048,Z3253,Z3253⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4914,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1899,Z5619,Z1899,Z1899⟩,⟨(R u48 Z2458 48),(R Z6572 u35 35),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3446,(R Z7217 u19 19),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3525,Z7256,(R u1 Z36 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4936,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1948,Z5644,Z1948,Z1948⟩,⟨(R u112 Z2480 112),Z6644,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z310,Z3758,(R (R Z7583 u19 19) u89 89),Z310⟩,⟨(R Z1356 u89 89),Z5083,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2083,Z5800,Z2083,Z2083⟩,⟨(R u52 Z2859 52),(R Z6815 u19 19),(R u52 Z2859 52),(R u52 Z2859 52)⟩⟩,⟨⟨Z497,Z4116,Z7741,Z497⟩,⟨(R u96 Z1546 96),Z5220,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2224,Z6040,Z2224,Z2224⟩,⟨Z3134,(R (R Z6960 u19 19) u89 89),Z3134,Z3134⟩⟩,⟨⟨(R u13 Z679 13),Z4744,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5414,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2348,(R Z6410 u19 19),Z2348,Z2348⟩,⟨Z3324,(R (R Z7105 u19 19) u59 59),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z158,Z3569,Z7291,Z158⟩,⟨(R Z1145 u85 85),Z4990,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1970,Z5704,Z1970,Z1970⟩,⟨(R u52 (R u51 Z2638 51) 52),(R Z6718 u19 19),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩⟩,⟨⟨(R Z348 u67 67),Z3842,(R Z7605 u19 19),(R Z348 u67 67)⟩,⟨Z1413,Z5127,Z1413,Z1413⟩,⟨Z2131,Z5834,Z2131,Z2131⟩,⟨Z2962,(R Z6846 u59 59),Z2962,Z2962⟩⟩,⟨⟨Z529,Z4220,(R (R Z7774 u35 35) u59 59),Z529⟩,⟨(R u32 Z1577 32),Z5250,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2240,(R Z6118 u19 19),Z2240,Z2240⟩,⟨Z3165,(R Z6992 u35 35),Z3165,Z3165⟩⟩,⟨⟨(R u13 Z738 13),Z4777,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5499,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2386 112),(R (R Z6500 u35 35) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3375,(R Z7137 u35 35),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3639,(R Z7350 u89 89),(R u65 Z233 65)⟩,⟨(R u32 Z1215 32),Z5026,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z5730,Z2010,Z2010⟩,⟨(R (R Z2755 u50 50) u53 53),Z6740,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z3874,(R Z7689 u89 89),Z380⟩,⟨(R u96 Z1451 96),Z5158,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2164,Z5868,Z2164,Z2164⟩,⟨(R Z2998 u114 114),Z6868,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z554,Z4520,(R Z7825 u59 59),Z554⟩,⟨Z1624,Z5272,Z1624,Z1624⟩,⟨(R u112 Z2275 112),Z6193,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,(R Z7020 u59 59),Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4872,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1859,Z5604,Z1859,Z1859⟩,⟨(R u112 Z2428 112),Z6541,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3420,Z7171,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z282,Z3697,Z7370,Z282⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5057,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5751,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2816 119),(R Z6766 u19 19),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z470,Z4008,(R Z7711 u89 89),Z470⟩,⟨(R (R Z1514 u85 85) u89 89),Z5189,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2184,Z5966,Z2184,Z2184⟩,⟨Z3081,(R Z6906 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z613,Z4652,Z613,Z613⟩,⟨(R u96 Z1643 96),Z5306,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u13 Z2314 13),(R Z6250 u89 89),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3260,(R Z7057 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4920,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1911,Z5624,Z1911,Z1911⟩,⟨(R u48 Z2463 48),(R Z6590 u35 35),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3452,(R Z7222 u19 19),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3533,(R Z7262 u35 35),(R u1 Z42 1)⟩,⟨(R u21 Z1098 21),Z4967,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1954,Z5649,Z1954,Z1954⟩,⟨(R u112 Z2484 112),Z6650,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3762,(R (R Z7588 u19 19) u35 35),(R Z326 u5 5)⟩,⟨(R (R Z1385 u19 19) u59 59),Z5097,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5808,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2876 119),(R (R Z6830 u35 35) u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z506 u66 66),Z4148,Z7749,(R Z506 u66 66)⟩,⟨(R u96 Z1556 96),Z5230,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2228,Z6062,Z2228,Z2228⟩,⟨Z3144,(R Z6964 u19 19),Z3144,Z3144⟩⟩,⟨⟨Z715,Z4757,Z715,Z715⟩,⟨Z1712,Z5455,Z1712,Z1712⟩,⟨(R u48 Z2352 48),(R Z6417 u19 19),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R Z7120 u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z164,Z3579,(R (R Z7323 u19 19) u35 35),Z164⟩,⟨Z1180,Z5004,Z1180,Z1180⟩,⟨Z1974,Z5710,Z1974,Z1974⟩,⟨(R u52 Z2648 52),Z6723,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z353,Z3859,(R Z7611 u19 19),Z353⟩,⟨(R u32 Z1420 32),Z5140,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2136,Z5849,Z2136,Z2136⟩,⟨Z2973,(R Z6851 u35 35),Z2973,Z2973⟩⟩,⟨⟨(R Z533 u9 9),Z4248,(R (R Z7780 u35 35) u59 59),(R Z533 u9 9)⟩,⟨(R u32 Z1581 32),Z5259,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2247 48),(R Z6134 u35 35),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3180,(R Z6999 u59 59),Z3180,Z3180⟩⟩,⟨⟨Z744,Z4782,Z744,Z744⟩,⟨(R (R Z1815 u67 67) u115 115),Z5535,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2390 112),(R Z6506 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3384,(R (R Z7143 u35 35) u59 59),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z261,Z3661,Z7354,Z261⟩,⟨(R u96 Z1229 96),Z5035,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2016,Z5735,Z2016,Z2016⟩,⟨Z2763,(R Z6746 u59 59),Z2763,Z2763⟩⟩,⟨⟨Z391,Z3878,(R (R Z7695 u59 59) u89 89),Z391⟩,⟨(R u96 Z1458 96),Z5164,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2169,Z5872,Z2169,Z2169⟩,⟨Z3032,(R Z6883 u59 59),Z3032,Z3032⟩⟩,⟨⟨(R Z562 u67 67),Z4556,(R Z7848 u59 59),(R Z562 u67 67)⟩,⟨(R u32 Z1630 32),Z5279,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2285 112),Z6202,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3232 u55 55) u59 59),(R Z7036 u59 59),(R (R Z3232 u55 55) u59 59),(R (R Z3232 u55 55) u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4904,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1868 u116 116),Z5610,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u112 Z2432 112),Z6550,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,Z7178,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z289,Z3704,Z7376,Z289⟩,⟨Z1311,Z5063,Z1311,Z1311⟩,⟨(R u48 Z2048 48),Z5760,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2827 119),Z6771,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z475,Z4044,(R Z7717 u89 89),Z475⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5196,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2188,(R Z5994 u35 35),Z2188,Z2188⟩,⟨Z3101,Z6910,Z3101,Z3101⟩⟩,⟨⟨(R u13 Z621 13),Z4672,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1647 96),Z5363,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2327,Z6266,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7061,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1010 u18 18) u19 19),Z4924,(R (R Z1010 u18 18) u19 19),(R (R Z1010 u18 18) u19 19)⟩,⟨Z1922,Z5629,Z1922,Z1922⟩,⟨(R u48 Z2467 48),(R Z6600 u35 35),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3460,(R Z7238 u89 89),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3553,Z7269,(R u1 Z99 1)⟩,⟨(R Z1121 u18 18),Z4978,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1958,Z5656,Z1958,Z1958⟩,⟨(R u113 Z2516 113),Z6685,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z334,Z3813,(R (R Z7595 u19 19) u59 59),Z334⟩,⟨Z1404,Z5110,Z1404,Z1404⟩,⟨Z2115,Z5814,Z2115,Z2115⟩,⟨(R u113 Z2927 113),(R Z6836 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z511 u66 66),Z4168,(R Z7761 u59 59),(R Z511 u66 66)⟩,⟨(R u96 Z1560 96),Z5237,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2232,Z6076,Z2232,Z2232⟩,⟨Z3151,(R Z6970 u19 19),Z3151,Z3151⟩⟩,⟨⟨(R Z719 u77 77),Z4763,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5462,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),(R Z6438 u19 19),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R (R Z7126 u59 59) u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z186,Z3616,(R Z7329 u19 19),Z186⟩,⟨(R u119 Z1193 119),Z5008,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z1998 u35 35) u55 55),Z5716,(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6729 u59 59),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z359,Z3864,(R Z7617 u19 19),Z359⟩,⟨(R u32 Z1430 32),Z5144,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2146,Z5859,Z2146,Z2146⟩,⟨Z2984,Z6856,Z2984,Z2984⟩⟩,⟨⟨Z539,Z4404,(R (R Z7794 u35 35) u59 59),Z539⟩,⟨(R u96 Z1601 96),Z5263,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2254 48),Z6166,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3189,(R Z7004 u35 35),Z3189,Z3189⟩⟩,⟨⟨Z770,Z4811,Z770,Z770⟩,⟨(R u52 Z1834 52),Z5583,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u48 Z2404 48),(R Z6522 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,Z7149,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z267,Z3668,(R Z7360 u59 59),Z267⟩,⟨(R u96 Z1238 96),Z5042,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2020 119),Z5743,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2775,Z6754,Z2775,Z2775⟩⟩,⟨⟨Z403,Z3882,(R (R Z7700 u35 35) u89 89),Z403⟩,⟨Z1479,Z5176,Z1479,Z1479⟩,⟨Z2176,(R Z5946 u59 59),Z2176,Z2176⟩,⟨Z3041,Z6891,Z3041,Z3041⟩⟩,⟨⟨Z567,Z4584,Z567,Z567⟩,⟨(R u32 Z1634 32),Z5284,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u13 Z2302 13),Z6221,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨(R (R Z3236 u55 55) u59 59),Z7043,(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4910,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1873,Z5614,Z1873,Z1873⟩,⟨(R u112 Z2436 112),Z6566,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3439,Z7183,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3713,Z7382,(R Z296 u66 66)⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨(R u112 Z2064 112),Z5781,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z6777 u59 59),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R Z483 u9 9),Z4064,(R Z7731 u89 89),(R Z483 u9 9)⟩,⟨(R u32 Z1522 32),Z5201,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2210 u35 35) u59 59),Z6018,(R (R Z2210 u35 35) u59 59),(R (R Z2210 u35 35) u59 59)⟩,⟨Z3108,(R Z6919 u19 19),Z3108,Z3108⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4708,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1651 96),Z5372,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2335,Z6284,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7067,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1021,Z4928,Z1021,Z1021⟩,⟨Z1930,Z5634,Z1930,Z1930⟩,⟨(R u112 Z2472 112),Z6617,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,(R Z7243 u89 89),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3521,Z7249,(R u65 Z30 65)⟩,⟨(R u21 Z1044 21),Z4933,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1943,Z5640,Z1943,Z1943⟩,⟨(R u112 Z2477 112),Z6628,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z306,Z3733,(R (R (R Z7579 u19 19) u35 35) u89 89),Z306⟩,⟨(R u82 Z1350 82),Z5072,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u112 Z2073 112),Z5786,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2840,(R Z6810 u19 19),Z2840,Z2840⟩⟩,⟨⟨Z491,Z4096,(R Z7738 u35 35),Z491⟩,⟨(R u32 Z1533 32),Z5213,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2218,Z6035,Z2218,Z2218⟩,⟨(R (R Z3131 u53 53) u57 57),Z6925,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z676 13),Z4736,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1656 96),Z5410,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2345 u77 77),(R (R Z6406 u19 19) u89 89),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3320,(R Z7100 u19 19),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z152,Z3561,Z7277,Z152⟩,⟨(R u82 Z1139 82),Z4984,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1967,Z5682,Z1967,Z1967⟩,⟨(R u52 (R u51 Z2635 51) 52),Z6713,(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩⟩,⟨⟨Z342,Z3830,(R (R Z7602 u19 19) u35 35),Z342⟩,⟨(R Z1409 u89 89),Z5121,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2125,Z5821,Z2125,Z2125⟩,⟨Z2946,Z6841,Z2946,Z2946⟩⟩,⟨⟨Z520,Z4200,(R Z7769 u35 35),Z520⟩,⟨(R u32 Z1574 32),Z5244,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2237,Z6100,Z2237,Z2237⟩,⟨Z3157,(R Z6989 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R u13 Z735 13),Z4774,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R Z1759 u114 114),Z5478,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2377 112),(R Z6494 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,Z7134,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3632,(R Z7345 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z5020,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2006 119),Z5725,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2749,(R Z6737 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z377,Z3871,(R Z7631 u19 19),Z377⟩,⟨(R u96 Z1445 96),Z5151,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2159,Z5865,Z2159,Z2159⟩,⟨(R Z2994 u114 114),Z6864,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z548,Z4488,Z7811,Z548⟩,⟨(R u96 Z1606 96),Z5268,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2269 112),(R Z6190 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3203,(R Z7014 u59 59),Z3203,Z3203⟩⟩,⟨⟨Z775,Z4854,Z775,Z775⟩,⟨Z1851,Z5601,Z1851,Z1851⟩,⟨(R u48 Z2409 48),(R Z6534 u35 35),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3413,(R Z7156 u59 59),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z276,Z3680,(R Z7367 u35 35),Z276⟩,⟨(R u96 Z1247 96),Z5051,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,Z5748,Z2030,Z2030⟩,⟨(R Z2783 u114 114),Z6761,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z3976,(R Z7707 u89 89),(R u65 Z447 65)⟩,⟨(R u13 Z1485 13),Z5184,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2181,Z5958,Z2181,Z2181⟩,⟨(R Z3050 u115 115),(R Z6899 u59 59),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z595,Z4616,Z595,Z595⟩,⟨(R u32 Z1639 32),Z5303,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u13 Z2311 13),Z6232,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨(R u119 Z3254 119),Z7050,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z967,Z4915,Z967,Z967⟩,⟨Z1901,Z5620,Z1901,Z1901⟩,⟨(R u48 Z2460 48),(R Z6573 u35 35),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3447,(R (R Z7218 u19 19) u35 35),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3528,(R Z7257 u35 35),(R u1 Z37 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4941,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1950,Z5645,Z1950,Z1950⟩,⟨(R u112 Z2481 112),(R Z6646 u59 59),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z319,Z3759,(R (R Z7585 u19 19) u89 89),Z319⟩,⟨Z1360,Z5090,Z1360,Z1360⟩,⟨Z2084,Z5801,Z2084,Z2084⟩,⟨(R Z2864 u55 55),(R (R Z6816 u19 19) u59 59),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z498,Z4120,Z7745,Z498⟩,⟨(R u96 Z1547 96),Z5224,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2225,(R Z6050 u19 19),Z2225,Z2225⟩,⟨Z3138,(R Z6961 u19 19),Z3138,Z3138⟩⟩,⟨⟨(R u13 Z680 13),Z4751,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5427,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2349 48),(R (R Z6413 u19 19) u35 35),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3325,(R Z7106 u19 19),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3572,(R Z7292 u59 59),Z159⟩,⟨Z1148,Z4994,Z1148,Z1148⟩,⟨Z1971,Z5705,Z1971,Z1971⟩,⟨(R u52 Z2645 52),(R Z6720 u89 89),(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨(R Z349 u67 67),Z3848,(R Z7607 u19 19),(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),Z5133,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2133,Z5835,Z2133,Z2133⟩,⟨Z2965,Z6847,Z2965,Z2965⟩⟩,⟨⟨Z530,Z4228,(R Z7775 u35 35),Z530⟩,⟨(R u32 Z1578 32),Z5253,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2241,(R Z6120 u19 19),Z2241,Z2241⟩,⟨Z3167,Z6994,Z3167,Z3167⟩⟩,⟨⟨(R u13 Z739 13),Z4778,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1796,Z5501,Z1796,Z1796⟩,⟨(R u112 Z2387 112),(R Z6501 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3378,(R Z7138 u35 35),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3641,(R (R Z7351 u59 59) u89 89),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1216 32),Z5027,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2013 119),Z5732,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6741,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z3875,(R Z7690 u89 89),Z383⟩,⟨(R u96 Z1452 96),Z5159,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2165,Z5869,Z2165,Z2165⟩,⟨Z3026,(R Z6876 u59 59),Z3026,Z3026⟩⟩,⟨⟨Z557,Z4528,Z7826,Z557⟩,⟨(R u32 Z1627 32),Z5273,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2279 112),Z6194,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3208,Z7021,Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4873,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1865 u116 116),Z5605,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2429 112),Z6542,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3424,(R Z7172 u59 59),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z283,Z3699,Z7372,Z283⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5058,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z5757,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2821 119),(R Z6768 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z471,Z4012,(R Z7713 u89 89),Z471⟩,⟨(R (R Z1515 u77 77) u89 89),Z5192,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2185,(R Z5986 u89 89),Z2185,Z2185⟩,⟨Z3082,Z6907,Z3082,Z3082⟩⟩,⟨⟨Z614,Z4656,Z614,Z614⟩,⟨(R u96 Z1644 96),Z5308,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u13 Z2315 13),Z6254,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3264,Z7058,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4921,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1918,Z5625,Z1918,Z1918⟩,⟨(R u48 Z2464 48),(R Z6592 u35 35),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3454,(R Z7224 u19 19),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3540,(R (R Z7263 u35 35) u59 59),(R u1 Z44 1)⟩,⟨(R u21 Z1099 21),Z4968,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1955,Z5650,Z1955,Z1955⟩,⟨(R u112 Z2485 112),Z6652,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z328,Z3763,(R Z7589 u19 19),Z328⟩,⟨Z1394,Z5100,Z1394,Z1394⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5809,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2892 u116 116),(R Z6831 u89 89),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z507 u66 66),Z4152,Z7751,(R Z507 u66 66)⟩,⟨(R u96 Z1557 96),Z5231,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2229,Z6064,Z2229,Z2229⟩,⟨Z3145,(R Z6966 u19 19),Z3145,Z3145⟩⟩,⟨⟨Z716,Z4760,Z716,Z716⟩,⟨Z1723,Z5459,Z1723,Z1723⟩,⟨(R u48 Z2359 48),(R Z6420 u19 19),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,(R Z7121 u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z165,Z3613,(R Z7324 u19 19),Z165⟩,⟨(R u119 Z1181 119),Z5005,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1975,Z5712,Z1975,Z1975⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6724,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z354,Z3860,(R Z7613 u19 19),Z354⟩,⟨(R u32 Z1424 32),Z5141,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,Z5850,Z2141,Z2141⟩,⟨Z2975,(R Z6853 u35 35),Z2975,Z2975⟩⟩,⟨⟨(R Z534 u9 9),Z4288,(R Z7781 u35 35),(R Z534 u9 9)⟩,⟨(R u32 Z1582 32),Z5260,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2248 48),Z6142,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,Z7000,Z3181,Z3181⟩⟩,⟨⟨Z749,Z4801,Z749,Z749⟩,⟨(R (R Z1817 u67 67) u115 115),Z5537,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2401,(R Z6508 u89 89),Z2401,Z2401⟩,⟨Z3385,(R Z7144 u35 35),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z262,Z3663,Z7355,Z262⟩,⟨(R u96 Z1232 96),Z5036,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2017 119),Z5737,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2769,Z6748,Z2769,Z2769⟩⟩,⟨⟨Z392,Z3879,(R Z7696 u89 89),Z392⟩,⟨Z1466,Z5167,Z1466,Z1466⟩,⟨Z2170,Z5879,Z2170,Z2170⟩,⟨Z3035,Z6885,Z3035,Z3035⟩⟩,⟨⟨(R Z563 u67 67),Z4564,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1631 32),Z5280,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2286 112),Z6205,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3233 u55 55) u59 59),Z7037,(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4906,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1869 u116 116),Z5611,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2433 112),Z6557,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,(R Z7179 u35 35),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z293,Z3706,Z7378,Z293⟩,⟨Z1317,Z5064,Z1317,Z1317⟩,⟨(R u48 Z2050 48),Z5771,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2828 119),Z6772,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z476,Z4048,(R (R Z7725 u59 59) u89 89),Z476⟩,⟨Z1519,Z5197,Z1519,Z1519⟩,⟨Z2189,(R Z5995 u35 35),Z2189,Z2189⟩,⟨(R Z3103 u116 116),Z6912,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u13 Z622 13),Z4688,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1648 96),Z5368,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2329,Z6274,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7063,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u82 Z1016 82),Z4925,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1923,Z5630,Z1923,Z1923⟩,⟨(R u48 Z2468 48),Z6601,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3462,(R (R Z7239 u35 35) u89 89),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3555,(R Z7270 u59 59),Z141⟩,⟨(R u82 Z1133 82),Z4980,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1959,Z5658,Z1959,Z1959⟩,⟨(R u113 Z2518 113),Z6686,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z335,Z3816,(R Z7596 u19 19),Z335⟩,⟨Z1405,Z5116,Z1405,Z1405⟩,⟨Z2116,Z5815,Z2116,Z2116⟩,⟨(R u113 Z2930 113),(R (R Z6837 u59 59) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z512,Z4172,Z7762,Z512⟩,⟨(R u96 Z1561 96),Z5239,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2233,Z6084,Z2233,Z2233⟩,⟨Z3152,(R Z6982 u89 89),Z3152,Z3152⟩⟩,⟨⟨(R Z720 u77 77),Z4769,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5463,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),(R (R Z6442 u19 19) u59 59),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R Z7127 u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z187,Z3617,(R (R Z7330 u19 19) u59 59),Z187⟩,⟨(R u119 Z1194 119),Z5009,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1999 u35 35),Z5718,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6730,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z360,Z3866,(R Z7624 u19 19),Z360⟩,⟨(R u32 Z1431 32),Z5145,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2151,Z5860,Z2151,Z2151⟩,⟨Z2985,Z6858,Z2985,Z2985⟩⟩,⟨⟨Z541,Z4432,(R Z7795 u35 35),Z541⟩,⟨(R u96 Z1602 96),Z5264,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2255 48),Z6168,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3190,(R Z7006 u35 35),Z3190,Z3190⟩⟩,⟨⟨(R Z771 u77 77),Z4831,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1840 u35 35),Z5588,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u48 Z2405 48),(R (R Z6526 u59 59) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,(R Z7150 u59 59),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3670,Z7361,(R Z268 u5 5)⟩,⟨(R u96 Z1241 96),Z5045,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2021,Z5744,Z2021,Z2021⟩,⟨Z2776,(R Z6755 u35 35),Z2776,Z2776⟩⟩,⟨⟨Z404,Z3883,(R (R Z7702 u35 35) u89 89),Z404⟩,⟨(R u21 (R u13 Z1480 13) 21),Z5177,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨Z2177,Z5950,Z2177,Z2177⟩,⟨Z3044,(R Z6892 u35 35),Z3044,Z3044⟩⟩,⟨⟨Z588,Z4588,Z588,Z588⟩,⟨(R u32 Z1635 32),Z5287,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u13 Z2304 13),Z6222,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨(R u119 Z3248 119),(R Z7044 u35 35),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4911,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5615,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2437 112),Z6568,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3441,Z7185,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3715,Z7391,(R Z298 u66 66)⟩,⟨(R Z1332 u18 18),Z5068,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R u112 Z2065 112),Z5782,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6778,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R Z484 u9 9),Z4068,(R (R Z7732 u59 59) u89 89),(R Z484 u9 9)⟩,⟨(R u32 Z1523 32),Z5203,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2211 u35 35),Z6026,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3109,(R Z6921 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4720,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1652 96),Z5373,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2338,(R Z6286 u59 59),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7096 u19 19) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1023,Z4929,Z1023,Z1023⟩,⟨Z1931,Z5635,Z1931,Z1931⟩,⟨(R u112 Z2473 112),Z6620,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3512,(R Z7245 u89 89),Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40916 ok40916)
