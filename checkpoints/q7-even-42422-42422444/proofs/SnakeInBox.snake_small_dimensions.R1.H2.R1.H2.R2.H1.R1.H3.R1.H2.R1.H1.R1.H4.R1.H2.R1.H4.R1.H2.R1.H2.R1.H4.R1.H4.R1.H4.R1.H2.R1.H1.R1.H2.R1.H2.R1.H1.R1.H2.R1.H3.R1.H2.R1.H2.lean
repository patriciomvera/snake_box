import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s27986 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 878296495806578716) (lf 90119) (lf 90119)) (node (lf 101716168319113) (lf 7896017203845363302440) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738507) (lf 747675612864430092) (lf 14832738507) (lf 14832738507)) (node (lf 1675405039931916340) (lf 1098989370893828170) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 9887652997286160605194) (lf 1144052856904466556) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 31339638464533) (lf 88520216551438) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 135249459888142) (lf 134705007206597) (lf 134705007206597)) (lf 16980599029)) (node (node (lf 46732801155093) (lf 7379508360984463310872) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074925) (lf 17248337940) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 137450094542868) (lf 138003676356811) (lf 138003676356811)) (lf 3408153)) (node (node (lf 120958896832669) (lf 8043681221830785957916) (lf 120958896832669) (lf 120958896832669)) (node (lf 1630403) (lf 945863684692525124) (lf 1630403) (lf 1630403)) (node (lf 2105561) (lf 1098968476816801818) (lf 2105561) (lf 2105561)) (lf 3227987))) (node (node (node (lf 1006706695) (lf 981891931754414110) (lf 1006706695) (lf 1006706695)) (node (lf 97318390243469) (lf 7379508373079091216430) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 91268860559372) (lf 13893198023) (lf 13893198023)) (node (lf 9298276040562678857908) (lf 9224281871739832057924) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7527046286980976582788) (lf 8043483056850111528976) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101717107859607) (lf 909815644542287880) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 891820487888896014) (lf 122609976631447) (lf 122609976631447)) (lf 9445881521099733975230)) (node (node (lf 10256777044238889312262) (lf 9298113859841822457880) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9298010295745849426076) (lf 141298385469462) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241755165) (lf 135256305729556) (lf 6241755165) (lf 6241755165)) (lf 3440927)) (node (node (lf 105014031999119) (lf 9298275991627431346204) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393167559) (lf 1098993768604794962) (lf 118211393167559) (lf 118211393167559)) (node (lf 991305) (lf 115462009143322) (lf 991305) (lf 991305)) (lf 3457393))) (node (node (node (lf 92919001325701) (lf 981891932828155950) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819226767) (lf 9372026953419035902006) (lf 12819226767) (lf 12819226767)) (node (lf 16174948559) (lf 7453367388276404027404) (lf 16174948559) (lf 16174948559)) (node (lf 136905775325369) (lf 1108000970610720842) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 96216999387275) (lf 7822230214356251344912) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825655833) (lf 882782501436162060) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 9224317870850037137422) (lf 8120901719) (lf 8120901719)) (lf 3318163)) (node (node (lf 31337759301641) (lf 7379454319987958022172) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292319) (lf 115459526115354) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 1107975678353244182) (lf 8523604055) (lf 8523604055)) (lf 3506477)) (node (node (lf 1319057) (lf 6863008537417445982238) (lf 1319057) (lf 1319057)) (node (lf 7969930299079227113608) (lf 747680010642571272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 138554573095116) (lf 1125991177314582564) (lf 138554573095116) (lf 138554573095116)) (lf 3244411))) (node (node (node (lf 1812062219) (lf 1144024269602144328) (lf 1812062219) (lf 1812062219)) (node (lf 11879653521) (lf 8043735291414593568844) (lf 11879653521) (lf 11879653521)) (node (lf 8929188018558074372242) (lf 909805195020632078) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139105067032763)) (node (node (lf 44533509398537) (lf 6641530511643681980440) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622809) (lf 882794047180668942) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 111055640674324) (lf 14564270233) (lf 14564270233)) (lf 3211535)) (node (node (lf 50029859659787) (lf 9150395794262824747036) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564857) (lf 13288915073) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 1098987170796830742) (lf 778321) (lf 778321)) (lf 3227973)) (node (node (lf 100617059377319) (lf 8043681222930297585694) (lf 100617059377319) (lf 100617059377319)) (node (lf 927853687049044106) (lf 135251071401992) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577896691) (lf 1108000968060583972) (lf 16577896691) (lf 16577896691)) (lf 878285499884830736)))) (node (node (node (node (lf 1597573) (lf 918841536836894748) (lf 1597573) (lf 1597573)) (node (lf 828759099802157192) (lf 9297996775047603634216) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 121509793800333) (lf 1107963583054069772) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905641320661) (lf 135254024437842) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95117487743115) (lf 7526956208386795044880) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443187381) (lf 141303619682337) (lf 16443187381) (lf 16443187381)) (node (lf 1098997070630109380) (lf 891802895702589454) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16980549821)) (node (node (lf 1243039680132513813) (lf 7379517368183718068248) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107757) (lf 13288611860) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 135253084110868) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3162395)) (node (node (lf 17044242358287) (lf 9371864809538799108124) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734412161093) (lf 111063962566689) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445732885817342951584) (lf 13288914970) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391829))) (node (node (node (lf 13745036271623) (lf 878301994170105896) (lf 13745036271623) (lf 13745036271623)) (node (lf 12684992677) (lf 9372026949020989390894) (lf 12684992677) (lf 12684992677)) (node (lf 14966972615) (lf 135249325670412) (lf 14966972615) (lf 14966972615)) (node (lf 140204444672183) (lf 9224471022924181962820) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 25839664226311) (lf 7379409277394614468624) (lf 25839664226311) (lf 25839664226311)) (node (lf 12819292311) (lf 135250735857672) (lf 12819292311) (lf 12819292311)) (node (lf 135804653068487) (lf 1107993270002679822) (lf 135804653068487) (lf 135804653068487)) (lf 1056889)) (node (node (lf 118209782161559) (lf 6862900449926877265948) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341791) (lf 945844442500841494) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 882787994900316182) (lf 16980353243) (lf 16980353243)) (lf 3227941)) (node (node (lf 999887088878010510) (lf 8043537107742221467678) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1646665) (lf 747674513084350472) (lf 1646665) (lf 1646665)) (node (lf 8121098281) (lf 945866977925742618) (lf 8121098281) (lf 8121098281)) (lf 3178869))) (node (node (node (lf 110512261177481) (lf 963877534721294388) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719401) (lf 8043708259921224646714) (lf 3288719401) (lf 3288719401)) (node (lf 14027432081) (lf 909835985775837196) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315055288) (lf 1126035163148402804) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 113811198828687) (lf 7600959357463881646096) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825541145) (lf 1157540562351046668) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 82465117093908) (lf 5973385241) (lf 5973385241)) (lf 3449251)) (node (node (lf 101715094462601) (lf 7822194192156302082076) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 16510099482) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 945847191279910934) (lf 14967070935) (lf 14967070935)) (lf 3506487)) (node (node (lf 160532187643941) (lf 7527109338470707314718) (lf 160532187643941) (lf 160532187643941)) (node (lf 972891882211803272) (lf 91268592123912) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 138553767592108) (lf 9002893903664964468772) (lf 138553767592108) (lf 138553767592108)) (lf 3375485))) (node (node (node (lf 5033385995) (lf 1135019269370642508) (lf 5033385995) (lf 5033385995)) (node (lf 12282405011) (lf 9372081008709192351820) (lf 12282405011) (lf 12282405011)) (node (lf 64327135158341) (lf 675618011176157198) (lf 64327135158341) (lf 64327135158341)) (lf 1144052860663513274)) (node (node (lf 82209907429036952849055752) (lf 7822122132363240767512) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341787) (lf 945844441963970574) (lf 4228341787) (lf 4228341787)) (node (lf 67626206978075) (lf 137447140966420) (lf 67626206978075) (lf 67626206978075)) (lf 3408145)) (node (node (lf 10404369013426366930954) (lf 7822239228152575868956) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548473) (lf 115459861659681) (lf 1548473) (lf 1548473)) (node (lf 1056849) (lf 1107996569074483222) (lf 1056849) (lf 1056849)) (lf 3162443)) (node (node (lf 12215238823) (lf 8043708244528061857822) (lf 12215238823) (lf 12215238823)) (node (lf 44535388921925) (lf 1107993269600026632) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846348531) (lf 108864805847108) (lf 16846348531) (lf 16846348531)) (lf 954870333050617872)))) (node (node (node (node (lf 106662426919044) (lf 1144021518205829148) (lf 106662426919044) (lf 106662426919044)) (node (lf 163831125213194) (lf 9371864816135868874792) (lf 163831125213194) (lf 163831125213194)) (node (lf 1695823) (lf 945832893064839180) (lf 1695823) (lf 1695823)) (node (lf 136905641205941) (lf 137455463612538) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 95118293082253) (lf 5829873768000938803216) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 725157614459142152) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 1107975677816373262) (lf 48934106587159) (lf 48934106587159)) (lf 14093889002893577273406)) (node (node (lf 47830836387863) (lf 7896107267041817853976) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 134148203487252) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 134153707094036) (lf 6241869909) (lf 6241869909)) (lf 3326235)) (node (node (lf 52228882915343) (lf 9150539909450900865052) (lf 52228882915343) (lf 52228882915343)) (node (lf 178126521466949) (lf 17248993478) (lf 178126521466949) (lf 178126521466949)) (node (lf 16242213058) (lf 16510140442) (lf 16242213058) (lf 16242213058)) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 878300894926897196) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 882796795825520652) (lf 5436465225) (lf 5436465225)) (node (lf 140204310192311) (lf 135253487829066) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 25840603750411) (lf 7895963147455695224848) (lf 25840603750411) (lf 25840603750411)) (node (lf 16577388695) (lf 725162012774154252) (lf 16577388695) (lf 16577388695)) (node (lf 9076798002144061571270) (lf 1098987170259959822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105593)) (node (node (lf 819742003801809042) (lf 7822131141761518780444) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228243487) (lf 141303754178582) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1098960780235325462) (lf 14832803997) (lf 14832803997)) (lf 3457321)) (node (node (lf 1318945) (lf 6862972508620426952734) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 7231763262812585050120) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175112365) (lf 135256305729562) (lf 16175112365) (lf 16175112365)) (lf 3252619))) (node (node (node (lf 900812294115631236) (lf 954870335869190202) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583703057) (lf 9298140900131284402234) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 1126008767890014220) (lf 1728595) (lf 1728595)) (lf 69827377979451)) (node (node (lf 927837191354318991) (lf 9371846788543219826704) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639145) (lf 88520215658510) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 909809593067159572) (lf 14564384981) (lf 14564384981)) (lf 3383707)) (node (node (lf 7969822190145161576584) (lf 7379481341585722294300) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516145) (lf 882795697723179044) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 891820488425766934) (lf 14967038159) (lf 14967038159)) (lf 3408193)) (node (node (lf 99517145063557) (lf 8043618172535514284062) (lf 99517145063557) (lf 99517145063557)) (node (lf 1486230763086635018) (lf 747687707224080392) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 17114456239) (lf 945864784405479460) (lf 17114456239) (lf 17114456239)) (lf 3473789))) (node (node (node (lf 13624270987) (lf 981901280086278228) (lf 13624270987) (lf 13624270987)) (node (lf 16308953235) (lf 9298239996915272777818) (lf 16308953235) (lf 16308953235)) (node (lf 51132995510293) (lf 1107967981234864142) (lf 51132995510293) (lf 51132995510293)) (lf 1144052310303523002)) (node (node (lf 7674638256168252850316) (lf 7379409281792660979736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16845873339) (lf 1125988427059118094) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694859) (lf 945846087204503572) (lf 67626072694859) (lf 67626072694859)) (lf 3522833)) (node (node (lf 33537051025429) (lf 7600896313666168111132) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515697) (lf 141303620092020) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 9224317875248083648534) (lf 1827025) (lf 1827025)) (lf 3342667)) (node (node (lf 2751766537) (lf 9150566932148176764958) (lf 2751766537) (lf 2751766537)) (node (lf 51132458688525) (lf 135253218885640) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056435) (lf 135253084913732) (lf 2056435) (lf 2056435)) (lf 878300893584719896)))) (node (node (node (node (lf 11074117765) (lf 900827138461597726) (lf 11074117765) (lf 11074117765)) (node (lf 4094009381) (lf 7527055302971760164908) (lf 4094009381) (lf 4094009381)) (node (lf 114912858300559) (lf 747680010911006732) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618513076) (lf 135253219377220) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7526974222789667537028) (lf 7379400270195359711248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1396149973103861782) (lf 738678858701897736) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 135804250415303) (lf 945847190743040014) (lf 135804250415303) (lf 135804250415303)) (lf 17114816735)) (node (node (lf 30238650327047) (lf 9371846792941266337816) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091061) (lf 88520752578582) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1098989367538040852) (lf 6241820749) (lf 6241820749)) (lf 3473693)) (node (node (lf 86440483642843358226989070) (lf 9150566931048665137180) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 7822338331541218279556) (lf 1157559258209747018) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 945863679390810138) (lf 16443547845) (lf 16443547845)) (lf 3490145))) (node (node (node (lf 9740205143287027277830) (lf 981891932693938220) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879702671) (lf 9371900851529957670964) (lf 11879702671) (lf 11879702671)) (node (lf 5436416017) (lf 1098969577939697676) (lf 5436416017) (lf 5436416017)) (node (lf 1144050111280234678) (lf 1126015368852095058) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 81604190059559036492267526) (lf 7822194185559232315408) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135801968320663) (lf 738678858970333196) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 9002920913168100835342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227907)) (node (node (lf 963870386419851410) (lf 9297870667660967264284) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325103) (lf 107762944606234) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 7231862349700968775702) (lf 6376087639) (lf 6376087639)) (lf 3260715)) (node (node (lf 270353) (lf 6862999530218191224862) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 91268592074760) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980418765) (lf 909818395200405540) (lf 16980418765) (lf 16980418765)) (lf 3506553))) (node (node (node (lf 1006739467) (lf 963880284506996808) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 9298276008120105762874) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 1108019658147921932) (lf 185823505580115) (lf 185823505580115)) (lf 1702429936633724986)) (node (node (lf 26939175854093) (lf 8043735258429244735504) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622745) (lf 141296773840910) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 1125982378402168852) (lf 14564368585) (lf 14564368585)) (lf 3178765)) (node (node (lf 50029859676187) (lf 8043564128240474112028) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056825) (lf 1098968479837356068) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 1107993270539550742) (lf 14966972575) (lf 14966972575)) (lf 3522881)) (node (node (lf 1026919682631073957) (lf 9371783745845017919518) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 113813212455051) (lf 108862792335368) (lf 113813212455051) (lf 113813212455051)) (node (lf 17047339182) (lf 9002920925262728740900) (lf 17047339182) (lf 17047339182)) (lf 3383707))) (node (node (node (lf 24740957921293) (lf 1135024766928781398) (lf 24740957921293) (lf 24740957921293)) (node (lf 133053122248850) (lf 9372063014101892137072) (lf 133053122248850) (lf 133053122248850)) (node (lf 119311307530437) (lf 108861180821518) (lf 119311307530437) (lf 119311307530437)) (lf 14020102025499227619388)) (node (node (lf 14161207443) (lf 7379454317788934766616) (lf 14161207443) (lf 14161207443)) (node (lf 4094124085) (lf 90170758299668) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 111061815083028) (lf 121510733439179) (lf 121510733439179)) (lf 3326229)) (node (node (lf 85837127663781805736280084) (lf 9150422815860589019164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105521) (lf 108864805806148) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 91270471254042) (lf 1810641) (lf 1810641)) (lf 3539277)) (node (node (lf 92919941079177) (lf 9372062969021915398174) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094493409292) (lf 9002956938666584981512) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727597867061) (lf 134153707503732) (lf 68727597867061) (lf 68727597867061)) (lf 981891931351760920))))) (node (node (node (node (node (lf 17314168838) (lf 878300893853155356) (lf 17314168838) (lf 17314168838)) (node (lf 6789194545579406164104) (lf 7896026211044618059816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980237) (lf 891790800940285964) (lf 13758980237) (lf 13758980237)) (node (lf 1675407238955171892) (lf 135253487566922) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 9887797112474236461066) (lf 5756068777307456864272) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64324987297813) (lf 10805583892) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 1125977980355690510) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139105067245789)) (node (node (lf 46732801187861) (lf 7822230218754297856024) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 107756703195156) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 108864805044244) (lf 138003407855819) (lf 138003407855819)) (lf 3424537)) (node (node (lf 990895282853224588) (lf 7822338307344378200092) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1663171) (lf 1098986069003108385) (lf 1663171) (lf 1663171)) (node (lf 1777825) (lf 135250936365082) (lf 1777825) (lf 1777825)) (lf 3277139))) (node (node (node (lf 1543577607) (lf 1135014319085289502) (lf 1543577607) (lf 1543577607)) (node (lf 11879686309) (lf 7822230230848925761582) (lf 11879686309) (lf 11879686309)) (node (lf 113813078204559) (lf 882782497342177292) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204444672243) (lf 1108000970208067652) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1171471) (lf 9150287701274697891856) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 945844441561317384) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 7453367389375915655182) (lf 135804116164807) (lf 135804116164807)) (lf 2105473)) (node (node (lf 10256777044239291965446) (lf 9372026936926361485336) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 882794047717539862) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1126034055449444372) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 122606218043535) (lf 6715371534432717832222) (lf 122606218043535) (lf 122606218043535)) (node (lf 113263121064130) (lf 141303754670162) (lf 113263121064130) (lf 113263121064130)) (node (lf 991273) (lf 134153707094042) (lf 991273) (lf 991273)) (lf 3482023))) (node (node (node (lf 110511187370117) (lf 900827139937992756) (lf 110511187370117) (lf 110511187370117)) (node (lf 855780697969049742) (lf 9372062982216054931510) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 7748515293456293724172) (lf 14027448465) (lf 14027448465)) (node (lf 1153058410315284696) (lf 1108019662308671562) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 113809185431691) (lf 7379517363785671557136) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639543) (lf 108862456823820) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 1108019658282139662) (lf 5973401625) (lf 5973401625)) (lf 3326211)) (node (node (lf 84628054252200188107210772) (lf 8043537106642709839900) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325175) (lf 141301337702426) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 882796796496609302) (lf 6376054815) (lf 6376054815)) (lf 3522863)) (node (node (lf 1351717) (lf 7379517371482252951582) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 7231799291609604079624) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 138554573095084) (lf 891820489365291044) (lf 138554573095084) (lf 138554573095084)) (lf 3277179))) (node (node (node (lf 122891) (lf 954875284275494988) (lf 122891) (lf 122891)) (node (lf 16174686377) (lf 9298113888429124780108) (lf 16174686377) (lf 16174686377)) (node (lf 8929206032956583854226) (lf 945833992576466958) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 140204578857179)) (node (node (lf 82208726765350394861289480) (lf 6862891440528599253016) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1531963) (lf 1157532865903755278) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 115454224056340) (lf 16711884953) (lf 16711884953)) (lf 3244303)) (node (node (lf 50031738740763) (lf 9297969746852769595420) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564849) (lf 17248600230) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 135253219000342) (lf 761945) (lf 761945)) (lf 3260741)) (node (node (lf 100067236446375) (lf 9298059819944828796958) (lf 100067236446375) (lf 100067236446375)) (node (lf 981896882577490058) (lf 1125991175435534344) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16846332147) (lf 9224317882944665042980) (lf 16846332147) (lf 16846332147)) (lf 878294295977984016)))) (node (node (node (node (lf 1204363) (lf 954870333855924252) (lf 1204363) (lf 1204363)) (node (lf 3959808045) (lf 9371783751342576058408) (lf 3959808045) (lf 3959808045)) (node (lf 13758931085) (lf 91268860510220) (lf 13758931085) (lf 13758931085)) (node (lf 134706483601589) (lf 1126015366704611410) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 112709673787531) (lf 7600743184681767469072) (lf 112709673787531) (lf 112709673787531)) (node (lf 12685058213) (lf 137449759055994) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269653364932) (lf 7453223274187839537166) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872513900345000124)) (node (node (lf 1237015) (lf 7379535382582227583000) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 111061479538708) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 1126007667169984532) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3244315)) (node (node (lf 34636696870935) (lf 8043708243428550230044) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463857270853) (lf 111063963279434) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1990885) (lf 111061815083034) (lf 1990885) (lf 1990885)) (lf 3424597))) (node (node (node (lf 22541129293831) (lf 900827139132686376) (lf 22541129293831) (lf 22541129293831)) (node (lf 11611185293) (lf 7822239241346715402292) (lf 11611185293) (lf 11611185293)) (node (lf 122609439662223) (lf 747687707492515852) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905775308983) (lf 1126035159927177284) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 25840603766799) (lf 7526983229984559317008) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577454263) (lf 725157614727577612) (lf 16577454263) (lf 16577454263)) (node (lf 122609976533143) (lf 9224254820455253835790) (lf 122609976533143) (lf 122609976533143)) (lf 1056881)) (node (node (lf 100615985488019) (lf 7379409283991684235292) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341883) (lf 1098966829831716886) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 108861717692438) (lf 14832853149) (lf 14832853149)) (lf 3260709)) (node (node (lf 999903581619609750) (lf 6862963501421172195358) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 5436416069) (lf 891789701160206344) (lf 5436416069) (lf 5436416069)) (node (lf 8120770601) (lf 135253486813210) (lf 8120770601) (lf 8120770601)) (lf 3277173))) (node (node (node (lf 110512261243017) (lf 981891933230809140) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719377) (lf 8043735281518988918842) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 945864782794866700) (lf 16174948553) (lf 16174948553)) (lf 1153058410180837560)) (node (node (lf 783713206245908618) (lf 7822320286348798918672) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639529) (lf 1098966829160628236) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 738672804676943892) (lf 8120901705) (lf 8120901705)) (lf 3482023)) (node (node (lf 119307280507017) (lf 8043555121041219354652) (lf 119307280507017) (lf 119307280507017)) (node (lf 9371806279240076607646) (lf 17248993306) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070927) (lf 1098969578610786326) (lf 14967070927) (lf 14967070927)) (lf 3359035)) (node (node (lf 160532187676709) (lf 7600896314765679738910) (lf 160532187676709) (lf 160532187676709)) (node (lf 1663051) (lf 108860778168328) (lf 1663051) (lf 1663051)) (node (lf 17114734799) (lf 1107993271479074852) (lf 17114734799) (lf 17114734799)) (lf 3391869))) (node (node (node (lf 614411) (lf 1144026468625399884) (lf 614411) (lf 614411)) (node (lf 16308953269) (lf 9372026966613175435342) (lf 16308953269) (lf 16308953269)) (node (lf 46734814781461) (lf 747680011045224462) (lf 46734814781461) (lf 46734814781461)) (lf 9372081034555501002938)) (node (node (lf 79724190736521) (lf 8043483061248158040088) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624193450011) (lf 1098966829294845966) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909905995) (lf 91270471254036) (lf 52232909905995) (lf 52232909905995)) (lf 3440913)) (node (node (lf 10404369013426501148682) (lf 8043600157037493141532) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548465) (lf 115459862306898) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 9224281846451064619030) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244363)) (node (node (lf 1384489) (lf 8043735266125826129950) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 909835985507401736) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577880275) (lf 909834888009039940) (lf 16577880275) (lf 16577880275)) (lf 981891930814890000)))) (node (node (node (node (lf 9463472261) (lf 878297595452440606) (lf 9463472261) (lf 9463472261)) (node (lf 163831125229578) (lf 9298140890235679752232) (lf 163831125229578) (lf 163831125229578)) (node (lf 12322848423588720623630) (lf 1098955282677137420) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 136905641074869) (lf 909835989533933636) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112710479126669) (lf 6420169578360718196752) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702859460773) (lf 88519813005320) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641470487) (lf 882796795959738382) (lf 52232641470487) (lf 52232641470487)) (lf 14093889002893577273406)) (node (node (lf 30238247673863) (lf 8043681219631762702360) (lf 30238247673863) (lf 30238247673863)) (node (lf 16980091067) (lf 134151224066068) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 16510402580) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 52231030431771) (lf 9298113862040845713436) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747322053) (lf 945866983227408458) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007269) (lf 137450094542874) (lf 2007269) (lf 2007269)) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 900827139401121836) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719375) (lf 9371864822732938641460) (lf 3288719375) (lf 3288719375)) (node (lf 5436465169) (lf 108862792368140) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371822294) (lf 1126010970805583946) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 25840603750407) (lf 6420241635954756255760) (lf 25840603750407) (lf 25840603750407)) (node (lf 105015642742935) (lf 1157507577001721868) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 135253218934798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105585)) (node (node (lf 963857191877664914) (lf 8043492070646436053020) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341871) (lf 90170758299674) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 135249996759062) (lf 16980353229) (lf 16980353229)) (lf 3506473)) (node (node (lf 270367) (lf 7379481342685233922078) (lf 270367) (lf 270367)) (node (lf 4899512329) (lf 891790800671850504) (lf 4899512329) (lf 4899512329)) (node (lf 16980517069) (lf 137455463251994) (lf 16980517069) (lf 16980517069)) (lf 3408249))) (node (node (node (lf 900812294652502148) (lf 981891933633462330) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879702701) (lf 9371927876426256826426) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 7748542315054057996300) (lf 50033618231379) (lf 50033618231379)) (lf 68727731871803)) (node (node (lf 927837191354310794) (lf 7600977371862391160848) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639129) (lf 141296773791758) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 945838390622994452) (lf 14564384969) (lf 14564384969)) (lf 3178761)) (node (node (lf 972878685320454280) (lf 7527055294175667142684) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 499769) (lf 108862658322468) (lf 499769) (lf 499769)) (node (lf 17114587351) (lf 7453367393773962166294) (lf 17114587351) (lf 17114587351)) (lf 3440961)) (node (node (lf 125906229469349) (lf 8855274911780210950174) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486237360156401674) (lf 891802895299936264) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 17047617742) (lf 1098987171736354852) (lf 17047617742) (lf 17047617742)) (lf 3506557))) (node (node (node (lf 111060205011083) (lf 1117009268907638868) (lf 111060205011083) (lf 111060205011083)) (node (lf 16308986003) (lf 9372026973210245202010) (lf 16308986003) (lf 16308986003)) (node (lf 64327135043605) (lf 738668406630465550) (lf 64327135043605) (lf 64327135043605)) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 8043492068447412797464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845889723) (lf 88520752545812) (lf 16845889723) (lf 16845889723)) (node (lf 50033349713947) (lf 1098968476816801812) (lf 50033349713947) (lf 50033349713947)) (lf 3178773)) (node (node (lf 51129237069845) (lf 7822257242551085383708) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 16510140577) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 1108019658819010582) (lf 2105567) (lf 2105567)) (lf 3391821)) (node (node (lf 10920724719606218129416) (lf 9298140884738121613342) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535388872717) (lf 1126008767621578760) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990867) (lf 1126007670123216964) (lf 1990867) (lf 1990867)) (lf 900827138058944536)))) (node (node (node (node (lf 13221601413) (lf 918841536971112478) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 7527109346167288709164) (lf 3020201997) (lf 3020201997)) (node (lf 14027448519) (lf 891795198986862604) (lf 14027448519) (lf 14027448519)) (node (lf 9298276040563618382004) (lf 1126008771648110660) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7527046280383705464964) (lf 7600761199080276983824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639143) (lf 91270270746632) (lf 12416639143) (lf 12416639143)) (node (lf 119311441649815) (lf 1098969578073915406) (lf 119311441649815) (lf 119311441649815)) (lf 17114783967)) (node (node (lf 47830836371463) (lf 7822338305145354944536) (lf 47830836371463) (lf 47830836371463)) (node (lf 12684992669) (lf 141297310711830) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 1126010965704917012) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 86441664369572614550798358) (lf 9298140883638609985564) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412634141899923931268) (lf 141303754604618) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 135253084110874) (lf 16443547813) (lf 16443547813)) (lf 3514795))) (node (node (node (lf 9740205152083120300038) (lf 878301994572759086) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105015105872015) (lf 9372026952319524274228) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 135251071434764) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710125068344) (lf 135256306401396) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 81605370651179753903570950) (lf 7379481334988652527632) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9076653869361651826838) (lf 1157515273583230988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1107996568537612302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3252619)) (node (node (lf 1253401) (lf 9371657643955939688476) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 13288874010) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 891802896239460374) (lf 6376087631) (lf 6376087631)) (lf 3309867)) (node (node (lf 1319071) (lf 7379508364282998194206) (lf 1319071) (lf 1319071)) (node (lf 114912455614601) (lf 108860778119176) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980418733) (lf 945847192219435044) (lf 16980418733) (lf 16980418733)) (lf 3539321))) (node (node (node (lf 1812045835) (lf 981894683016511560) (lf 1812045835) (lf 1812045835)) (node (lf 11879686313) (lf 9372062984415078187066) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 78067070566414) (lf 185823505596499) (lf 185823505596499)) (lf 140204713140467)) (node (node (lf 26939175854089) (lf 9372026932528314974224) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622837) (lf 738678859104550926) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 11140284436) (lf 16711885013) (lf 16711885013)) (lf 3244301)) (node (node (lf 50029725442059) (lf 6862999529118679597084) (lf 50029725442059) (lf 50029725442059)) (node (lf 1056817) (lf 107763280912452) (lf 1056817) (lf 1056817)) (node (lf 17114587295) (lf 9224254824853300346902) (lf 17114587295) (lf 17114587295)) (lf 3547567)) (node (node (lf 1026915284316102788) (lf 7600959365160463040542) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 120410282221707) (lf 909818393321357320) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200477232) (lf 1107996570014007332) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3408255))) (node (node (node (lf 42333143965709) (lf 1144031966183538774) (lf 42333143965709) (lf 42333143965709)) (node (lf 133053390684306) (lf 9372081028500401651824) (lf 133053390684306) (lf 133053390684306)) (node (lf 121510330785989) (lf 909805195020681230) (lf 121510330785989) (lf 121510330785989)) (lf 114852675792889672658288700)) (node (node (lf 1728659) (lf 7895963151853741735960) (lf 1728659) (lf 1728659)) (node (lf 4094124077) (lf 141298250317844) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 115459861659668) (lf 138003542139091) (lf 138003542139091)) (lf 3211543)) (node (node (lf 85837127663781805736280076) (lf 9297996768450533867548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 909834887673495620) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 108862657298458) (lf 2105565) (lf 2105565)) (lf 3359055)) (node (node (lf 97318121824393) (lf 7895981175048344272936) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027432139) (lf 1108000966181535752) (lf 14027432139) (lf 14027432139)) (node (lf 66528305913909) (lf 16510402726) (lf 66528305913909) (lf 66528305913909)) (lf 1144021517937393688))))) (node (node (node (node (node (lf 1138821) (lf 878304192388087836) (lf 1138821) (lf 1138821)) (node (lf 828759099802173604) (lf 7379535391378320605224) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027432077) (lf 7453124193896525578252) (lf 14027432077) (lf 14027432077)) (node (lf 13724936103172250435636) (lf 1126010968658100298) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 9887797121270329483274) (lf 6346364587667236257808) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11363716799950966136868) (lf 10805583898) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 990910679573217476) (lf 747687707626733582) (lf 990910679573217476) (lf 990910679573217476)) (lf 16980599005)) (node (node (lf 1243039678521868309) (lf 9150395792063801491480) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8389107765) (lf 107762944606228) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 909834881834975252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490073)) (node (node (lf 990895282853224588) (lf 8043699236229295472668) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1728707) (lf 1098986072023400516) (lf 1728707) (lf 1728707)) (node (lf 2105553) (lf 1125990074983677978) (lf 2105553) (lf 2105553)) (lf 3293523))) (node (node (node (lf 1543626759) (lf 878296496611885096) (lf 1543626759) (lf 1543626759)) (node (lf 11879686285) (lf 8043618181331607306286) (lf 11879686285) (lf 11879686285)) (node (lf 122609439694991) (lf 108861046603788) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905775538359) (lf 9224317900536851087428) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 17043571204107) (lf 6346391609265000529936) (lf 17043571204107) (lf 17043571204107)) (node (lf 135802102669463) (lf 1098966828892192776) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 7748515294555805351950) (lf 118211661586583) (lf 118211661586583)) (lf 1056895)) (node (node (lf 100615985504407) (lf 6346391615862070296604) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341815) (lf 108862456905750) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 738672804676976662) (lf 14832853205) (lf 14832853205)) (lf 3522847)) (node (node (lf 122608365592727) (lf 7379454321087469649950) (lf 122608365592727) (lf 122608365592727)) (node (lf 117661167575234) (lf 141304023400570) (lf 117661167575234) (lf 117661167575234)) (node (lf 598057) (lf 16510402586) (lf 598057) (lf 598057)) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 918841538447507508) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 8043681238323460374586) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 1107993269868462092) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410315284664) (lf 1126035160329830474) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 96217938911371) (lf 7379535378184181071888) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825639449) (lf 909815644810723340) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 9224470993237368012814) (lf 5973385289) (lf 5973385289)) (lf 3350935)) (node (node (lf 84628054252200188107210760) (lf 6862963500321660567580) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226783) (lf 134151224066074) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 108862792450070) (lf 6375989279) (lf 6375989279)) (lf 3391797)) (node (node (lf 29140078370853) (lf 8043600158137004769310) (lf 29140078370853) (lf 29140078370853)) (node (lf 972888033719779464) (lf 891795198718427144) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131956697825452) (lf 7453367401470543560740) (lf 131956697825452) (lf 131956697825452)) (lf 3309947))) (node (node (node (lf 5033287691) (lf 963882483530252364) (lf 5033287691) (lf 5033287691)) (node (lf 16174686353) (lf 9372026965513663807564) (lf 16174686353) (lf 16174686353)) (node (lf 8929206034056095482002) (lf 1098956382188765198) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 140204578660539)) (node (node (lf 82209907429036952849072140) (lf 7379400274593406222360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124059) (lf 108862456840206) (lf 4094124059) (lf 4094124059)) (node (lf 1794139) (lf 134148203429908) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 10404224882845128286218) (lf 6863008536317934354460) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564833) (lf 111061815795786) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 1126008768561102870) (lf 761937) (lf 761937)) (lf 3293509)) (node (node (lf 11678318759) (lf 7600977379558972555294) (lf 11678318759) (lf 11678318759)) (node (lf 981897982089117834) (lf 891820487486242824) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 1108019659758534692) (lf 16443662547) (lf 16443662547)) (lf 900827137522073616)))) (node (node (node (node (lf 1597579) (lf 963877533110681628) (lf 1597579) (lf 1597579)) (node (lf 1342104577880981514) (lf 9150485872852442087464) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14832738445) (lf 882782497342128140) (lf 14832738445) (lf 14832738445)) (node (lf 139104933028053) (lf 135256306139252) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 112711552835723) (lf 7822104113566684741648) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443220149) (lf 725156514947497992) (lf 16443220149) (lf 16443220149)) (node (lf 1098999269854716100) (lf 7748371179367729233934) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2089087)) (node (node (lf 17044108140551) (lf 8043618169236979400728) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685107381) (lf 115454224113684) (lf 12685107381) (lf 12685107381)) (node (lf 1126020867820241098) (lf 111063962566676) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3277083)) (node (node (lf 52228882915351) (lf 7896161312436369653788) (lf 52228882915351) (lf 52228882915351)) (node (lf 178125984563269) (lf 134153707462772) (lf 178125984563269) (lf 178125984563269)) (node (lf 1876163) (lf 115459861659674) (lf 1876163) (lf 1876163)) (lf 3539285))) (node (node (node (lf 22541666164743) (lf 918841537642201128) (lf 22541666164743) (lf 22541666164743)) (node (lf 12684992653) (lf 8043618184630142189620) (lf 12684992653) (lf 12684992653)) (node (lf 13893165199) (lf 891802895568371724) (lf 13893165199) (lf 13893165199)) (node (lf 140204310421687) (lf 945866985710436426) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 43432789811215) (lf 8043492064049366286352) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282290327) (lf 88520081440780) (lf 12282290327) (lf 12282290327)) (node (lf 135804653068439) (lf 909835985910054926) (lf 135804653068439) (lf 135804653068439)) (lf 2105599)) (node (node (lf 118209782145171) (lf 7526983236581629083676) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 1157559254720086038) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 909809593067192342) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 999903581619609742) (lf 7527046288075924013086) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 44535120437257) (lf 7748263089678137262088) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980517093) (lf 1098993765584617498) (lf 16980517093) (lf 16980517093)) (lf 3309941))) (node (node (node (lf 756688309946753156) (lf 1144021519816441908) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3288702993) (lf 8855419042361449857082) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 1098987170125742092) (lf 14027399313) (lf 14027399313)) (lf 2056315)) (node (node (lf 927828394321764490) (lf 7896107262643771342864) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639513) (lf 135250735890444) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 91269531615252) (lf 5973286937) (lf 5973286937)) (lf 3514795)) (node (node (lf 828750302635278472) (lf 9297933718055750565916) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516157) (lf 141304022384666) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 135251071516694) (lf 17114587355) (lf 17114587355)) (lf 3350935)) (node (node (lf 99517413531813) (lf 7822257243650597011486) (lf 99517413531813) (lf 99517413531813)) (node (lf 50033081294923) (lf 945830694041632776) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114734767) (lf 9224254832549881741348) (lf 17114734767) (lf 17114734767)) (lf 3416479))) (node (node (node (lf 9597722763) (lf 981897981551394894) (lf 9597722763) (lf 9597722763)) (node (lf 16308986037) (lf 9372026969911710318676) (lf 16308986037) (lf 16308986037)) (node (lf 64327135158293) (lf 7231799294908138962958) (lf 64327135158293) (lf 64327135158293)) (lf 1144052860663316666)) (node (node (lf 114908697043081) (lf 6198817661073102192664) (lf 114908697043081) (lf 114908697043081)) (node (lf 8254873627) (lf 1157559254183215118) (lf 8254873627) (lf 8254873627)) (node (lf 52232909840411) (lf 882795691481792532) (lf 52232909840411) (lf 52232909840411)) (lf 3457297)) (node (node (lf 1286173) (lf 7379535384781250838556) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 115459862044754) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 9002956946363166375958) (lf 1827037) (lf 1827037)) (lf 3260747)) (node (node (lf 26940786647049) (lf 8043744273325080887326) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458688581) (lf 945864782526431240) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023667) (lf 945863685028069444) (lf 2023667) (lf 2023667)) (lf 878294296514854936)))) (node (node (node (node (lf 11074084997) (lf 878300893987373086) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 9371927866530652176424) (lf 1417261) (lf 1417261)) (node (lf 1504253957957607438) (lf 135249325621260) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 139104664330421) (lf 945864786552963140) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112711552835717) (lf 6641530507245635469328) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675520925860) (lf 725162012505718792) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311441748167) (lf 108862792384526) (lf 119311441748167) (lf 119311441748167)) (lf 1720445434923302974)) (node (node (lf 47830433718279) (lf 8855337958876459368472) (lf 47830433718279) (lf 47830433718279)) (node (lf 12685058221) (lf 141303619682324) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 137452242026516) (lf 8389369947) (lf 8389369947)) (lf 3391773)) (node (node (lf 34636696838159) (lf 8043744272225569259548) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907840344261) (lf 1157540566511796298) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876165) (lf 108864805044250) (lf 1876165) (lf 1876165)) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 918841537910636588) (lf 40134926016521) (lf 40134926016521)) (node (lf 1360121175547961358) (lf 9150539922645040398388) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436448841) (lf 909818393589792780) (lf 5436448841) (lf 5436448841)) (node (lf 1144050661371822262) (lf 1098993771087822930) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 43432789794823) (lf 7527046280379342618640) (lf 43432789794823) (lf 43432789794823)) (node (lf 135802505322663) (lf 88520081489932) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 1126008768024231950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371)) (node (node (lf 963870386017198226) (lf 8855148809891132719132) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341855) (lf 11141390362) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 1125982378402201622) (lf 14832738461) (lf 14832738461)) (lf 3162411)) (node (node (lf 270365) (lf 7822203200455068467230) (lf 270365) (lf 270365)) (node (lf 114912455614661) (lf 1107963582785634312) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980517037) (lf 882796797436133412) (lf 16980517037) (lf 16980517037)) (lf 3424633))) (node (node (node (lf 900812294652559497) (lf 927851487487967304) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702697) (lf 9298239979323086733370) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 9002956940865608237068) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 69827243499579)) (node (node (lf 1187857) (lf 9371864802941729341456) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 725162012908371982) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 1098960780235292692) (lf 16711885015) (lf 16711885015)) (lf 3211529)) (node (node (lf 17044376608779) (lf 7600842270470639566876) (lf 17044376608779) (lf 17044376608779)) (node (lf 499761) (lf 909817295487451172) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 7748515298953851863062) (lf 14967038111) (lf 14967038111)) (lf 3473729)) (node (node (lf 99517413499013) (lf 9150422816960100646942) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486237360290619402) (lf 1107975677413720072) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 17047617710) (lf 135253219115044) (lf 17047617710) (lf 17047617710)) (lf 3539325))) (node (node (node (lf 1155085) (lf 1135023667417153620) (lf 1155085) (lf 1155085)) (node (lf 102266796671122) (lf 9298276025712291807322) (lf 102266796671122) (lf 102266796671122)) (node (lf 102762974726248130400632852) (lf 91268994777102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727732084829)) (node (node (lf 7674638256168252833928) (lf 6641584554839210524696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 10804740116) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694811) (lf 107763280150548) (lf 67626072694811) (lf 67626072694811)) (lf 3277077)) (node (node (lf 33537051025421) (lf 8043618171436002656284) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105529) (lf 137450094862458) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 9224470997635414523926) (lf 1826977) (lf 1826977)) (lf 3457357)) (node (node (lf 97318121824421) (lf 9371927861033094037534) (lf 97318121824421) (lf 97318121824421)) (node (lf 51132458639373) (lf 7748542312855034740744) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007157) (lf 111063963320394) (lf 2007157) (lf 2007157)) (lf 954870333587488792)))) (node (node (node (node (lf 13221798021) (lf 954870333990141982) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 8043618180232095678508) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 7748308127873434304524) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150688575524852891828) (lf 7748542345840383574084) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7527046286980976582794) (lf 7822122127965194256400) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639127) (lf 882794046778015752) (lf 12416639127) (lf 12416639127)) (node (lf 122609976631495) (lf 135251071451150) (lf 122609976631495) (lf 122609976631495)) (lf 17114783935)) (node (node (lf 47832447049751) (lf 8043735262827291246616) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 738678859641421846) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1098993765584617492) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 86441664369572614550798350) (lf 9371927859933582409756) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8412670170696942895236) (lf 1126010968322555978) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1126007667169984538) (lf 15369543845) (lf 15369543845)) (lf 3539297))) (node (node (node (lf 9740205152083657170950) (lf 954870335063883822) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819226791) (lf 8043618185729653817398) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 1125991175703969804) (lf 14027448525) (lf 14027448525)) (node (lf 136905775554777) (lf 137455463874682) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 81605370723237347941498886) (lf 7527055287578597376016) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1515577) (lf 91270270779404) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9002956941965119864846) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 13745439023113) (lf 6641584557038233780252) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325179) (lf 17248600090) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 7453223278585886048278) (lf 8523604059) (lf 8523604059)) (lf 3326251)) (node (node (lf 1319069) (lf 7822230222052832739358) (lf 1319069) (lf 1319069)) (node (lf 119310502125705) (lf 1098953083653881864) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369609389) (lf 1098969579550310436) (lf 15369609389) (lf 15369609389)) (lf 3187075))) (node (node (node (lf 106507) (lf 1080973874818842696) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 9371864833728054919240) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 91268994727950) (lf 120410953392339) (lf 120410953392339)) (lf 140204713140443)) (node (node (lf 26939175837705) (lf 5829873772398985314328) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416524441) (lf 91270270795790) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 107756703137812) (lf 14564368537) (lf 14564368537)) (lf 3293453)) (node (node (lf 50031738724379) (lf 7822230220953321111580) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 13288914977) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 909835986446925846) (lf 778333) (lf 778333)) (lf 3178821)) (node (node (lf 1026919682362613892) (lf 7822320294045380313118) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 120410416439435) (lf 945847190340386824) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974481) (lf 9224281854147646013476) (lf 1974481) (lf 1974481)) (lf 3473791))) (node (node (node (lf 42334217707533) (lf 1144034165206794330) (lf 42334217707533) (lf 42334217707533)) (node (lf 133053390700690) (lf 9372081032898448162936) (lf 133053390700690) (lf 133053390700690)) (node (lf 134704470319301) (lf 945833992576516110) (lf 134704470319301) (lf 134704470319301)) (lf 14020102025499227422780)) (node (node (lf 29139004497941) (lf 9371702677753190219800) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124061) (lf 11141390356) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139083) (lf 134151559610388) (lf 138003542139083) (lf 138003542139083)) (lf 3277079)) (node (node (lf 85837127663781805736230924) (lf 9371783744745506291740) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 1157536168062566468) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 909817289648668698) (lf 1810593) (lf 1810593)) (lf 3457359)) (node (node (lf 101716168335497) (lf 7379508369780556333096) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758980293) (lf 639588114242846732) (lf 13758980293) (lf 13758980293)) (node (lf 68727329169461) (lf 137452242387066) (lf 68727329169461) (lf 68727329169461)) (lf 878288799225069596))))) (node (node (node (node (node (lf 1204357) (lf 900827138327379996) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 8043618178033072422952) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14832738501) (lf 7748272099076415275020) (lf 14832738501) (lf 14832738501)) (node (lf 139104933028083) (lf 1098993768940339282) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887797121271134789642) (lf 7379382255796850196496) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11363716799950966136852) (lf 107762945105988) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1098999269854716114) (lf 7231862345302922264590) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 16980598973)) (node (node (lf 1243039680132481045) (lf 9297969744653746339864) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094009373) (lf 13288874004) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 945863679390810132) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522841)) (node (node (lf 1302559) (lf 9298077833243826683932) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1126007669787672644) (lf 1613893) (lf 1613893)) (node (lf 1712289) (lf 107763280150554) (lf 1712289) (lf 1712289)) (lf 3342675))) (node (node (node (lf 1122313) (lf 878300894658461736) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 7600959373956556062766) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197967) (lf 945832893064888332) (lf 13893197967) (lf 13893197967)) (node (lf 140204444672215) (lf 1108019661906018372) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 17043571204103) (lf 6862900443329807499280) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819292327) (lf 1157559253780561928) (lf 12819292327) (lf 12819292327)) (node (lf 135804116164759) (lf 9002893891570336563214) (lf 135804116164759) (lf 135804116164759)) (lf 1056893)) (node (node (lf 118208171548823) (lf 6641539521041959993372) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341807) (lf 909815645481811990) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 91269531648022) (lf 14832853197) (lf 14832853197)) (lf 3178789)) (node (node (lf 855771900802154638) (lf 7895963155152276619294) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 117661570228418) (lf 630578715964833800) (lf 117661570228418) (lf 117661570228418)) (node (lf 8121098313) (lf 137452242026522) (lf 8121098313) (lf 8121098313)) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 954870335466537012) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719405) (lf 8043699252721969889338) (lf 3288719405) (lf 3288719405)) (node (lf 16174948557) (lf 9224254819355742208012) (lf 16174948557) (lf 16174948557)) (node (lf 9445854497302812229816) (lf 1126035160866701394) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 113811198697611) (lf 8043618164838932889616) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639541) (lf 945844441829752844) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 1126035156303298574) (lf 8120901717) (lf 8120901717)) (lf 3416479)) (node (node (lf 84628054252200188107194376) (lf 7527046286976412385308) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325167) (lf 141303619682330) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 909818394260881430) (lf 8523603999) (lf 8523603999)) (lf 3359031)) (node (node (lf 160531650773029) (lf 7379535385880762466334) (lf 160531650773029) (lf 160531650773029)) (node (lf 972891882211819656) (lf 1107967980832210952) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 138554572898476) (lf 7748515306650433257508) (lf 138554572898476) (lf 138554572898476)) (lf 3342715))) (node (node (node (lf 221195) (lf 981896882039767116) (lf 221195) (lf 221195)) (node (lf 12550856885) (lf 9372062994310682837068) (lf 12550856885) (lf 12550856885)) (node (lf 1744981) (lf 135249459838990) (lf 1744981) (lf 1744981)) (lf 1144052860663513306)) (node (node (lf 82209907429036952849072136) (lf 7526974227183351070744) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67624059232283) (lf 909815644944941070) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398212635) (lf 16508993556) (lf 51133398212635) (lf 51133398212635)) (lf 3375377)) (node (node (lf 10404368998033204142090) (lf 7379517370382741323804) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105535) (lf 141300801519690) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 9002920917566147346454) (lf 1056857) (lf 1056857)) (lf 3342661)) (node (node (lf 12215189671) (lf 8043699237328807100446) (lf 12215189671) (lf 12215189671)) (node (lf 1679437) (lf 9002893888271801679880) (lf 1679437) (lf 1679437)) (node (lf 2007283) (lf 1126035157779693604) (lf 2007283) (lf 2007283)) (lf 918841536031588368)))) (node (node (node (node (lf 1597587) (lf 981891931620196380) (lf 1597587) (lf 1597587)) (node (lf 163830319906826) (lf 9371846801737359360040) (lf 163830319906826) (lf 163830319906826)) (node (lf 8117504253868195217548) (lf 108861046554636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104933028021) (lf 1126034058402283636) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112709673787525) (lf 8043465042451602014224) (lf 112709673787525) (lf 112709673787525)) (node (lf 16443154597) (lf 1157502079175065608) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 9002749776382260445198) (lf 1761367) (lf 1761367)) (lf 1720445434923532350)) (node (node (lf 30238650343447) (lf 7822320290746845429784) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 115459526115348) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 115462009143316) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3293467)) (node (node (lf 34636696870927) (lf 8043735265026314502172) (lf 34636696870927) (lf 34636696870927)) (node (lf 178126521434181) (lf 16510402721) (lf 178126521434181) (lf 178126521434181)) (node (lf 1990851) (lf 134151559610394) (lf 1990851) (lf 1990851)) (lf 3318163))) (node (node (node (lf 40133852209159) (lf 954870334661230632) (lf 40133852209159) (lf 40133852209159)) (node (lf 846773498580074636) (lf 7822320306140008218676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8191291231262545068174) (lf 1107975677682155532) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 135805995245751) (lf 1098989373041311818) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 43433863553039) (lf 7379454313390888255504) (lf 43433863553039) (lf 43433863553039)) (node (lf 16577388711) (lf 141296639574028) (lf 16577388711) (lf 16577388711)) (node (lf 135804116066455) (lf 945864782929084430) (lf 135804116066455) (lf 135804116066455)) (lf 2105597)) (node (node (lf 118209782210711) (lf 7600770212876601507868) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 135250735972374) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 945838390623027222) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 8191210140627843072142) (lf 8043555122140730982430) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5973286981) (lf 747675612595994632) (lf 5973286981) (lf 5973286981)) (node (lf 16175112397) (lf 135254023749658) (lf 16175112397) (lf 16175112397)) (lf 3342709))) (node (node (node (lf 900803498022609028) (lf 954870335600754742) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288670225) (lf 9150566947541339553850) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 135253218918412) (lf 16174948497) (lf 16174948497)) (lf 69827377979483)) (node (node (lf 927837190414786698) (lf 8043681215233716191248) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639157) (lf 1125988426924900364) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 108861717659668) (lf 8120901657) (lf 8120901657)) (lf 3547567)) (node (node (lf 972878685320454294) (lf 6862972507520915324956) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 516153) (lf 91270472278052) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 1125991176375058454) (lf 14967070879) (lf 14967070879)) (lf 3375425)) (node (node (lf 95119098552453) (lf 7896044219945569435678) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175256455500821782538) (lf 135249057234952) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16174932143) (lf 909835987386449956) (lf 16174932143) (lf 16174932143)) (lf 3441021))) (node (node (node (lf 13624254603) (lf 963886881576763476) (lf 13624254603) (lf 13624254603)) (node (lf 16308936851) (lf 9372026971011221946454) (lf 16308936851) (lf 16308936851)) (node (lf 48933972254741) (lf 891795199121080334) (lf 48933972254741) (lf 48933972254741)) (lf 1135045111048782010)) (node (node (lf 7674566190327676371080) (lf 6862900447727854010392) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104751533025091610) (lf 135250735906830) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626341195803) (lf 108862657298452) (lf 67626341195803) (lf 67626341195803)) (lf 3490065)) (node (node (lf 15944730714125) (lf 7527109337371195686940) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105533) (lf 134151559979124) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 1108000967121059862) (lf 1827033) (lf 1827033)) (lf 3293515)) (node (node (lf 3288670245) (lf 8855419026968287068190) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 1098987169857306632) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315731) (lf 1098986072358944836) (lf 16846315731) (lf 16846315731)) (lf 878297595049787416)))) (node (node (node (node (lf 13221568645) (lf 878304192522305566) (lf 13221568645) (lf 13221568645)) (node (lf 3288702989) (lf 9372026945722454507560) (lf 3288702989) (lf 3288702989)) (node (lf 14027448523) (lf 675616911664529420) (lf 14027448523) (lf 14027448523)) (node (lf 9298276040563618513108) (lf 1098987173883838532) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6346382602072256233604) (lf 6862891436130552741904) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 88519813054472) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 909818393724010510) (lf 135804250415315) (lf 135804250415315)) (lf 17114816759)) (node (node (lf 47832447000599) (lf 9298059816646293913624) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 137449758998548) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 945866977925742612) (lf 6241869853) (lf 6241869853)) (lf 3440925)) (node (node (lf 52228882882575) (lf 8855419025868775440412) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412670172896167502018) (lf 1098989370558283850) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876133) (lf 909834881834975258) (lf 1876133) (lf 1876133)) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 954870334929666092) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 9298113875234985246772) (lf 11879702695) (lf 11879702695)) (node (lf 5436448785) (lf 945847190608822284) (lf 5436448785) (lf 5436448785)) (node (lf 1117028513516011702) (lf 135254024699986) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 43433863667727) (lf 7600833256674315042832) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505322647) (lf 141296639623180) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 7748542316153569624078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139)) (node (node (lf 963870386419859607) (lf 9150296715071022415900) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325111) (lf 17248337946) (lf 12819325111) (lf 12819325111)) (node (lf 16980353181) (lf 747687708163604502) (lf 16980353181) (lf 16980353181)) (lf 3244331)) (node (node (lf 270361) (lf 8043564129339985739806) (lf 270361) (lf 270361)) (node (lf 119310502125765) (lf 738665108095533064) (lf 119310502125765) (lf 119310502125765)) (node (lf 16174915757) (lf 108862792564772) (lf 16174915757) (lf 16174915757)) (lf 3449251))) (node (node (node (lf 1138699) (lf 954873085252239432) (lf 1138699) (lf 1138699)) (node (lf 11879702673) (lf 9372026955618059157562) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 1108000966449971212) (lf 185823237144659) (lf 185823237144659)) (lf 1702428837122097210)) (node (node (lf 9346855575561) (lf 7822347307946563190800) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 88520215707662) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 135249996726292) (lf 14564384921) (lf 14564384921)) (lf 3326217)) (node (node (lf 32437673631771) (lf 7822203199355556839452) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 945846092506480676) (lf 466993) (lf 466993)) (node (lf 17114587343) (lf 9002893895968383074326) (lf 17114587343) (lf 17114587343)) (lf 3506497)) (node (node (lf 810742502202318980) (lf 9297996769550045495326) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 120410416455883) (lf 882796795557085192) (lf 120410416455883) (lf 120410416455883)) (node (lf 16107815086) (lf 7748542328248197529636) (lf 16107815086) (lf 16107815086)) (lf 3359103))) (node (node (node (lf 24740957888523) (lf 1144030866671910996) (lf 24740957888523) (lf 24740957888523)) (node (lf 133053390700724) (lf 9372063002007264231514) (lf 133053390700724) (lf 133053390700724)) (node (lf 102762974726248130400518164) (lf 882783596853805070) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14020102025499227619420)) (node (node (lf 1237139) (lf 6715371531134182948888) (lf 1237139) (lf 1237139)) (node (lf 1548349) (lf 17247191060) (lf 1548349) (lf 1548349)) (node (lf 67626072629275) (lf 13288914964) (lf 67626072629275) (lf 67626072629275)) (lf 3293461)) (node (node (lf 51129237069837) (lf 8855274910680699322396) (lf 51129237069837) (lf 51129237069837)) (node (lf 1450145) (lf 141304022745210) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 1126035156840169494) (lf 1810649) (lf 1810649)) (lf 3490125)) (node (node (lf 101716168335525) (lf 9372026940224896368670) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052440094493458444) (lf 1107996568134959112) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727597867093) (lf 115462009831506) (lf 68727597867093) (lf 68727597867093)) (lf 963877532842246168)))) (node (node (node (node (lf 882795696314450053) (lf 963877533244899358) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11068316686594672459788) (lf 9372026947921477763116) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439695047) (lf 1107967981100646412) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298262528114529304756) (lf 1107996572161491012) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7527046286980775231620) (lf 7895909104260166680592) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16577405111) (lf 108862456791048) (lf 16577405111) (lf 16577405111)) (node (lf 135804653068499) (lf 1125991175838187534) (lf 135804653068499) (lf 135804653068499)) (lf 140204310257855)) (node (node (lf 10256632915856673923078) (lf 9150539907251877609496) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16980091037) (lf 91270270861334) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 135254023749652) (lf 8389369933) (lf 8389369933)) (lf 3408159)) (node (node (lf 86441664369572614550765582) (lf 9372026939125384740892) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8412670172895966150788) (lf 1098993765584617505) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 991345) (lf 111063962566682) (lf 991345) (lf 991345)) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 963877534318641198) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745419407) (lf 7896107283534492270646) (lf 11745419407) (lf 11745419407)) (node (lf 14027448521) (lf 891820487754678284) (lf 14027448521) (lf 14027448521)) (node (lf 136905775554745) (lf 9002956974950468698186) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 81605370723245044522893318) (lf 7379508356586416799760) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825655861) (lf 882794047046451212) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 1108000966584188942) (lf 5973401685) (lf 5973401685)) (lf 3293443)) (node (node (lf 48929945346069) (lf 6862945485923151052828) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292335) (lf 111061479538714) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 7748371183765775745046) (lf 6376087583) (lf 6376087583)) (lf 3457325)) (node (node (lf 1319065) (lf 8043591150937750011934) (lf 1319065) (lf 1319065)) (node (lf 972891882211819716) (lf 135249057185800) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16980222125) (lf 135251071631396) (lf 16980222125) (lf 16980222125)) (lf 3219847))) (node (node (node (lf 5033271307) (lf 1135017070347386952) (lf 5033271307) (lf 5033271307)) (node (lf 16174686381) (lf 9372026963314640552008) (lf 16174686381) (lf 16174686381)) (node (lf 8929206034056162730178) (lf 108861180772366) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 140204713140411)) (node (node (lf 44531361882121) (lf 6346382606463792283672) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622825) (lf 141298385403918) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 13287768084) (lf 16711885001) (lf 16711885001)) (lf 3326221)) (node (node (lf 32437673615371) (lf 8043591149838238384156) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564861) (lf 13288915105) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 945864783465955350) (lf 778329) (lf 778329)) (lf 3195205)) (node (node (lf 1026919682631049348) (lf 7896107270340352737310) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 981897982156300482) (lf 1098969577671262216) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1974449) (lf 9002956954059747770404) (lf 1974449) (lf 1974449)) (lf 3539327))) (node (node (node (lf 42334217805837) (lf 1144046259834699888) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 88520082333708) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 1098956382188814350) (lf 134704738771141) (lf 134704738771141)) (lf 14020102025498824769596)) (node (node (lf 46731190542357) (lf 7527046284777389129752) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107771) (lf 11141128212) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 16510140436) (lf 138003676356819) (lf 138003676356819)) (lf 3375385)) (node (node (lf 103364831715468) (lf 7822320292945868685340) (lf 103364831715468) (lf 103364831715468)) (node (lf 1614019) (lf 945863679390810145) (lf 1614019) (lf 1614019)) (node (lf 1777873) (lf 945846087204503578) (lf 1777873) (lf 1777873)) (lf 3162451)) (node (node (lf 97318121808009) (lf 7822230227550390878248) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713566560397) (lf 639588114645499916) (lf 112713566560397) (lf 112713566560397)) (node (lf 1675407239156768852) (lf 945866983562952778) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 878294296783290396))))))
set_option maxRecDepth 524288 in
private def p27986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b7e0368ade9e73194c5394f3796421ab4359857306f60d9c05181af13ee062459b4eeb8d663baa3ecc1b7028e03a4375c7030f6e1baa38eca6f022e2902368cf3501ee3cdc79a810b00ea1acc356887f06f60de41b3801100da01bc5198ee5133e27dc59e819b14820ab412185d483371abc35686b314f60c2c29181b50d4615ec2b9832f0fb205ec389871b0da21b3438e87d3033619ec29f864d0a1629ca3ecc32f0d5a1ac43598a7905861abc53d830b0a461a8c2bd857302b229cc285864d0cf60a643e487478fb21d1a5b8c6af0d5a1acc53d830b0a460dec77289f702161ac453c86a30af615cc5a38aed02b2063c539850b0c9a19ec5b887c9055a1b44520874705860a6259ec6ad0d660dec77289f70d5e29ec3588a790b0215ec2fa85f70bf229b451d8487167a04e4156826714ae055c59b4b3d8d5a1acc1bd8ee513ee11742528a7302b22cf279bc58106f60dd400981529e6b0dec1ba8581029d3b06760817a95b31acc35685850af60dec1bc836f081e0f6c03883d914e603c40c18ee514d6236c4cf89f7015a056456c47058f361c12799c07100213cc635986ad0ba53c8e185817c9e0f17e47834a0f8d661ab450785a71e45283e35986ad141e297a797cf2b0f213cb62b586ed8e061edc3ca46cb8d961bb2795c7d90e39290e521878a9e53051c790817c9e4f166c30c4f2581ea236a791c5ab142d3c7e2cd81dc941f16a45074e6f8d661ac43568a79142e16ac52f4a89821e2cc2534c5f91cdd299e1c88a659dfe0722378c6cf0de1297607d801094670dec2bd836f030123562c2837b06f2012407a462191aa18842cb8efa8c431abc35986210b8d28461c689899dfe071a46ac6af0d66171c35686b114ce29a453286a30af60dec1b7807504563c7c0138f231e4a28cc1828f271512169c2d48a5d1422012446a8251087603a437486c70f9619fc291818113113c967928f278b263bea792c6af0d66171c115837506de0a52791c6b10d5a299c3578a6906ea0dbc2fa85f9052a28ca790c7150f9a1c0278fc6af0d66171c11586b10d5a299c532837906ea08242d48a108f431b2c3d04f1d8bea0a5278dc019052918861bc836f045d186e310858b0c353c5611585c293f3290408789f902163c5278cc5ed0c693c5e009801093f31acc35886ad13ee169c4fc4f158ae60dec1b381aa9e2700540084f118b020dec1ba801101ee053a787c1cd05293c361c9848c9e1701bc0084f098c9a0bd2783c3050cfd3c163d98f038f9a1f2a780c3910ece1cbc0e54eff8e5a1d963c7876494871edc3e747078d9e1c1a520c6ad0d62290c359859f14813bf63298b4c9ccb166c2f38e649df71acc35785c09df3116c3c1c0030f061e7c35e4ef79c9a1e0277ac5850b02006c00983c89de7000c01e86b50da71ef43694ef18506072a777c4f108b13bb62d2838e8aaf1ab42ab8588929b0cec0d6430986120bfc17d894c86132514184897a9dab111476a4eeb8d5a1752772c3670ae606b275fc56b1d7e11da348c56b1dca1a42774c52b1dc53b9e2b586951dcb1f5c3c84ee3862e3b6a770c1bd0a62060276fc25503c2081a76ec3111db706f40c04ed9837a0c4419b837c9daf17c413c4ed587260f02769c4d9090d276e1bf843f0a963b3c4ed858907ae13641cf4ed1872614b42074ecf8a4a149c1cf4afb95f62be41be4ecd87ae10ba765c6b109be192a763c75106b9289e13d85f30bce121a4edc43f1d8e16224d9c9db015e02b44d949db93b602ac5134ec986fe0e7275dcebb06b906a60dd81a89d8f0edc2174ec58bda09ea761c6cf0f391ed636487b49d8315ac38a87cd0f253afe3c987898f9a1e223ccc6cd0f3215aa75ec3090eef147c10f83f90e821e6c3bb4ebb8e9e1f5e3ec87d68df71efc37d4ddd9bc613cc6ee4eb98f9a1d1275bc4df0c913ad622c816b1d671e04385c7b10e153ac617982a7157717c413e4ab995762ae41be4eaf84b60c540e6822e9d5b06fc0a8858106f93aae0e682089d5317a42c84ea7862a096c1be414d837e05320d3c1bb034d2c061c983c895fb2bf4580837c9d4b153c2834ea387020042750c2971d3f08c40f44e9d8e1a1e7c39c4e9b87a2398e73182109d3316542c84151837e054274bc1bb0676069a74ac7370f0131061bf838318813a4e3d886e29d2316741bf8e8f8be216423a5c7d90e9533c607d8cf09d1b1a5c31c4e8b8d2e174a34ac6a50d293a263e687149d0f1e043e0c7b10f811e162f68590874f00341d3477b8fb21dea360c381074d180e22c87850c061b043d64e85851e09da741c0fb18211bf63cf86fc9d0303ec28446b98d72000a73fc06b07aa398c1094e7380da39ca362c6c50e7939f639d86bf80061b0435f476b87aa398c72746e18f7e1b8239bc7b10ed51aee39b81c70d761ca2397c6c50e5d39ee3ae877e9ca7016c7294e55800639540e546f38f7a1bca73cc05b02de05a273bc78f0f0939d63cf87829ce7006c0084e7182de0422737c10116291c9e3de87268db31ef436c4e6d87a639ae001876b1cd31ec435c4e6780d60f4a732c6b10d5e0a3c30c4e619cc20e32731c73b0edf1e3c3b74e618ed21d763de875c9cbf01b407580ce9cbb03ec13e4e5b81ee004272cc1c91caf000c72ac7270f7a1ad2729c16f010d394603680109c9f019c1094e4d8f621cda725c1e10409) (q (ReplayFast.packedGroup 6 0x1abc53d830b0a4606d404486a30b0a0dec1bc81790e2a1b1c3808793028e15ac01380df1e49011e020810b0d5a1acc2c0837b06ea074c02386ad0d660d9c2b9804102160dec0d589f70d5e16042bd8111021e29bc5208181058629b422e8509096a18bc33441818d5a1acc023818114da0b0e07f8af6808f1ab435983670ae60104085837b035627dc1b7818d02ae295c1618a6d058e248c07f8046858f01040858f34808f3c2402342c38d5a1acc1b385730082042c1bd81ab13ee055c52b858106ea0a160c081d3829e248a0c0c6ad0d660d9c2b9804102160dec0d589f70d5e29ec3588a790d4615ec26782cd0222043c5378a4108ba142432681810bf2099c51d41818616148c33d81299e0a18ea023c6af0d5a1acc53d830b0a4606d404486b114f21a8c2c2837b06f217dc263867b0f961f3c3e986c70d921b3438087930f161c6c2b584771e460fcc31083d714d610cc21888db14be03d446a8047004e285c49182cb028d031e22e848480831abc35686b314f6148c02086c706ea031c35186b114f21f2c7838a3b06de0c2c78e867e818f165c0638efa824f295c2858f38818f1acc35686af14f61ac453c830b00821b1c3e585230d4619fc2fb8a6d0bea031c2c0857b1e1903662ce839c818f070c02086c70e8a1abc35686b314f60c2c3588a791cde031c51d85f9058e0a12063c1d3039a1abc35985c280871acc35680d500f2287c00a81cd00a1010635786ad0d6629ec18581b501121ac453c85850b020dec1bc870101b228ec0208923099e0b340a28143004e03fc07a8a6d11b600c40198a1714be010c0e181cd143e01e41e4824d070e0e4c31084370eed010e1bc8375041101062c0837b06ea053c04486ad0d621acc53c858506f60de402088db008603d2020c6ad0d621acc53c812714de036451d818100820b2c0948a1680831ab435980d91476049c0208a6e818b099c52b40418ea206d435786ad0d6629ec18586a30d6229e40c0835d0f2616041bd837502a604a4020837b06ea16040a980d50d5a1acc43f80511e221ab435886b314f213043578a7b0a4606d404486a30b0a15cc06289f70a860cc42b58a29086e10cc3108a6b15b2031c1ec83b9085d031635986ad0ae60dec0928a41064a0cb452b8a29018a2532094c37b06ea16040a980270d5a1ac43598a7909821e4c37486af14f6148c0da86a30096297c21c856b01ce150c0518ee513ed049e35686b30ea21abc53d830b036a1ac453c86a3024e04a44fb8a4105860cbc1ae86ad0d66036451d86b114f216041bd837502a6060402188da8303022435986ad049e093450b8eaf143d03663a8871f0e021abc35686b314f60c2c0da80890d6229e4351858506f60de4163818112461b442af84c1099629bc52f8f35024e04a44fb8a41065e0d740cf80a301e2236c38e86b30d5a16041ba8351049e036450b819f009627dc09381508e3b1ab435986b114f21b442658a5f098229bc2af87010302248c16387510e3e1abc53d830b036a02243518ab3024e04a44fb8a41065e0d740cf824f01b6285c0258a8e8da31ab435986b114f20b1c3578a7b0bf21ecc335c6a30c75010e0228047141d01060218041141d060616381b5099e03f40a140898d5e1ab43598a7b0d6229e403a86d1124606dc26782cd030228ec0448a331641066e0db852301fa3c8a044c6b30d5a1b44491871d13ee0444537810b030228ec534808910fe16042bd857306f60dbc78c84b501f600440368f4101fa2bdc0c48ad2830329a435686b30e3a27dc04486b114f21b4449182cd099e01d43578a7b10fe16042bd857306f60dbc78c8a891cca179c576801100da3ca40c0899f0a460c2c77a80ff14da066c0858111021e29bc52084b508ba099c539866b14ae056477e419b8d5a1acc1b7857b06f629a443f86d11246022478c8a8915da00440c0899f00de17d438e89f700ea066c52082ad04ce2c6c0ab8a5695db03dc79f8b30951329a435686b30e3a27dc368892310fe2a24576801101ee09a479e8b2c95db1ab4359871d13ee15ec1bd836f00da01bc5768181168e06244cf8b7116592a260448f190d5a1acc38e89f70da2248c3578a7b10fe1ac453c85810af60dec1b785f714da123424380fb1ce606044cf8b3d1696055c52b82671512290278cc6b10d5a0abc78c4f298d661ab42c2837b06f20dd4013820901e6285c01888da8e631e8c3984ef5836e3ca23a9c35d028a1d4c381c7b70e0529a61bc837500323bd238ec71d0d5a1acc43f8f3b0022006c00c86d112461abc53d86b114f216042bd837506de3cdc5344f3b8ae60dec1b380f703553cde732837906ea3bd600982091de92c864cf852301fa3c8c790814295bf1d4c1ae471d86f601b477240898d661ab443f8f3b0e3a396c35986af0d5a0dec1bc836700da2b7c1218ee5145227dc05588db011602242e3471d8d5a1acc368892316423cdc56f887f1e7600443578a7b0d6229e42bd837b06de3cfc51d85f90e3a2c5407e8f418302267a38ec6d116421ab435989231e6e2b7c43f8f3b00223cfc35886af0b0215ec30d871d0c32166407d84848e3b1acc35685810ae60dd41b385e10bca0aec25a871c9e7f1acc356857306f60d9c1348a410356043c4fb4f3d821e290279dc37906ea006400982031deb3bd47374a69891a0a545368a691475) (ReplayFast.packedGroup 6 0x6dc2a142c3836a0b0a1ecc4c907b1060e00b81828d47146435146cf8d4e1b3a3adc6a91e0d1d360da8f228d270b5c753417b836a05ea0bec1b502f91a3e352869283731a9434740e38372038a31dc6a90c7519e6353867881d306e407440e5837203920a3c1b7028d050e0db8142828b06dc0a2467b8d4e19ea33fc6a70cfd19de35386768cfb1a9c33e45db8d56176a3a1c75b0e851c8e3cd87228d871d3436147118e9a1c4237cc74d0df11b7e3a686de8daf1d3436b470f8f1e1c3a37bc78f0ded1b763c786dc8efb1e8c3be47758f461dd239fc7a30e7d1e2e3db878a8ee71f343b947978f3e1eaa386c79f0e191bd63cf86f48db71ec436d46d58f7e1b523cac7bd0f5115ae3ce856a8f271e5c2b547918f2a15aa3abc7930ad51d563c8856a86bb1d5c1ae46b58eaa0d72001c6b500051b0e36180028d6f1adc001499d86fe39ca0cec1b3033906660d9819881cf06e4073419f8366067a38dc54b0e351bb635786ec8e3b1ac475b46ef83821c72366c1c10ddd10c600d8430899706fc26540d9803a03622c0c37f0d990c1618285808d930dfc364435183720d424c4c37f1d9d25f626c8ed4929b111476840f5838203d2077c1c101dd03ce0e080f287370dfc1cd40f1838203c20bfc1bd02fd0f861c183e0835f06ec0d741ab837606aa1ccc37f07310e7e1bf839e88c30e14230445f870a117a1cbc37f072d0e961c083a487470e041d14463870a118a232c38508c90f7e1c183de87cb0e0c1f24153837e054a0a7c1bf029d0f8e1c183e28c971ac432546498d621922323c6b10c8d191635886448c871ac432141ad837606b2350c6ad0d411a2e357868a8eb30d742b58ec30eb11d3e3a7835c92770d743ad8758924710b436048db80da03ac04d46e380c21b8a35ec6bd0005131e35786ad098d1b963c786e48f871e7c3e148d58d621ab40208a770b522852469c57b0ae6142a464c6b30d5e01045388651149922f603484f707a921fe15681388ed701ac3b547c78cb23a1c22d473d8e7a19643a687c6864b195432983248f9701ac74d4777917a234c05b88aa8ea302b405789b68e8b26cc46446e38312009405f80031cd21b8a392c033049a01e43ec471d84ba03c21e2c55309610f0e1e1857f07891c6e21e8ecc8e2b111429385888ddf113407846ed8c2a14bc34546d18d5e0b6c3078646830b06f40c246cf861619f2366c59507351b262ca839e8d8f134c2a8843f0b111a8e1c4843507f119ae2b58f2f033d18be0dc807b0a4205f2310c1b5060e01e40be45818d4e146c2fe867e8a870b34267856b0dda050a265c4d7029d131e2f48668898326241c7445d845e103c2e3443187fe01bc04c43d981fe147477a439d8f4a0dee3cd86ee86a3094421d80e4864b1ac435786ad14fa167c02042c38a463c8c161867e8597129409942c78702005c1dc839a85871f4c142c79b0e35074e2f0859083070ee402941818bce16420bcc5990b210226044899d12fa058c49d4089811227640ac8a5282530e042c841278d5e1ab42bd85730a16141c2f78668818b1b3c39240c180821ac43568a5b0b52282a044c15d02ae27d2023c2ed0421010635986ad0af60dec1b780890082060c4cf40438772013a020c0890d5a1acc2c2837b06f20dd41b783670082042c02180f51d5a236c49180470c4201ec547813d155d011e35686b10d6629e41bc836706de0dd4020810b00863ab4491858506f6022407a88db008e1abc53d80c1018a17dc2fc8a6d14763b4452f8e6f00662a3c03c8f0f143d031606086ad0d660de41b3836f06ea010408580431d5a248c553813d1629030635686b10d6629e41bc836706de0dd4020810b00863ab449182cd099e1abc53d830b0a461a8c06040438d5e1ab43598a7b0616148c3588a790d460b1c49184cf059a010c060c5f5025219fa021c6af0d5a1acc53d85230616009c0bc8a6d03020b1c49186b114f2133c16680c501fa28ec2c0857b06ea0dbc24682950b3a3bec35786ad0d6629ec291830b004e05e45368181058e248c3588a79099e0b3406285810af6121c07e8a3b06ea0dbc07d848d002e0a540da812702f60104044887f0b0a0dec1bc839314be010c4fc88db04ce03c452b801100a603040e68a290416287a093c6ad0d66009c0bc8a6d058e248c3578a7b0a460c2c0c086b114f2133c16680c501fa28ec02380410d4616042bd85730e361b343e981d30bea123414286210726297c4fc867d04ce193409342858d5e1ab43598a7b0a460c2c013817914da060416389230d6229e426782cd018a16042bd81d30bea03f451d837506de0a54246859d07ce3bea0e9c7150d8e1ecc35686b3058e248c3588a79099e0b3433540c5836a03120c0c04102161acc35685810ae60dec1ba8367035627dc0ab815914ae0a145394179808e010408586af0d5a1acc53d830b0a461ac453c86a30b0215ec2b9837b06ea0d9c2fb84c702f206ac4fb815914e6142c283864d08a219ec3e786c90f1611d407f81d282f31ab435886b314f21abc53d804102160c2c291858106f60dd40e984c7036a0b3407f80c5828e3c840bc40478082042c04486b30d5e1ab42b9837b06ce06ac4fb804714e6056429f8ab7058e248c0878a41030203f451d80c5169a099c33640c58d5e1ab43598a7b0ca603120c0c6ad0d621acc53c82cd099e))) (q (q (ReplayFast.packedGroup 6 0x138c32548f591ea27fc07f893c972b140c2f783e30016118a5c8c40b1dc92df6293852d08c52dde01286e10df602fc5398122808301047a64b6780823cd227fc04109fd1c5602087148d8f010436349db8082276a349c0410d2529560208ed88b1301042c4437d80820df251bcb15071d258e52a89f2920f28dc48380ff12c525ee0ac897a96c7290422c4a6594ca0e3a5a5c1f903cd2cf62a383350d212cde19a868e8f5711a43d54a778fae1a3a50dc98513ce055c52349af9436251c0ab89ac935724944d7815d135522d64d688b5015a02ac1924a7581d6013a537c4110e6e3dfa52dc3d508220d9c3604a5985da084a52aca5102ae266a509c4a508c92826156813091b7004c46d49d989e6116246ac73711a701a41ea48c987520e3a3b5c469071d1ac60358e631ccd1abe1f3809c8d5b08c4069458580e2034a2bdc64f13b115ce0308eac898f01bc1ff83e088bb00cc3ec437980d229ba1bac5e90969049e00a812686df06d4183807f1d810d9e247845a824f07e40ed40c185060722020c04106de0d9c06082f505c62d8c77582310d5e1ab42f4866709ca3c647988b67166e10443b540c18082030478c88d481833cc402084c7024e03045b18eeb0b0a15cc1bc8375085e08fc102857b08ba0dfc2d4c5ed1f0d049e78c8b7681832d8c09380c080831ac4464804108a22d8c77582310d5e1ab40358b910b523cc42c585950b261044334866705c613941098a090e7501060208ba4864b01ac19248c980822e945d186af0d5a17bc334866705c613943588eeb04622d2c3b584111e611ace2c985908d632d8c5cd45a996c63bac11886b30d5e1ab42e98efb1736170c20883e700d60854192cb3d07a101063268b6311a63c5419280410b3e296a192c3251192167c53a43258d661ac435783250c9e29542cf8a58818316a40604a098ede0f545cc8b7d1f162e5246aceeb0d661ab41bc8367048610b42e940c181820c9446a45a98d661ac43578a13064a193c52a8a590b522822509c6af119229d42d48a130ca2281a53ac6b10d5e29d43288a4e94b71ac43568a77064a296a78ac36f06ce0bd22bdc6b30d5e165c78a445d96c61acc35785850af6103c7bd845c9f1f1d741c747dd8fba176a5b1cf8f16c53e4e73e821296c72e4478c8b629f2307ac0e34f8f8d661ab421085d28e7b1cf41094f8d891e1efa7c5ce770eca3e2a22ac46908a93e2e234838f1e7a11527c4c0fb08c904ae09581aa9f0f165c2c841d5800e075413d4f859e061d5a7c1c3e708ce1eda7c0c4f108b53dfe03583d0942f016450b47dd8f421f727bec1f903c93dee2cb85c088bb1acc35785850af60de41b7845c9ef301bc20183e09eef01741074f7585aa19227b9c5250a153dc600e839a9edf0d140d64f6d80960b740a94ae395c22b8c2c44f6b81a603347b4c25701e9075e13481d69ecf0f247b2c57109693d8e00a81de9ec30ea41d24f5f984201b463a4f5d9e063b1a7adce7d04213d6636d86b89eaf07dc14d81e69eab1f341084f53804a02827a8c6bd0e1a059a7a7c1ab01a53d3618a825306f93046608847318a92b265648ac706f92d0e5a18b4106f93d2e2728e669d6f11a467e438b87161d8439b83d108223adc3604ab78be20a2c55b4f4989ba053a75dcebb0d1d3d1e39b83d29e8b0a3c13c429185223c7a7a1c4e508b13d0600c8e5087170e2c1d483a51d6f123c75b4f3f88ae3cf61d4848f07493cee2ce8f3987023a3a59ecb3d0ee13cde1c8846708c528a601186b881431ae4756873714510276050800501393cd62f7846308c2125427f4f2f88362c82794c01300a53c9616a86469e47294c39d4f1d81f609ea737c3a31cde0e92788c7291c9a0842786c3b9074929f61188a7c9e132c541c84f078e763c163b2876f071a28a651483d09d9b3b342314efd889613641df44ff89f613fc2c44ee580360e6a76ac0fb08c53b462cc839a9d9f11f42308ecd800e0e7a761c5ef08c93ade22b87810efe1cdc3ae83d114520e2a756cb1507193a9e01186bc9d370f54739ce9508b139be21484b49cd300846364e6588da115a536c4f314d92dc674a83d48dcb1b9439d4b4d8f06115a5a3c39f08ce116236fc6df0ecd2cf6362820e9663005c1dc8ec8965b0b343ac4b21876a0e8a58dc72306b92c563ae800295ef03ac0284aed83d6079a090c13d0046048437e86bc95b3008435f4ad38d861dc41e84ab785e209ea559c59d0f612abe32d8590830b14dc18f8184954f1a642e94a8f85c60842544c23703ea079253ec68d0bb129ee0f881c694f30f54539c48f14e310443604a6f89e60e8c1d28411091e29b61ea8e950f3929ae35c80031c9a1c9c108879f83960b8c3cf49f99c9a1c9c4fc4a6981ee0ab413c827d03ce0c3416b829494bf0e8c52bc78108221cdc1ea4a5380461afa520ce770e5928ee11f81e4946710b41d146bb83d2079c11881eb0d7528a61d4841107451aee35d820e8d07178c341866e943f11ac3d54a178042035c35c86db0109285615681e8941f17c407b82ad04f9282e36289f9838e27de107899f83d608c40f2417986fe178c0bc47cd842a077a3dfc46908ad1ef62ce839e8f6f167400e839e8f6300740ef47ab88ae1ea673d83908f4717c407b827c8f3f09fc13d479d89e6116a3cdc5db0f421e4a3c7c5270a111c9621c87248a87) (ReplayFast.packedGroup 6 0x44e0df81bb11e206f4472891302b22ce2071c1d10026407c00380e3153a04f45918a0916b5038e002800703a20064009819901c6001c01881d10026254454a40e383a200140038019002622fc49580fd01fe0e3c3b3872f03960c1c0cc824f0062407c2c181bb0afa25043a4810d0226009408a89dd1376270c07189df091a185413386e9018e17d44f189c71e06278429186530cf524ae002800703a200640098199006222fc495895194122a6a495c1bd037624ac54a810d0e9225060338a968e9307040de86c300063ab43b3872707ce0e3c04e8101042a072a0ccc8bf06e606ec0de8377037e40c4816892b1282080c4a881e10262259c08782c1065e2a54014829900061d2439180a500ce06624d2c5e704f125460de81bb12560704065895101562a4409e8a0915a922fe1b981c1037606f41bb81bf153204f40188b1d026222fc49589410406078406589a512a122fe0df81bb153204f458e813100620dcc0e0837701fa22fc4fe89bb040607840658a21134b02ac56d48bf837e06ec098837306ee28241338203140a26940ab8b3283a3407c1b981c1037606f41b6837706ca2afc56688bf115224ac81589a5155a03f481889bb03a22ae2576c1e1019522fe0038acd117e04347d548bf959a407c55f8373038206f41b6837706ca2ab445f8fe11132409c55a902b151a057c00a9023000522fe5568acd038206f48108899118a2bb407e88bf118540868108abca04740b455c5021959a40ac556901f157e0dcc0e0836d06ee0d940df9021151a3e9c02a8ab92062408c0f09024a0432ab48108acc917f099c45f5021800e4082816c75d0e4e0e3c08081c8a05707040df81eb006201545464acd837a06fc4728abd15da06fc48482af15993f860ab8ab495db2af400381bb037e0a5c0988ab102262bb47f04113837606fc08c811311e13f8600381bf03760a5c0988ab1205a2af480f8abf205607e40e88a8d155a04f401e89010daa040c7f0502b800e06fc0dd829702622ac480f8abf06e607041b6837706ca2ae45569031110e23c4815811d1222031c487810303921cb435f80a5205e2aaa818c0ff01fa2992817c005038206ec066806b1586108c562502d837606fc4d2810f11f1031e2c1857d018d40ae0df81bb11e2244c0ac8ab4a05303fc22b5027838206f40df889911ca00c44a09023204a078455e5025837e06f447281bb1256001c0988967021e2ac2811c1bd037624ac0e08899000a408a80fc007000a0dcc0e081bb037a0ddc0df801d002e006c5568a8d203e226449588e5027a00c455889410262080c0f090238196409c4a8501f802e006c546901f03d6408a80fc01700362a34556901f027a4092813c0ab15554096003801b1f55407e00b801b151a0074003837303760ddc0df88f911e2080c5048ab1004600f436a901f0d6d408e00d836506ee0dcc1b6801d1572001c0f88aad037e23e4810c13d1f55407e0aa8ab4a03b0ecc54f501b8be20bc4334501985ae0b3c0f350178b160c5418c85c8805f1bdc3b286bf020e00bc1c75015803208ac0ef501389ea116a808c04d00a6113437746eb80a60134269844d0b1112ee16684cf028a1bac07344b7897615bc25b500f870a0e041c18551085e15fc258500d8b0e160c1df4edf85a23b7a31dc2cd0c7506be2ad81ae894300845ec412f81f617cc097827d1d2e0cec0d684a1201904be2f980fb068204bc0d6900d8a9e1192805c4f508b1402626c84d10749401e24e86c0a00b18e431a84990c9509be2c5826f03bd3d961d186c11ffe134c7b242278452088c1be42218442089c1be500388ae39ee73d838e8ddb0c64376423b80da08ec065834103d14006038842307c11b1e1c083a10d8e3dc429680d89fff0e8c3608ffd89a60f227fdc42707c10ace15981e89ff31be43b34ff78b3a07727fac2d303cd3fce1e483a49fe30d242ad81ac9fdf166c0e94fed88d23e927f5c54d0cca1a82363c6c70aa2036426885889fd30e8c36087158a921c527f3c3ef07193f962aa8f6e9fc713c474d4fe18ebe0e3a7efc1df05ae076a7eec0150402076a7edc015040207727ecc4d109713f5e2aa81ac9fab00540fc8fce9fa708fc0f44fd18a5a16227e7c1db062a07727e6c30d03bd3f2e31a86391f93135432546d78dae1d9a7e3c2df04113f1609e803c9f7f13c47df4fc38a063b0a7e0c6651db11c5626987149f7f0f547dece9508b5189616a8f750c9618943594fbb85a23eda097c341025e15540d74fb98ab2156c2ec4fb784b60c3c1be4fb588e60e3a7d9c4591f631be43c34faf88960f1a7d6cb1d152a3e9e0e081bf1f4d3eae55e8a0915613e9e00a8fa69f5305bc5494a09837606fc5044fa783f201327d2cfa107213e8e03186c29f4339ec22c4f9f838206ec0654f9d8be611823dec01d063216cc37687bc9f37170c2e283190a661a2a0d4c55503513e6626885510b113e5e34b86329f2b140c1f14f8b8be209ea7bdc06d01d6004c46d809906370c6c76d4f4d80e20f8a79ac2d50c953c963158f249e6313543244f21862a0c3c78e84b49e3303e425385eb08c13c5616f864a9df7148c7818e890cfa0bb40bd4ed98aa63b62775c0d11dcb1554097834103553b661a186310d413b061fe83e09cc7138c1708152974b099407a4ba389c6053a5cdc4af0d812e667908142927b)) (q (ReplayFast.packedGroup 6 0x2c6e0ab852313e52bee0dd81bd037e23cc0ab88ea95db043c1608b1b033d2b8e0dd81bd0caa19444b149d7837606f4327897b92f6275a566c2af0bda1a5c31a8acd04f2003c0f3859105be164c5764acd8bda0abc34b8acd0c6a3a3416d8afb15c6199c179854915da18442c88383070a141c0f4857d046e0df257dc697055e17b431a860f15db0abc2f686970c6a3f247464ae3855e17b431a84d504ee39743348671141e183c8028940959b0bc480d831904ed2a0e1ff801b098e0f8c80089db073529b616782ba944f040c1c84a218a4e1a0a502c3a30d820ea4247900293bb2774679846b1b91278e07b855903560d7c1b0834106760a5413b48d591aa1e024eec46908da33b24ddc3c9089611142e349678436071a4a8c9111fe525062a484b292570b6c309864a92330184361447f88fe12042c4491787fa0f8a48ac0670d85244e0348a6c92230e9421f86c0921717843594909863a094c11749018bd219c247cc3e3087a0f92478c5e30d0219ba468c68b06260a2c78e48cf802e0e623dec22b0b2e405420585c50f7a1722466c3850bca3e1a465c77107a9231614788c38bce187a45fc33703be3eec78f48af876e3b2244cc43d0bde2df42f78ec31f32118a443c46b08b103661bf80d88ebf086c73881cb0e9b1bd4395474b802639423a4c4f10e3f116474386568e273b042a583e28dd3001c04c467b838206f400c809888ab0a3c78f434f809e005410242cb8afa161c2ba858315c601d400983c915220ecc01541ed859607b21a6c4691cf61152177c48f02650b2e02d805915ad07b65558061156907460e081bb019906762c181c10b0e06fc0268055002e0efa0bdc1c10376108c066415583d601320a0c42107c1046606380630232019c02e8ab50806400459d411b87ae033208cc06715ad044e0dd81bf01f20b2a063c06b00ce2cfa058c5830aea161c2be8ae308d62ba2015c1c1037606f40df8007203e074400c80130056226444388a9016203fc4658119018e233c0ac8b39152e044c5994119838206ec45481bf110e06f444c8133119a044458e8a951646044e0f89030816307040dd802b037e221c0de889903a2004c00c901f000e0dcc1b6837706ca2a4c5418b0515f6044c08d80c70162232c579851d099204c40a0819d15ea07040dd88a9037e221c0de889903620d940aa8157118a05ec4688547033e008408c88bf059207b4181814304071c0c56f419d8e3e1c84744870302fa0d4c0a1417b8c623faa0a0c34d069e2e640be411b838206ec45481bd1132233c0ac8af481630dcc0e8836d06ca0ddc00c8afb00262a4c002802b203e2c140588afd03d6079411881ed038206ec45481bf110e04340a0800702262a0c0de88990362031c465851d02361ae445f8e4d060607140be828506ba0ca4106411b837a06ec0e0802b1152046c44c40b1838206ec45481bf110e043c461810d06da0dcc1bb836515f622bc08c820303c2032c45d80b115a1044e0e081bb115206fc4438133119a0444579402b83a2004c0158a93022600c4014836d06e600641bb836515f6407c582811900ce2bd208dc15515e904660e081bd00063ab439383e70e92071a089c1d1203e00ac0098a93000e06ec0de81bf11ca23c408c815502b2244c08d851d0225046e58281bb037e243c1c780c70ece04cc361802315e5044e0e8802b203e2c1408c81bf037623c40de88e502b2055c485811b122600640bd819d0cc2044c48b87d3050a1d320cec1bf037a23940dd88f10232055c485819986da0d9417a417b86e60db42be81bf0bea11a414a8b0f1202140c2fe868b122d046e0df8913037623c40de88e50aea15f4285864d0cca198448c89170a8e0cd43a68a770e2504660158af4822719343308917061619ea071c427019900ae0e8901f037606f40df80e311ca23c40158155167206fc0dd80e311e206f4472901f03a200ac0aa8019166606fc0dd80e311e206f4472901f03a200ac0aa8013152e06fc0dd80e311e206f4472901f03a200ac0aa80a50002044c08c838f0ebe1b540f8803c8233070400281bb037e038c47881bd11ca407c0e8802b02aa029456b80cb019a001c1b6836508ce1474239846b168a2d042f28463023205ec18589170cc20bd208cc1bf0e321b2c1a885cf1229044e0df81bb11e206f4472800712160ca417e811308ce1474239846b02f62d145a087130bca3e74795874b04fa067417785470c9a3b6448c41138b0615f40df890f071e1d9c37c810704fe289a015c1bf037623c40de88e50026006400380050382044c08c890b02ae2a5c599811b0056008c05388f9166a2c6456b8aed0261046600380190026044c0df81bb11e206f447281191226056454b8b330332046a369c267026106660038023166a282458c411b917e000c0818f8e8233044c0df81bb11e206f447286e90232040c48780c71222066447c8a37023600ac54a419986e60ddc104411986e60ddc0df890104ce046410481e7163d04660df8909037623c408c80030da61c9c0cc81eb117e079c5a748bf80061c9c0e081bd1d5a072c1f38749842a02720ccc03d03922a62089ca9d022606643748b230046000c369803d03d62d6c0f382970242123c1d28b788dd306fc0de88e5037604cc09880c7121e040c1338900833306fc0dd88f1037a239448581571671) (ReplayFast.packedGroup 6 0x18ac7cc41758b060db42be86d10c1e24043454173838206ec5a4814302ae22b417e8afb0b0606c40de85870d6a24ec763835d0e7e1dd43d087d51d121c1426689e102ea080c0bb818f0eb214840b9851d1436051c38b89ea831f2d240a181570376070445682fd0aba176c4cb818f12c619f42bd85cb0b9a1d444f4418f838206ec5a4814302ae22b417e8afb037a16d42d989ab13ce01e410f862120620fe20bbc1b102860bf476381750d6a1e8436581c103762d240ab88ad037a039403c807b1356286c2db8feb132d05d60e081bb1692050c0ab88ad05fa06f421b843b1436265c2d985b712c626ac03c8efa8287214c0a181718b2606020a1c1bf121a0c2c4e084cf0d520b0c0b881c1118e06ec4e88b490362050c5268251087605dc0c7818b06620cbc25d8a25032625920a1c1bb13a22d240de8a490616270435482c3028605c40e088c7036206f40ba893b0a861f5450e8079159602742d989630a4619fa0bac1bf121a0c2c4e084cf0d52050c0b881c1118e06ec4e88b49036206f4126824b143a28940ba85b70b9a258c52380890a4619fc21b85471f090c2e2c183730c96164c42990228587050c0b881c1118e06fc48681bb13a22d240d881bd06b20b0416682c512ca27045168f2b0112151c185860f0c26258c5258523099203fc33f82c30fa601e403d8799143a286c21d85b714990c2e0df890d059a270416089650b063cd20a1c1bf121a160c2fa814305820b344b28f351381050e1b6857d0bea0c2c528868b037e24344298583028603fc525848d090e16542b1c5ef0b21050e0e088c70c5e28741268171037e24345a481b10286159c2b184cf0c42270414289a906b9050e0e088c70c5e287403c824d037e24345a48583037606f42c38725148a050c2b285210a3a1f6450d8a4b0e2f009c58041438382231c0df890d0c5e287403c824d0bea05c40dd89d11692160c0d886211dea1c5c14280310e06281c0a18f1503162704354835c86171c644e085f7149617e451681bf121a0b3418581c1118e18bc50e8079049a17d40b88b490b060dcc1b6857d052a12340e18393043e291426687408e3317d42c183730c950c2e2fa858306e6291c18581c1118e10dc3178a1d00f209342fa858306e60db42be85f90bee28b45258295091a070c1c38ebc8c5f17d40e088c70b060dcc1b6817512c6150c1278a070c9627042fc8f0f1459150e0ba89630382231c0dd89d10a8629342db8a47086e01ec31786cb01ca02ac05689988c5f0704463817512c6150c52685b7148e16c40b881bf121a160c2be87190c5e03fc52584870be63f822a1c6a70382231c0df890d037627445a4858306e606c42a1830b8c9627020bac36d0afa1a2c2dd88531d1d05c65a4835306aa0c1c0ba830302e20c2c50e8a2d14a216d452690250382231c21d81bf121a160c3ec84c9099e292c49589c0a04b287451681c1118e06fc486837306ee009c0188eab140d3ae633f84371f09249e0de81c1114225d45a4824d04a2252c2da89968f1b15d41b281d30d411c1e2d989d68cf31dcc1fb40df969219e447188f10bea07040dd81b1037a201444b8929149e14fc04486a5124e1834307897312b6144426482c502022c5c27b84f5161611d47e4878d0f122ab4383875701be051a493c1bb037a24a419a853f12f6275c28a8eb90ced19e647885f5169206ec0de815d02c61ff452780890caa14f4195892712720bfc33c8eb994ee1f22493c1bb037e06f446e860d0c1e24c449389ef82022c5a143c1bb037a2d24478880f149e0224499832915f617d40d882e715c61834307898f12be0b140808ec71d720a1a4cbc1bb037a265c0ab89eea047074c7cc4a4f8aea0d9448586a093832d244e08a4e92c72d240dd81bd12c528f673889f18de6000a4e0c1bb037a27c24b2cb49037606f451e89c102b22592810c1bb037e001c0994ff38d2e19c2557c3bf009d16e62dc8aae96932d247f98b34a03f109c1f24ff386e60db42f682af04ee09f4007890b1f0e0a527f5c2510bb51e6e128843b0f352cb62678b2c9fc30e142c84fc980de100c1f14fbd80e2074621381d09cfb39f47bb4fbb87662a5a4facfbd07a5194e16283d88af715ec329865113e915ee2bd89d09e3f01b40e84e878e0e1bc474345a783760e842d389c6966f1a5c3244a49866a0cc404485cd1449266652485cf14490d462a38b368327009c0188edf140d05de0c9843b04a21d641ae817302ee0dec38283510312050a0c9c2510325150e12884cf059a0c2c2a18193832606440c6835d06f61c144cc45438616148c21d8251099e0b343ac856b031e062c378835102de150a4d4c1bb13a206f419a832f01123cac51e44cd8e0a0dec2668f1e8593160c0dd82c9058a26a44df86131e293eae3ef868e9b93160c1b986270c91080e164824f00620d74101837b1b913e662c183730c913cae2c183730c52192278fc03308723a1e0a38dc982de03a2101c031049e080c0a34cf3804e0f1a5ccc1bb037a058c0ae86531271266e0e081bb114e09444e94979837606f44ea815912f125ee0dd81bd12f523be0e081bb114e10ec21989d30b96272a471c1bb037a06fc471815911dd26661a8816f02850bae0e081b1037a06fc4ba899b13322284475899705ce0bac35382cd04a210ec49d87a70bb527c64cc815713e1)))) (q (q (q (ReplayFast.packedGroup 6 0x6c41b6857d0f321f4c367897b05821a2a0c7c36d0afa193434589d682ef00cc21c81759d0e15aa0a1c0db037606f4494851701be2d2447184cf0d52050c0dd81c1114e06c40ba89d30b9623bc2e689cb0eaa26c43bd80af082905d60d8879a828706ec5a480db11c6037c2b0853b0a72272c4e785cb13a606ec0de89290382229c16684cf0b06161c2d38feb0f4a1e9c2668e8719e6271a06fc0db1692160c1b981bb01be05640ae89d50c96037c5a480db02ba05640dd89d50b2606ec40b902281bf036c5a4858306e6050c06f864a82bf12bc1d24143837606f44bc8163126d036e5a4858306e607040de8143101e25d4450815f049a09444a589970b62036c4e0864b03a6192206dc14302be2d240de897503822284128899701b6249c4b1824d129616dc4c2851f086e16c41ab835b037624cc0df88eb101e06c42678175028a043c0c6896b0f321f4c3ad895f04d616420bac14302be249c4b181bd03822284126894b169225d412889970b6e261428f843706aa0d6c0dd893303621c043818f030f2219f42a28177131503760c481911e5a051206dc1bd03822284127894304962564126894b06e60ddc01380dd01b60824103822b047e2aaa0afc1bb037a050c49981bf11d60704450897516920dcc1bb815f031e062405580ad12b2262c2e8819306a60bec17c894b12be05d44e084cf0406051401380311d56250a101c1bd0286063c0dd8933038222840558959015a262c2e88975169202241438191065229dc37f4193837606f45a4814302be063c49981c1114202ac4ac80ad1316174404486a5050e06440c48975065206fc47581b10406087c4e081931d75087e26782cd0ea5080e14381bd028606ec49981c11142063c5a4819102be25d419481bf11d6203c1b981b106ee009c01889430406270435482cd0e9e2b7c3eb87b5043e1a3c1618088850f06f40a181bb12662d240af8975065206fc475880f03620db42be8286831f057c0de814312ea2d240dd8933065206fc475880f03620db42be818f050f1934173868b0bea164c3c680890d4a0a1c4e084cf059a2b7c3da863a831f06f40a1897516920b940df81bd028623ac0af81c11142063c01889430406270416686a912ea06ec49980270652203c1b981b106ee2b7c3da821f05820b0e32d8f8704110b062f88670843f06fc0de814311d6250c10189c1099e0db42be868b0bea18ea101c1bf037a050c47585831e2a23c4307860d12be27bc4c7418f82be063c0de814312ea06ec4998329038222842c183730362039c1bd8203043e270432381930da223c44af8a8b05f20d7210fc1bd0382050c450818f01ce0dec0af8975037624cc19481bf11d6160c2ba81b10d520b3425d835d0216043c08882fb05f225ac4ca894b12be12d42dd826b1fc1080e0de81c1028622840c780e70dce1f5c1bd8975037624cc19481bf11d62d2410189c10976043c088818d12d6265434786310111080e0af81bd028625d40dd89330652203c0d8819304060d7417d82f91296257c2dd81750c461642101c1bd028625d44078b4903761aac3528a8b132e022432d819b8b5a16420c9c1bf037a050c47582c1058a25ac4af8f2b02e9057e0c781bd028625d45a481bb1266057c19481c11142258c0c9855d0a3e146c50d898f0336080c044866d043e0b0c0738a770dcd0b0e0df81bd11d60704450803300522604756828587262e1a10fc143037a06ec49981c1114202b44c580ab12b22d2410180890336063c4ba85cf06a21f744cb4203837a06ec0a1893303822284101898b043e02ac2e88958843f050c0de82031316258c0c9851b131e06ec5a4851f143615744ba82ff0d4e063c4998329037e23ac0e088a103622bb44b58f2b13820b3435a835d0d961c8c073819f004e00cc0888981132a0e844be4203837a050c4b181930a36263c0dd8b490a3e286c2ae897505fe1a9c0c78933065206fc47581c1114206c40568aed12d63cac4e082cd0d6a1b2c3be80e701ca00cc03a8981129a0f2c209419b837a050c4ba82ed1691064e0de814312ea258c17f86a7031e06ec4998329037e23ac0e088a1169206c40c98651011205dc4c580ad0a8a2bb4596896b1e5627020bbc64d0aea0d940dd81bd1692258c0a189750ca20224350880f0b060dcc0bb890b0c960baa0c9c1bd028625d417f86a7037624cc19481bf11d62d240d8867d0f921f543eb893b05820b344b589c11e5602242a3868e831f06f40a18975037624cc19481bf11d60704450880f1692160c0d885690aca10dc21d84331436265c4c585b70b66258c18481770cfa1f5449d82c1059a25ac31289c082ef2d240dd81bd0ca205ce2e5808882872d240a18177031e0ba40b9418f838206ec5a4814302ae22b40de86ab0d4e265c4f985b30b6a279c04e807b14fd05de0e081bb1692050c0ab88ad049609444db89970b9a07040dd8b490286055c4568251132e06f412689ab0b6e279c03d85b51636258c2d8882115f60dcc1b6866d0af61b3c56787d304560a140cd8591137e179c14a417383762d240a1815705fa2bec0d881bd06da15f40b9855f0986132426789ed13d627046e482c9011224ec7d5864d15c61834345417383762d240a1815715f606f40b982c1059a0b144e289c1137e3cac044817512c62c6c57186cf0f921f5c347854113da) (ReplayFast.packedGroup 6 0x135479242fb889e2e9217cc59517210bae07d8f9c85d30b845d142e789c23db2164c5f31cb90b0e2ce8f70858317cc78e429989ca123c23242878bce0a3c742827905c6001c7aa428587660e3a127c2dd029d093622180f084070ff416341918af215fc21f839b07321664243418f81ee09e2072c43b01ca0e747f541778a1e15b42864175846e07a20b9c2b903d1058e2f682b104f105862f3861c82bb0da41b58e4a828f0c6416d868b0aee192a074c2530485038626d864a81bf06dc1628ec681bb006411581da81b7110c0798f1701e102260dd81bd1692036c06e815d02c603a4044817301c215742b0853b125e037c49c82ff0cfa1f443d081bd038206ec44885cb1fd624d206fc1bb037a2d24074808901b603740b1815d02e6038427685610aba037c0df88dd059a070444887fd0d5206c40a3865b0b72164449685bb135601f41fb877905d205820a3c36d0afa051a0b9c1bb037a05740b187fd06da15f43268b99028f293c34540e19692037417481bb037a2d2406f80db01ba05740df816311ba133c0e088910d52051c3d3817313560bec12680e10aca14542898939125a16cc2ed893481c31f540dd81b1037a15ac33e80e1127105ce0de81c1037622440d881730ad610dc21d892d0b6e24d20b9c1bb037a05ca0a3c0df1692036c06e815d037606fc0de816311ba0b340e088910d5206c40b089ab028e05ce28a8513127216fc4964147969206f40dd80db01ba058c0d880df0d5205740e08891037e237416681611356133c0a389390b6a1e6c49a416185f6093449d414781be2d2406d80dd02ba06ec0df81bd02c6237416684cf0382224435481b105fe19f449d87d304a209343cc8935135610dc2db892c81d3037c5a480db01ba05740dd81bf037a058c46e82cd099e070444886a90362195429e832b01d224e428a82ff0cfa1f4c3ea8799127610dc21d824d125a24d42db89aa81d3037419580db0a7a195406f8b4902ba06ec0df81bd02c6237416681c111221aa40d880e90a2624b42d985bf126a26ac12882fb1d7503a65a480db01ba05740b180e1065614f432a80df037606fc0de88dd099e1aa40d8869081c306f40e081bb112210dc21d892d0b6624d206ec0df0d52036c5a481c1037606c40de88e3099e0b3407485f50b2623c406e81590a2e229c40b878d011214f40708033087205dc0a3879906aa09343e9867f135616d44bd40e181b606ec0de8b4901d2164c47880dd02b2205c3c680890a7a070445385170bea037c47184cf0d5206c407084370f321ee431d40e181b62d2406e8159037606f4074859311e2205c3c680890a7a0704453815b0a2e17d406f88e3059a133c35489c901c2051c2db89ab060e01e477a80fd13720f642c8860b1399051e0dd81c1114e06c44e9899b087605d20a1c0ff028e11dc3c4870081c306ec4e489c70382229c26785830b0e009c0148ead02860f243d983930f12273407f847681bb03a44788b4901b6238c0e081bb037a225c494816101ba00cc014896d01c2144c28884e912de3ab4142897281c3036c5a481bb037a24a40e0889711c603a42c988f1100a1e3404483350a7e17d406f82cd099e1aa40d880e102861ee43dd8799127610dc21d896f12ee16dc2d983088287133c31d40e1837a070444b8b4901b6238c06e8031127e06ec49480e90b2623c4402878d01120cd429f80df099e1aa40d8824b01c2253c3aa874702e503760dd81bd169203a42c988f1100a1e3404480db125214fc0e088970bea037c47182cd099e1aa40d88143031e25dc06e8355049a25142db85b512de3ae44bd40dd837a06c447181c1112e06ec494853f031e25dc19a80dd086e0644383896e831f094421d80dc828706ec0de8929169203a42c988f1100a1e34044833501b6070444b88e301be1aa40d885150a26144427384e9050e25ec4b78973173a25dc2df861507fa09444a2895b170e0c041c8821f0ece043448a40e9837a036c5a4814302b203a44bb859f01bd05ce06d8b4901be238c16680271dbe2594087829881d307040de80db1692050c0ac88970a7e037c47182cd099e1aa40dd81b1050e05cc49f818f0ad61e4c3cc86f10eea1f4c1278945049a03a44b785b3040625ec184864f0eb2022419885cd129d093e14381bd06e60db42da897b0eb63c3c4ad40e9838206f444b85830b0e093403e80e907f2009c0198387079225b2101c287037a16dc2d983090cfa25ea0c7c0db1692050c0ac81bd0382225c06f88e3059a1aa40dd8437086625bc4b885b7128a172c1268089066a063c0c841739692036c0ac8287038206f444b853f01be238c16684cf0d5206ec0d88203086e10cc4b789710b6625ec127864f02e5093e0ac81bd0382225c0d888e30a7e0a1c101843712de16cc4bd85b7061200c412781910cfa062c3e7870302890a1e0de85150a2625ec2d9896e840700c412780dd81ba064e2b586f101cd06460e081bd112e06c42b2843712de16dc2d9830912f624ec3ea867c828706ec0e088a7169206f40a1899b049a092c4d589b10b6e272421b85cd0321050e06d81bb037a24a428b81c1114e037c5a488e3059a1aa40d881430112063c0c88437087610cc4e489d3139616dc2d985cf135625ec4d883070cfa0ccc7ae41919692036c0dd81bd0112063c29e89290a2e037c47184cf0d52)) (q (ReplayFast.packedGroup 6 0x10da3d2c46908d634423d0c28500462c523cbc0eb1cbe03343bac34503551cfe6ea86c71b6d1c8e005850c8de3109c7bc46c7855e3f4a328cf470ec118ee15786ba8abb164c2ae460b997a0a0c631455d8c7616546504535829a053c2708050899b134424242cb8ada15dc259422d812e026c29a8eda81b7157431d84cd2032036c07d870104fe0e1c2c58a69052a18540a7836b06da0c6411684a3093a1cfc64882cb0c1626ec10483a303ca173c2e3841b081a1622305c057000a08b430581eb03ca0134029823101160ea42e3838f0b9a1d8480d8e4d198e2964640460b94ca072439587970d8d0b2e380856b137608241d181e50b9e106c2e3840d0595036e28786f10016036c305901904fe162c14a830d04fa0abc65f87230efe1942391c7270eba3bb40e446f181b640641c3858b0de215ac2878a69052a0dac18c822d061a082413e81e5055e3d942e785c707ce0e443b18e750ca232fa378c60b0a1e001c80c827f052a09a418b822d0de1036e80c872301b60a52391cfc9080601bc3ba460ba032162c305800b19220abc0f4827d200a2b341a3830d05e9182e13f87a10c16123c1d2800720320a541348317045a1c8c0f38049012d1e8680c858b19220a54157830d04f9182e3058c8d191e115c3bf875d0f2a18042d0838e8f373c1439647999e7e0e3a3c7c59f0ecd1e361f283e10a921e3a31dc55d0c7632523bcc2db0c9518ee3bc863a8f130ecc0f88a648efb06f40e080968ef31df465940db88060dac18b822d01b51c8e18b83150e461de23bec2af05920c343ad477b8b1a00423bcc36b062e0c5407980968e9f1344246463b8e9e09fc31d8c89196232bc656862f0efe11642798c7883c70abc0f1463b9f92139413f8c89196232bc31d8c5e8eeb001c7749019013e08b414a475ba0320a523a8cee9013d15762ae873f0ea11d5620d85dd0ba619742e3473f8a1e119c2c5875508c2128c39f475589d214ea3a9ca7111a51d46658847318bd1d3e6588469195d1d1e15a8741847a07a239fccc308e6319a392c3470c691c8e04f8449012d1c6619b837c883f107c803471781320c6c04d450f89d2143a389c3370dfd1c062c587008e0f0ef41d242cb8b1a162c00882cb0b121c0624a900908c11bfe19c81e88de3027c0f383e703d6299a373c23d03d20d0c2ec46d18ada15bc24646cf8af215fc24646ab8d2e199a348c58b0ba616b4333468f8bbe08dc2eb467f8c721894319466d85a6053a30ac4610cda11922b4c41b0bba175a2aec4cd0aba18543478c91070e15a417590090cfd15a62c580fb04f20a6c3228569070e125434883e7081a299c24686aa8d2315a41c386910ece1ebc1c786c78b4218046614691892a162c07d82790536191416082e30ad2163439786c50396072410a81eb03ca08c42d286910d5612342bc8fff0026004402b82128d57168c51a46918742173c51785c70a5e12322b4c56919851a3e2c585668cff0bac1ab866d8a4a123232dc7670721195611881e28c2b13342ae858b0ace32ca309c22d044a0df22b3c0fb0c25157630a85670aba32f41c38c6309120a0c65f8655071e29943b185a30f2e18022b3c4bb0ace32e463f84f306f211641d48e7a8cab0ea42d285a1074a27fc51a84991e29194622c8cbb09e632022b3c4bb0aba19443b387630e5e39d43cb84590caa0a0c2b380c08cab31842798c5a8ca30e3c1d483a50746123c20886510c42115a328cc611226316a323cfa1071d18ee443877f0c5f1c9c3ae879503920e3c2d586008c2b1854657462b89e60f4a30ac4cd0aba0e1c2448c5f1962162c53482830b1631bc659861d0efe185422b46218efe1876393875d071e16940604615855e09dc5158e97023a26f2309c2af04f1157664486131916323430a877f0ab918563ae838f07520de4639461395b601bc2648c88831f0ab40c743bb87760e8a305cc8f08d232322edc0fb04f1172e17182c08b731cb40e445a78a4a14b41f144cd899a32722cfc0690d8515ee575847315a115ae2c68f168ad30a0c633455f8a063e5444c83e4899b13342af8c9b08e631722b2c5250b11157e2b28c97192a3264251855f0ec21cdc03586c108220f5427283568acf168c30045658aca325c64a85670abe1d8c73a858d08b213c41d28c9f06a20ccc26f86248acf123c22b877f0eba0e3c1d4837918e915962348c9a8ac313cc0348e6c8abf3d841c7448b8f06402a244c48b0aee12222aec45909e631ca2a2c3e70721150e2e886388a7703ec287cc6308e632f206dc06f0b1a0f8406d809c8a1b0f841f283e709ca3e92274c46908d63192273c4e50875133656e806f192a132621083e109873fa41f244bb8842281221dc3e707c510de0848ef1086705b410a809e882b0f9c1d48eac88271e0c22c43f9836e2cb2143c59b050d050e2648142843f06dc10f43f783662cf21b7c52106dd0f660378a828597006c165439d8be623421c9c59b117d09462ce86c6832310f40c840e584a203921bdc3fd0e250d760098a7486b7166476742038b2a080a0a3c60f028d038616f80e086b3166c46243578be63e22137c00704dd0d5607c8a1286a703dc50443518bd23a32199c5e91f2d0cbe29186ce82c703dc0b140dd8b2e0372194c4db125505ee038817a8617165c80a41af869206ba184c4df1e290c1e170893c85ff) (ReplayFast.packedGroup 6 0x26fc67b461d89d211a41b3807718ea26fc6c444e989d2164c03b8367193626fc6fc436786ce11a430e84c300ca009403b8597100a36da30ec4c300ca0094361800306ce11a44c087d10c3a337a1b3c02509860194361878700ee164c6c784f306ce130c03280250b2601dc6c784f31bf21b0c3ce44e980ee164c2358cfc80ef130c03580770b26165c26184e911a211a44e4802d92861e043bf87370eba18ec644802d185a0fbc1c8463b89e6234c50244e9804a18ec27487cf88d2201237cc5290a0d13a601280770b26165c2618d8109d21f4231dc02500ee164c2cb84c31af6374c3e78cee80ef130c035894509d2130c31d8a05082223544a284e90c76260439786f90986253401285930b2e25ec03b463b898613a44a2894d004a165c31d89430efe1d741c883ef0aba1874607463b898613a44a2894d004a165c6d2855d0c76086c612494d8d861afc35e8f090fa2260439686f507ce0fbc612843719bd2516261806b11a1243607588db1ef608ec10a857d0c260a6c35d48d1928a234427485930b2e130c5028411121a23144db494591a213a4012880491a313a42c985970986272c27988d10ca20fbc2ae8c4c91a300943e8479d8d821dc446944e993a211ac2348593098623443ce897b09d11e7648c87870ee21e7424786c11a42104456688bd1a4524363ee8c648ca319441c848d589e623544a1475389e61e1c3b8879d091e1d4a469c41111a5231627988d5110d201636189808fa712a421486c08987165c261473f8b161a5c34886670852106c34285888e4703540b6809889871cfc3e984c30e4625346458469137d1c8e39f87d309861c8c40289be8e47318463d859308d632e44c082830df239c406d8c0480ef31fc62d89c5050601da261c4c30e4501de0e5862f020e042403b877f0006045481444c388d6164c26147d38e7e1f4c4c5880588d211ac4a247d38e7e1c8c39f859308d611a400589748e471084391473f918a1cfc6e785931c5e11a42ae8d0d1b3e2434624473f93a215744cc873f0fa625f439689cf0182244c0f58c4f100a30ca4e7c42718bd26664e887230b262662463c89903d1231601289d1118a373c686859300c6273a462c9d1004a23144638cde8e7f1cfc64449d18b261e924e7ce2f139b187400149cb8b26368a4e4cc7312f635ea4e3c9151301271606d8bfe8dbf05bc36f83908a1f002c4cb44c388a2002c234850f1626130a462c061001624644628f089383036c5fe4573804a15ca4dfc42d14091f76491842d047e3f4c51d89b90fba3baa4dcc923085a08fc7e98a3b1dd601241d149b792f631fa4d8c70d02d526ae1188b76935301947a9499b867e090a4c5c025131526662138cb0932b0e1c4ca499782f6130a4cac00b084213242c38fa71ffd262e7d189818f0e1d9c3cc48c788d60094463497d80161d9473b84e78722139c22c497b8016248c11f8fd3085a3b940694919804a24624bcc02500c6000c4fc86b892ef00947d149759626132224cc49907491c1e24c87068987400421184c292e703ec68349719f7206aa4b7c0fb1a2d18ae034862a927f03ec49f493b81f624ea4b6c1e7055e34ca4b5c46d08b125962398f0892c703dc694492b81f624aa4afc0fb1b51256e1f388da92b3164c6ab494f8b2637ba4a6c5970b2637623c5c5931c7d11d63c584749297164c6b349458b2634624a1c46913b11ece3d98e70927f03dc69f493d8b26165c6ef493b81ee334a49cc4730c5d1b7e36f8086926f164c6d649358b263472495c0f71a5d24a62ac81aa924f03ec613491384363bc2486c2830ebd240623584690fad23be02d82831479238e02d86c291a3164c67248c780c6231a366c04d0d9a014a465c46b08d2304a463c00b1e121b0c462c3e70f0e3d0c1f148bf8b2634c2456c967133e3dda453c05b0d7d10ee005816b02ca139421d8a2691430f9c21b48998462393a44bc73b0421201615781e68fbb09843d347d98462296205fc411017d1f5e07b8cd48dc303ac04b40bf8dc21bec05f8ea102451f5609d81068fa711a439147a783ca07a416882088c8f11a43234797809e01341d481eb1421093e141846d049d15762ae8593005916e6141815d83e2294c2dc402d81f603dc378815d0b2a00b22a2ca4101810e5609e828308da07c4127c1070e9a0302016c7970faa093c1ca802d1a22337c6678d0308d21f4a016c02d1b2a1e9c695402d89e601a42a28d511ac211ac14187cf110e00bc3bf872d0de6030401681068a8b008c3e787a71c2d0e565f28bef17762f2c1ca84f3110e1dfc37987270eba151421b47d59b9e277469d8d7b17a61f4e01187d08f2f37447168d0f1abe36845f68e351c2a04f40118069050611cc4f88106849f34345f58d5d0f4e384a0aec0f7049e164c0ae439588d611b45f3424f8f2e15b42b8856f1ef6093c1ca83be849f03ac003824e82bb162c4f1859502b91f46279806908251f3e27980690f9311b420947bb80d213cc2cf88ca8f733ec4083424f86ba093c028415d81ee001c005858b01d6032c3dc85bd081a08b404b8369062e3b7413b815d0a691ee6075800711b63dec2bb85790afa0efc120835d00a20b7430947b5850611cc08387b39ff20e4229ac5350099095e12b837c8f4f11ac0f886d7804604f41d982850dae00f23cbc00b0f2d10de003800b0506))) (q (q (ReplayFast.packedGroup 6 0x26de1f7838a936313c44d5c6c31df21dc453c49a987de086c358479988d21e624cac4f100d62dc4443498b80d60f523cec79d12d914c6298848492fb1b143a9497980422f8a4b7cd0119fa191e27a864692db11a473d894292bf13cc702495d87523e3a4a6c46b11aa252e27884111d3524fe26d8484927b03dc6b7493b81ee352249bc0f71ad124d60338a58925725dc63d412380c200940c481230d79195e3398656924f0184012818913621af237ec0f71999048e37e8122921b00847d1474d9f4e1d32477c977190503160cf80c50fbd23562358a0491a703dc69a48bf81ee33621bac42109921b042c8878d0aea160c1ba48ad81ee34b2450c42d19751f6623589c68faf003c74747b589ee0f4a3d6c1e704d207723a6cfd51efa07e409381e703ba094c19f901906f91cd680c80408df7008c5ed462180463f1229dc29303bd13a630f861708770b6c79842e785ce05cc21d8b9b0ab23dba21bc023027a0ecc779411f9e460842016c0f7005a047c667811f005a10dc07b8d2a886f047c016858b001e03dc07d8d5f08d63e1c2c98d3b1ac20a0c317877f110e250c2728d5d1f921d7c60d411f805a047c21b84bb81ee332221bc11f005a03dc579800b086e047c016893b00d213cc2c987d71202281452b8942823f00b408f892b01ee22fc27481eb12da349a08fc0f7023d10ee5cd82e7019205ca1b3c4af1245047e033843b08d612ec21d846b023e00b429d8367005a252c27481eb03ce0abc6b4460b8f5a180229dc46b1a8e164c6a58621128513a608f84c381821cbc11d443b81f600b408f85931ada0a0c2398d490c5e1cd46b78acd055e35c43ec81e8823f00b408f859701ee332a08fc02d023e165c07b8d24823f03dc2cb802d087611ac5028411118a00b408f443b8b2e24fa21bc4c919a1087e354821e8857162c2578636823f002c08f8d3c881b11ac1b3ca0508222312173c2b9095e057c0f382e7026d08ee2358980823f2c74264402d81f600b205fc3b300463ab203bc07b12b900b603b802d023e08ec1b38597005a01dc05f87dd191902fe2cb802500d601dc0168cf11afe06244bb86b70ece24f4239838f07520e941d1848f017d08ee03b802d04760d9e2cb8dba8477047c03b802d0476018c1b3423b80ee00b411d83678b2e103211dc077005a00941b3823b132a257c4b7818908e61adc3d088d303f22fd2206cdd70a1e32321b3c02d00ee24f211dc00b16ae13246eb411f80ee00b42cb8dd080ef08ec0168077023e0d9c07d840d085610dc0b3897b19f510de215811f081a01a411d802d01f6001c005843719f630dc1418473128a2f7407587b507ce236c04c821502da3bc43a68108886f10ac08f802d00ee25ec1b3442b881a08ec2fa802d00ee047c07d81c30c16318c29d87b30875103611d802d00ee047c1b380fb0216338c63e8d8d00d610ac0118bcd12fa249c1f7879b122508ee08f843700d200b403b836701f6042c2618999126a251411d88ad0df508ee07d858b000e002c2c98bf901d608ec48685bd081a025c7718edd04ed130e2c98cbc886f00b407d893686cf03ec0e1855d1b42343c62584e902cf0a0c23987b2823f00b407d807702ce0d9c21b84730506047c08584c3196e37fc033875f18a625f45fa878b827a235475344c388e60a0c2fa80fb0386143c3af843b81b6301a21bc02d01f6059c03b84c282cf00b407d8077023e070c2ae8d0f1896059c14184730ebd059e07d802d09d1047e6d0894d18f901de07d802d000e009403b891900c206243b386bf0d72000c3968e930e161bcc08f84370f160a0c23988ef1de20304784838f020e08540f583a9027604f40b3843a8f17228408f802500ee018435c870b1d26062407d802d13520fbc37d8167042a25e44cc46fb8b26315221bc11f004a01dc03086b90e163a4c0c488a101f600b44d483ef1d06059c10a897919f5059e1f38061000e002c0b3411f804a01dc03080030de61afc39689190ece03ec0168007023e26ac141847311de0304784838f020e07ac1f383a9027604f421b843b80a62eb208fc98b01f600b43c5802500ee018435b8189114203ec016811f03d6234c4cc411f804a01dc03086b70df61ae438586bf0e5a000c48c8767031222842c581c904fe10ec1718277052e047c0918f3d205926ae00588a101f600b468b8b0f099126662c98e06931703ec016893480ef228407d802d00162d0403b802d01f6338c0128065085624da450c02501f600b46d08d0f00c213a400186f30d7e1cb423988ef1e122284625497d847603ac35d87b5042a256a3d9c3ef0f651ed62398283000e1ed4533813b02a925d64fb8966915b086c1f78f050e5a1cec45641678136027c06a816d01760f340b3494d8a1e257a215c47305061afc0018e551e121cb437983e7021210dc03f8926877b128c491423b800e03ac11d842b03c2014402683bd0cd910ae075800b1cbe032c21581aa928b008c1d9813d03e23bca46ac6f5020d234e0f381e5052e26aa468c4210d8118ee254842b0d8111be1d7846f071d13a62c98e348987164c71f850f19790d9e68b850f18c501de264895e805b130c2cb859306ce01dc2748469005a18ea3cec3a906f118ee6bd89bf18e518762aa80cc80ef13a4234836700ee164c2cb84c30c3a250c3bf875d07220fbc31782831382) (ReplayFast.packedGroup 6 0x29c05489b490bb005442ac1c1037e013a3a2cfa706e60db41bb836515f906660cc8088864b019c0318ad681cb26cc07288bb016e22a2072c1c103761d12046c08d012a03942018b7681cb0e1c10a83e70b0e15f41e5840f045616f42db8095011a0c945bf80e516a51e5e0e081bb078103965bf8075038206ec5c8879701ca0f0611f80ca81cb161c1c3858307820f2c2ba81c1037610bc80e88190fca217442a80ad01c92e667338211172713941718088972316441e58b8b8aea0db42be83650be217cc2828b8385ea02225bfc381025200440c080fb16ae01ac13886ba864b15f42c383870796103c2db822b07ce0d9419280e90bae10445a782151efe1da4393875d038e16941c643258afa161c1c383cb081e02340e081bb019a0f9c2c3857d070e0f2c207808d042a10447cf823106492dde5c583810022060407d8b928f2f07040df879694b739dc3b78a5a969317b413c4b41867a0bd259ec5e71e89132e16e84ca878f15e41e34b2d82ea07a41a2837c82c30a3c2cd816096370fbc32844dd89ba053a589c01d14b23edc0ef4b1186ae295c268855109712c3615781748c2b12e430a4b0389b6118226ec4d709ba1182580c5ed0c6a292c57dc4d50ef12bde485864a95db1344297858895c701bc2854a2f945e04d40d54adf890a3b442434acb85e23e2a1bacacb1b3e0dd47164acb959638e427b8da0959713cc2788da684af0cfc12b4aa78892103a12ec25d045d2a2e40e8010945716740ed4817902e0042227c44f14552a0e5418b7f161a11cc5cf4a8395062c0c2368b82950711a42358b108727179c14783928e330b3c38c4a7f88da3ecc7384a798d0223c4334854d0a4a141a159c23d056529de2f3827a94eb0ab40f349c780c2271a536ca6d14e329c427984f51c4129c671284f71c3929b66ce8d9909e2365a532ca651b0a35fc2788d7c94cb377427b84f51bad296600e8ff692bf257c7058d8d09ee37fa4afc95f09ea13c46c5495f92be364a52bc5f31da929462cb85c2949f0a3c2cd81d8949b03ec25382b10271292e2f682af0c7121fe07b887e94930b2453682c0948f291c6f68def08da33d2523ca471d6e33ea523c47308d6381a522c9890a1128f625b84b509a60e8a517c0f7035528b6164827d0be205da494c0cb1252033a2edc5f30bb51f7e2f6827c8e871d0c3ef4a2b84ca03c21c9c39304f528962f28462943b0cfc12c837c943710a45534a13827a041a508c49b02a604c2504c5c50b820c74297868a940f149426885490b1127e64fc8ec8863f0c7c76d4a0580be0fbc1e948f9889617022abc8f90aae0f924ffc4e305c219224fcc39f0e2a118a4fbcec9073613447e849f387fe0e6a4f8c4f5124d27be23484e68b4f164c2d3450d884e143211dc0190475050e28e814287ef1a941fb45638706158a4f6c3831d1d159e2f585668087005c021435b8bca0d6a4f4c01315ed279e038901e93c70e0472849e181d601b4491842d019a397c2aa87748df31be433449dd807e1e9a4cbc5e312e3164c094496f8ade141a495c6810ccd23be21083a291ab00d404241058dea041245fc071047e109c4b880d2914301bc26447a9802a0772273c7870ece139a1d3c3a707c91e961c18f328ea301c44cb46ad8d021722331c00700161d422d3c5e30b4d13361f286630ba5103613f875e8303003c0168e8f030108ee0ee81df03ee08820c3cfc9189d011e0338046830308ec2668cdf0f4a133407b823b005a003c0058d15199e3434206818100d20bb48058fe31d6a1e0420881870312393462f86ad12691e96266823b19be133407b823b005a003c0058d15199e1ea40c0c1810f491ea603382ed09ea402c75a8781030e06247268c5f126a08c421380d2899b133411d802d001e16442f68da4899b03dc266823b081a11ac443877f0eba0e4473a87870f0200b43d4891900ce3a9c4508bf31c6637f465a88c507de08fc2088e5f18a1228603383e71c9a0bb438f82110fb319cc10a85c88f53103444387810f8239346ae8d6505da231449a8659082229f2266c46b01ee08ec016800f00161ea42c884270bda358c71e900b0f0e246465944bb85961332206c4f509e638ca1bac4f51c6508ee228823a84e724643a9423b8976042c0168387001e002c747837502ee08ec20685910bda179c1398489117e1f6446a8025114122fe68c8d1b08d222fa206c00b001e00b40858375047610341bc83a90ea6003c0168e8f0f3a25dc2c885e712de25ec632423b91de338446a823b085a24aa477c00f005a3a3c2c885e700d6277423588d50476252c21688ee93bb33a4672899588d2252a3a8cfc9080608ac3a8830a81e709840794569885a248c11f89b90746134c2b483c892033a7c49a48d3851e0c2a456c231126912ee0168387001e002c2c880f71d1e179c139837502ee240424484bb115a35ac45fc4f513b912ee1c3802d001e16442f384891202002c07b83751d1e05dc13984bb132a234a25dc4bb117e13cc4eec2ed1495265620888d491a723144ca88d28b4f1a0430f86190b4e24fa4ebc02500ca26c24eaceb31cf11ea623583e107ca0f9c27287a893a71a0430f49d18aea160c25a8950939f06245bb47a98f52221a4e5c473004a27323dcc7b9110d27262be8508938f06240b549c589e639cc315494b929628124e0c4691301)) (q (ReplayFast.packedGroup 6 0x10c54a88b9165217d42c183731182192c0dd81bd137a240c0558031165e288c47a85eb09463b7c31b48b981c62bcc2fa8583038215f40df845108da121c45c88c111b2217642e8a9493670ea406c48d988da038c0e081bd01ae2ac421888d9163123060e081bd037e230444e80fd111922e62be85f50b06114424380e315e611b456a88b91632038c54a88d9123b05ec4a948d988a2038c2ba81c10afa06fc593850709e61f4446c80291239254e0718b24921f03f448748b981c607040df885d80862c923bbc4310b751d160718ad500ca2c9a369c283137916fe0718b3915c2249c591434f86e607041bb81bf069e081a1a9c0e314a62c92177c5750afa0e0c1c28506807722a401d41d1838206f4009809881c70d4c071816316e5044e583816f1585038e07b80e3011206ec0df86d281c707040dd89b301c6044c07b81bb037e0bbc1a980f70b0615d40e081bf03a2408442e84b10b7e010c00a801306ee0db4117857d0b0612141b981c1037a0d945b58abd16b62bf45a7846b0436287c4a4807b117116fe1a9811909ca2dac56e85bf1df107464d9838301ee3c2c1bb89b306da1d14117859703a11d1607b837706ca0d4c12189b307062b7455e874507ba00423a2c38301ee02bc1ed8010815f07040dd81bd0e8a1ddc0578a1900f2254a057c0ab015e27924d9c5750afa141c089c1bb149a044c5c7408d838206f43be808d013125860e081bd013a0264037815481c701c407149558b760272482c3fd0b0122de59c84f316f522ce4b080ff120921760dd81bf10b9224e5cb8b0b12ca2dea3a2c1c103761d1445b889300fe229405b88b2912707040dd81bd112602dc44848b7837606f403e80ad00f624923a2c8b700f61d1245bc1c1037a22dc03f889a8d5717a47c345bb8d5616ec56685bc8ccf199c51f81111385199e08b810f13bd16ee2dd86ab1f4e0d4c5c7838112aa26cc7478666936716744e84955971e0e042dd892f8be63e1a466c011117700342c848a98daa1ada355c6ab16bd217615881308d630f9c3584745837606f44aa80ab125d1ba62f78f868d5716ec316c5bd070218b2333c5750afa14140cc462d8be23e1a2ddc36d06ee08bc04a81c702aa0dfc2ca85ba838f07040de800b0dd1055604a837706da08bc0e081bd02aa071c04c800d0b772e2c2c8420d801216420e3cb8b001216440aac4cd012a0ddc1b6822f00ea160c1b981c1037a161c2be85930c96055404c801304120f24246802b06e60db414a81bd037e0ecc54c8aa5152608341418a350b5623d20aac21506ee0db411784cd0b26001402b806d0c5a16f42c183730382161c0df8155052a15ec2dd83c9009a07ac0e387291c9a08441718f8a8b770dcc1b682950b06192c0e08377037e013c104820d154a0084260ce5714f508362398a9303e20ecc4fe85fb1419055600281c1037e0854266837706da08bc2c9805700da18b40aa804f0b7a16ec2ba857d0d56217410689d10a0e02a2106c3a5038206fc02785bd0b76162c10a820d09461d141d98a9a82ab160c0e08587037e0ea41e48155098108360e08377037e013c1d187a7082208c42e886690cce0b8c272820d1cfe1cec5938a53154121762c181c10b0e06fc1df804f203a13040f88a9e8d5708541bb836d045e13342c9800500ae01b43168583038206ec2c381bf02661aac08984a7077e013c80e8745898207c455446ab837606fc09881330b0615d41b981c10b0e0ddc1a982b1040a12c402683c916ca2cd41bc8b6a8c5b2d6456d86ab16ae11a43168353169d1aae5ac8af908e618b40898b528c5b07040df8b1d0f4225dc54c87671192013a266c09506ee0db4117821516f61334005800d00da2ce42de8ae10c5a02241718b8b0d5613cc5c084630b22160c2be859309191aae10a806b04221cec3b7870f15c20d944e383d5164610441a980e90bae16c42c8462d96f601ac5a885750afa141c2f78a6b16b600941a98b22899b07040de80990012004c5c584cd0b2116f62ba857d0a160662266cb05153a2d442c18373037a0db42be8377037e164c5c2848d052a082414181f111e902561bb836d045e02142058b5b010a0ddc1b6822f081616f404a8b8b0c5a2a741a984cc8c5b160c0e08587037e04a455744cd810a08541f3836d06ee08bc2058b2316f6008c03586c30d7e1dc439d8b9883db009458f41cf9de211cc77f839081cb07040df8ead00060ea43938f9100a902a62f486aa810b0e1c1b685870afa0d94046840f0b7a02141eb80e4810b02141b68377011a15f42c38387081e08541f38373038206ec1b280a9001606041f280cd039e140c5518ae9142e2b220e7c5750afa3a02054c1ed000a0ddc1b6808d045e073c2db857d0b0e0e1c20780a9070615d41b28f8703ce174c266862d0d4102a60e081bb03da001406680850b0e0e1c2c183c90746407405445bf80422a6a0f6c57d0b0e0e1c046840f07060db42de836500220f6c072c0e5011107461c185750afa3e1c4f685f30a1103964f682f481530d940748add038206ec0724085810a02341b68377045e16fc2be83870b0623342428358810b02342be8587070e103c05483e7010902a602b81d103d902162c1857d070e12341bb836d045e3e9c10a81bb0b0e0d943a2885d07520e3475687610db60efc0bd80e916de11cc55e8add010a) (ReplayFast.packedGroup 6 0x2a7c1a9889687bb00a40128063012a07040de85bd073a02741e0c2151eb50e761ce842115850e7601483df09ca249c55a40d983860dcc1b686b305290256171808901b215d42be8ae30a1601c41ee82e3059a0b042f98385011204642728029012a0bb45678af1086205bc58b409584fe2ad456b80951f0e2cca04ac36d06ee070c10d822f039602bc39482310129050659c82ed170d036617181bd059a0b042f983850382050404c86b301b10506171839d0aea15f4044850b0782050459d43c185c606ec044811909ca00a40e082ed162e2b3c0b7843107822bc2218c02503123d421cecb3505da2dd2166c0890aea27220aac6c313dd01de08686be8053038c01484311646060407d8b2880530b340718029165601dc1f381550b320e720aac0e3059a2c9c03b83e7038206f459183ef15620274115815488630b3407180291656166403b83e7073b16ec35685bc859b038c166407781c601dc59382cd870600a40b88b2a84db086c10740a580260b340e8407781c600a459583cb0b7601dc052819f03db178c359419f801a00243be40a581c62c7c0528077079616ec0718029165606ec2c3857d033e05e420789ac838f0dfc74c419f833e029403b83cb0b76038c0148b2b038206ec0de85870afa08fc0bc80d1081e10444a38b1902ae1f2a0cfc0a500ee0f2c2dd80e300522cac0e081bb0b0e15f456a8179081e22d2052c0e3156201dc1e585bb00522cac2c3857d04362c742cd86810b9205e42074077879616f2014c0e300ee2ac42fa802901b2029403785bd001a0dcc1b682950b2e3aa459740d986e60db478d40a581c607040de808d0efa1ddc591407781c601dc56a891d01c62bcc014827f164e029459184730f662c62052c37f0bea0dcc014836d052a0294272808904da3e1a052c0e316322bcc2fa837300520db414a827f14fe2ca42f9837f1f0d02567268f7680ef025402c80290bea038c1b9836d052a2bcc03b846708e62c8c2fb87b716320f9c0b78f59010501de01480a5012a09fc0718af300b207040dd81bd163201dc0b780b511210296014827f014a119c2fa857d0b0612342fb805900ed029601485f506e60db414a809501c607040de81bf15e6029444d888b01fe235a052c0e3014a2bcc0cf8095038206f444e80e315e611b42398b2916460bac1d080d8814b025405180e3038206f405281c7113a2bcc236847316522c8c52b871b0f6d071e0718af3033f05bc58c40a5812a038c0e081bd037e226c44588d701fe2bca04ac0e301ae2a5401485f506e60db414a8fa7163d01de07185f915e500be03e8948805317d40718583037606f42be837706ca00a4218809515aa07b40178ab100ee070c24680a500f6035c4988fad0156090c4ab40a581c6160c2be8af3091a230203bc0e3163a038c0178ab103da10c401485f50b0606f42be8af3091a0a0c03b88c0805f00a40f681c707ce038c04a8ad508622c8c2fa8583038206ec0de857d00de0274579848d033e074410a88c1163a2a541418ef1137a1cb4052802e838f0f9c0718b23038206f459383ef156202740e3830b02a907b6071809515aa10c40148b230bea160c0dd85870afa07b43a28af3091a23043818391081e1d9c1858b1d050626f405386c283db10c40718029164617d42c1857d037e2bcc24688c10e060e4404287670e5e07b4558806f0efa067c0098b1d152a0a0c0608031120507b60718af3086217d42c1857d00521234460809515aa06ec02c80d70d8607b405386d31f59025621880e3005217d42c185870afa025403a8af3091a1984381839d081d1c0e0de81bf1462260c07e891a8cc3038c0148b23012a0f9c1f78b270bf701c47fd443181c600a4591847315e50256071802916462ac40368af3033e2c741418095073b05ec59242cd810a1df20cfc0190119025607185f500522bcc2c1857d091a2c8c23988c100da07040de81bf120616ec046809d0032004c1f38b1d152a00c4533402981c607040de839d15aa00a45588431003601b41668099012a1df2014c05d01c617ec579819f08ce07040de81bf163239c40b786f5112a238439586bd0052244c33045fb81c60e7456a88b916522bcc1b6836505062c74160859d003a077c17a85bb0a060ff47a6439d81c62bcc05185f7073a17ec1418b1d0b3a00740ef82cd042a2ac458c816f01c6000c36c808101ae19867d68b1e8bf7028c1ce85f7033e119c0718af30bf617e455845fb81c60b3458e81bd0382028c1ce85f71caa0854205809c8bf3000c3798e7116310b3600d81bd038210c42ce85bb03bd067e0718af311722ca4166819e8bef038c0e081bf004221721cec0e315aa07040de80590e8a10c455842cd8bea06f416085db05d6295c17f82cd073a17ec08185fd13410e760de81bf120e17dc45942cd86da15f4330868a833f038c579839d037e240c0dd89bd119a230445c8b2906fe17d42f982c10bb60bac52b8fc105fe046451c8a350a8e0cd416684cf033e1c843818145005200c4001872701822c742ce8590873b038c45c8b2915e617d40de857d037e0a0c58e82c10bb60bac52b82ff073a236407e891f0bf2248246cc9910bf2264a1cec661073923360718af311722ca40df81c112a6010c54a88c101ae2ac400d837f11b20a0c58e85f301f6167446648d981c62bcc4a981bf0382))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140c04482e313ce16fa02dc57d0b0e000403a840f02823ef42df402f81a22ce2015c02b1672016c017807981a22b82017c57d0b0e0004015807500f2103a015cabf0056025401785bb015e043459c40af80521df459c806d015d043655f8029012a00bc0c48ae100da00ac5bd806900020f9c0e081bb0026033454e84110046038e73583ce812b15f401584510aea141a017c451012900ae55f802f08a200ac04ac1bd037624cc0df88f30b0615f4582848501fe27aa015c07915c200ac014407982f62de2017c00107ae00bc78f8ae0805f00041eb81190052009477c848f0d822de2000c029000201e459c802f042a02545708061004a038c55f806f0cf607445a884c11539038e000809515c22ce403080d180ee05bc58240958bf601e2017c00100f22ce4014802f031217ec5704079800200a40e081bd037e16ec04e802f157e02540868079032601ec03f8884812b15d42be813f0a0e03ec2728001038206f404a80e315c216ec04e8abf00522ce4017818b031a2dec0348a87037617dc48a86bf05c60b940ab87710e7628b40c98e6707aa04441f583f1082203441a98231041e085c03e83f9113e0bfc451413f800207040de809501c62b842dd809d157e00bc5bd8b3900d200a42c1857d01120b8c09f88b702b22e0452b8193021a1afc39d821104360bbc5a84193838206f40df807911be01f4441413f81120b8c01481c1037a06fc2fb810d00f223ac03d888e81c7000459c8029031216ec017c001038206f404e802f157d01de01480250d7a1c3403b408d870a1ba2015c18916710006000808d06ee0db401580750052038c0c4802f045e165c4f6809481c7023401580950002038c7ca8b95000a119c02c8029004a1b0c3b381c1037e0e3c1d4804f1f75038e0008029011a0094015805906e60db41bb836516861b0c3c380e315ea11ac22b40e3891e234459d408d8002023456b817b167502360158095000200a40e081bb036206f41bb8365037e02340388a81059a0e741ee80e315a2090c0b7889d11d224c44c18957027e04f40c683f307ea092c0c943dd8b0615f424240e38052038c2c18575037606f40df8ad102de23a4498810f022225a44c682af09690e760588ad0859b038c28183df059a140c2108acd16210b362108c94811b00041f08421000217ec572402b812a000401582cd156a00a41b9836d06ee0d9448c8787011a13942818ac9110e2ab2046c08905c60e72015c00100de02340e883e10b06161c1e4802b08424072000c1c1037a00041ee895515690f76000848d07ba0fbc59f448d80be2cfa1eec001012a00a42dd8af500f200bc0868965091900be01783dc80f306f40df807911cd12361a98b4480f307040df88ff00f2222203bc18902ca2e4c218402f838206ec0de802f125a01e4455402f838206ec0de807f00fa2242000c0950b760d4c2dd80770002160c2be848d0cc2160c2be848d00b607040de8b0b172e224c0b78473005e2272330c8e30ee2016c1f78a0509ca13cc52b8b0f12ca2e82316c21b14d501de0008029012a160c0e081bd0afa01dc2dd809d158a0d4c3308aab0c5a249a330c0c7158a160c2be85f70c5b13942798ac7091a295a1a9c5930d590bbe2cb86ad091901de00082e3011204640018727012a15d42be85070bde0bbc1b981c1037a0db41bb83650b760274160827f157a01dc54686e9157203660f881c880ef0dcc1b6837706ca3e9c06c8ab880030254014857506e607040de836d0afa008c33085bb013a01dc00082e30112141c1a98abd15862a347d382c1132e0a521a9c2e3037606f41f789af0bde022417780290046086c31683531f0e2a62316c5ef1f0e2d3a1a9cfa713722d4a03bc1c1037a16ec04e8029004606fc5628aa116ca3e9c5aa821b07ba04341a94001838206f42dd809d00021b4c55e8b5f07de01dc10d862d169d1b4e33087970cc200a401186d31f4e15a454f46d3838206f42dd809d0052008c00086d3151a2a641f7821b00ed1b4e0028661038206fc02785692019198601480250046025456e8ae515222b9c7d38adb0da6265c57587030cc22aaa381c00b000a2582369c029004a2b740118a9115ca02540e88aab132e3e9c56d8aeb0cc3059c56845f98046009454842cd8bf62aaa0ccc4f7124d047e1b68365059902be0c48ae0812b02540148575038206f42be811f015e2afc04e819915c6085408c81d104223c8c54e40af815e16f21a9c353110917de0e081bb0d863e4c3b8823107aa104406843dd838206ec0de89ad124a01ec45240b7816e3e4a057c029023e02547de8ae1004a01747c98231015e10845bc411f823e16f203bc029037606fc10888ff135a01dc39d43c180ba086c788896686a706f40df88df00f623fa08fc11f00ba025401483dd0bee025408f8fbd07ba0f042108352878317e42ba857d07be0f0428445f980ba00a42fbc0251f250f761188fbd023e02541b6836507ba02bc1e082cd85ea0b321e0c36d06ca0bd41648add055e2bba057c05d005200941e080ae87bb025408f805d005210841a9802507820e0c1b6857d0d7e1cec108821b16a6165c7c385c90bce1a2a1a9cfbd15c9047e04a83dd023e2aac561817b0b79047e0148575038206f42be809d03322b8c10a85bb023202941a9817b023e2a421a9c575033215f457180a50232) (ReplayFast.packedGroup 6 0x188423389b286ef3f247bc854b0806006c482859503221b2426c8989015d0bee216837705f6175a28ac3a30d820edc25580ae8a230ff46aa40e587460e9421e80e489ff405c0ef44cd9b3e01bc61244c98bae114c2e944c189ca3cda25fce151c4612bc5cd858b1bda0ae42a18172812b162c04a8464893f140c231412f825e29321e7c349079d123613182d101490f5e1eb83de88ff1a5c2ea42358d2a1d0c11a447585e619c41a1827c88e30ee41d1445d8b3217947664453868e1a8221cc5c11212171220ac42107ca0f7c45d840107f616bc36083a314360fe626980ae87e30cdc07143eb850611b4423407b80f603f45d3400180022cf21eec2df01490cbe0da85231f0a0cba1ecc4c507123afa1ebc54f03590f561ea83d7130614444c243d78a2614644c743d58a3a148428b8a6085c3164c2e4415185c2138c0a843cf8ab606aa08ec445015d045e08b83cf11f6047447b43cf821e04445014117934e23b408b89a2873b040421c82c508b90e4e2f5849f08c9054e0f4834506be05d480c837d04fa179c0f381310272135c14a81f902a50df6186833901490dee37f80e286ef10b4775892286e73b042ca8917016e2412177c65914fa084a0dbc515036e04042fe82ee86db19c44af43038aa6174a0bec5510aa6176206fc30301fa14840be8aff1d12037a1b2c41b015d0d3e205839e864b086c73e431f8e761c3c0b4430184b6170a177c53908a612fc23a879085cb0d0c31942cd8ece1cbc3b08e4d00ae086c4ba428182de10c212bc06b00ba30d2128c54f0aaa0d5a125c2ed0e7907ee0fd81fd014908ee29b831e844f17a47f942218aa20e6c21e81bc83a30744230421d84fa09e4389830d0149085e2c58355094a0252000c0010725074600089f88383000439a41bf8002095a0dec00113ed06ee0008aec8363000450e419f8002155a0cec001140d065e0008718832b0004589419380022cb20c6c0010475062e000873e82f700042af4159800222820abc001099105060008612827f000423f411f80020f6208dc00104410466000822682270004375410d80021c52072c00104a1038e0008fb68083000402040d180022d9a063c00109fd02de00089da8163000434940af80021622052c00106f9025600086c10a96244423087010ac9021e00083fd0d920014264408589e227d203cc2b10fbd01de11182631455016e038837a80ab1b0c3b880b707a900be2ca83fd1d8200141cd4029802e1e92000c00100522e3a000c0550002047c2f8802e80ab17cc000802f8b2a04a2014c029000200ae1bf85951d5100a6000837f0f0a0db41b28b83000216742cc857506e60db42be83650a120a5417a82c0800300a4052805b0002100c04a817b010a00ac1f380bf005e0ea402a885500ed015601480a5005600041f38085017e016c201809502f6015403bca8d15223ea403b4055800e00bc1d48029014a02540e081bf00aa00540f5834f07460e94208848f00f21b8c750812280f3000402d83d7080602540bd802b07ce2aac5688adb12ce1cb43b2839108ce15ec51280b0805f00ac01480a500b60004201809502f602141f38079015e00542b9838d005e2aac568876102de1b6c10d808680f300ac00083e7010a016c04a817b00f23ab2057c1bf06ee016c0008403012a05ec36681eb00560f9c01480af004a0e3456e8aab0ece3e9c397896715b502be000808500560f9c75640a58056016c0008403156a00a404a817b15ae0094542808507ce07040dd81b1037a06fc36186bf0ece1cb40528a97015e015402781eb002a2ccc57a838d0722072407284c508e20c041408101144e087446e8883032e065421c8758815f00ac02d8001005202540bd8ad7004a021420a40a5805600a400083e7010a02fa04ac095000200a4042802b07ce02947d38b5e812b2cec042809516a5029605f8a9e812b00a402d8001080602540f5802b15860f9c10d819d153e008c5148ead0db6235204acac300020f9c4b3821b0e5a1b740898086810b019c02d8b3b02f60c9202dc1190056021402d857d0b0e000420783e70052025423989650722008c03c8761154229bc78f4095800200ac02d83e7005202fc54940858b0e15f4000840f0b7a031c0158085033e07b4000805b00560f9c0148b97154a008c0508b8c81130f9c78440798bf200a202dc5870b0607042be8001081e004c0df802b014a013c5c58085033e16f41df804d075201b402b8f8703d600ac00083e70052265c017838d1d5a1d9c012872f15a20304575402f805600041f3802915b615cc599402b805e00ac0338b38805f000401485870afa008c0128b5b16f22a745708fa702f61334207801300da1df2015c02f082200ac272808905c600042c3857d16721ae4726805b081e2dec2dd88b709ee067c5c08b870bde16442d788990bad016e59c802f082200ac27283e500de01c403c8abe805f15f42c3800100b6103c01584e513ce2b8402d802f157d016e02d8b7b0806000202dc00107ce2b4a015c00107ce00a402d8abf00562b84036809516f616ec78f877d0822004c54e80230232038a04ac05b157e00ac570806d203e00ac570805b157e01b400081c10376046a015c02b1702028c04a8029004a00041f38b7b00ca39b204ac5bf05c60504281808880b7016c0158b810afa161c0008075081e)) (q (ReplayFast.packedGroup 6 0xb7c31485cd0d3a07a4049c1190d1101fe16f864907020e0c03f820504120114049835d028210bc34e823d0bb1024e16f82050c921b1c078407f801e0024000407d80f616dc26d838106fe3bf41c2800915bd01ee1c2837f0b1e163413180310b9201f403f807b0c3d01fe16f80090b1a077c104860706fe163c1c183070c8a192c184804f0b1215dc55380a501260c8203ec2df001216340ef8209004e0f9c303837f0b1e0e0c38980a505ee0c4403e861f060e192c184804f0aee12f4553807500fe1fcc42188070ca6215a03fc58d0b1e187c1bf838100fe03f404d8e17070a0e042358e34813711cc04d40fd908e202c07e87f481370e141bf83811b860fac70a407f86fe0e04681807f070a0e041c183ab16123434687806b08d21944405887509d613c4197407f8702344203ec38506fe01ee296893e8067163c7e586448063066c2c681470b6a0aac189803105be098c3038713014900c60cd800900fe137c27185b30b6a0034029803104ca03d411d809e806301fc27184df03360024029814709b60aac18985b30b6a003404d836f030a01ec018810100fa00ca080c00f0b1e09e2019c2d5036219140f285f5006a209c3f187ed0ffe0b14019407d89be136c2718009001a026c0c2803100f6014c26a84bd0aee0c4c1c2837f0b1e18f4320868b1506197c31c81b1066e07940528035048a209c416807d104901fe155831303360dfc2d98009028e16d41c28381001a0efc321848300fe15b4081868b0bea0714028809b020205440c2807b0062050c1ec8f748287079c01a88270fc620a43f687ff057e00ce019814287b301fc2b682ab0626040c345863f066e177c2a0407d8fc601f42d6403587022f6401a80370fc105460a889fe82030024028837f070a120c080836f02a3058c0a8436f8012003404d80510b1a077c1c0818500f600c4352871507122f4c01a87e682030024006809b00a20dfc1c284830b1a077c1c089ff1eea079c0c280310e2a0f62018c00900a216340ef8843106620ac3f2810100621fca0e2c19b028e003c2c786d304ca01fc2b682ab0626040c345819b0b1e18fc34d8541066e0ce431c85510bb1040e340819b028e003c2c7864b05aa09e203fc0af0d0a066c00685b506fe16cc00480af0a6e027c1c28483028e14a43218381077e0dbc0e2882b105e20b441286a50ffe040c03f8c0c86df0034004809f070a0dfc1c18843108e211441888031096131421a838900fe29c45608c41188613ac1b741c583360dfc1c28483015e14dc2948381077e0e0c2d985b5038a20dc4198703107220040818d051a0e13c468541c5855602bc29b852903360e14004858d028e16d40ef8383038a0dfc2d98381077e120c33982e30a5e299438c885a8a5f0e141bf83831b8e37146e68ced0e9213c4081880e8907183429784828e33219c1c488708c8716d40a3819b0b1a0b7c1318f150c0e19242a0823d0c8607a238ac6a50e060714423838910891c0e41b838910691a9641783891059190e16a81470336163413185410b6a0ad430342ab8336003c2c7814704f501ee00480531016215c3fa8863108e20bc3f4803700f5051e0cd800f0b1e0c6416d81470c1e190c3528fcb05561bfe2ef80a48d4b18a432f827c8d471a94773468984c608122a0c68901490f666da83b317a504060e28bb707b225fc08088e487b3040c487439d886a14641ec407d80fa146421a839d0d4623f43b986a50a821d5a2d6c9fb11f628042d688b08c870b6c30786448c0f0b7c1038f63040916b603e839c833716b42f6819a8b5b16b432186450c0e1642321c5ad06d2164430386430aee17c434546eb81f217cc15686e9827e09e2373c5710afe12ca36dc5e30b26274a369cf7504f10bfe1c283331216164417f83508d9b1a2430b90170c351ab62f1892a833b0f7c0ce86c08833176c09fc5fd0591016e02d8071027e106476042ff8b1a162c17f8b030c4917f6186871302ea17f20bdc07102f51a4e45f84270dcd19ee23284630cc3127423d80ae8c27165c3ee460388da0a0c30145fda03202922fcc5dd018d17de14b81228b7f162c31b861104f110a6454803886cb10a41b245bd800a055a12cce8b0bb209644cd45bb895e23422c4c69d056a3f2a2c3c00b0001160e0ba80a48afb3d5c758857b956e2a2405242879eae0abc143854f83d2067c7e5431d813a08ec2e4426f87063c2a0f0c5ef1fc1075e15d81f5014907561b182a7040d067e2e6819f068e3d5c11b80a5061e0c4c528419f868e3d5c11b80a50516067c2f88ab704ee07840eb811b063a15ea0cfc3471eae08dc052828b047e1744137818f04ee09ec15781e11db2075c00586a10d82046c2b6856f0a9a067c0ea426f868e3d5c11b80a50516162c2a781e104ea0464137454f9eae08dc052828b023207620eaca590582075413d8fcf005a0dd42a7457b847e174416086970be22adc507869904ee19bc0078a3d03c2139474786c114b200b42a7cc3f1a0636546a88ca10503017414041d7800e075a064c54f0af614240bb80710192149c1f0425384a63de4117457b8a9e3dba2bac4a30acb1194230c4610d8224442a58525201202ba0cbc30d032d157e2a5843d015d155e2a881bc8a8701bc0bd4539866e077c0ee82d101c5145e1af836b0485100e00e859d0f62076c13f81eb1426) (ReplayFast.packedGroup 6 0x1044618832f17ad0fde4bd80a383860f54051802d1bd215746ca8c3f00d2086c35d83f1855e38621f5c54512d50f660168d9487ab0f54287802d07b10f560168e13005a03dc1ea43d98c2637aa1eac6931bd10a1e0168c93005a03ec65283d5190e31dc650858b0016055c651806b0ea61b141438ca887ab00b41ea8593194d0f5601680fb194a31dc1d580f718da04240f58c9303ce0abc65443c396e225aa197c0eb065d056e279896a822b11b43c541098506030439686f71cee11b44b5824f0212115c08a815b0d7d0eae016800b1a060eac0ab8d04875700b467a802d1a060eac6858cdd12e61d4c3628d09055e24021d5c02d19ea00b45668d0886bb162c1ae439d8676032a1c4c4f31c250dbe1f389c486bb1f4c34b86f9044d0cd60058156821b0e8c00586c107ca04341f0432f80161b0430e807c8657186430f84db1ee90c962fe827c8643284409c412b868204aa18fc36915ee1c7218dcc0704363232184c27b0a722d22182c0171e1a0ee40c88557074506460c88b20817f017c1f780be8607184457d42e980ba0c9216ac06108610b2e53c803482ff008c0bf418580ce06120ebc2d103ad092e033824a858b0abc5804197832e2aca15fc5930d9905462368150857301a43da41d586c2075215ac5f108e909b602f826c832b16740ca4137870604da133c47d08b9097e2f7849e80ef007403b425d87061e1211ac01b13e5089600a874c842f0b441f841b98a4e157a079c0f9042d01e607b80788093113402480f2832f00742ce86c90dda17220bfc13d085104ce31c863505961b9c2aa84d5015d045e1a2833f026102c6058804e822711042ec40ff89a6113405740f18aa20c0a058c0af09ae03c40778261022501ee34b8a3c80a30ce402040358bc6164c2c886db022e0c542f185930d02185c16d838307020dfc1c2805100f600d424780b104be08942e0831f018a02a432440c58aee15fc20740b185b6178c0528197067a1ab431c86490aee25ba03dc66f0cd215342838577166d014616a844511f100d62f186810db6164c30b82db022e0e141c0800907060c5401a833b023202c40a080a504ba097c13380510b82398c099855b145e135418440358bc61a0436d85930c2e0b6c08b8009062a17d4326831b1d5e00d40bf85c100f6097c052819706fa0c8c19e871301fe398c17480510216113c0518235056a0c14062888110c20afc43540c58a8e03140dc423590ee207441e882f0a8e092411a42b5856a1ff440388111012131421a83f6856b0e141bf82b502de36342358d86856b0e141bf8c3108d630da07fc00f0bc6164c34086170bea04c416282b910de203407f87f6806b0b6c18d8eaf070a003c1bf800907060c5418f86ad056a0cf40f2811904ce09740288e6302620b1401a431f8a4e141c2b8840e86370bcc0a04305903a208c40d8819057f13141c482be8573207c432887910de216443d81b30a8e1a9c1ce42b5868e010208bc5e30d020d4c0f68383070a045c099855b056a19bc5108506856b045c1a981ed07060e1409983490b261a042e185e30c2e1b6c16d82b482671ab42938ea4822f178c2c986810c2e0d4c2e1844703da0e041c28305001e1b6c09982b904ce19a41a1811682671a042f181390266138c18d86690bbe065a18dc6291ee90c1626a83050d5a0c2631383c4860b149c2a480ae8573178c2c986810c2e07b415c82c5870a0e0425b84d51282189c35642b9858a0ae216ac4df077d0ae60f6838507060d4c15c85270a0d0ae62c986810b86178c30b86db05b60ae208bc5df048900d61c0837f001201341e18103022e0b5401a87f285ab0e041bf83c30cce00dc5ec42c58b261a042f186170db60b6c2b786990c72192215fc51b08ee290c33b42b98d5a23c419e82b5861a1bfa09fc567055e04fa155c69716810a8e2a484b90aee142a144c3810f09099615a82a301490916144828d014908ee00989e2840b0ff42ca890509b20e7a0e2c061139d06de3b28e770f3106ae2f58464833713d44ea900a830b011c176831e82a7180c3ec815196c63bc20a3c597028735340818784826f01bc00c86630021040e1c08d4482030fbc7f640e380da03ac49440e18ef6077a04dc2ad02ea054c052407d819a1dd40674033870a17ac2c8403185be00cc03e809b09aa00c432280e11496038a07ec1ad026d038e13182df0d12165c30340e184c60b7c31186290b9a3e1c0494031806200cc04d84db0b26230a04dc2df1e2a242c324407d8b6200cc018807d118618242c8409383d2081203fc50907bd01f62d8803305be1e14322407b80f601f428d851d130d01f603d89830a46298a03dc5190a3e14844c9403384c60b7c01883830b1a163c1c2807b0b6e01f430f83070c8a192c184809b0aee15bc25e84d50066141c18d858d0b1e187c1c2837f07aa03f403f8a83012621ec4308881109a21ac43e87fb0d4e10d40db4093801e0024006814301261a5435187db1e060384182885f086a21a2070c843086a2112049c32306560cd4071881680ff003c004800d10ae218c43a887710e22a2c21a864f07ed01f6131807b06fe0e0416f84db1dfa0384324807d0ada040403f82b70572024a03fc2df0c92002417481030e8e081c03f804e828714f42a388208207003c16f858f01c609ea07ec3410232081415c81aa8137))) (q (q (ReplayFast.packedGroup 6 0xbb4023873b0e1e30ec73c8d1e862b0aac2cb825c822f12d408b82a90bb23fc409841b1882a06c2155c3a704a6055c037820f11a21524284852907b60c5414fc8d1041e0cd42108751036216ec12185df045e17242c583d5023a0d84154829504f106c61d184d3147a0a7c76c81b10ba50a7e2f6827d04f20aac3bc863483630a7c0d88388862b083c0ab825311a2152428484210746134c29483db066a1d4418a85c90b16105476c85d90a2e0e641ea84b4882b09f41868278862b094c10788d10a9210841d184d3066a1d4418a830f06d60d7c7628275096a0ab408e43a7841e055c12988d10a921424294852508420e8c26983db00de0e0c2c985c10b92177c117831f057d090e10784210bae174c1d38452823b1a8412185d880ff094c1078421023a0f841ef805700de1394468854900fe14940438e25188636641768d07082a39e208ec4870842100428886c109360472243c4210d82094c24383fd09320fec2548e228933134c477448784a6083c210875107c20f7c02b84e511a2152403f8525010e36646528e2503120bb40b584158e1a1c3c39c87c505dd094e10784210746234426984a3093a0fec1ef84f904a602ba1fdc40107f602ba129c44b0991083e4f6858b07063e1c4f6858b08420e8c46884d302ae0cd420a850107b613f4057844b0eaa175c129831515950706726820e81d30704074411d87461b04255811c874f1084078854d074d07d60fa81f7014911de0fa81f70b36063414980a485d3017472b82e888eb086c02e872f1415016e03883fd040a245c1cf898900b6121a22ec3911e021d8413f8e4d151e0b0222bc1cb1e021cb4233876f1e96295a1eec25b07b9068e00a81da81a701c42fd89e7084e149c06981a30a1105ee07d817a885716342c5867e824b04940654299805a162c0918299124d0e3e016858b04fa09e43328afb0c6903ce2c6858b1f0e03cc61580f3073230ba079c0f3071e164c1cc8c38871f0e3c2ca80f3073230c21c7c47501e60e3c1cc842b186d0e3e1cc85930b1a11a422e84b70e0e1264312838f075228cc1d283a31802123c210802508ae11dc61a438f88d20e3c8018763093e123c73a8157066630d47778c3c896f11a45d484b70f421efc2478923180201944688c34896f1dfc3ae82851751127e02b87670ec61b0c73a80251ebe30044a1875118691266234802d0b1609e413f87790c5e18dc3bf8f8c88bb3064158845c88ef01943c140f38b26316424c81eb01e611d42ca8c451876305423b828312721dfc51d849f0f311266079859508ea126462284c31829127e24f87668933164c62c40f398ae11d424c848f038603cc60f8c291876087414b81230fba302224fc9771811085e10b85c6881f10f4207449988ea00b404a449784f609f452482cf06be0a52241c687203511de1ea8399183d11d66198399189d11762c98c3b183203f4619443188d210c2197c245065d11362368b4c888f0ac407e443188b21dfc4ae8a5e885700b4251809488530bfc34b8e8b092e17e434844098d4e1aa42ff409d81aa0272136c3ef00d6102478281eb0e760794118826c881301ac1f7879b12cd0fde009826e87e311ac27343d5855a0872192c32504f10eae022813084e70d8c13941fb83f6079204cc0970132085435842e985d2267c4b34399855e08760ba802d0b16087480c8278865f2b2c76b829b01490c662f8827d0cde09ec18c82cf0149047e016811e860f0edc24a83a4829b0a1c0a6402d8b2a00b20c1cf0d091e060a139c261125104360868c6b004a09ca0c1c46d05063994183877f03d61bcc3ea8182860f03045208e6486070edc24c428785ba3fd207ec58b095e1f4c21583670c720c1c34e80fc84e700845e0410d804a008c5d740bd88120e62051c02518fd00b607d80bd005a361c0868de90016055c6f580a3050e03dc1398d4285cf271c3888752821b02f40168dec817b028c143802d065e043417380f70606355401280bd1c450c0e1d580f701460a1c016830312c610840308d5309e60f0c4ac430381460a1c01283f1017b0abc0f4823103ce2c341ea80a3050e018c07b858b000e174452586350742132c1818fc7009e09dc06a82e3017a1b9410943f181460a1c012802d0842366c3dd8e1e84cb09940f343d980b21af2173c02d05ce0f64118832f01460a1c01686e31b290f6601683f103d10e262ec817d0c6228f2197c411021b043411881e9055e03dc19786c102fa28f2197c02d1c3104360518287065e04341c489770f0d0e26085802d00160e2424786c11c320fdc1f284e507b10fde0168e13159a386c27883d9875625ac1ec4389805a002c22d84e507ca29b41fb83891b290fde1d186c109a610a40c58a3c87b3164c70b410d805a0f6408682e781ee3542086c02d021a354c1738e1e87b30cbc01683f707b210c41738d9a88630cbc1fb802d1a5110a62a985490d210fde01680f71aa235645668d5b06bb25f449a432f805a0cbc25f8d54865f00b46cc80a3050e00940168e150016055c19782e305da38941ae8e22865f00b470a800b02ae3874051828700ca3e4a051c32f07ee00b40518dc307aa38621fbc613065d0f567ab859b0b160abc2a7432f805a028c2cb8db4814700b41fb894f07aa00b41fb8d8700d203ec6f684f301ee350c05183ab050611b41e18a7f0f16) (ReplayFast.packedGroup 6 0x13c0298261018602f412640d1860e03ec0e68f2f0cc20342051c0a31b2a0e2c1cc80fc8147028c0c0838b071a03f21c5cda50716366a21dc02100ca26aa1c5c0a3071609441c0806b1b6605c44ca8db08717028c07e8251132e0b342f881291b6234cc035846907160fbc61487dd01b625dc4e040a3814610ec07e8da107330e041cc443b814604fc07e40a3814636ba166c0f70be20ab41668a0e814736946cd80fd04a21bac6998d83070a01ac3ee80a3190236c40128ce708e62732218c2730f4d10a61c08170879301ac1f7821b1e0e08441e4845688030e1405140fd9b2203f41fcc59506fe1e1207ec25101fa364c6c88d8707f210046c78d89084301ac4ca44019b1217844b843f99b12363417fc5eb070a0c6c016859081fb364401582ff1b2209446c38d890bd20e04485859107f203f469343f98702242c6c784690bd2164403584310f4213945e4870703150bfe6c68d91070a17a42c8802d05fe128c6c442438a9a090a199c37f1d510a9607b82a485631e0c77742a5895e0ac42df828881fb12bc0af80fd06660a9476543e5805a17a4214419d894e0672110c37f02e1056600b8f0d077208841d140ed81da05621edc3ef00be3c121ecc48f1f010f2613f85ca843b087474743bb82623f9409a42c383d217b40cf900481cb039416143b79eae046452742519b5609446c583b586fe0e621d3c37f121509466cb82511b550cbe758832e87330e643c242519b1609441cbc181071b17b4157832486b7068406541bd802e0ee40de4355800e06f61d28191095206f21a6c44705110cd600a800084a30cd46cf41b9962a0a120cec35705d60ac4526835104a105660ce835b060e06e436040ed8946127424a859908fa03b40ac80ae866b36a407d85f30aea36aa195c0fb0be612942308354863f17cc37441d78da23dca0eac28f0b36179c59e832b03aa0ab40eb831304f50c6e2f5857485c302bc1b283ba859b17f413c42bf8a920fe214fc4410ba909be74a8eee84cf123c2088fbe842701ac109425184a23dca121c6331e6a18e2117c441089600ba107c595141107362f980fb0ac903d626c84d305d5023e1db9009119d00fe1308449011e00fc07a41af82de06120cec47d0bca117a07fc01b04dd01f6038807d01fe0e8a076c5990bca13a4299852904cd02f624a84a5093a0ee405e80af01da132c02140bd803611ec05e4159876a0e5c21e8b2082af01f407a8f6906c63d3a08ec2ed126a3a744e341178a9215441ef40a38bca1aca043c1af026501fe21080a30d82126c25583a30b76090c22580af091e01fc1078401033a021c16685bd066a108405186c1093612ac1d185bb0486112c057840107be067404383c90a5213942ef875102b2113c24783a900fe083c1c1834d022e055c117829f08d6400a08bc48f07520d342ef84510b2e08942e4811d022e09fc0e6804d02760afc000829e857f11ac3dc429f9a460c5467241178b2e07740258116845f164c30d85c9063e08ba0abc42101461b0424d84ab074616ec121844b015e10041ef8529033a177c0ac843b02ae0b8415f822e82af108405186c1093612ac1d185bb0486112c057840107be14a42ef815900fe11441078751053e0d7c80b8a69023903c60788bd68147056405140f183e236d2051c07f041e108405180f107be0e8c46884d3091e055c1fd84a9059b38ac18a8d9a82af10841fe83de81e3234427280a300fe083c2108751091e03c4238845b1cea0c6c0ab8c47059a342a18dcc7718460f64694802518ed0b360ab816f19560b546ad40f180fe114410785490a1215e42bb8421147a0e8c3a880f1021a0f24107807f08a215242de8399148903c603f8451041e10843c68057091e139477c40a3841e108403f845111a21e3402b80f107460ea4247875107060c6c1a68ef9059a116c1ef87870a9228f41c68fef014634c21c6c38d18d231cc5ff8475074d0e360128c171a4a11d4693431b884213941ef82cd8842083c03f845111a21e341d183e701e20ea43a8831b00ae3ab41c682cd1a4e0e9e0128c74859b0e9c0128c73059a2ffa1d3cd25059a305a18dc07f11a2123c1f387ab041e1084228878d00ae03c41d183a90ea20e9c18d8d310b36089469343a788420e1c46883a3088a3ff218dc7ab1d5a009463f8c750b36089218ac4f502ad06c60128d4e81e301fc228820f066a10843a8838301e20f7c27283a311a20ea42478549147a0d340ab890b1aea331409182970bda06c20abc2ed20261f1c3c0868d1c9a22b42ec40f18802108407883a309a62342078c3e700fe083c210875107060e8c46883a9088a123c057817d01e208c42d7859102ae0e32155c2ed13e1055e3b087670ec6393473a89350f7e055c48c85e71989055e49a85e71ae901fe210815707be0e8c03f88d109a60c5415583a907ce094c3a883fb095236bc6a4857319390aae21081570746234426983df055610840ab83e50746234426983df088a0ea41f3806f00fe094c1c3820f0ea20f2418d83898b2e089218dc38d0ec21d9c7268389074e0c6c1668d7e86372464660831b008d0e9e1668d3e8713301c613891918390c5621081570746234426983df055712ac1fd415780fe094c1c3820f084213940ab806f07b60e8c468854909a614242bc85290556165c1e485c9044a085418a8daf1c8e)) (q (ReplayFast.packedGroup 6 0xa5605d83e31c560a546bb83ff942a03dc1b4c2ad07aa08dc0f3815906d10a1e14383ba852b01fc032802505290f8e03f8e4481770ffc1f18acd017a388c1668acd1ab22b344bb80bb1c3d0ffe03f83e3959a02f470c431d8fa2014a181c033196505ae0f58654815f0c0c057405580c21af4386805502d50126024831c878f0f1c76940b7816e03fa1ecc061091500ee010805900750d961b28514869f006c2ca834e86573e8c4f741b9804206e201dc0d7007502de016800b098e0ffc05b83e2860313dc0d742ef80d213dc177412b80fa38c201fc12b007d0ae64a1805284e31f741388acd1c6e09c4230832b04e23ac411f8a3b060217c40e382cd007e0e346b18e311c3238ec03584690f420ae45f880e3189d0dbe2ea848309190cae1388461071a3752180c32f0b261a042ef830085c300b4003862b09e60dba15cc47505c109c61958fd3005a003c1388590808f13dc15c83e7008d092e1578e9f126a092c39d868d1cee0f64525441f92b6399a0d5c02d000e06aa023c00700160bb40338047086605a220dd00b1dee011a095c23f1fa6109c2c28fb902550bbe24f82ee86571f7419544198bce0c92195c38d1c6e00fc6ea817706ea344c7e982ad00a638f417681af1c62106c20c8c4f08d60cac3e8802317e1106e51d823f183601b419584308833313c4ce8e1888071e0472688c686571d2c03680eb0026214c04c871306550f362938504879303ac009804c807f00fc3d243bd8706242a0d7c21b035d059e02e8166807f01c4213823f007e17ea067c595087100fe067803f03c90dce28480710ae210947b541ab8046114a07cc0f903550486278812086d311141dd434d94ae3f641ab432b86220bd2122c245134906ae25381aa80b7001c005805b06e50c6e176819a860f379c1768d828577393449a42b59762009424c42958d8602ea129c569195107461e580bb8ea6014a04ec3e700d21ae43858e930312249c0b283cd02da027405d4095802e0ee403e8f0d07461544737857f0129059e10d821081db017c27883ef052a3cf404240b189e2296a04ac4d70aee02c203dc42d00f501f61958095077a01f2063c02317c101f603e80fb0be6031c2ce801d03a2025420e834d0ac9031e18d807d01f617cc04a830701da107415a867b018e059a03ec36904a601f412980950ad237c47018dbf19fe35345f0806b1289094e07d80950476094c15d8df11c0636fc1e48c3a86d30e0449741cd89ee0bb473c407d812a107c21181cd1ffe15e403e42c187de119c22b8a5704fe139416082e313510c6e3ee809485ff085420142eb80d6019c12841ff80ce0fbc10d86de834707fc0d142bb8ad20252061c47301850a561f78e611409069e7f881a7068218e204ac07f05760a5404a838105d6380c2f58f8685d7025417f832b1ad21064128429580fe0a5415dc095192e025409f8cba852b025414a80fb0636380a14ac095065603ec2f9813f039a0c942478297095e35a20b3c16705290ad607d85f3092d0a5613c8415052a0d8417a41d786ae075c175421780a6047611884f70239059e19b82bb06d20bd2068c0dd061602d614581f4812b10a425e85f301f60c9414d82a7039a127424a832b063602d4068857b02ce0dac1788f210d0e0ad427d80950969059e2f980fb064a0a6c15381cd092a029414a868f0bbe08dc160841b06ca079423c8b7d042d02d625e85f301f60cac18d83cb0702071c7c3812900d6014c05a8ca90832356205ac4bd01f60cac18d8167083235dc6a08d7319ae0bb427b82730e121da4001816b016a22f20b3cc67198632440b380db01e512d64dd84b4897f029411b81fa897b03ec18d84bd0be6071c6f844bd870212f40f68381065601ac2f98f871a9a32747068dbf139633fa25ec32b01f60c6c64e8e111b2206646a641b18362327a25bc23d03e912d61d283a3092a0d92257c12300a512ae00c8000893f104445e4419839a106424785f685870abc161409b81ee026a04ac0fb01290d56016835486330e0410e420f87fa083a15ac2b5063109ce141893884ab095413943098bda0c2223cc56d093d016e2ca805a869b11e433042a5854a0d32254c38514b912962958edc82a711b40a941b3836619aa02ac06500a9128e0cc8052893f14a40dd8a5689372f1c0108c70893339a45e1419985da066203dc9230bb205f403d441d883a2c821f2c3e50065121e279805288ff086c1f78f0088fb14b42424089806a1a0423380890b8111ee23589be88c300b43eb41138d2e044c23f42e187de196a04acf390e02025424e82e086a30adc1a8445f888210ba1b7c3e7168d0b1e163836f166111761c08f1688a71f44233839f089f0f9c2b0436f88ce0dba165c5e30595112e23584691a3108d62a1802d0ac502de00d80b7046911261f3843284b31a5c12c444780d6086c1f7845c888b0a1c104438b82b20c7e016856a84cf16540ac40fd8816236a051c1eb03c5014e02980a3076a03f2126c0f70719014e0298da481870a0c3c5405384a2030c05180fd1b6601ac0298daf04ce36c418f83b9049a3c3218fcdb309e2360c5e781f107d6339a133c59904c3179c0944121804626aa029c6eb01f6073418f8d3300a6339c247829702422f3a126c2670745030e05180bd8be2071a029c0fb063e0734183837f002e0ee452e866d0746) (ReplayFast.packedGroup 6 0x265c6db807f1b7236d46de879d00a5022667581791b7a11b46db807f1b7236fc1528d37004a0c72032c02f1b6e0e040b8807f1b723704278806519d636f4236896b07861dfc3c384110eba022423883a3119236d2044c90d17a1012e0d481a6808701f46db802f809600bc021837f011600b43c2402f805e04fc047404b812600bc044804b1bc1024e044802f011f01f46ea4089809600bc044813f19190226126804b005e022469f807d1a750226025802f027e2b341578dd11bc635fc03f80a3023a07a2025c02f009602241cb8c8681170abc2f6841504fa2b3417a836106c608f404981e281132b341578089072e370c6e6807f03d2085c6e24089849a0e5c69c404b805e32440178dd5070201fc6ed805300963504044821d052e00940918a730f75022627980888097372c0c082b3059a0ab40ba82450095010e0178c91005e37540178de100fe010c0294089860e0b9a021c02f00fe376c279804308762f52025cdcb1bce360c05d8de4805f00bc09f802f009601f4659404b805e04fc017804b0dd601f46b1404b805e0094031804b0be60e1404483cb0b22022c029408980c600942f980fb00fa38c40448da505da249c31684e5030d022603e8e31011238f2045c061004a17cc07d86bf0c5a29ac39d80f301160a5c2ed82c904fe0b8c72c816b0425022e10a8061004a1ae474989190ee206240918299091e082c1ab80b909ca035416a83d302da1aba044c1e10dd601f4281834d16221a643484055888e086c160404b8ace0abc13f808f059100be0178055195e0e6402a8cbf005f01540458089005e38b471c822f03323682017c08900aa022c01780a300ca02c41cc83871ade24f415683d5142a079c11881eb0d7602dc10a8f0507ce17142ee85cf07461b047ff8fe5009604c2058c3990146128c72340a387323902044c05501122b3471b408980aa022c0518acd01123902051c2cd159a35ba04ec5cf1ffd022623085f1011600bc1368129063203cc14b805300ca009453586b7014208540e2820b0139015602a802f0302022c044838d014601ac6598cc7070226540b88cc2814706041c68cba811301540178acd19663ce42c980bc80ab00bc0c0838d005e022c0678055011201940c080a31ac638f410782ad049d028e1c0818101b626540588209055a28540f38231014508260b88d7281b706046bb82ad142a08240f38231036e028e0f580b6811301940c0802501b602241f18e3c811325dc3b387870702275c3cc81711c9101560178181071a00bc04580cf00aa0b346b189971ae600bc1668d63011606dc3968cd700a603042d2896c80ab01940c0802512ee1e1c0518055046e0cbc2c985df011108de15c8e3a80ab060401285f100ca29ac18c829700a6009403286b709e60714105805481470abc05140cf805e0604045824b019e0e347228d69055a0c942f38237049f02ec02940cf8496093c2f680250496018c0c080cf049f0f8c722424b8302092c166838d1ad1092e2f88063030200944bb87870ece1ebc127824b046d093e0c084690ed61efc204839108b220142498491086a144c5c487570c5a19e2125c38d132e38c211bc38d1c8502de396873b0392093c109408b811601fc657806300fe022c1178e37004a17b4157825d005a02da117cd5f049a38da051cabb01463b5a104c2ad049a0acc0ba82451c91022e017808b00fe0604059c38d1965022e045802f0412018c03f8181016608bc11b80211a560ab435d821b0495093e13f835c84972f2c1fb8c24846f0f2c19582e9099902ce104807f03020e34117846901660f6471e40b380c608dc17684f520163ad43c080b3057508de6b282ad03d2079c1dd81eb0276093c68a422f830201fc1c6820f9ac638ec15684188413018c0c080250412036c155807f1b49082603f8181071a38f2045c02f159a01fc65982cd03023ac403f8383041234ac1078021043a2f1414d808b097e333c565846b0819083e166807f0412018c1c1800302e235841398cce841301fc566802500c6000c1c181711c7609cc68940db8bda033e15780b6817b330c06d8469181211d44c040bb88d20bb4201900a816f2d2413e80a384fe023a04ac6c9073608147d7820e811f0b8c051408b93da00b41fb80f280870c141ea8042805f00bc0458ca107f232ca045c02f00fe022c6528ca3011e2b3465584f1049631da047c02f04a6022e1da8cbf00fe0bac03f80bd076a022c0478a15055a0f5411b81e7012a05641044095811e285407b82ad050d023e1da8c708117042c05b8043812a0ee41828f0d063e39bc04784d70116010a05bccc7197604845da402f852a00bc70a83f91c6d00be14a80bb005e09341fc8e1b1aa20aac6ca40a39f26396411880a2805f0a5405d8e1906d203dc15682b302ea079c12281eb005e38f471884f11c760fac689402f855a07a405b83d507fa033c11785cf07c20f7c01783d7000a262415f887e86d30da40298e3d0556358a1b4c0b71ac6009471e82ab05d2309214ac399052a02ec71183ff06d2391c03f84a31add0da603f8e4086bb0b8c13a4295852a108c4eb836900fe356450a823106ba014a1b4c9d700ca0da401680f71362056424d436980fe0da44eb805309e20bb41bc80550772126a211c29500fe387c03f83e3126e01fc6b4836986d228521f1c2ab00a5)))) (q (q (q (ReplayFast.packedGroup 6 0x2f4052813506fe0e046f4807909e601841c2812107020034009812507ce33dc2358195013e08540a0824d083637f20cac311094a3b84438412589e60e1409083810ca2040e2358cf6814b02f41c283811bee0e0c1c082e3020637d4279892680a30104052836300a20494075800d00260a5a028c041014a03ac007858f001a004c13c829706e20dac1bf8381001a0f244f4819509c2014472f843f077d06560758013045904961e4823901d6003409280e2814b003c2c781d304f2029416982d10791029619b801314aa0294187819483a703ac006830d03a60df41ce80a483a70b6416b83c88083010403c419f862e065203cc38502420e046fb4041801e163c13d827f04fa0e0c029838502420034009819f00d213cc03c810303a6010405e810d05aa15842248e5480830b3c07581730082038a0b9c00d02e5074e1c28121070236da03cc079070a048404cc3811bf501061bf838502420e046f480690706010446d809907ce37f416582c0833f0e140908383070237d20b9c33f0682032a090c58d044a019208ccbdd047630da086c025017903b67ab85ed055e2d240f38277000e00b41bd81de819f0a3c162819f03d102e67ab81bf03c902de2cb82cc816b07e453a40b3854e1d02051c9511ece028a04ecf310e3a0e92018c007071a2cf405b82a7076d00260178389013a02cc5d98009053a05cc6594009813a00bc2cb8303013a00bc1c48bb318be033c0048245016607ac0868caf08da00c46598ca102e61b5c6374031996a012404a8c03195a017c1584009805e033c04e8009052602e40fa4009816600bc067809d196607dc2cb81d3006200240ef40b3805e165c06781f7047a046405a81df000e027405940b5805e033c11e80b4819f03b401780cf0b2e048411182648243076c003838c81db00bc2cb822905160762067c09d196502e63a38cb2813b01f404e8399197d0276017809d017201fc1c0810d005e0e242cb878505d6331c5da8cbb024231c205cc01d0702165c06784070541027603f802f0b2e04a41c0810d02e202e4076830b013a09ac0f440b9805e02e465440ed805e02e46638cbb01da302204ec0dd04560c2c2cb8129071208f40fa8477202e3e6c202809c821b04b401740bd98ba02f42c985e70252325205ec0bd192e0b7464f810d192609141788c9485bb043464982dd193211ac05e8c9718ea01ac27989d905de09144b683a914be3252086c10d05d23252086c24505ba326462e810d192a327404581830b3a010a086cc9d05ba326423680bd192e3254152810d0fa231d2174c2e90b323ce40ac8c9f00d6327415282dd193204344d842f185ba108464c42ef932e3252174c07f192d0b9e03e82dd027e32ca16fc2ad1679091612282df193632c405c8cc285bf019464d424580fa32c2093cf5703f2091409342b98a060ae405442dd80fa3252166c1f90f510b2601f802e8587165c0ee81df045207d215fc467006a291a159c6eb00c90a862cb82a11f0e08a427f42a195120acc05282a1057d0b066fb8fed1bf106ee0dd80a8857f0acc0fa81e685770b6416e81dc853b008c0108c6e8293128464a413586c203dc14e8149026a3f5c09842b98bde0ae43678462857317bc2318ec30da206ea122c53520220914377409580fe165c04a412d88c215f203dc56912463f4c11f807b05f604b44ce42a38d2e3ce4383842a8537008464a41e38436072c3af872d08ce1b740f1839e8287351414d859502850a6e2108d42853300946a2429786d6096c11642959c02383c0768c38852337e401a8dfc850f016456c41539772054c5ef427192f2327a137c3db02d10266075801300da13dc1768098840f004c1c0820713c109b623480710a1905b64658c1082d31cec396821b0f3e059a04cc09902da05a40c2870d042a1db420f42538032090c2cd811b0a76068a127c33f0e49090e1008290835311a402f89b681fb13c4080407780ee01262ce80dd0456102c02482f880ef08ac07e8076832b01b437040c5851e031412185a7000a161a062c5f1051e1a04793803511a6165c16582f305e20654062835307ba06a422a419594b20b7c0ca416b803205aa126c2f305521e8a125c4f314fd09162bf814e8487007402d800081a70e0c7c340c993ce17ec069852701920dca11bc59703ab00740ea411d8f021db408e422f8f0a382210bcea70d6e3d6c37a86d505fd084e1768e4d0e6e1f04177420f8be60e147c34077803201da106c3390345075e106807d0546075a106ca570da2024a104c07d0c29068e052811b0345081e0368e5a840b11ac4e241e387ce394a0eac3fd040a24141e3839e812b007404a41c589e225aa04ac3fd012906f62038481073d06a62f1820c834f11ac13780da8333140c07c40c5818a11f20c8c56f0a92090a018c59b0232178434e85d90baa11042da80310c31062627880ba830f1d943b783ef098228120bac3ef01e505ae08d81da824709041ad411d8c563e0c4ec40778b3a102c11580dd1fbe171403b8206815f107431d80ae81b713c473340cf9e5e0d9480488ae817b01fc64a40bb80be2c6a05ccf57058502de0fc81d4816301f40c840a380fa39ba049c07d069901ee03e807a811f01f41aa408b80fa06f2044cdbb00cb09c40174043808600bc6424043808601940178dba80cb00bc03280891b6e) (ReplayFast.packedGroup 6 0x119c2288377004e13cc22c87810b2a0dfc74782131bf9038e071802701d203ae6f4837f0b2a1e146fd40e989e601a43618787110e33da071c0e91bee0ddc0718de881d33f2427281371b6e140c6fe82ed01be32544938d45025e37ea071c06700de0554070cdf9077a37ea06fc0df080237e206fc0fb00262f6467b8283133a37a42398788819b0224065c07d1b6d02fe0a18d4e815b140c12f8417037502ae03f81a9004d02a65de8c13017e3352052c4b703d1027e1af83410325026603e8dfc812f04f40828ea6812337dc1c083e7042a33ec0138069070e024446d8bdd012e022404f84730131027e025899904c1026667d82830f11025e67d830b11a63d0413f8a470f1624ea048c02707da0fa4048810d00f102461c3838102e2291c0258cfb00d22da45b686c3000628dc3b887af0e4e0ea41d783a3082222f44c58e0b09da17c43ab8f871e06022410c8283018219f42d5860480f335241528e0880c30b8c32b40519e522f62025cdf91c1a0e0402585a91b7901366fc804b1b7a167403e82670252381c5ef804d004202f42168923091e363c18a85f11c1d01360258dbd00fe009c2ce807d1c0e00742298d8e809738340288def00962f7c02680271bf201f4703806b0766018403c8cfc80c3008401180bd06ce352a028c061038e012c5ef806b1bf201f470385f11c1e26c4010802300a1012e0258061809a009a025c0610096381a030c06b0796024470784f11bf226ac1338def052a081c0868060812337e42f881c71bde06041378c39040e363c05e8753123201866a582a51c1901466a580bd06ce3832026c07f1bf1012e03e8df8808b1654020c07d006700cc6fd4027804e012c6f580451b7216746fa8159008101166fa804b1bd601141108e00808b012c6f58cf903062f6c70183950089012e0308df5070201446dc81810096351c04883351e26380402b8cf90f9e0134086409180a236e40258d471bea06045ed80190f4101466fa805104a1021e14181e2804f009c6ff407988d628da028c42900a101862358cf880a301446a382a51c0501467008cf908d20a0c08485a3036e182a026c07d08f637fa00cc25700c600644f180bc8097380c1528df4808b0a946a340418b3a0dfc0208e8f1c0901065ed8e031bea0a9467c8d470df6094403382ed042d009e03e8df480271d2c006c013004e16341bf8385024201040e1800d06c20af410082bb1fba090c7ed83c9009a08540488489148e0b3c16d80e9017a202c41e884f0fea20bc4398063036a0cb412486a9099e07cc39987310e0a1ad40a282fd021a3d6a006c38502420264006804500a201141208078808b01e4007858f008a04cc19f827c808b01041c2812100f200340a3804500961a741c083830bb20a7c217404b870a163c1c083830ade1a7c0a787ef009601841a08813022220fc4a0836d108101861c2858f0702021c1a5404b86760cdc409810f107501161c08385001a01e42c78045066e0cf431a863909aa05f42594045808200341c28121001e0dfc03a814700f202f4119804b008a12ac523404b86460e141bf858f07063d242448097013e18f429884850a4a1a0c296804b0652257c030880f0ff2037c433409f8b1e0b9431b4097870a0dfc1c084ba808b0104428822b008901e62c68041070a04841bf82530236068c06680a50a2e1224523883d10a201161058836801b1634020838502420dfc0068013004e042c04f807904a605ac08d81a3019a02940ef82f70a2e0c5c3228489148e025c41e8851106e21cc0228327048e087c3fa4079813e01e405481a5068a0d2406585d88153027c1c2800f0702038c05580a9013e01e405680e102661762070c00f0b1e09f2056c35f037e1762055c09f00f2003c80782a9027102a61c28121013e01e405e800f0b1e0e041c180a902720cfc1a183370bb21754220842f0a960db4420882101561faa054c09f002602a40a584d3009d02a68078385024202f42c7838107060f14258854901520db4099817c815321b441080ad0fd501e600780eb034205cc09c807909ae04c204fc00d013e03ac09180a580821634009811b0346067c0ef409f815201041c2858f0b1a00341c1801301c2044c129811b0346077c18b80a503220f3404f41138b1e0e041c182b70d3a18e42ec85d502fa117a066c0410b1a004c08d8fcd0345029607080a900820e140908383019a094c05240cd8b1e0adc34e8639019a1762070c0a900820e1409080bd0b1a003c2c783830a2e068c1a38345056e18e407080cd12be21b441080ad0fd60eac06e40e1870a0e0c0bb40a98b1e1a5c054813301c219c2054c69700820e042c68383024a044c2ec8227015210bc189817d06a2068a099c58d00820e14090851704190386070812587020e0c34b81130bb2152c21740e189ca0e14090858d008202f4031800f0b1e0e0400680130462145c34b81a30cd2093c15b8639091e3f2c3078df701c2085422d81c10f01038e1a180e30272052c1e240e386920d0c09840cb870200341c18013019503361c0800d0706004c25680cb885e15e4221843d0e2d02964af838506fe291c244887080f30e140078381001a033409c855109610186424881502221fc2028c3850b1e0e0400680eb01c6032c0b983cf026501061c1838502420e046fa838300a6010402883850242)) (q (ReplayFast.packedGroup 6 0xef4092402f80a6009c1f7803709ca3b542338391005e1e3a01bc027140a00dc3b84051809e001c00280511e3203e40cc846709ca02ec0134051800a02b2027c0050205001e0028103000e00140654007800a001c0564037805e167a003c005006e001c1c2890a806f014c11a8c20800f17bc01b81990a06043c03d83fb000d00de002804b00fa009c0ce8069005e1afc001872d0de61d7467b80c11f6a0a0c23981eb0752041c09d803700a230ca017c07d00aa050a002c13f005e05ec02985ef00fa02bc091869908020acc0f08a3b047e023409c809303d607f400981fb01e6001402b84e501ee047c07680f504fe013c06a8147021605040ba8a050ed21b64041816f19dd042e0e4872d0dba086c040816f0215051e03e8dcb0392086c39686dd010205bc6814123805e08fc1c2821d015e0dbc0f2408d815e28ec11f8fd306de023434c8697015a0acc164802f012604e451d823f09f6197403687a70d1e096c131840f0b8d045e0fa816a821701f468181231a1903660e182c8800f042c06c84d10a0601f41ef8117000e12e20a2c01501c9050e14c80bc828301f46e7405580fa114406680df1bd2015461941399fa628ec11f84a9054e09544ee8928826b0074000405f88d2017a099c1f117b102b603e8dfa800f001c0564131800e09ba00cc0070031049e00382de824b001c15c4119800e0462091c007030d04860038168823f001c10440ff800e03fa08ec00708b9046e003838c822b001c20a4113800e0c82088c0070611043e00383928217001c12f4029800e00a207dc00714ed0006003800081ef001c26e40ed800e2b2a074c00713c5039600387a48027001c00940d9800e3f0a063c00714d502be0038eb08023001c0084099800e09ea03dc0070aee118c3a78464809b026401dc05b004e382c026803b1b8200742ce80af17c637f46c98453004603646a7403b9bfa013401d805b009a01ec705404d809a37ca055c00707ed01366fe807d009a382a03dc02700d611440528c3d0436257c51983b917c6042c53d404d809a01ec214804a80f71144055404d80fa382c063804d00fe01ec013404d809a03661528e10818f01f4705846b1a0102ce05a8126813f0d8404f40b1800e09d2055cdfd1c1602ac61e40af82b237f203dc7d11b2501662f3804a8077364c02c80bd00f600ec5f1407b80b20ee403d81b102be384203dc3b900fa382c10180af0b0100ee003803b187a01f470580ff00f6009a01dc1f1004201f4705803b0752165403f839b015f113c0134059800e01f405e801b002e007461e8be304e237046808059050e1ae4396870b01b209fc141804b14ee01fc1718d9312be39e2052c0071339023e0038ea280f7001c4f18595058e09c4229405b80fe37f2026c0071a9e06c4011801317c5011e0328db6807b1c2c386811c807315642aa86c0805b08fc7e9838900f61ef417d400b80ca34da003c00b01f601940038039005a0b0a01cc0fb014a002a016c0b30015003e011844c8017002c6c480470016039407d8cf708c237f4007805b004d003e0068c33039a0c04385870d023a36da005c0e5030200b4007800b01d203940c0800b1b0e33d401c8c3102de03ec016800709ea0bb40d7819b1b6a291c14787cd0309002e016800b1b22022c03f803c8017039407d805b004e023c0058cff005a022c0d58bb88017023c07280fb00b6009c2798039000e0bac07b802d001603b4063808b0c7602bc0588157037a10441e1804c818f00b407280fb00b6009c003808f058e031c22940ed81ca03ec02d802709e600b400780bd05021e1461d408f81f6016c01380e5011e03dc37e8039183203ec02d8027005a003c0e68e8f1a9d023e385870d0f021db41704039801600e41c5804781ca0604016800f0f0a37c201cc10501ca060401c8d8701ee350c5eb8023122a1dc40338a530e763a9c386802d001e011c0744039823e009c07280f7007a03b45f08d4d007233fa01ec0f7007a349a01cc02300d200b4003800b027a1adc2b086d507ce0e6c1cf83a908ce00e43918096807b0394016800700a6364466d8bc9011e0bac011813d07521adc36a803d03d611540ee804d04fe0452072c0e501da03ec70440ed8bda00b4007859081cb03ec016800700ca033c6d7893d1a3e019c3d6806503d607e45fd8023086e1adc71186d50c420ea40728e36814b0194076826905160292076c0fb00ca00b400387ac819f03b415780ce8217296c39641099bd2361c6da83811be20a2448580e317ae1c1c151837903160e3c1d08258820b01fc013410380fa37a2074ce8f1be5038e15281c3070201ac1e580e301d21e140b885950096350c1d9896d00a503a6011806b0d86070c0e840e380fa35242f6815d025226641418cfa80bf062401ac05f07de37f401a87690e4e1d747f3839108ce0a442348df7011a36dc2d28966806b36241e8862b082237dc1f28dfa801b0f2c6c480331bd233dc2358027001a012c4a1896d0efe1e5401a830b04fe1684300403581c636da006c0331bd2362401388d31b6e040c00689d91bfa084c3c0400d806637a46c480e303da00d41c1800d08ce009c5ec89d90efe1d7414240e3806637a4071804b020a03a4013410583020fdc136814881d333dc02584f312da16941f54033806603a46fb40338b2a00ca074cd89069e) (ReplayFast.packedGroup 6 0x112c234846b015100560098011023634240108035002a007c001802900d60f2c0278005136200dc3e4812d14d900de001811b1eae02740519009025a058471440159eae00540fc8054806b000c08d8e230236049c05a80291c4e2fa468480350f0e243400f8008806b046c0ad8d9a8053001403f811b1c3d0086001811b1c45007e2b480048023004c00885971be20a24002401180260044001803b0b2e3ce4002401180260044001801f004200a4605800511a6291c035894a805301ac4a68004804313c407e8189140a012c233876d00820a3c1ac87c300c2026200fc0030b2e00141c0822e8027000c0328db5003e004c013401f800601946bc80030112019400283810f3a05c4025401380fe00ca003c00500fe001c110804b070e004c00f846d0069007e00980270386007c2ca802905f2102c00d80e90772014c05e87d10042054a014c595004e00a40ac8ba901c630ea01ac467005233d41a78c0a800f000c013806b000e01340e18013006a10a45234035804e3bbc3c0821300a500a603f802704360e04009801f02e2012c0a88101070233d42ca878519fd007e01381c3090d004e00281050006004c6f680030b2a0dfc11740138006004c02589990bce04a40024013800633ec0358387000e013400981c3003e30dc1e58053042602443948ef0802701ac001801f186e001403c80030142004c0118bdc803f0014098800307de086c2f3804b039e33ea003c00500060f2c0e1803500a6001c67d82bf03fe30dc00f82a5051235244cc80c300520464009810d012200da01ac00703860f2c0228004800f000c0e18ded0212361c6f484f3000e086c618806d023a03c467a83eb0069001e6f485f1000e39dc67a80031bda361c0ad8035929e0a246f8402980062f746a485b919f5007e0018e088027004c08680a08023009c006c07f0009001e396873b039600fc108400580060014032800d1bd2001c6198df70022017c025803505c600cc07d827f19ee11ac23f4011800600140198065001a001c619821b00ba00a40138bd9070633dc00f8037053601c40084035800600140198065000e30cc1e08035005204ca01ac003000a01940038c330066059c39d876f001a37a46fb83ef01b600d2006c003000a0194019803d19ee0034026800718660c041e58052807b000c002806519ee00cc00680071866086c02e8029004e2f6401b829b004603246a2400d800600140198065000e30cc6fb8179009633dc141846d0ebe3622003c003000e0014032800c806f3954063828300b1001e0018005005201945ec802700de37dc0038de919ee1bc401b83f0800f000c0028065000d001602480051866046c6274005800a011c002811b1a2600f402d83ef034e001408d807a80b7016c002c003007a00140138df707de33dc1028d88807b03ac02d80731d22046c001800506ea01a471e8da5007a0bb473c8d1280b7001402d4055816e14d414580b91695012602a804700aa0014024805b823638c2024c05500b6012402a811b01ba07e45f8404980aa046c7ab806b0616012413f828b00ce11ac3c5809b1ac50126052804880fb3d5c0c6828b022d01ee0968e3c80cf01cc02a405b8236344a02ac003000a009c006c00d1bed00de05e829b1f4500160028d8902363692002c003000a00dc0008df6806f000c002813511a600046f48c3319ee11ac18d80c500b5001603d800300aa0f2c014803700ce2f64002805b0be2034a033c03708d20f2c014812d00ce2eec5f9831b026e2eaa033c037025a001408d8e3c800b11a403384f50c8e0bb4805841307620eb438f8eb50f02008401186a70cea39343e08935000a0cc40d94037806e01ee025811b1c7501ce08d8e1880ab37dc023c11b00d100de0018597079600a401b81d51c2900de1e58029006e000c11b4037806e165c1c18ea91c3100de09b83cb005202546818c3f08da0c6c70d40338006011a014c0030052009c03280cf1c6100a6001802900ca02ac0a280150b2e02ca014c0331bd200a46db859d04ba37ea014c029009600cc6f48d89002e02ac6198cf70b2a021a014cd89006637a400b859919ee00a46a280ab1866078c13f81631bf500a600180331bd237dc6c48029017a0aac02a403381c2000c6fb838308d233dc6c480331b6e00542cb8137186600dc13f81df042a106c4f6805a806f000c6fb8a7f09ea00da019c0031bee11a4141875f006501a60018e36805b000c016806480ab05e401d4051847a160a027c2b500461262022c027070207b4029879d009501062f885e7009a03f4025403f84fe0b8c04c403780761aac6fd4033815630ca018c07f00e500be0018df6800f03fc013400180620002002c53f0a8e1962001c003005e17cc0e38007079617cc0c7813f08020012017c003000e0f2c09f85f3005e0a3408a82ad038e0012017c003080217cc1c28f870eb5001600281d6800f001c09f812a800f036401f820f0085000e03e8cf708a2001c06680ad00fa0e140178c330066037c08182e7025e018c0a18003121609cc025402f88a2001c066807d16c22d740028dfd0be6086c02e80450206048436e870f0eca3624176816f1ca639e4453846f0782059404083f307ea13bc3c981ef03e2029c36580e6800f165c02040058bde071c2f783851f0e00140568051009e001c00285ef005e))) (q (q (ReplayFast.packedGroup 4 0xee40b7809717a1003e00080091b6e000c0008009003630ac02e801717a2004c0258ceb0112010c00883671246002c247800e802700041d38011802200040048dbe8023001403f8001026a00040028011002a3cec0094015800600247044013801201343db8467032e085420d8d908023000c1f380010012012c0028019004e1674008841107a21db473a8cff1c123ce40e2804c8023000400280030d82123c1f380090032009c2ce8e091e72021402640098006004400481e900ca167411e807c802300247e980108013002401680048013000c032859d000a0a9c03e80030011004600180050013019400e8031011d000600280030026004400a801f004a000401083891eae046c1538009055a027403180a3201205840688003175a30740b687a08003000c00080210236347a000c00307120084014800901ae01d400085f508e61224001811b055a0534051857f01de223409e8d6e8003000c1c480210052002406b805d055a00046b683b302fd00a6001811b17f5008600480030712046c15382ad00020344051857f1ffe104403f8021177e2fdc4628bce8043018c01081b8804b004c008801f03ce0e24012838903ce07dc00281130072027c0d6402583ee07a4118800900c6046c028828b01620b8c7c980250935007e00f80108043) (ReplayFast.packedGroup 2 0x167419980108027000400480770015003e0008009005e000c00080090022003c1528d48801f000c000800900160044015804d0b3a022c5ee8cfb0006008c005800100120034013806b042e0bb46c6400b8006010c0088001001202246758013009611b40078033011e03941b380e91466015c029800b1856)) (q (ReplayFast.packedGroup 1 0x70c000c00b0026000400480110b3a0014045800f001a009c035801d022204d4152827f0096005402680bf1362008c5d48bb904962f2200ac0010016) (ReplayFast.packedGroup 0 0xc0038000800700140018064800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27986 : (runProg 6 (evenMask 217) (s27986,get4 s27986 0) p27986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h21 h50 h51 h52 h57 h67 h74 h77 h85 h89 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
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
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s27986 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4132,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1029,Z5346,Z1029,Z1029⟩,⟨(R u118 Z1958 118),(R Z6888 u19 19),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7609 u19 19),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z268 u2 2),Z4732,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1321,Z5883,Z1321,Z1321⟩,⟨Z2179,(R (R Z7080 u59 59) u77 77),Z2179,Z2179⟩,(R u118 Z3189 118)⟩,⟨⟨Z475,Z4981,Z475,Z475⟩,⟨(R u32 Z1530 32),(R (R Z6184 u19 19) u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,(R (R Z7226 u19 19) u74 74),Z2335,Z2335⟩,Z3433⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5152,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2482 112),(R Z7408 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4236,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1133,Z5511,Z1133,Z1133⟩,⟨(R u119 Z2015 119),(R (R Z6933 u19 19) u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2998,Z7747,Z2998,Z2998⟩⟩,⟨⟨Z299,Z4763,Z299,Z299⟩,⟨Z1394,Z5998,Z1394,Z1394⟩,⟨Z2228,(R Z7128 u35 35),Z2228,Z2228⟩,Z3260⟩,⟨⟨(R Z536 u9 9),Z5040,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1570,(R Z6244 u19 19),Z1570,Z1570⟩,⟨(R u48 Z2363 48),(R (R Z7290 u59 59) u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3463⟩,⟨⟨Z767,Z5190,Z767,Z767⟩,⟨Z1796,Z6642,Z1796,Z1796⟩,⟨(R u52 (R u51 Z2636 51) 52),(R (R Z7454 u35 35) u77 77),(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩,Z3829⟩⟩,⟨⟨⟨Z181,Z4404,Z181,Z181⟩,⟨(R u119 Z1194 119),Z5704,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2064 112),Z6993,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3088,(R Z7801 u59 59),Z3088,Z3088⟩⟩,⟨⟨Z329,Z4831,Z329,Z329⟩,⟨(R u32 Z1419 32),Z6063,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),Z7157,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3326⟩,⟨⟨Z573,Z5078,Z573,Z573⟩,⟨(R u96 Z1604 96),(R Z6322 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R Z7318 u59 59),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3533⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5247,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1866,(R Z6766 u19 19),Z1866,Z1866⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7500 u19 19),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3869⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4588,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1244 96),Z5797,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2133,(R Z7045 u74 74),Z2133,Z2133⟩,Z3141⟩,⟨⟨Z372,Z4908,Z372,Z372⟩,⟨(R u96 Z1458 96),Z6130,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R (R Z7194 u74 74) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3384⟩,⟨⟨Z633,Z5124,Z633,Z633⟩,⟨(R u96 Z1644 96),(R (R Z6415 u19 19) u35 35),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R Z7367 u35 35),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3635⟩,⟨⟨Z967,Z5272,Z967,Z967⟩,⟨(R Z1920 u117 117),(R (R Z6816 u19 19) u59 59),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u113 Z2921 113),(R Z7550 u59 59),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u116 116),Z5371,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1968,(R Z6899 u59 59),Z1968,Z1968⟩,⟨Z2975,(R (R Z7616 u19 19) u59 59),Z2975,Z2975⟩⟩,⟨⟨Z276,Z4742,Z276,Z276⟩,⟨(R u89 Z1337 89),Z5942,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2186 u74 74),(R Z7086 u35 35),(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u118 Z3202 118)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4992,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),(R (R Z6199 u35 35) u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),(R (R Z7255 u59 59) u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3441⟩,⟨⟨Z735,Z5164,Z735,Z735⟩,⟨Z1723,(R Z6569 u35 35),Z1723,Z1723⟩,⟨(R u112 Z2487 112),(R (R (R Z7414 u19 19) u35 35) u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3708⟩⟩,⟨⟨⟨Z146,Z4268,Z146,Z146⟩,⟨(R u118 Z1139 118),Z5583,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u119 Z2020 119),(R (R Z6944 u59 59) u77 77),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3032,Z7767,Z3032,Z3032⟩⟩,⟨⟨Z306,Z4774,Z306,Z306⟩,⟨(R u89 Z1398 89),(R Z6022 u59 59),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2232,(R Z7135 u59 59),Z2232,Z2232⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z548,Z5062,Z548,Z548⟩,⟨(R u32 Z1575 32),Z6266,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R Z7297 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3491⟩,⟨⟨(R Z772 u77 77),Z5203,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1818,(R Z6718 u19 19),Z1818,Z1818⟩,⟨(R u52 Z2646 52),(R Z7461 u77 77),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3842⟩⟩,⟨⟨⟨Z186,Z4448,Z186,Z186⟩,⟨(R u32 Z1206 32),Z5727,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),(R Z7001 u35 35),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3103 u116 116),(R Z7852 u59 59),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z346,Z4860,Z346,Z346⟩,⟨(R u32 Z1430 32),Z6076,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),(R (R Z7173 u74 74) u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3333⟩,⟨⟨Z599,Z5095,Z599,Z599⟩,⟨(R u96 Z1608 96),(R (R Z6342 u59 59) u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),(R Z7325 u19 19),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3578⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5259,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1870 u116 116),(R (R Z6780 u19 19) u77 77),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7528,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4616,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u89 Z1283 89),Z5816,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2144,(R Z7053 u77 77),Z2144,Z2144⟩,(R Z3153 u117 117)⟩,⟨⟨Z379,Z4914,Z379,Z379⟩,⟨(R u21 Z1480 21),Z6142,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2305,(R (R Z7201 u74 74) u77 77),Z2305,Z2305⟩,Z3393⟩,⟨⟨(R Z643 u9 9),Z5131,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1648 96),(R Z6421 u19 19),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2468 48),(R Z7375 u59 59),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3661⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5287,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1925,(R Z6846 u59 59),Z1925,Z1925⟩,⟨(R u113 Z2930 113),(R (R Z7588 u19 19) u35 35),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z4188,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5389,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1977,(R Z6910 u74 74),Z1977,Z1977⟩,⟨Z2987,(R (R Z7632 u19 19) u59 59),Z2987,Z2987⟩⟩,⟨⟨Z287,Z4751,Z287,Z287⟩,⟨Z1348,Z5958,Z1348,Z1348⟩,⟨Z2193,(R Z7093 u59 59),Z2193,Z2193⟩,(R Z3234 u59 59)⟩,⟨⟨Z519,Z5015,Z519,Z519⟩,⟨(R u96 Z1548 96),(R Z6221 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),(R (R Z7262 u35 35) u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3449⟩,⟨⟨Z739,Z5175,Z739,Z739⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6596 u35 35) u59 59),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R Z7421 u19 19) u59 59) u77 77),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3758⟩⟩,⟨⟨⟨Z158,Z4320,Z158,Z158⟩,⟨Z1148,Z5618,Z1148,Z1148⟩,⟨(R u48 Z2035 48),(R Z6961 u19 19),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3044,(R (R Z7774 u35 35) u59 59),Z3044,Z3044⟩⟩,⟨⟨Z314,Z4793,Z314,Z314⟩,⟨(R u89 Z1402 89),Z6038,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2236,(R Z7142 u35 35),Z2236,Z2236⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z559 u67 67),Z5066,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1580 32),(R Z6288 u59 59),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R Z7304 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3512⟩,⟨⟨Z777,Z5224,Z777,Z777⟩,⟨Z1833,Z6738,Z1833,Z1833⟩,⟨(R u118 Z2773 118),(R (R Z7486 u59 59) u77 77),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3854⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4528,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1221 32),Z5745,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,(R Z7008 u35 35),Z2083,Z2083⟩,Z3109⟩,⟨⟨(R Z351 u67 67),Z4867,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1444 96),(R Z6102 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R Z7180 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3341⟩,⟨⟨Z616,Z5105,Z616,Z616⟩,⟨(R u32 Z1629 32),Z6362,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R Z7353 u35 35),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3615⟩,⟨⟨Z923,Z5263,Z923,Z923⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6793 u19 19),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u119 Z2833 119),(R Z7532 u35 35),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1296 89),Z5864,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2154,(R Z7066 u59 59),Z2154,Z2154⟩,(R Z3157 u117 117)⟩,⟨⟨Z403,Z4927,Z403,Z403⟩,⟨(R u89 Z1499 89),Z6166,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2312,(R Z7208 u74 74),Z2312,Z2312⟩,Z3399⟩,⟨⟨Z677,Z5140,Z677,Z677⟩,⟨(R u96 Z1652 96),(R Z6440 u19 19),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),Z7382,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3670⟩,⟨⟨(R u52 Z1005 52),Z5304,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1933,(R (R Z6854 u35 35) u59 59),Z1933,Z1933⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7595 u19 19) u59 59),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4216,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1100 21),Z5422,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2007,(R Z6919 u19 19),Z2007,Z2007⟩,⟨Z2994,(R (R Z7739 u35 35) u59 59),Z2994,Z2994⟩⟩,⟨⟨Z295,Z4758,Z295,Z295⟩,⟨(R (R Z1381 u19 19) u25 25),Z5974,(R (R Z1381 u19 19) u25 25),(R (R Z1381 u19 19) u25 25)⟩,⟨Z2223,(R Z7100 u19 19),Z2223,Z2223⟩,(R u119 Z3251 119)⟩,⟨⟨Z529,Z5020,Z529,Z529⟩,⟨(R u96 Z1558 96),(R Z6234 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R Z7269 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3455⟩,⟨⟨Z745,Z5184,Z745,Z745⟩,⟨Z1760,Z6620,Z1760,Z1760⟩,⟨(R u113 Z2556 113),(R Z7446 u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3762⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4352,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u119 Z1184 119),Z5637,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2048 48),(R Z6968 u19 19),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3051 u115 115),(R Z7781 u35 35),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z321,Z4806,Z321,Z321⟩,⟨Z1406,Z6046,Z1406,Z1406⟩,⟨Z2240,Z7149,Z2240,Z2240⟩,Z3321⟩,⟨⟨(R Z564 u67 67),Z5071,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1600 96),(R Z6310 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z7310,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3522⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5236,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1848,(R (R Z6751 u19 19) u74 74),Z1848,Z1848⟩,⟨(R u118 Z2777 118),(R Z7493 u19 19),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4568,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1236 96),Z5750,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7034 u59 59),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z356,Z4884,Z356,Z356⟩,⟨(R u96 Z1451 96),(R Z6112 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R Z7187 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3372⟩,⟨⟨Z622,Z5110,Z622,Z622⟩,⟨(R u32 Z1638 32),Z6390,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),(R Z7360 u59 59),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3619⟩,⟨⟨(R Z931 u81 81),Z5267,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1901,(R (R Z6809 u19 19) u35 35),Z1901,Z1901⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7543,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z3881⟩⟩,⟨⟨⟨Z261,Z4688,Z261,Z261⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5870,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2164,(R (R Z7073 u35 35) u77 77),Z2164,Z2164⟩,(R Z3180 u54 54)⟩,⟨⟨(R u65 Z447 65),Z4942,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1520 32),(R Z6178 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,(R (R Z7219 u19 19) u74 74),Z2326,Z2326⟩,Z3420⟩,⟨⟨Z694,Z5145,Z694,Z694⟩,⟨(R u96 Z1656 96),(R Z6534 u35 35),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),(R (R Z7398 u19 19) u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3679⟩,⟨⟨Z1018,Z5311,Z1018,Z1018⟩,⟨(R Z1950 u54 54),Z6866,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2959,(R (R Z7602 u19 19) u35 35),Z2959,Z2959⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z4140,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z1036,Z5357,Z1036,Z1036⟩,⟨(R u118 Z1960 118),(R Z6892 u35 35),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7610 u19 19) u59 59),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z269 u2 2),Z4733,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1327,(R Z5887 u74 74),Z1327,Z1327⟩,⟨Z2183,(R Z7081 u77 77),Z2183,Z2183⟩,Z3190⟩,⟨⟨Z478,Z4984,Z478,Z478⟩,⟨(R u32 Z1531 32),(R Z6193 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R (R Z7248 u35 35) u74 74),Z2338,Z2338⟩,Z3434⟩,⟨⟨(R Z721 u77 77),Z5158,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6557,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2483 112),(R (R Z7409 u59 59) u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4248,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u118 Z1134 118),Z5514,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2016,(R Z6936 u77 77),Z2016,Z2016⟩,⟨Z3026,(R Z7752 u59 59),Z3026,Z3026⟩⟩,⟨⟨Z300,Z4765,Z300,Z300⟩,⟨Z1395,Z6002,Z1395,Z1395⟩,⟨Z2229,Z7129,Z2229,Z2229⟩,Z3264⟩,⟨⟨(R Z538 u9 9),Z5053,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1572,Z6254,Z1572,Z1572⟩,⟨(R u48 Z2364 48),(R Z7291 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3465⟩,⟨⟨Z768,Z5196,Z768,Z768⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6648 u59 59),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u52 (R u51 Z2637 51) 52),(R (R Z7458 u35 35) u77 77),(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩,Z3830⟩⟩,⟨⟨⟨Z182,Z4432,Z182,Z182⟩,⟨(R Z1195 u85 85),Z5706,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2065 112),Z6994,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3099 u116 116),(R Z7815 u59 59),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z330,Z4839,Z330,Z330⟩,⟨(R u32 Z1420 32),(R Z6066 u35 35),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R Z7170 u59 59),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3327⟩,⟨⟨Z588,Z5083,Z588,Z588⟩,⟨(R u96 Z1605 96),(R Z6324 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),(R Z7322 u19 19),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3543⟩,⟨⟨Z883,Z5248,Z883,Z883⟩,⟨(R Z1867 u116 116),Z6769,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z7522 u35 35),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3870⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4596,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1245 96),Z5800,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2134,(R Z7046 u74 74),Z2134,Z2134⟩,Z3143⟩,⟨⟨Z374,Z4910,Z374,Z374⟩,⟨Z1466,Z6132,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R (R Z7195 u74 74) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3385⟩,⟨⟨Z634,Z5125,Z634,Z634⟩,⟨(R u96 Z1645 96),(R (R Z6416 u19 19) u35 35),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),(R (R Z7368 u35 35) u59 59),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3637⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5275,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1922 u117 117),(R Z6817 u19 19),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u113 Z2924 113),Z7551,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4164,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1044 21),Z5372,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u118 Z1969 118),(R (R Z6904 u19 19) u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2982,(R Z7617 u19 19),Z2982,Z2982⟩⟩,⟨⟨Z277,Z4743,Z277,Z277⟩,⟨(R u89 Z1338 89),Z5951,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2187 u74 74),Z7087,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3207⟩,⟨⟨Z512,Z5002,Z512,Z512⟩,⟨(R u32 Z1535 32),(R Z6202 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u77 77),(R Z7256 u74 74),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3445⟩,⟨⟨Z736,Z5167,Z736,Z736⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6570 u35 35),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2508 113),(R (R Z7415 u19 19) u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩⟩,⟨⟨⟨Z147,Z4276,Z147,Z147⟩,⟨(R u118 Z1140 118),Z5591,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2021,(R Z6946 u19 19),Z2021,Z2021⟩,⟨Z3035,(R Z7768 u59 59),Z3035,Z3035⟩⟩,⟨⟨Z308,Z4775,Z308,Z308⟩,⟨(R u89 Z1399 89),Z6030,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2233,Z7136,Z2233,Z2233⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z550,Z5063,Z550,Z550⟩,⟨(R u32 Z1576 32),Z6282,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),(R (R Z7298 u35 35) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3493⟩,⟨⟨(R Z773 u77 77),Z5211,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u52 Z1830 52),(R Z6722 u35 35),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2648 52),(R (R Z7466 u59 59) u77 77),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3847⟩⟩,⟨⟨⟨Z187,Z4452,Z187,Z187⟩,⟨(R u32 Z1209 32),Z5733,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),(R Z7002 u35 35),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3104 u116 116)⟩,⟨⟨(R Z347 u67 67),Z4861,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1431 32),Z6090,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),(R Z7174 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3335⟩,⟨⟨Z600,Z5097,Z600,Z600⟩,⟨Z1624,(R (R Z6344 u59 59) u77 77),Z1624,Z1624⟩,⟨(R u112 Z2429 112),(R Z7329 u19 19),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3589⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5260,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1871,(R (R Z6784 u35 35) u77 77),Z1871,Z1871⟩,⟨(R u119 Z2821 119),(R Z7529 u59 59),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3874⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4620,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u89 Z1284 89),Z5834,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2145,(R Z7055 u19 19),Z2145,Z2145⟩,Z3154⟩,⟨⟨Z380,Z4916,Z380,Z380⟩,⟨Z1482,Z6158,Z1482,Z1482⟩,⟨Z2306,(R (R Z7202 u19 19) u74 74),Z2306,Z2306⟩,Z3394⟩,⟨⟨(R Z644 u9 9),Z5133,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1649 96),(R Z6422 u19 19),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z7376,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3665⟩,⟨⟨Z989,Z5293,Z989,Z989⟩,⟨Z1928,(R Z6848 u35 35),Z1928,Z1928⟩,⟨(R u113 Z2933 113),(R Z7589 u19 19),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4200,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5410,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z1999 u35 35),(R Z6914 u74 74),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2988,(R Z7733 u35 35),Z2988,Z2988⟩⟩,⟨⟨Z288,Z4754,Z288,Z288⟩,⟨Z1351,(R Z5962 u74 74),Z1351,Z1351⟩,⟨Z2202,(R Z7097 u19 19),Z2202,Z2202⟩,(R Z3235 u55 55)⟩,⟨⟨Z520,Z5016,Z520,Z520⟩,⟨(R u96 Z1549 96),(R Z6222 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7263 u35 35) u59 59) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3451⟩,⟨⟨Z740,Z5176,Z740,Z740⟩,⟨Z1749,Z6602,Z1749,Z1749⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7422 u19 19) u77 77),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3759⟩⟩,⟨⟨⟨Z159,Z4332,Z159,Z159⟩,⟨(R u21 Z1151 21),Z5624,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2039 48),(R (R Z6962 u19 19) u35 35),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3046 u115 115),(R Z7775 u35 35),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z317,Z4799,Z317,Z317⟩,⟨Z1403,Z6040,Z1403,Z1403⟩,⟨Z2237,(R (R Z7143 u35 35) u59 59),Z2237,Z2237⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z560 u67 67),Z5068,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1581 32),(R Z6294 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),(R (R Z7305 u59 59) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3514⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5225,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u52 Z1834 52),(R Z6739 u35 35),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u118 Z2774 118),(R (R Z7488 u59 59) u77 77),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3859⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4536,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1229 96),Z5746,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,Z7009,Z2084,Z2084⟩,Z3115⟩,⟨⟨(R Z352 u67 67),Z4868,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1445 96),(R Z6104 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R Z7181 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3351⟩,⟨⟨(R Z617 u74 74),Z5106,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1632 32),(R Z6366 u35 35),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2433 112),Z7354,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3616⟩,⟨⟨Z924,Z5264,Z924,Z924⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6797 u35 35),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7536 u35 35),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4664,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u89 Z1299 89),Z5865,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2156,(R Z7068 u77 77),Z2156,Z2156⟩,Z3158⟩,⟨⟨Z404,Z4932,Z404,Z404⟩,⟨(R u89 Z1505 89),(R Z6170 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2313,(R Z7212 u74 74),Z2313,Z2313⟩,Z3412⟩,⟨⟨Z678,Z5141,Z678,Z678⟩,⟨(R u96 Z1653 96),(R (R Z6442 u19 19) u59 59),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),(R Z7395 u59 59),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3672⟩,⟨⟨(R Z1010 u19 19),Z5305,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1937,(R Z6855 u35 35),Z1937,Z1937⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7596 u19 19),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4220,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1101 21),Z5455,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u119 Z2009 119),(R Z6923 u35 35),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2995,(R Z7740 u35 35),Z2995,Z2995⟩⟩,⟨⟨Z296,Z4760,Z296,Z296⟩,⟨(R u89 Z1388 89),(R Z5978 u19 19),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2224,(R Z7104 u19 19),Z2224,Z2224⟩,(R u119 Z3254 119)⟩,⟨⟨Z530,Z5022,Z530,Z530⟩,⟨(R u96 Z1559 96),(R Z6236 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R Z7271 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3456⟩,⟨⟨Z747,Z5185,Z747,Z747⟩,⟨Z1761,(R Z6624 u59 59),Z1761,Z1761⟩,⟨(R u113 Z2557 113),(R (R Z7451 u59 59) u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3763⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4376,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1191,Z5649,Z1191,Z1191⟩,⟨(R u48 Z2050 48),(R (R Z6969 u19 19) u59 59),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3075 u59 59),(R (R Z7794 u35 35) u59 59),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z322,Z4816,Z322,Z322⟩,⟨Z1411,Z6048,Z1411,Z1411⟩,⟨Z2241,(R Z7150 u59 59),Z2241,Z2241⟩,Z3322⟩,⟨⟨Z565,Z5072,Z565,Z565⟩,⟨(R u96 Z1601 96),(R (R Z6314 u35 35) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R Z7311 u35 35),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3524⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5237,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1851,(R (R Z6755 u35 35) u74 74),Z1851,Z1851⟩,⟨(R u118 Z2778 118),(R Z7494 u19 19),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4572,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1238 96),Z5751,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7038 u74 74) u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3132⟩,⟨⟨Z359,Z4900,Z359,Z359⟩,⟨(R u96 Z1452 96),Z6114,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R (R (R Z7189 u19 19) u74 74) u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3375⟩,⟨⟨Z627,Z5116,Z627,Z627⟩,⟨(R u32 Z1640 32),(R Z6410 u19 19),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2437 112),Z7361,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3620⟩,⟨⟨(R Z932 u81 81),Z5269,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1906,(R Z6810 u19 19),Z1906,Z1906⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7544 u59 59),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3882⟩⟩,⟨⟨⟨Z262,Z4692,Z262,Z262⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5871,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2167,(R Z7074 u77 77),Z2167,Z2167⟩,Z3181⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4946,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1521 32),(R Z6180 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,(R (R Z7220 u19 19) u74 74),Z2327,Z2327⟩,Z3424⟩,⟨⟨Z695,Z5146,Z695,Z695⟩,⟨(R u96 Z1657 96),Z6538,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),(R (R Z7402 u35 35) u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3680⟩,⟨⟨Z1021,Z5321,Z1021,Z1021⟩,⟨(R u118 Z1953 118),(R Z6867 u59 59),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2962,(R (R (R Z7603 u19 19) u35 35) u59 59),Z2962,Z2962⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4148,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1037 u116 116),Z5363,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u118 Z1966 118),Z6893,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2972 u50 50),(R Z7611 u19 19),(R Z2972 u50 50),(R Z2972 u50 50)⟩⟩,⟨⟨(R Z270 u2 2),Z4736,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1329 u25 25),(R Z5895 u77 77),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2184 u74 74),(R Z7082 u19 19),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u118 Z3192 118)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4988,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),(R Z6194 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,(R Z7249 u74 74),Z2342,Z2342⟩,Z3437⟩,⟨⟨(R Z723 u74 74),Z5160,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6558,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2484 112),(R Z7410 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4256,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u118 Z1137 118),Z5537,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2018,(R (R Z6937 u35 35) u77 77),Z2018,Z2018⟩,⟨Z3029,Z7753,Z3029,Z3029⟩⟩,⟨⟨Z302,Z4769,Z302,Z302⟩,⟨Z1396,Z6018,Z1396,Z1396⟩,⟨Z2230,Z7130,Z2230,Z2230⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z544,Z5058,Z544,Z544⟩,⟨(R u32 Z1573 32),(R Z6258 u35 35),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R Z7293 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3467⟩,⟨⟨Z769,Z5198,Z769,Z769⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6712 u59 59),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u52 (R u51 Z2638 51) 52),(R (R (R Z7459 u35 35) u59 59) u77 77),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩,Z3831⟩⟩,⟨⟨⟨Z184,Z4436,Z184,Z184⟩,⟨Z1201,Z5712,Z1201,Z1201⟩,⟨(R u112 Z2067 112),(R Z6999 u59 59),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3100 u116 116),(R Z7817 u59 59),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z340,Z4849,Z340,Z340⟩,⟨(R u32 Z1425 32),Z6070,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),Z7171,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3328⟩,⟨⟨Z590,Z5091,Z590,Z590⟩,⟨(R u96 Z1606 96),(R Z6338 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),(R (R Z7323 u19 19) u35 35),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3564⟩,⟨⟨Z894,Z5253,Z894,Z894⟩,⟨(R Z1868 u116 116),(R Z6770 u35 35),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7523,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3871⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4600,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1247 96),Z5813,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2135,(R Z7050 u74 74),Z2135,Z2135⟩,Z3147⟩,⟨⟨Z377,Z4911,Z377,Z377⟩,⟨(R u21 Z1474 21),(R Z6134 u35 35),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2295,(R (R Z7199 u74 74) u77 77),Z2295,Z2295⟩,Z3388⟩,⟨⟨(R Z639 u9 9),Z5127,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1646 96),(R Z6418 u19 19),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R Z7369 u35 35),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3639⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5277,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1923 u117 117),(R Z6839 u35 35),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u113 Z2927 113),(R Z7564 u59 59),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4168,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5379,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u118 Z1970 118),(R Z6907 u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2984,(R (R Z7630 u19 19) u59 59),Z2984,Z2984⟩⟩,⟨⟨Z283,Z4744,Z283,Z283⟩,⟨(R u89 Z1340 89),Z5954,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2188 u74 74),Z7088,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3211⟩,⟨⟨Z517,Z5007,Z517,Z517⟩,⟨(R u96 Z1546 96),(R Z6205 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2346 u77 77),(R (R Z7257 u35 35) u74 74),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3446⟩,⟨⟨Z737,Z5172,Z737,Z737⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6590 u35 35),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2509 113),(R (R Z7416 u19 19) u77 77),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3715⟩⟩,⟨⟨⟨Z149,Z4280,Z149,Z149⟩,⟨(R u118 Z1141 118),Z5603,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u119 Z2022 119),(R Z6950 u35 35),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3038,(R Z7769 u35 35),Z3038,Z3038⟩⟩,⟨⟨Z309,Z4779,Z309,Z309⟩,⟨(R u89 Z1400 89),(R Z6034 u74 74),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2234,(R Z7137 u35 35),Z2234,Z2234⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z554,Z5064,Z554,Z554⟩,⟨(R u32 Z1577 32),Z6284,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),(R Z7299 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3495⟩,⟨⟨(R Z774 u77 77),Z5213,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1831,Z6724,Z1831,Z1831⟩,⟨(R u118 Z2771 118),(R Z7471 u77 77),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3848⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4468,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1215 32),Z5743,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),(R Z7006 u35 35),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3105⟩,⟨⟨(R Z348 u67 67),Z4862,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),(R Z6094 u59 59),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),(R (R Z7175 u19 19) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3337⟩,⟨⟨(R Z612 u74 74),Z5100,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1627 32),(R Z6348 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),(R (R Z7330 u19 19) u59 59),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3613⟩,⟨⟨Z920,Z5261,Z920,Z920⟩,⟨Z1873,(R Z6786 u77 77),Z1873,Z1873⟩,⟨(R u119 Z2822 119),Z7530,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1287 89),Z5849,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2146,Z7058,Z2146,Z2146⟩,(R Z3155 u117 117)⟩,⟨⟨Z392,Z4921,Z392,Z392⟩,⟨(R u21 Z1486 21),Z6160,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2310,(R Z7205 u74 74),Z2310,Z2310⟩,Z3395⟩,⟨⟨Z671,Z5138,Z671,Z671⟩,⟨(R u96 Z1650 96),(R Z6423 u19 19),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),Z7380,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3666⟩,⟨⟨Z1001,Z5298,Z1001,Z1001⟩,⟨Z1929,(R Z6849 u35 35),Z1929,Z1929⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7590 u19 19),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4204,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5411,Z1095,Z1095⟩,⟨(R (R Z2002 u35 35) u55 55),(R (R Z6915 u59 59) u74 74),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2991,(R Z7734 u35 35),Z2991,Z2991⟩⟩,⟨⟨Z292,Z4755,Z292,Z292⟩,⟨(R Z1359 u74 74),Z5966,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2217,(R (R Z7098 u19 19) u35 35),Z2217,Z2217⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z521,Z5017,Z521,Z521⟩,⟨(R u96 Z1556 96),(R Z6224 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R (R Z7264 u35 35) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3452⟩,⟨⟨Z741,Z5178,Z741,Z741⟩,⟨Z1750,Z6604,Z1750,Z1750⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7444 u35 35) u77 77),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3760⟩⟩,⟨⟨⟨Z160,Z4336,Z160,Z160⟩,⟨(R (R Z1173 u19 19) u55 55),Z5635,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R u48 Z2041 48),(R Z6963 u19 19),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3047 u115 115),(R Z7779 u35 35),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z318,Z4804,Z318,Z318⟩,⟨Z1404,(R Z6042 u77 77),Z1404,Z1404⟩,⟨Z2238,(R Z7144 u35 35),Z2238,Z2238⟩,Z3317⟩,⟨⟨(R Z562 u67 67),Z5069,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1582 32),(R (R Z6298 u19 19) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),(R Z7306 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3517⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5228,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1845,(R Z6746 u59 59),Z1845,Z1845⟩,⟨(R u118 Z2775 118),(R Z7491 u19 19),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3860⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4560,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1232 96),Z5748,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7019,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3121⟩,⟨⟨Z353,Z4875,Z353,Z353⟩,⟨(R u96 Z1446 96),Z6106,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R Z7185 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3352⟩,⟨⟨Z620,Z5107,Z620,Z620⟩,⟨(R u32 Z1633 32),Z6370,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),Z7355,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3617⟩,⟨⟨Z926,Z5265,Z926,Z926⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6804 u59 59),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7537 u35 35) u59 59),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3879⟩⟩,⟨⟨⟨Z247,Z4668,Z247,Z247⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5866,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2159,(R (R Z7069 u19 19) u77 77),Z2159,Z2159⟩,Z3164⟩,⟨⟨Z405,Z4939,Z405,Z405⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z6174 u74 74) u77 77),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2314,(R (R Z7217 u19 19) u74 74),Z2314,Z2314⟩,Z3417⟩,⟨⟨Z679,Z5143,Z679,Z679⟩,⟨(R u96 Z1654 96),(R Z6446 u19 19),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z7396,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3675⟩,⟨⟨Z1016,Z5306,Z1016,Z1016⟩,⟨Z1942,Z6856,Z1942,Z1942⟩,⟨Z2946,(R (R Z7597 u19 19) u35 35),Z2946,Z2946⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4228,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z5459,Z1107,Z1107⟩,⟨Z2010,Z6925,Z2010,Z2010⟩,⟨Z2996,Z7741,Z2996,Z2996⟩⟩,⟨⟨Z297,Z4761,Z297,Z297⟩,⟨(R u89 Z1389 89),Z5990,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2226,(R (R Z7105 u19 19) u59 59),Z2226,Z2226⟩,(R u119 Z3255 119)⟩,⟨⟨Z531,Z5037,Z531,Z531⟩,⟨(R u96 Z1560 96),Z6238,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R Z7275 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3460⟩,⟨⟨Z748,Z5186,Z748,Z748⟩,⟨Z1762,Z6626,Z1762,Z1762⟩,⟨(R u113 Z2558 113),(R Z7452 u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3764⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4396,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u119 Z1192 119),Z5658,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2058 112),(R Z6970 u19 19),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3081,(R (R Z7796 u35 35) u59 59),Z3081,Z3081⟩⟩,⟨⟨Z323,Z4817,Z323,Z323⟩,⟨Z1413,(R Z6050 u19 19),Z1413,Z1413⟩,⟨Z2242,Z7155,Z2242,Z2242⟩,Z3323⟩,⟨⟨Z567,Z5075,Z567,Z567⟩,⟨(R u96 Z1602 96),(R (R Z6316 u35 35) u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),Z7312,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3525⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5240,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1853,(R Z6761 u74 74),Z1853,Z1853⟩,⟨(R u118 Z2779 118),(R Z7498 u19 19),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3866⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4576,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1241 96),Z5760,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R (R Z7040 u19 19) u74 74),Z2110,Z2110⟩,Z3134⟩,⟨⟨Z365,Z4904,Z365,Z365⟩,⟨(R u96 Z1456 96),(R Z6118 u19 19),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R (R Z7192 u74 74) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3378⟩,⟨⟨Z628,Z5120,Z628,Z628⟩,⟨(R u32 Z1642 32),(R (R Z6413 u19 19) u35 35),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R Z7362 u35 35),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3632⟩,⟨⟨(R Z933 u81 81),Z5270,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1912,(R Z6811 u19 19),Z1912,Z1912⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7545,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩,Z3884⟩⟩,⟨⟨⟨Z263,Z4708,Z263,Z263⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5872,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2170,(R Z7075 u77 77),Z2170,Z2170⟩,(R Z3182 u54 54)⟩,⟨⟨Z471,Z4951,Z471,Z471⟩,⟨(R u32 Z1522 32),(R (R Z6182 u19 19) u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2329,(R (R Z7224 u19 19) u74 74),Z2329,Z2329⟩,Z3427⟩,⟨⟨Z697,Z5147,Z697,Z697⟩,⟨(R u96 Z1658 96),Z6540,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),(R Z7403 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3684⟩,⟨⟨Z1023,Z5342,Z1023,Z1023⟩,⟨(R u118 Z1956 118),(R Z6884 u74 74),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2965,(R (R Z7604 u19 19) u35 35),Z2965,Z2965⟩,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u116 116),Z5368,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u118 Z1967 118),Z6894,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2973,(R Z7615 u19 19),Z2973,Z2973⟩⟩,⟨⟨(R Z272 u2 2),Z4741,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R Z1330 u25 25),Z5915,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2185 u74 74),Z7085,(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u118 Z3193 118)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4989,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),(R (R Z6198 u35 35) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u77 77),(R Z7250 u74 74),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3439⟩,⟨⟨Z724,Z5163,Z724,Z724⟩,⟨Z1712,Z6566,Z1712,Z1712⟩,⟨(R u112 Z2485 112),(R (R Z7413 u19 19) u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3706⟩⟩,⟨⟨⟨Z141,Z4264,Z141,Z141⟩,⟨Z1138,Z5543,Z1138,Z1138⟩,⟨(R u119 Z2019 119),(R Z6939 u77 77),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3031,(R Z7766 u59 59),Z3031,Z3031⟩⟩,⟨⟨Z305,Z4773,Z305,Z305⟩,⟨(R u89 Z1397 89),Z6020,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2231,Z7134,Z2231,Z2231⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z545,Z5060,Z545,Z545⟩,⟨(R u32 Z1574 32),Z6262,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R (R Z7294 u19 19) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3488⟩,⟨⟨(R Z771 u77 77),Z5202,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6714 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u52 Z2645 52),(R (R Z7460 u35 35) u77 77),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3832⟩⟩,⟨⟨⟨Z185,Z4444,Z185,Z185⟩,⟨(R u32 Z1203 32),Z5720,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2070 112),Z7000,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3101,(R Z7832 u59 59),Z3101,Z3101⟩⟩,⟨⟨Z342,Z4854,Z342,Z342⟩,⟨(R u32 Z1426 32),Z6074,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),(R Z7172 u59 59),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3331⟩,⟨⟨Z591,Z5093,Z591,Z591⟩,⟨(R u96 Z1607 96),(R Z6340 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),(R Z7324 u19 19),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3572⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5258,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1869 u116 116),(R Z6777 u59 59),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7524,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3872⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4604,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u89 Z1281 89),Z5815,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2136,(R (R Z7051 u59 59) u74 74),Z2136,Z2136⟩,(R Z3152 u117 117)⟩,⟨⟨Z378,Z4912,Z378,Z378⟩,⟨Z1476,Z6138,Z1476,Z1476⟩,⟨Z2304,(R (R (R Z7200 u59 59) u74 74) u77 77),Z2304,Z2304⟩,Z3392⟩,⟨⟨(R Z640 u9 9),Z5128,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1647 96),(R Z6420 u19 19),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),Z7374,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3641⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5280,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1924,Z6845,Z1924,Z1924⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7566 u59 59),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5381,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1972,(R (R Z6908 u35 35) u74 74),Z1972,Z1972⟩,⟨Z2985,(R Z7631 u19 19),Z2985,Z2985⟩⟩,⟨⟨Z286,Z4746,Z286,Z286⟩,⟨(R u89 Z1342 89),Z5956,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2189,Z7092,Z2189,Z2189⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨Z518,Z5014,Z518,Z518⟩,⟨(R u96 Z1547 96),(R Z6206 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2347 u77 77),(R (R Z7258 u35 35) u74 74),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3447⟩,⟨⟨Z738,Z5173,Z738,Z738⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6594 u35 35) u59 59),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2518 113),(R (R Z7420 u19 19) u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3756⟩⟩,⟨⟨⟨Z150,Z4288,Z150,Z150⟩,⟨(R Z1142 u85 85),Z5610,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2025,(R Z6957 u59 59),Z2025,Z2025⟩,⟨Z3041,(R Z7773 u35 35),Z3041,Z3041⟩⟩,⟨⟨Z310,Z4789,Z310,Z310⟩,⟨(R u89 Z1401 89),(R Z6036 u74 74),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2235,(R Z7138 u35 35),Z2235,Z2235⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z557,Z5065,Z557,Z557⟩,⟨(R u32 Z1578 32),(R Z6286 u59 59),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R Z7300 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3496⟩,⟨⟨Z775,Z5217,Z775,Z775⟩,⟨(R u52 Z1832 52),(R Z6735 u19 19),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u118 Z2772 118),(R (R Z7472 u59 59) u77 77),(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3849⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4488,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1218 32),Z5744,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),(R (R Z7007 u35 35) u59 59),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3108⟩,⟨⟨(R Z349 u67 67),Z4863,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z6098,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),(R (R Z7179 u35 35) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3339⟩,⟨⟨(R Z614 u74 74),Z5104,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1628 32),(R Z6350 u19 19),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R Z7331 u19 19),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3614⟩,⟨⟨Z921,Z5262,Z921,Z921⟩,⟨(R Z1893 u33 33),(R (R Z6791 u59 59) u77 77),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u119 Z2823 119),(R Z7531 u35 35),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4652,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1290 89),Z5859,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2151,(R Z7059 u35 35),Z2151,Z2151⟩,(R Z3156 u117 117)⟩,⟨⟨Z401,Z4926,Z401,Z401⟩,⟨(R Z1489 u25 25),(R Z6162 u59 59),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2311,(R (R Z7206 u35 35) u74 74),Z2311,Z2311⟩,Z3397⟩,⟨⟨Z676,Z5139,Z676,Z676⟩,⟨(R u96 Z1651 96),(R Z6438 u19 19),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),(R Z7381 u59 59),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3668⟩,⟨⟨(R u52 Z1002 52),Z5303,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1931,(R Z6853 u35 35),Z1931,Z1931⟩,⟨(R u113 Z2936 113),(R Z7594 u19 19),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4212,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1098 21),Z5414,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u119 Z2006 119),(R Z6917 u77 77),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2993,(R Z7738 u35 35),Z2993,Z2993⟩⟩,⟨⟨Z294,Z4757,Z294,Z294⟩,⟨Z1360,(R Z5970 u77 77),Z1360,Z1360⟩,⟨Z2218,(R Z7099 u19 19),Z2218,Z2218⟩,(R u119 Z3248 119)⟩,⟨⟨Z522,Z5019,Z522,Z522⟩,⟨(R u96 Z1557 96),(R Z6230 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R Z7265 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3454⟩,⟨⟨Z742,Z5183,Z742,Z742⟩,⟨Z1759,Z6618,Z1759,Z1759⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7445 u77 77),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3761⟩⟩,⟨⟨⟨Z161,Z4344,Z161,Z161⟩,⟨(R u119 Z1181 119),Z5636,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2045 48),(R Z6964 u19 19),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3049 u115 115),(R (R Z7780 u35 35) u59 59),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z320,Z4805,Z320,Z320⟩,⟨Z1405,(R Z6044 u77 77),Z1405,Z1405⟩,⟨Z2239,Z7145,Z2239,Z2239⟩,Z3319⟩,⟨⟨(R Z563 u67 67),Z5070,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1599 96),(R (R Z6300 u19 19) u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2390 112),(R Z7307 u19 19),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3521⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5230,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1846,(R Z6750 u74 74),Z1846,Z1846⟩,⟨(R u118 Z2776 118),(R (R Z7492 u19 19) u35 35),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3861⟩⟩,⟨⟨⟨Z194,Z4564,Z194,Z194⟩,⟨(R u96 Z1235 96),Z5749,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7020 u59 59),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z354,Z4876,Z354,Z354⟩,⟨(R u96 Z1450 96),(R Z6110 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R (R Z7186 u59 59) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3359⟩,⟨⟨Z621,Z5108,Z621,Z621⟩,⟨(R u32 Z1636 32),Z6374,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2435 112),Z7359,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3618⟩,⟨⟨(R Z930 u81 81),Z5266,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1899,(R Z6808 u19 19),Z1899,Z1899⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7539,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3880⟩⟩,⟨⟨⟨Z255,Z4672,Z255,Z255⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5867,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2162,(R Z7072 u77 77),Z2162,Z2162⟩,(R Z3179 u54 54)⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4940,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1519,(R (R Z6176 u74 74) u77 77),Z1519,Z1519⟩,⟨Z2315,(R (R (R Z7218 u19 19) u35 35) u74 74),Z2315,Z2315⟩,Z3418⟩,⟨⟨Z680,Z5144,Z680,Z680⟩,⟨(R u96 Z1655 96),(R Z6448 u19 19),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),(R Z7397 u59 59),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3677⟩,⟨⟨Z1017,Z5309,Z1017,Z1017⟩,⟨(R Z1948 u54 54),(R Z6861 u59 59),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2958,(R (R Z7598 u19 19) u35 35),Z2958,Z2958⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4232,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1121 u54 54),Z5505,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2014,(R Z6930 u59 59),Z2014,Z2014⟩,⟨Z2997,(R Z7746 u59 59),Z2997,Z2997⟩⟩,⟨⟨Z298,Z4762,Z298,Z298⟩,⟨(R u89 Z1390 89),(R Z5994 u35 35),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2227,(R Z7106 u19 19),Z2227,Z2227⟩,Z3256⟩,⟨⟨(R Z533 u9 9),Z5039,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1561 96),(R Z6242 u19 19),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R (R Z7276 u59 59) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3462⟩,⟨⟨Z749,Z5189,Z749,Z749⟩,⟨Z1763,Z6641,Z1763,Z1763⟩,⟨(R u52 (R u51 Z2633 51) 52),(R (R Z7453 u35 35) u77 77),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩,Z3823⟩⟩,⟨⟨⟨Z179,Z4400,Z179,Z179⟩,⟨(R u119 Z1193 119),Z5666,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2061 112),(R Z6992 u35 35),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3082,Z7800,Z3082,Z3082⟩⟩,⟨⟨Z326,Z4828,Z326,Z326⟩,⟨(R u32 Z1414 32),Z6062,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),(R Z7156 u59 59),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3325⟩,⟨⟨Z569,Z5077,Z569,Z569⟩,⟨(R u96 Z1603 96),(R Z6318 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),Z7313,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3531⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5242,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1865 u116 116),(R (R Z6762 u59 59) u74 74),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u118 Z2780 118),(R (R Z7499 u19 19) u59 59),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4584,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1242 96),Z5785,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2130,(R (R Z7044 u35 35) u74 74),Z2130,Z2130⟩,Z3135⟩,⟨⟨Z366,Z4906,Z366,Z366⟩,⟨(R u96 Z1457 96),(R Z6120 u19 19),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z7193 u35 35) u74 74) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3380⟩,⟨⟨Z632,Z5122,Z632,Z632⟩,⟨(R u96 Z1643 96),(R (R Z6414 u19 19) u35 35),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R Z7363 u35 35),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3633⟩,⟨⟨(R Z934 u81 81),Z5271,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1918 u117 117),(R Z6815 u19 19),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7549,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩,Z3886⟩⟩,⟨⟨⟨Z267,Z4720,Z267,Z267⟩,⟨Z1307,Z5879,Z1307,Z1307⟩,⟨Z2176,(R Z7079 u77 77),Z2176,Z2176⟩,(R Z3184 u54 54)⟩,⟨⟨Z472,Z4957,Z472,Z472⟩,⟨(R u32 Z1523 32),(R (R Z6183 u19 19) u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,(R (R (R Z7225 u19 19) u59 59) u74 74),Z2333,Z2333⟩,Z3432⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5150,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6541,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2481 112),(R Z7404 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3697⟩,⟨⟨Z1027,Z5345,Z1027,Z1027⟩,⟨Z1957,(R Z6886 u77 77),Z1957,Z1957⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7605 u19 19),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27986 ok27986)
