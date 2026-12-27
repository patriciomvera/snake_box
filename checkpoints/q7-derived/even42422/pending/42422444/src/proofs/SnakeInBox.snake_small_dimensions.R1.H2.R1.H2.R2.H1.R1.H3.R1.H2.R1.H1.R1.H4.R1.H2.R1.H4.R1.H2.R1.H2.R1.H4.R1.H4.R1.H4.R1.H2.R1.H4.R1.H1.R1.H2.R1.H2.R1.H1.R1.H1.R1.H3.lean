import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s19105 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 9372081016405773746266) (lf 2113540) (lf 2113540)) (node (lf 97318390243469) (lf 134153975529546) (lf 97318390243469) (lf 97318390243469)) (lf 8120901657) (lf 3309867)) (node (node (lf 6346382602072256233604) (lf 1157536165243994138) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12819292327) (lf 106390194915959185433296928) (lf 3416479)) (node (node (lf 118209782161559) (lf 108860778528776) (lf 118209782161559) (lf 118209782161559)) (lf 96718788214909369626001440) (lf 1974511) (lf 9371864807339775852568)) (node (node (lf 122606218076311) (lf 909809593067323414) (lf 122606218076311) (lf 122606218076311)) (lf 113813078204559) (lf 17114718399) (lf 9298140892434703007788))) (node (node (node (lf 11074084997) (lf 725157614727577612) (lf 11074084997) (lf 11074084997)) (lf 131403384938639) (lf 138003407855819) (lf 3195211)) (node (node (lf 113811198828687) (lf 1157555957258895398) (lf 113811198828687) (lf 113811198828687)) (lf 1531963) (lf 1925315) (lf 1144021519950659638)) (node (node (lf 1269787) (lf 111060070252556) (lf 1269787) (lf 1269787)) (lf 1630403) (lf 138555110105300) (lf 9297933718055750565916)) (node (node (lf 3020234789) (lf 115459056353306) (lf 3020234789) (lf 3020234789)) (lf 7583965201) (lf 3293443) (lf 9298140893534214635566))) (node (node (node (lf 900803498022609028) (lf 747686058359308302) (lf 900803498022609028) (lf 900803498022609028)) (lf 11879702697) (lf 8389369885) (lf 3375457)) (node (node (lf 97316511015049) (lf 17248600134) (lf 97316511015049) (lf 97316511015049)) (lf 8389107771) (lf 16040943819) (lf 9150287701274697891856)) (node (node (lf 120407194820747) (lf 91268994875406) (lf 120407194820747) (lf 120407194820747)) (lf 972891882211819656) (lf 2040025) (lf 9298140883638609985564)) (node (node (lf 161631833538599) (lf 134151425392676) (lf 161631833538599) (lf 161631833538599)) (lf 981901281160872082) (lf 3293455) (lf 9371927874227233570870))) (node (node (node (lf 9887652997286160605188) (lf 108862456250388) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12416622757) (lf 6376054815) (lf 3457393)) (node (node (lf 46731190509573) (lf 1157555959674814538) (lf 46731190509573) (lf 46731190509573)) (lf 8523341883) (lf 69826438094895) (lf 9371900831738748370960)) (node (node (lf 85837127663781805736230924) (lf 11006148628) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 44535388921869) (lf 1135045110511911098) (lf 8043708244528061857822)) (node (node (lf 101716168319113) (lf 14093533226) (lf 101716168319113) (lf 101716168319113)) (lf 48934106587159) (lf 3375389) (lf 9372081006510169096264)))) (node (node (node (node (lf 1204363) (lf 1319041) (lf 1204363) (lf 1204363)) (node (lf 12684992677) (lf 137453047332946) (lf 12684992677) (lf 12684992677)) (lf 14564368585) (lf 3391797)) (node (node (lf 7527046286980775231620) (lf 11007172644) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 3825541145) (lf 2105567) (lf 3359103)) (node (node (lf 963870386017198226) (lf 134149546344456) (lf 963870386017198226) (lf 963870386017198226)) (lf 1564833) (lf 1974449) (lf 6346391615862070296604)) (node (node (lf 8191210140627843104918) (lf 111060741341206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 131406606491791) (lf 1056893) (lf 9371756733043346669614))) (node (node (node (lf 40134925950981) (lf 747686058225090572) (lf 40134925950981) (lf 40134925950981)) (lf 1071953480082833550) (lf 9224371956933029675210) (lf 3342667)) (node (node (lf 927837191354318991) (lf 1056810) (lf 927837191354318991) (lf 927837191354318991)) (lf 67623924883483) (lf 16712081609) (lf 981901280086278228)) (node (node (lf 50031738740763) (lf 137448349712396) (lf 50031738740763) (lf 50031738740763)) (lf 179225630408775) (lf 17114800311) (lf 9371765730346996776988)) (node (node (lf 99517413531813) (lf 91270471270436) (lf 99517413531813) (lf 99517413531813)) (lf 14027432137) (lf 3416479) (lf 9372026949020989390894))) (node (node (node (lf 10403029131) (lf 10805690382) (lf 10403029131) (lf 10403029131)) (lf 11879653521) (lf 14832853149) (lf 3490145)) (node (node (lf 7674638256168252850312) (lf 17248927854) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8389107757) (lf 16980517037) (lf 7526983229984559317008)) (node (node (lf 8043618172539944263826) (lf 108861181181966) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 181424653697099) (lf 69827377979483) (lf 6862963501421172195358)) (node (node (lf 12215238823) (lf 11140415526) (lf 12215238823) (lf 12215238823)) (lf 51132995624981) (lf 3490065) (lf 8043681238323460374586))) (node (node (node (lf 95117487743115) (lf 88520752709654) (lf 95117487743115) (lf 95117487743115)) (lf 16443154597) (lf 17114587355) (lf 3408249)) (node (node (lf 10182981059645284720644) (lf 7453115184498247565320) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 12819325111) (lf 132507191861423) (lf 5829873772398985314328)) (node (node (lf 8117414157133615939724) (lf 13288128532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 13758980237) (lf 14020102025499227619388) (lf 9298140884738121613342)) (node (node (lf 6789194545579406164104) (lf 1098987168514752554) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14564384919) (lf 3408159) (lf 9372062994310682837068)))) (node (node (node (node (lf 1089541) (lf 141296371138568) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 8781560015069509140550) (lf 1433647) (lf 1433647)) (lf 1794139) (lf 3473729)) (node (node (lf 43432789811215) (lf 1157562554194542628) (lf 43432789811215) (lf 43432789811215)) (lf 12416639145) (lf 2105565) (lf 878288799225069596)) (node (node (lf 84628054252200188107210772) (lf 891789696731086860) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 2105533) (lf 68727597867061) (lf 7600770212876601507868)) (node (node (lf 270365) (lf 137449020801046) (lf 270365) (lf 270365)) (lf 8781650092566125297806) (lf 2105597) (lf 9297996778346138517550))) (node (node (node (lf 9740205152083657170948) (lf 1071945231396356108) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 3288719377) (lf 9224362949183415074970) (lf 3162451)) (node (node (lf 26939175854093) (lf 115459526115370) (lf 26939175854093) (lf 26939175854093)) (lf 12819325083) (lf 16644964520) (lf 5756068777307456864272)) (node (node (lf 1270064576834289691) (lf 8781596011980690964492) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 113263121064130) (lf 17047683254) (lf 9150422815860589019164)) (node (node (lf 98967590600869) (lf 11006197796) (lf 98967590600869) (lf 98967590600869)) (lf 50033618231379) (lf 3547567) (lf 8043618184630142189620))) (node (node (node (lf 13624369291) (lf 1071945231530573838) (lf 13624369291) (lf 13624369291)) (lf 12282405011) (lf 16980353229) (lf 3539301)) (node (node (lf 14161207443) (lf 17248977012) (lf 14161207443) (lf 14161207443)) (lf 12685107357) (lf 138554573144236) (lf 7600842263873569800208)) (node (node (lf 1286173) (lf 134149948997646) (lf 1286173) (lf 1286173)) (lf 113813212455051) (lf 1702429936701104218) (lf 8043564129339985739806)) (node (node (lf 10920724719606218129416) (lf 115459861659686) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 134705007206611) (lf 3277079) (lf 8855419042361449857082))) (node (node (node (lf 112709673787525) (lf 1157555956185153558) (lf 112709673787525) (lf 112709673787525)) (lf 12416639127) (lf 14967038111) (lf 3506553)) (node (node (lf 47830836387863) (lf 909801896485748744) (lf 47830836387863) (lf 47830836387863)) (lf 12819292335) (lf 1144046262788374734) (lf 8043483061248158040088)) (node (node (lf 34636696870935) (lf 16375513108) (lf 34636696870935) (lf 34636696870935)) (lf 1695823) (lf 16980599005) (lf 7600842277067709333544)) (node (node (lf 163831125213227) (lf 1098993765584617514) (lf 163831125213227) (lf 163831125213227)) (lf 14430134423) (lf 3260711) (lf 9372062995410194464846)))) (node (node (node (node (lf 1409392645) (lf 17248092168) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810447) (lf 9224444009022999085138) (lf 61026049810447) (lf 61026049810447)) (lf 50033349713947) (lf 3211591)) (node (node (lf 1216014783430656015) (lf 17248337958) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 16711622837) (lf 1777825) (lf 981891931754414110)) (node (node (lf 828750302635278472) (lf 90169349013516) (lf 828750302635278472) (lf 828750302635278472)) (lf 1450145) (lf 68727329169461) (lf 9297870667660967264284)) (node (node (lf 1319069) (lf 8781397861293667696666) (lf 1319069) (lf 1319069)) (lf 7583965263) (lf 3195139) (lf 9150512897748741242926))) (node (node (node (lf 110511187435657) (lf 88520215658510) (lf 110511187435657) (lf 110511187435657)) (lf 3288670225) (lf 6241869853) (lf 3293523)) (node (node (lf 82209907429036952849072136) (lf 137449758998570) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1126004373065261210) (lf 1958123) (lf 6862891436130552741904)) (node (node (lf 120407060603027) (lf 6051225688587089690638) (lf 120407060603027) (lf 120407060603027)) (lf 1477229061658452038) (lf 13872528070710125068344) (lf 9371864809538799108124)) (node (node (lf 1368103) (lf 108862657576996) (lf 1368103) (lf 1368103)) (lf 185823505596499) (lf 3178765) (lf 8043618185729653817398))) (node (node (node (lf 42333143965709) (lf 141297579147284) (lf 42333143965709) (lf 42333143965709)) (lf 12483723410) (lf 8523604059) (lf 3309935)) (node (node (lf 15944596496389) (lf 1157536168196784198) (lf 15944596496389) (lf 15944596496389)) (lf 16980091061) (lf 1957999) (lf 9371765723749927010320)) (node (node (lf 51129237069837) (lf 9003083042754686468110) (lf 51129237069837) (lf 51129237069837)) (lf 8634004080183119200394) (lf 1144052860663447770) (lf 9150422816960100646942)) (node (node (lf 12416524455) (lf 8781559997477323096102) (lf 12416524455) (lf 12416524455)) (lf 134154915848402) (lf 3244315) (lf 9298239979323086733370))) (node (node (node (lf 95118293049477) (lf 10335035418) (lf 95118293049477) (lf 95118293049477)) (lf 1564855) (lf 778329) (lf 3277179)) (node (node (lf 100615582834835) (lf 84671522357256) (lf 100615582834835) (lf 100615582834835)) (lf 17114325167) (lf 1144045712696787118) (lf 7527046284777389129752)) (node (node (lf 86441664369572614550798358) (lf 84672461881366) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 43435743043599) (lf 2089087) (lf 9372080988917983051816)) (node (node (lf 24741897609229) (lf 134153707094086) (lf 24741897609229) (lf 24741897609229)) (lf 5973401685) (lf 3162411) (lf 9372026971011221946454))))) (node (node (node (node (node (lf 1138821) (lf 9372063014101892137072) (lf 1138821) (lf 1138821)) (node (lf 11879686309) (lf 137452510462026) (lf 11879686309) (lf 11879686309)) (lf 14564384981) (lf 3326251)) (node (node (lf 7526974222789667537028) (lf 1157559254988521498) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12282290327) (lf 1827037) (lf 3441021)) (node (node (lf 118209782210711) (lf 111059801817096) (lf 118209782210711) (lf 118209782210711)) (lf 1564861) (lf 16175194289) (lf 8043735262827291246616)) (node (node (lf 105014032031887) (lf 945838390623158294) (lf 105014032031887) (lf 105014032031887)) (lf 131405532717199) (lf 9445881521099197104318) (lf 9371927868729675431980))) (node (node (node (lf 11074117765) (lf 141296639574028) (lf 11074117765) (lf 11074117765)) (lf 131404458745999) (lf 120410684874907) (lf 3244363)) (node (node (lf 783713206245908618) (lf 1157559255793827878) (lf 783713206245908618) (lf 783713206245908618)) (lf 33539064422427) (lf 1917122) (lf 954870335869190202)) (node (node (lf 32437673631771) (lf 115458116829196) (lf 32437673631771) (lf 32437673631771)) (lf 1663171) (lf 138555110105268) (lf 9371720694350722990108)) (node (node (lf 2751766533) (lf 130852219371546) (lf 2751766533) (lf 2751766533)) (lf 14027448525) (lf 3318163) (lf 9371927869829187059758))) (node (node (node (lf 900812294115631236) (lf 1157516373229092878) (lf 900812294115631236) (lf 900812294115631236)) (lf 16174686383) (lf 14832853205) (lf 3408225)) (node (node (lf 114908697059465) (lf 13557309514) (lf 114908697059465) (lf 114908697059465)) (lf 4094074909) (lf 16846250187) (lf 9371648630159615164432)) (node (node (lf 120409073868939) (lf 9529802766) (lf 120409073868939) (lf 120409073868939)) (lf 1663051) (lf 2039993) (lf 9371927859933582409756)) (node (node (lf 100617059377319) (lf 137449960325156) (lf 100617059377319) (lf 100617059377319)) (lf 981902380672499858) (lf 3375377) (lf 9372026953419035902006))) (node (node (node (lf 9887797112474236461060) (lf 111061479538708) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16443187381) (lf 8523603999) (lf 3482023)) (node (node (lf 46732801187861) (lf 1157559258209747018) (lf 46732801187861) (lf 46732801187861)) (lf 4228309039) (lf 1648379043718479918) (lf 9372026932528314974224)) (node (node (lf 103914386186381) (lf 11140382740) (lf 103914386186381) (lf 103914386186381)) (lf 51132458688525) (lf 1144052309766652090) (lf 8043735266125826129950)) (node (node (lf 12416524453) (lf 15972810794) (lf 12416524453) (lf 12416524453)) (lf 47834326425623) (lf 3391773) (lf 9371873843126332932172)))) (node (node (node (node (lf 1597579) (lf 725156514947497992) (lf 1597579) (lf 1597579)) (node (lf 11611185293) (lf 134156391448686) (lf 11611185293) (lf 11611185293)) (lf 14564368537) (lf 3350935)) (node (node (lf 7527046286980976582788) (lf 17248321572) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 8120639529) (lf 1826977) (lf 3383707)) (node (node (lf 963870386419851410) (lf 137448081276936) (lf 963870386419851410) (lf 963870386419851410)) (lf 2105535) (lf 2007157) (lf 6420178592157042720796)) (node (node (lf 8191210140627843104910) (lf 115458787917846) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8781650092566125297862) (lf 1056889) (lf 9371765740242601426990))) (node (node (node (lf 22541666230281) (lf 88520081621004) (lf 22541666230281) (lf 22541666230281)) (lf 1071961176731410574) (lf 8191345281055680184474) (lf 3391821)) (node (node (lf 927837191354310794) (lf 2105386) (lf 927837191354310794) (lf 927837191354310794)) (lf 12685107355) (lf 16712081577) (lf 1080983770423492698)) (node (node (lf 1270046982769180699) (lf 7748542315054057996300) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 179226167279687) (lf 16711868599) (lf 7527109337371195686940)) (node (node (lf 95119098552453) (lf 7305658340891777351716) (lf 95119098552453) (lf 95119098552453)) (lf 16174948557) (lf 3449251) (lf 9372062977818008420398))) (node (node (node (lf 13624254603) (lf 891801246435426318) (lf 13624254603) (lf 13624254603)) (lf 16174686377) (lf 14832804045) (lf 3514795)) (node (node (lf 7674638256168252833928) (lf 16375513121) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389107741) (lf 16174915757) (lf 8043492064049366286352)) (node (node (lf 8043618172539944263818) (lf 111060204470286) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 181425459003467) (lf 69827377979451) (lf 7527046288075924013086)) (node (node (lf 1384489) (lf 891803990382428198) (lf 1384489) (lf 1384489)) (lf 64327135158293) (lf 3178773) (lf 8043699252721969889338))) (node (node (node (lf 112709673787531) (lf 141297310842902) (lf 112709673787531) (lf 112709673787531)) (lf 134702859460773) (lf 14967070879) (lf 3424633)) (node (node (lf 10182981059645553156100) (lf 78074452492296) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 12819325103) (lf 140203773485263) (lf 6346382606463792283672)) (node (node (lf 990895282853224588) (lf 13556596756) (lf 990895282853224588) (lf 990895282853224588)) (lf 14027432077) (lf 114852675792889672658288700) (lf 9371927861033094037534)) (node (node (lf 32438747504683) (lf 1071967769371164714) (lf 32438747504683) (lf 32438747504683)) (lf 14967038163) (lf 3178789) (lf 9372081008709192351820)))) (node (node (node (node (lf 872488965) (lf 725162012505718792) (lf 872488965) (lf 872488965)) (node (lf 34637770743847) (lf 9003083073541012045894) (lf 34637770743847) (lf 34637770743847)) (lf 67626206978075) (lf 3506497)) (node (node (lf 43433863553039) (lf 91270269976614) (lf 43433863553039) (lf 43433863553039)) (lf 12416639129) (lf 1810593) (lf 927848736091652124)) (node (node (lf 84628054252200188107194376) (lf 909804095509004300) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1515697) (lf 66528305913909) (lf 8043492070646436053020)) (node (node (lf 270361) (lf 738675004102967322) (lf 270361) (lf 270361)) (lf 8781650092566125265038) (lf 2105593) (lf 9371783754641110941742))) (node (node (node (lf 92919001325701) (lf 1157559254048997388) (lf 92919001325701) (lf 92919001325701)) (lf 7583703087) (lf 9224371956382669815962) (lf 3195219)) (node (node (lf 26939175854089) (lf 130852689133610) (lf 26939175854089) (lf 26939175854089)) (lf 16845889723) (lf 16107765928) (lf 7526956208386795044880)) (node (node (lf 87421711769747) (lf 738668406630416398) (lf 87421711769747) (lf 87421711769747)) (lf 117661167575234) (lf 16644751542) (lf 9297996768450533867548)) (node (node (lf 94569275629700) (lf 891802890870800420) (lf 94569275629700) (lf 94569275629700)) (lf 1522266157846528083) (lf 3383707) (lf 9371864822732938641460))) (node (node (node (lf 909811796654784651) (lf 1157555955648282638) (lf 909811796654784651) (lf 909811796654784651)) (lf 12550856851) (lf 14832738461) (lf 3211631)) (node (node (lf 1269907) (lf 16778535034) (lf 1269907) (lf 1269907)) (lf 16980091067) (lf 131957100478636) (lf 8043564121643404345360)) (node (node (lf 15944730714125) (lf 137448483930126) (lf 15944730714125) (lf 15944730714125)) (lf 129207314784459) (lf 1702428837122097210) (lf 7527109338470707314718)) (node (node (lf 92919941079177) (lf 130853024677926) (lf 92919941079177) (lf 92919941079177)) (lf 1098999269854716114) (lf 3293463) (lf 9150566947541339553850))) (node (node (node (lf 95118293082253) (lf 1157515274522755098) (lf 95118293082253) (lf 95118293082253)) (lf 1515703) (lf 17114587343) (lf 3187075)) (node (node (lf 1252047979033067543) (lf 945830694041583624) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 12819292319) (lf 1144046262788374702) (lf 6420178589958019465240)) (node (node (lf 52228882915351) (lf 16778215444) (lf 52228882915351) (lf 52228882915351)) (lf 44535523139655) (lf 16980598973) (lf 9371765736944066543656)) (node (node (lf 163831125229611) (lf 111063962566726) (lf 163831125229611) (lf 163831125229611)) (lf 14967038151) (lf 3309863) (lf 9372081009808703979598)))) (node (node (node (node (lf 2483134469) (lf 1157540562082611208) (lf 2483134469) (lf 2483134469)) (lf 61026049777679) (lf 67626072694811) (lf 3293511)) (node (node (lf 1216014783430770703) (lf 891803996489564198) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 12416524441) (lf 2105553) (lf 954870334929666092)) (node (node (lf 972878685320454294) (lf 91268860657676) (lf 972878685320454294) (lf 972878685320454294)) (lf 2105521) (lf 7852433461) (lf 9371657643955939688476)) (node (node (lf 1319065) (lf 10335109146) (lf 1319065) (lf 1319065)) (lf 7583965261) (lf 3219847) (lf 9298086850338686091310))) (node (node (node (lf 110512261177481) (lf 141296773791758) (lf 110512261177481) (lf 110512261177481)) (lf 7583703081) (lf 6241820749) (lf 3342675)) (node (node (lf 82209907429036952849055752) (lf 141304022384682) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094124085) (lf 2056427) (lf 7600761199080276983824)) (node (node (lf 102814874558603) (lf 84671925010446) (lf 102814874558603) (lf 102814874558603)) (lf 13490512009) (lf 1693423836756377656) (lf 8043735265026314502172)) (node (node (lf 30239724216359) (lf 111061680865316) (lf 30239724216359) (lf 30239724216359)) (lf 120410953392339) (lf 3244301) (lf 9371864823832450269238))) (node (node (node (lf 42334217707533) (lf 10804871188) (lf 42334217707533) (lf 42334217707533)) (lf 12483739794) (lf 6376087583) (lf 3342703)) (node (node (lf 29139004497941) (lf 1071965573770756166) (lf 29139004497941) (lf 29139004497941)) (lf 16980091053) (lf 69826572574799) (lf 8043618164838932889616)) (node (node (lf 51131384569883) (lf 10066509844) (lf 51131384569883) (lf 51131384569883)) (lf 8634058123378647646346) (lf 1144052860663447738) (lf 9297996769550045495326)) (node (node (lf 11342766217) (lf 9224443984833743274022) (lf 11342766217) (lf 11342766217)) (lf 134155184283858) (lf 3277083) (lf 9372026955618059157562))) (node (node (node (lf 112710479093893) (lf 10805788698) (lf 112710479093893) (lf 112710479093893)) (lf 12282290327) (lf 778321) (lf 3309947)) (node (node (lf 118207768879251) (lf 90169080578056) (lf 118207768879251) (lf 118207768879251)) (lf 17114325151) (lf 1974385) (lf 7600842268271616311320)) (node (node (lf 86441664369572614550798350) (lf 90170020102166) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 61028197556239) (lf 14093889002893577273406) (lf 9371765739143089799212)) (node (node (lf 33538124898317) (lf 137452242026566) (lf 33538124898317) (lf 33538124898317)) (lf 8120901719) (lf 3195179) (lf 9372081014206750490710))))) (node (node (node (node (node (lf 1204357) (lf 9372081028500401651824) (lf 1204357) (lf 1204357)) (node (lf 11879686285) (lf 130855977467986) (lf 11879686285) (lf 11879686285)) (lf 14564384969) (lf 3391789)) (node (node (lf 7527046280383705464964) (lf 1157562553523453978) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 8120639543) (lf 1827033) (lf 3473789)) (node (node (lf 819742003801809042) (lf 115457848393736) (lf 819742003801809042) (lf 819742003801809042)) (lf 1564857) (lf 16175194289) (lf 9372026936926361485336)) (node (node (lf 122606218076303) (lf 1071939182068580374) (lf 122606218076303) (lf 122606218076303)) (lf 122609439662223) (lf 2105473) (lf 9372026947921477763116))) (node (node (node (lf 90169349832837) (lf 1157507577001721868) (lf 90169349832837) (lf 90169349832837)) (lf 855780697969049742) (lf 138003407855771) (lf 3260747)) (node (node (lf 927828394321764490) (lf 344097) (lf 927828394321764490) (lf 927828394321764490)) (lf 67624059232283) (lf 958501) (lf 981891933633462330)) (node (node (lf 50029859676187) (lf 130851279847436) (lf 50029859676187) (lf 50029859676187)) (lf 1728707) (lf 136355885252788) (lf 7600842270470639566876)) (node (node (lf 3020201989) (lf 134150754304026) (lf 3020201989) (lf 3020201989)) (lf 14027448521) (lf 3326211) (lf 9150666020136072118318))) (node (node (node (lf 900812294652559497) (lf 88520215838734) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879686313) (lf 14832853197) (lf 3440993)) (node (node (lf 97316510998665) (lf 14094180434) (lf 97316510998665) (lf 97316510998665)) (lf 8389107765) (lf 16175161517) (lf 6346391609265000529936)) (node (node (lf 6862900449933387776138) (lf 945833992576647182) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 50033081294923) (lf 16711884985) (lf 9372026939125384740892)) (node (node (lf 11678318759) (lf 7748524313849688014884) (lf 11678318759) (lf 11678318759)) (lf 1744981) (lf 3408145) (lf 9372062982216054931510))) (node (node (node (lf 9887797121270329483268) (lf 141303619682324) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685058213) (lf 14967070935) (lf 3506545)) (node (node (lf 10182836931263069331460) (lf 1157559260625666158) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 4228309023) (lf 13503584177088541343790) (lf 9372062961325334003728)) (node (node (lf 121506572230797) (lf 1071947978161569812) (lf 121506572230797) (lf 121506572230797)) (lf 12249052440094493458444) (lf 2072701) (lf 8855419026968287068190)) (node (node (lf 11342749833) (lf 16375513130) (lf 11342749833) (lf 11342749833)) (lf 14564384979) (lf 3490077) (lf 9371927886321861476428)))) (node (node (node (node (lf 1597587) (lf 1157502079175065608) (lf 1597587) (lf 1597587)) (node (lf 12684992653) (lf 137454926381166) (lf 12684992653) (lf 12684992653)) (lf 14564270233) (lf 3408193)) (node (node (lf 1171471) (lf 1157559255659610148) (lf 1171471) (lf 1171471)) (lf 8120639513) (lf 1810649) (lf 3473791)) (node (node (lf 1253401) (lf 78074720927756) (lf 1253401) (lf 1253401)) (lf 1548465) (lf 8389599349) (lf 6862900449926877265948)) (node (node (lf 8191210140627843072142) (lf 130851950936086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8191291231262545068174) (lf 1056881) (lf 7600896323561772761134))) (node (node (node (lf 40133852274697) (lf 10805673996) (lf 40133852274697) (lf 40133852274697)) (lf 8781505959783715618958) (lf 9224371956933029675162) (lf 3457357)) (node (node (lf 1187857) (lf 108862456250410) (lf 1187857) (lf 1187857)) (lf 16845873339) (lf 16711753897) (lf 1144046259834699888)) (node (node (lf 1270064574955225115) (lf 9002920912068589207564) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 179226167328839) (lf 17114521783) (lf 8043618171436002656284)) (node (node (lf 99517145063557) (lf 7453232293481722200100) (lf 99517145063557) (lf 99517145063557)) (lf 16174948553) (lf 3482023) (lf 9372080992216517935150))) (node (node (node (lf 10403045515) (lf 909815644944941070) (lf 10403045515) (lf 10403045515)) (lf 16174686353) (lf 16980353237) (lf 3539297)) (node (node (lf 10403111059) (lf 16375881844) (lf 10403111059) (lf 10403111059)) (lf 12685107381) (lf 16980222125) (lf 6420241635954756255760)) (node (node (lf 8043618171440365453450) (lf 115458251046926) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 181425459019851) (lf 68727731871803) (lf 8043555122140730982430)) (node (node (lf 22542605918217) (lf 108862791794726) (lf 22542605918217) (lf 22542605918217)) (lf 102762974726248130400632852) (lf 3277077) (lf 9371864826031473524794))) (node (node (node (lf 112711552835723) (lf 10805755926) (lf 112711552835723) (lf 112711552835723)) (lf 1098981675520925860) (lf 14967038159) (lf 3449251)) (node (node (lf 1237015) (lf 74769609424904) (lf 1237015) (lf 1237015)) (lf 12819325087) (lf 140203773485231) (lf 6862891440528599253016)) (node (node (lf 1302559) (lf 14093533204) (lf 1302559) (lf 1302559)) (lf 14832738445) (lf 14020102025498824769596) (lf 9372026940224896368670)) (node (node (lf 1342104577880981547) (lf 1098989367538040874) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14430134471) (lf 3211559) (lf 9150666037728258162766)))) (node (node (node (node (lf 1409359877) (lf 88519813185544) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 8781596046065551425610) (lf 25841409253391) (lf 25841409253391)) (lf 67626341195803) (lf 3522881)) (node (node (lf 43433863667727) (lf 141298384584742) (lf 43433863667727) (lf 43433863667727)) (lf 12416622761) (lf 1777873) (lf 981891931620196380)) (node (node (lf 101715094462601) (lf 82472767504396) (lf 101715094462601) (lf 101715094462601)) (lf 1515681) (lf 8389566549) (lf 8855148809891132719132)) (node (node (lf 270353) (lf 90170288537626) (lf 270353) (lf 270353)) (lf 8781650092016033906830) (lf 2105585) (lf 9371864819434403758126))) (node (node (node (lf 110512261111941) (lf 1125988426924900364) (lf 110512261111941) (lf 110512261111941)) (lf 3288702993) (lf 6241869901) (lf 3227987)) (node (node (lf 44531361882121) (lf 141303216980010) (lf 44531361882121) (lf 44531361882121)) (lf 138001528610971) (lf 16644636840) (lf 5829873768000938803216)) (node (node (lf 102815008792731) (lf 9529622542) (lf 102815008792731) (lf 102815008792731)) (lf 117661570228418) (lf 139654621479094) (lf 9371783744745506291740)) (node (node (lf 98967322140804) (lf 909817289648717860) (lf 98967322140804) (lf 98967322140804)) (lf 185823237144659) (lf 3211529) (lf 9372026952319524274228))) (node (node (node (lf 1155085) (lf 1157559254183215118) (lf 1155085) (lf 1155085)) (lf 12483739828) (lf 6376087639) (lf 3244399)) (node (node (lf 14161240211) (lf 17249026170) (lf 14161240211) (lf 14161240211)) (lf 12685058221) (lf 138554170245292) (lf 9371729694952907980816)) (node (node (lf 33537051025429) (lf 7453376396575170412558) (lf 33537051025429) (lf 33537051025429)) (lf 120410282221707) (lf 1702429936633724986) (lf 8043618172535514284062)) (node (node (lf 11342766245) (lf 134151559610406) (lf 11342766245) (lf 11342766245)) (lf 120960776315090) (lf 3408153) (lf 9298140900131284402234))) (node (node (node (lf 112710479126669) (lf 1157516374034399258) (lf 112710479126669) (lf 112710479126669)) (lf 12416639143) (lf 14966972575) (lf 3219847)) (node (node (lf 1252047979033116695) (lf 1125974681820758024) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 17114325175) (lf 1080995317913600174) (lf 6862900447727854010392)) (node (node (lf 52228882915343) (lf 945866977925742612) (lf 52228882915343) (lf 52228882915343)) (lf 52232104534087) (lf 16980549821) (lf 8043618178033072422952)) (node (node (lf 1417261) (lf 115462009143366) (lf 1417261) (lf 1417261)) (lf 14430036119) (lf 3326247) (lf 9372026969911710318676)))) (node (node (node (node (lf 2483200005) (lf 1157559253780561928) (lf 2483200005) (lf 2483200005)) (lf 131403519221903) (lf 67626072629275) (lf 3342663)) (node (node (lf 113810124972175) (lf 909818394999078950) (lf 113810124972175) (lf 113810124972175)) (lf 16711622825) (lf 1712289) (lf 927848737299611694)) (node (node (lf 7969822190145161576584) (lf 9395585036) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 2105505) (lf 136905641074869) (lf 6862963500321660567580)) (node (node (lf 1319057) (lf 108861986488346) (lf 1319057) (lf 1319057)) (lf 5436448785) (lf 3227907) (lf 9371873826633658515502))) (node (node (node (lf 110512261243017) (lf 1157507577135939598) (lf 110512261243017) (lf 110512261243017)) (lf 7583703057) (lf 8389369941) (lf 3424597)) (node (node (lf 79724190736521) (lf 13288128545) (lf 79724190736521) (lf 79724190736521)) (lf 4094124077) (lf 1925323) (lf 7895909104260166680592)) (node (node (lf 120409073885339) (lf 738668407033200654) (lf 120409073885339) (lf 120409073885339)) (lf 14027399305) (lf 13872528070710125068344) (lf 8855419025868775440412)) (node (node (lf 161631296618535) (lf 115459727441956) (lf 161631296618535) (lf 161631296618535)) (lf 118211795902611) (lf 3211535) (lf 9371873831031705026614))) (node (node (node (lf 42333143932933) (lf 1318932) (lf 42333143932933) (lf 42333143932933)) (lf 1482805) (lf 6376054863) (lf 3408241)) (node (node (lf 46731190542357) (lf 1157555959406379078) (lf 46731190542357) (lf 46731190542357)) (lf 4228341815) (lf 69826572574767) (lf 9371864802941729341456)) (node (node (lf 85837127663781805736280084) (lf 10334978068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8634058124478159274122) (lf 1144052860663316666) (lf 9371783745845017919518)) (node (node (lf 97318121808009) (lf 13288128554) (lf 97318121808009) (lf 97318121808009)) (lf 134155184308437) (lf 3293467) (lf 9372080998813587701818))) (node (node (node (lf 112711552835717) (lf 10335821850) (lf 112711552835717) (lf 112711552835717)) (lf 1499303) (lf 761937) (lf 3342715)) (node (node (lf 100615985504407) (lf 91268592222216) (lf 100615985504407) (lf 100615985504407)) (lf 516145) (lf 13577380161132323012656) (lf 9371765728147973521432)) (node (node (lf 86441664369572614550765582) (lf 91269531746326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 61028197523471) (lf 14093889002892771967038) (lf 8043618180232095678508)) (node (node (lf 11068316686594672508940) (lf 115462277578826) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 8120901717) (lf 3244331) (lf 9298239996915272777818))))) (node (node (node (node (node (lf 1597573) (lf 9372081032898448162936) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 134154512400466) (lf 103915460010125) (lf 103915460010125)) (lf 14564384921) (lf 3457325)) (node (node (lf 7527046286980976582794) (lf 90170758348836) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 8120639541) (lf 1827025) (lf 3506557)) (node (node (lf 963857191877664914) (lf 130851011411976) (lf 963857191877664914) (lf 963857191877664914)) (lf 1564849) (lf 1974481) (lf 9372080980121890029592)) (node (node (lf 105014031999119) (lf 108861718052886) (lf 105014031999119) (lf 105014031999119)) (lf 131405532684431) (lf 1056895) (lf 9372080991117006307372))) (node (node (node (lf 1122313) (lf 1157509776025010188) (lf 1122313) (lf 1122313)) (lf 1071961176731410598) (lf 138003407790235) (lf 3293515)) (node (node (lf 927837190414786698) (lf 1318954) (lf 927837190414786698) (lf 927837190414786698)) (lf 67624193450027) (lf 23891705892) (lf 981897981551394894)) (node (node (lf 50031738724379) (lf 134149814779916) (lf 50031738724379) (lf 50031738724379)) (lf 1630279) (lf 138554908508340) (lf 8043591149838238384156)) (node (node (lf 10773132750418941878276) (lf 137449289236506) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 14027448465) (lf 3350935) (lf 9298239972726016966702))) (node (node (node (lf 9597722763) (lf 141296773971982) (lf 9597722763) (lf 9597722763)) (lf 16174686381) (lf 16980353243) (lf 3473761)) (node (node (lf 7674638256168252850316) (lf 15973228654) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094009373) (lf 16980517069) (lf 6862900443329807499280)) (node (node (lf 8043492070650799079562) (lf 1098956382188945422) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1486237360290627659) (lf 2056315) (lf 9372080982320913285148)) (node (node (lf 12215189671) (lf 8781596025174830497828) (lf 12215189671) (lf 12215189671)) (lf 48933972369429) (lf 3440913) (lf 9372080996614564446262))) (node (node (node (lf 9887797121271134789636) (lf 1157516373765963798) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16443220149) (lf 14967070927) (lf 3252619)) (node (node (lf 10182981046451145187332) (lf 76974940848136) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 8523341855) (lf 1648386740299874350) (lf 9372080975723843518480)) (node (node (lf 990895282853224602) (lf 344084) (lf 990895282853224602) (lf 990895282853224602)) (lf 1495245659191222284) (lf 14020102025499227619420) (lf 9150566932148176764958)) (node (node (lf 11879653513) (lf 16778215466) (lf 11879653513) (lf 11879653513)) (lf 14564384967) (lf 3359007) (lf 9372026965513663807564)))) (node (node (node (node (lf 106662426919044) (lf 725157614459142152) (lf 106662426919044) (lf 106662426919044)) (node (lf 846773498580074636) (lf 137455329034356) (lf 846773498580074636) (lf 846773498580074636)) (lf 16711884953) (lf 3440961)) (node (node (lf 25840603766799) (lf 1125990077601628196) (lf 25840603766799) (lf 25840603766799)) (lf 12416639157) (lf 1810641) (lf 981891930814890000)) (node (node (lf 13745439023113) (lf 9395404812) (lf 13745439023113) (lf 13745439023113)) (lf 1548449) (lf 68727597867093) (lf 7526983236581629083676)) (node (node (lf 1318945) (lf 134150485868566) (lf 1318945) (lf 1318945)) (lf 8781587041621250719886) (lf 2105599) (lf 8043618181331607306286))) (node (node (node (lf 40134926082057) (lf 891801246301208588) (lf 40134926082057) (lf 40134926082057)) (lf 1071961176664227982) (lf 9224371956933029609626) (lf 3490125)) (node (node (lf 9346855575561) (lf 111061479538730) (lf 9346855575561) (lf 9346855575561)) (lf 138001394393243) (lf 16644964552) (lf 1144052856904466556)) (node (node (lf 1270064576834273307) (lf 9224281840953506480140) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 118211393167559) (lf 17047683286) (lf 8855274910680699322396)) (node (node (lf 99517413499013) (lf 9224119724561060380708) (lf 99517413499013) (lf 99517413499013)) (lf 1728595) (lf 3514795) (lf 9371765743541136310324))) (node (node (node (lf 13624270987) (lf 1157536164438687758) (lf 13624270987) (lf 13624270987)) (lf 12550856885) (lf 14832803997) (lf 3424613)) (node (node (lf 1237139) (lf 16375619700) (lf 1237139) (lf 1237139)) (lf 12685107373) (lf 138554573144268) (lf 7600833256674315042832)) (node (node (lf 8043618172539877081226) (lf 130851414065166) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 120410416455883) (lf 69827243499579) (lf 7600842271570151194654)) (node (node (lf 31338833174537) (lf 111061815083046) (lf 31338833174537) (lf 31338833174537)) (lf 12544308438262711230484) (lf 3211543) (lf 8043735281518988918842))) (node (node (node (lf 95117487743109) (lf 1157533965952270358) (lf 95117487743109) (lf 95117487743109)) (lf 1499191) (lf 17114587351) (lf 3473785)) (node (node (lf 30238650343447) (lf 9126969352) (lf 30238650343447) (lf 30238650343447)) (lf 17114325179) (lf 131407411798191) (lf 7526974227183351070744)) (node (node (lf 17044242358287) (lf 15972810772) (lf 17044242358287) (lf 17044242358287)) (lf 990906280989769868) (lf 16980599029) (lf 9372080983420424912926)) (node (node (lf 163830319906859) (lf 1071972167417741354) (lf 163830319906859) (lf 163830319906859)) (lf 118211661586583) (lf 3227943) (lf 9372026966613175435342)))) (node (node (node (node (lf 2483101701) (lf 10805641224) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 9002956974950468698186) (lf 61026049810471) (lf 61026049810471)) (lf 67626072694859) (lf 3547567)) (node (node (lf 1215997190170869775) (lf 11141390374) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 12416622745) (lf 2105561) (lf 927848736225869854)) (node (node (lf 119309428007049) (lf 84671790792716) (lf 119309428007049) (lf 119309428007049)) (lf 2105529) (lf 8389566517) (lf 9150296715071022415900)) (node (node (lf 1319071) (lf 91269800181786) (lf 1319071) (lf 1319071)) (lf 5436465229) (lf 3162371) (lf 8043708253324154880046))) (node (node (node (lf 92919001391241) (lf 1157562552583929868) (lf 92919001391241) (lf 92919001391241)) (lf 7583703085) (lf 8389369947) (lf 3277139)) (node (node (lf 82209907429036952849072140) (lf 141303619682346) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16845856923) (lf 136355549610152) (lf 6420169578360718196752)) (node (node (lf 102814874558611) (lf 82472901722126) (lf 102814874558611) (lf 102814874558611)) (lf 1646665) (lf 17047404726) (lf 8043699236229295472668)) (node (node (lf 98967590576260) (lf 1125990074983727140) (lf 98967590576260) (lf 98967590576260)) (lf 185823505580115) (lf 3293449) (lf 9372080995515052818484))) (node (node (node (lf 24740957921293) (lf 1157562552718147598) (lf 24740957921293) (lf 24740957921293)) (lf 12215287954) (lf 6376087631) (lf 3285391)) (node (node (lf 1728659) (lf 909835987185123398) (lf 1728659) (lf 1728659)) (lf 12685058205) (lf 138554572898476) (lf 9371756716550672252944)) (node (node (lf 51129237069845) (lf 9002902898769591320590) (lf 51129237069845) (lf 51129237069845)) (lf 129206375243915) (lf 140204578791611) (lf 8855274911780210950174)) (node (node (lf 11879653543) (lf 137450094542886) (lf 11879653543) (lf 11879653543)) (lf 1098999269854716114) (lf 3490073) (lf 9371927876426256826426))) (node (node (node (lf 112711552868493) (lf 141297579278362) (lf 112711552868493) (lf 112711552868493)) (lf 12819292311) (lf 17114587295) (lf 3244411)) (node (node (lf 87421443301523) (lf 82472499068936) (lf 87421443301523) (lf 87421443301523)) (lf 12819226783) (lf 1144046262788145326) (lf 8043492068447412797464)) (node (node (lf 52231030431771) (lf 1071972167417741332) (lf 52231030431771) (lf 52231030431771)) (lf 61028197556295) (lf 9445872513900345000124) (lf 9372026945722454507560)) (node (node (lf 26941055131661) (lf 130855172161606) (lf 26941055131661) (lf 26941055131661)) (lf 8191327264458147414166) (lf 3457321) (lf 9372081013107238862932)))) (node (node (node (node (lf 9463472261) (lf 1125988426656464904) (lf 9463472261) (lf 9463472261)) (lf 105015105872015) (lf 138003676356763) (lf 3457353)) (node (node (lf 96217938911371) (lf 1071947981584711718) (lf 96217938911371) (lf 96217938911371)) (lf 16711622809) (lf 9445732885817342951584) (lf 954870335063883822)) (node (node (lf 972878685320454280) (lf 108861046964236) (lf 972878685320454280) (lf 972878685320454280)) (lf 9445588753034933305504) (lf 139104664330421) (lf 8043555121041219354652)) (node (node (lf 1351717) (lf 111061009776666) (lf 1351717) (lf 1351717)) (lf 5436416017) (lf 3260675) (lf 8855419035764380090414))) (node (node (node (lf 756688309946753156) (lf 1157509776159227918) (lf 756688309946753156) (lf 756688309946753156)) (lf 11879702701) (lf 8389369933) (lf 3318163)) (node (node (lf 97316511015053) (lf 13288874054) (lf 97316511015053) (lf 97316511015053)) (lf 4094124061) (lf 16846282987) (lf 8043483056850111528976)) (node (node (lf 102815008776331) (lf 90169483231246) (lf 102815008776331) (lf 102815008776331)) (lf 14564270217) (lf 2040053) (lf 9150566931048665137180)) (node (node (lf 161631833489447) (lf 130852890460196) (lf 161631833489447) (lf 161631833489447)) (lf 963886882651390098) (lf 3244303) (lf 9371900852629469298742))) (node (node (node (lf 42334217805837) (lf 2105364) (lf 42334217805837) (lf 42334217805837)) (lf 11363716799950966136852) (lf 8523604055) (lf 3441009)) (node (node (lf 46732801155093) (lf 1071967772794011722) (lf 46732801155093) (lf 46732801155093)) (lf 4228341791) (lf 62129856700463) (lf 8043708236831480463376)) (node (node (lf 85837127663781805736280076) (lf 1125984577425457172) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1679437) (lf 9372081034554964132026) (lf 8043699237328807100446)) (node (node (lf 11879653541) (lf 13556596778) (lf 11879653541) (lf 11879653541)) (lf 1761367) (lf 3326235) (lf 9372026963314640552008))) (node (node (node (lf 112711552966797) (lf 1157533966220705818) (lf 112711552966797) (lf 112711552966797)) (lf 1499287) (lf 729169) (lf 3391869)) (node (node (lf 118208171548823) (lf 9127149576) (lf 118208171548823) (lf 118208171548823)) (lf 499761) (lf 1657395039200477232) (lf 8043618169236979400728)) (node (node (lf 87421577519247) (lf 10066673686) (lf 87421577519247) (lf 87421577519247)) (lf 131405666967695) (lf 17114816751) (lf 9371783753541599313964)) (node (node (lf 11068316686594672459788) (lf 130855440597066) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 8120901705) (lf 3260715) (lf 9372026973210245202010))))))
set_option maxRecDepth 524288 in
private def p19105 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2c11388a3042e1e523b9c5910b2a1dcc26b47398b26164429146dd8bc61a042ea40738b26163c3f485910fd601cc288877b0f6501ce2c8859509ae01542c787e70b0a126c244831b0616133c56484bb097a1ebc39c80730dba065411e83a109fe19942d785c9016e023411583910f2a024c3f147af8b1e16443f5858509221224188830b03221104165856d0d0e16bc2f2815f02420ae421787cd024e1f922d6c5ad0cc11dee2c8859509ae082c18b83110a1609b2380c5910b2a135c2c9858f0fd21fac2c28497063a0c5c188877b00f21ce400f811f0f5e1c043d98401051a0bfc285802304d91ebe2c9858f0fd20a1c2c887eb0a22161424b831d062e1dec03c8739023e0bfc20087008ef7164c2c787e90b221fac2c2849709220c7418b83110ee600840d787b3023e05ac28882870e021ce420082fe8ee70c6c188820e8e5316542c984b1007a12ba37ec5930b1e14c230fc6630c3d1b6624b831d062e28cc08d46a18a7a142c1ee40bb847a0e8405d4685847a0e8427f42ff8596110429e856d0cd204f6340867e806b00d42c786a1094500d636c86850b26164425d88550a42165424b8491096212bc1ea80550a16163c35083110616035c12d82b9009204f401a800e827b04842c785930f8a16443e385850936125c18e8317023e0d0437e8193051a100429e86690cd616a42d585e30cfe197c17f813d0e521104165815e85ff163c2ca87c30b221f1c35085850f820f0c21b832f0ada1ef417f839909fd1b6640e86858b1e164c3e285910f8e143434286d914862192342c19f0b1e16543e185910f8e161402a820b0ef608dc16481ff0c0a181c2d485ad0cba1a142b6847d09fd1b663d784bd0b1e164c2ca87c30b221f1c2c2849b09220c74188816b0e521104165856d0cfe16a432e86d90a422ac426b87bb03520e6c3b9823b09fd1b662c7831109220c7436c47af8b1e164c3e285910f8e124418e83110f5e148c28887bf10ca1b66419816b0db21ca4069815311051efe25d80550b1e164c3e285950f8616443e38585092e124442a819f04161dec11b82c903fe181c1ee85ad0f7e1a14287843d0ad9215618b8311061609b412b825501a60ae240ec5910b2a126c248831b0622083c26884d7097a0dba36cc58f0622124418e816b0e5220cc43281530db2220a3c5c491063a0c440b546d98b1e1a84248831d062221940b587290db2003c3c5858f092e0c7418b8a4f00421efc08f80dd0df91e2e45b88330b1e0c6c188885511191b66419858f09360c7418d83110f160134063881d038e1b640e98057041e1dea42ac20f03f21dea3c5c8a30b1e0c6c185804d116e215411282150f15207642a858f09360c7418d881d019202bc36c4641856e1902565c04d029d2b262ca85910972133a563c3b90c6f000431b86570b3d2b1615b814494df17f431a45f58bea29bc1954721809a003a0c5c417076d04fe176813f03151c7638e82c1057a1c8238ec71d05921cca561c58b07f61154240433586420cd2560c3a9068104ee1858489031504de09d8137001d2afe10581b28d1306640b3464181a6096a2bec4810afa1a243204abd85ae066409c816682970664224814a95770bc412081c304490b460cc82d105d20c7a55cc0d3156f01240074ab58c320caa0a5c467093d05260a5800902912ace244848b063d2ac6225836e955f0d3c1c64aad842a06f2555c487090a0c841a04aa9895a14c2553c321001d193602480808b6316c43264aa58b5619aa551caa30c1119262d78649090118be325862e8d131a2c34445cf8cea173a551c5a9154319a429c4a9f82622a7631a85d98cce1762445c88b11120c7a54dc4bb09a92a6625d84d29123091416a81a9041d223e4478891063d2a5e0cd811d092e0c7a54ac2d5048a0c7a08cc19b02312a4e00a89629523224c44a831e951f176c32b85fe823b066c08e4a8d86f227d22dec5bd0cea1882545c34b1513188c31a4a6587c629941954a87813617bc542c6670b7d166e19486190b3618841a44a83897e128a540c57f0a6d15f62c3857c94ff0c0433086630c2129f6340865c94f718d433bc6670ced28f651e834a8bdb08542f681ee8be317c42e8c6570ba1211e10b821b108d186e31f861a94f308540f94a77803229640008a490bb1169e2d386028b4718042d0c0010b46168253ac34d147a07ca539c5a70be929c62fa832d14df169c30e4a6d8cea16f2535c5950b2612bc258833703960ca40de861b0c7e17ca534c5950b1e13c2533c32d14cb0ee4531c6190cea18ca311c6670c45297e2c8858f0976297c2ac4a61894a222a52fc4910912294c2158a5d8646296e25d84a28ce7083c26845cb8ce6172a52cc153025d18e631f863894af085c0f74a5584360702529c4bb147d29460a9801901d5293e24b849107b917ae33985ea8b7319cc2dc4a4d8696292e00086231493199c2ce4a47817a291602380a69487164c2c882690a452906313834c947f0c942514a3d8c02189e31f862694770ddc51cc34d065a28ac3104a378b26163c1f6852e946b16542c984ae8bdb17ec2cd85ed037928ce067800e9463007c2508a2f808e003a516c60103e528ae33a86188bfb199c2fe4a2987de0f0a513c1c1144b17ec511c6750bd928861bb832c90e321c410b886a943f085c0f94a1d842e070250dc3770699) (ReplayFast.packedGroup 6 0xc7418581890eda00dc3ff812508b6209c07e870501de00d405980db0f6a02d444284c30ab102d62c8858f0b2a20142a6824f0fb502ce2c785930b2a200c14684010b2220141658441032201a42c2849b063a0c6c0ae85e30b52175432181130902009c05a87c0806f00cc076858f0b2a125c18e831701ee02cc2c785950616122401980ed063a06243b68591092203c43fc803701fe1fd41dd842d0986156a07fc0dd10b103f601980ed0fc902ce2c785950616122401980ed063a06243b681230fb600de01b80b281ef046c38240b38b1e165435684a2813f16542c884d6806f0c4418584c3057100ce01985a9013e142c2ca858f006e02c652787f4813f16542c780330b5219fc2c88805059611042c2856c806f163c2ca867f0b22201416584410b26200c2c2850f0ad900ce2c785950322164c4018585092e12442ea866900661c14200828d0222037435087f48067125c18e8317023601a42c785930b2a126c18e831b00661b8c0658037007212da019c58f0b26165440180b30ff202c43da811d013e0a2c0198776813f163c2ca80b10f6a02cc3fc860d032216442c78595100a0b2c2c286690b26200c1fd811d0602190c24b831d062e0c4408f809f004203dc136409f8b1e1654356809f0db103de2858538813f163c2c9859510060fec2c88805088206440348585013e1db42308481073a1f8c039409f8b2a163c244831d01fa00d416e82e30fb61ea404f813e80670c7418b8497023e009c2c785930b2a200c1fd86430b8a1644402844103221ab42c2803d00661f7c1cf8481158602e423087ff011a1db407b813b0282003a059c58f0b2a18342c88805059606442c988030b0a03fc080876d006a0a1417283010b1e165405887b50b26125c18e8317023e02cc08e86e3006e12da08ec0690b2a163c11c82350eee22443c240b38b2a163c01c803d0dc608e43bb40b18c1a17a42ea85910b1e165440282cb032201a42c988030b0a126c18e831b050e14d438285b308f20fec1ff87f90fbe1f9407f81010eda00d4172830102fa023406386e3016616542c78497062e0bf411c80b10eee05f401e876d01fe0472059c58f0b2a164c40185b307fe1f7c1fd87f908f2175429a8705050e18342f48591100a0b2c0c880690b0a209407f81010eda00d4172830102fa08e40598777007a20322d9c58f0b2a164c40182870b22201428887948a6b0a1c0c8840101b60442034c06904a3164c2c7827d0a61058633185f68267064c0b040f9819a2ada035c491063a0c44099816680d3163c2ca80f90f7a1ab451985950b22163c18e831b0616011c02485e5044a04ec3d4876d011e1b8c035806909ad03e62c7859501f21c1429a85b30bca1ab43de800f0b2220142c9880309220c7418882510f6a14443f3886501b6034c0b387448fcf03e429a858f0b2a1c142d985e50d5a1ef4007873904a316542c78489063a0c2c12880d3006a0624077876c8f7b16542c9831b062e008c00f81e9096117962c8858f0b2a2014248848906220c2c02380490096297c15c842f10ae1f6c2a687fe8b6714d42c7859501f21c14356849b092e122418e831b062e0c2c046818d0eda03c4077816f0ff200d42f285b3001e008c00f81e901921ef4371834101220cbc3f745b3809221dc2d988748bcb16542c78491063a0c4412880d30f6a059c42c80db0e8914d62f285348d0f0cec25745e590ce16542c7886b0b6620f42f287a910e20e1c27b45e590ce21ac2d9883d0b1e165418d830b044e17861c385ae8b6716542c7831b0616023410a82250f5114d629a830b0636089c108886710de16542c78a6b06e216be25c84f08a6b219c2c785950f5221c41f7c4b909e5057e24b849b068103ee2ca8593096103e63f2815f0b1e164c07d80f90a69057e3f387e501da01542ca858f0d5a164c2c8831d001e011c024804b0f6604ec3a2876d07de20743f4803502021fe4230815f02461f6c127852282f30864450415f8b22163c2ca8805059611040c8858506220c2c0af85e10bca16cc2d785e70d0e05e42b582df0a8e0ae43ed47e98b22163c2ca8805059611040c885850922122417287e902be17842f285b30b5e179c34381790ad6116c2a3842f0ffd1fa62c78595092212243f4481d8b1e165418e813b0eda124424488830fd304943f487fe87df163c2ca8591100a1ab42c98803092e1244244850b0a1e1fd41eb83ef07861fa652f842e87df163c2ca831d02761db424d848907760fbc3ff838d024a1fbc41f888106f221fa3f3c497063a0c5c00f811e8f67124418e83110f651f9618e8317092e046a3f1c5950b1e126c248831d06360c441b78355009e01441a887ff018e05a409d87ef0dc61d143b68091024a20fa2ebc64b0bad1f3645588c9042e22623e3c04f001d1f162c985910a411f0e2ca859109a1058608986dd02c11f0606586e28f7f120429e8aa50c891ef62ca8593096d1eee2ca85930936125c1a084ae8c0b14441628aa304bd0b262ca859303b612c211bc135014507fe11b82c903fe13fc53e86048f6701240b3460f8602183c2d587af8cd614f23cac58515411dee24d831d063600ec06547018b2a164c0ea84b080e71c0403985910b2a135c2c98773035212c2380c0730e0216442c785930fd21fac3d987390a221dcc56481b503aa239445b858f0636)) (q (ReplayFast.packedGroup 6 0x125c2488317062209b408f813b07ba1edc383886501be1fda01dc0390b22163c2c98595063a126c18d803b0dce1a1c064403b807200ec19d803b004202b40f28042807701d4011885f0b22163c18e8317092e047c38380bb0922031c01d40758b1e164418e8317092e047c38380bb09220c440b58079007704743a340398b22163c18e849b092e0c6c18b803901921b9c01d811f0e0e01e403a8a3515821c04564811280f3208c40880af107500ee2c8858f00761d1c24d831b063a00e406486e70b1e164418e8317092e047c38380bb093612441a083dd0fc21fdc01680dd102100ee2c8858f0d5e036c3d9800f00f601e401d878681b716442c780db0fc2126c18d831d007203243738005017616442c786af063a125c2488489062e0c4408f81670e0e03e406a8139005a0f5c1fb880110361fdc1d887fa81b700e40af40c78b22163c357831d09220c4455c8166813f034c007407781aa2ada03ac0bb0b22163c18e8491062e0c440b5826d0e8e036c3db40398b22163c2c98807146a027c51a813f0072163c2c880770cc2198c3378593100e161403a8779007a07943838401027614f203bc0330b0a13fa03ac1cb01f500ee2c8859503ea135a01cc027017616442c78593100e00cc18e849b092e124418d847f08fa0e841cd86e70fd6031c01d803900ee01d402a87790e0e1e1c3a3828b058e04cc08ec0dd023904fe01985910b1e08ec11e877900761b9a089c49b09120c6c1858112827702ec2c8858f0b26201c24b8491062e0c4413683dd0f6e144c3fb411d87ba1fda089c393045a16442c787f300661eb426f85910b1e1fcc2ca87ad09ee024c42941018cca03fe32585c881fb08f41d080b68177142c2c8858f0b26201c2ca8585146a02ec07e8707051a100429e866b0cda197c07f877b096103fe01985910b1e161434286e681fb1ca407e40bb81fa16442c780bb0e521c1a05dc05501fa009c28585910b1e164c40380330b0a064c14684010a7a19ac33685c701fe02ec37340ff8b2603f451a8595007612c207eca350936125c1a080fd062e0c6c01b80fb004609440f440fd946a16442c78593100e142c18e8317092e047c383828d0b0a100429e866b0cda19140c986af0066124418887bb006e03f419787f3073214841ea83bb077a20040078457009212040b384390e8d03f62c9858f0a5d027e145828d0ef200f4383409d83d203ea01bc037013e126c248836f097a1f0a01bc3110636083c1908037013a03f400780d50b26164424b849107aa148207ec1af0e710276188830b013a0ae4077c32114b502d605a87430e6a04a438d40b5816a1d7409287d681630c84251409d813a16442c780ef06220c6c521820f092216542c88489085e135c1a987c2813b1244188831d02d2163c24b8489061603f452180ff01621f5c39a81250eba06243e2809d07a902c61888a4309220c740b480370b1e126c0808743016a1dcc09d80b106dd0406188831b041e16442c783170616049c3a387230a9a22ec41b81f9111d03fe188831b041e16442c7882710ee221443981f90f0e1e0c2a6877e81fb16442c7855c81630c841c084bd06b9027619080d1145100de01b804f0162027207bc5910b1e1244244842f01df12ec2ad409d806e013c24885950b22126c029c36f09ad00de01b85950b220274029809f06ae1342076ca7f09fd02d609381230ed502c62ca85930962126c248836f0ee606a439c409d86220c6c521820e80d30aa40f840378b2a164c2c880370e72135c44884b0806f0144248849b06dd00ce2ca858f09220c741888069006605ac3a240358976157a019c0690b1e165424d831d06360c5c188830b006603b401b80cb152e1b8c382803500e60164406810f104500d62c785930b2a200c24d8069006a1644402809d0a1e2ac43fa409d8b1e164c2ca880306360c2c1888317006603b401b8a970e0a0a342008591100a161417f40378b22163c2ca88050b26200c2c280fd0e0a100414680370a160bfa01bc58f0b2a009c0588035006603b42c8858f0b2a201416584410b26200c2c284970922122418e83170616143c1fe8037024206243b681250ffe10bc2158547075e15ac34185ab0c7a0f3406e80f6806f163c2c9859510061644402803301da0b2c2208497063a0c5c05a4035806603b42c8858f0b2a201416584410b26200c24b831d062e00d4090809d004e00dc3fa80b581ee0ff40c8828d01ba044c36e815c806f00d42ca858f006e1ffc211849709220f52059c4bd0945027640c85950b1e00d4090859310060c6c1858311062e00cc0768a970e0a0a342008591100a0b2c22081910b0a043c0ae85e30b5219a429d4037806a014401980ed0b22163c2ca88050596054435685931006161424b8489063a0c6c18b83110616104401b847908f6115c22d84550fde1db43fc818d011a027405083810dc61ea41fb823101aa05341e080b3152e1c14146853b0a6219a412785a90f6a182428880db04bd02ce01980ed0322163c2c985951006161424b8491063a0c5c01380b902360f742e387050a1616ac14687ae806f00d4090803301da01a42ca858f0b22125c248831d06360c5c188811b006e1c1406e87f5097a0f745218672806f00cc07680690b2a163c24b831d062e046c41180b30e0900d601980ed00d216542c8858f0912) (ReplayFast.packedGroup 6 0x11ec36946d98026157a0bcc17914d51b5610c821710851b4e2c98595096212bc24d84970682079401d447b8b26165425884af0d5a126c1f784890716057c0f28a470da6211c23d88c08da70b2444c43cd879a07ba23dc5930b2a12c418d8317037229ac0f48a4708f51a362fe81f2876316b434641438b221e6c2c7879d06220c2c2a585490f1a1e5c15c83b10286003a08ec11d0b2a164c2c787a509b61eaa01dc5950b22126c248831b062200ea357c4bd00960da41ac46ad897a16542c985910936125c18d8311095e134426784b106820da40f2820e87df16542c783ee8d43110c217468b845208ac12081c6807b00f414d811e8d0f109406a83c082fb05f41944685866e12ca341c4730715101e0828407023d1a062d181f08cff054c033859907ad19e621280d5078518160fa86048ceb17140f84077864a01da096c4790b3e04b2339c2d5047e0c7a336c5a303dd177e13285de8cd709a40da4667954a14e2331c26f037d07160ea81c48cc309a412b465f83ca0cec2594657866e0f7c19946198c3218a232ac3df1441194e06b825a811723ec00a8960810f022c00180868ca3035c12c464f88220f7c1e1461f8c3e1202325c01d12c5191e4e882151299191605f80808c87058c0a2463f802a11e231ec34d15120eda316c1470332059424f45d38832174a315c637076918662d381ee8c2f0a3428c4395872a0d2a30ac2150381184e51381ee8c230a8453c460d854209bc12d460b80321682304c4bf0161181e10a81ee8c0b072c0d9460394c60ed22fbc10f002a17a607985d108f1179e2af86290691179600a855e8bc705fc05145df855a096215ac2af056a0c7a2eec0150b41176e1a683df06e20cd22eac41906620ccc1b883df0ba70d3454485c08b9b106454585c08b9308440f745c784220722032c0af00260f5c2cc80648b8b07d40db45c3856e034c12c417b82f60b120b3c4f90822059a2e0c419077116fe1bc832c81730b5405c458d8b12181217fc58905fd11ee26c847a83ff16240ff40df819e037a2bdc295152915a62c3857a8a73162c29c41958b1215a205bc195016d13fe2c684fe8223064c088456d8b1215b22b3c5890acd157e305855e8b77182c2ef45b78c7e17722dac63f0ba516ce31f85b68b63198c31645ab8cc6181a2c2c66d0b0916a6336863c8b4b1a04315459f8cae176a2cec6570b99166633385ba8b2f19d42da44a78ca2129a2c2c64f094d120632384808b07191424045778c861202180c613060115ae30883008003165c000455f8b4a0002162c5990001036e23380da813f0c9404f4039858a00e207ec19501f915762c686848ab3102456040cb833a032a1acc32306b106360cb818c8313065c0c443bf864a0efa199c32106650cc6190833087830c941e043c3864a0f0a1aec32306b9047e0cd811e8237066c08d435b86460d6a29ec58f0b0514ee2c885768a6b112455e4519860212042d886148a270c0430b86148a1f05fc05244fd870e0cd226fc047017a021225bc0cd02fe2b2a0b5c04d02d5121e1a6839595120ee21c7c21b0432272a117c395090e0e3a114c229060e08ba23ec3a10902191c33186610d090b262ca85930936125c25782c9068111ee1dd8377109d11e62cf800088c302bc04c445788360eda22ac26f07be05721ffca8703810ff631f85c087f7106c1dc43d78b3a00021dec6570cf10eee1de83bb11b905e60bc8215043622d20bcc17911290f3651585fa877b0dec1be88d887770de447043b18922122421780d508510e662ca859100661ff42a587d08727199c32a4357882e0d4e525834c863b10741a642fd8cce195427342e386e2064216ec5a10be50a2e3f8879909ba1fb2142c1f903e1097e00081f30bfa167211dc3e3032108ce30d832c8463155453d83b8845b03340bf810a835f180c2aa860b0cf90646196817d8002186433a859882f719d455a416b82fe02aa0b4c6750ca5059e1b8834c82bb29c40e0414187be0cb209fc54f0a9a009a09dc58f004e1e8c2a68792827309bc0e041378efa152c3c04133947a07c208ec4e109be00ca049c0930d96025436940938122024c3a8411382de03e604d8001149216fa06fc27704b60bb408240db87462aba064c3a9088a127a063c58d09f902ee0cc816a81730c7c130820e813f035c1e14079880a11b41d2849e80eb12e427c406b80d61b5411986e280d708f411887a88073162421e85190ad9009e03c80750072011c04685910b1e1abc019831d09220c4404f8027017a003c37380c9032a08f41d080b90e8e170c0b3813700d604e434581210fba1dbc40085e705be116c0bd409f8b22163c05d849709220f743fb831d062e047c383809f0e8e037442f409f8622163c2c88491063a01d401c80470d5e027c0b34075803e008c03a4079817616442c7831b062201e40638021041e04ec3c3888d106607e445b40c78922126c063836f0072013c2c8858f0f161d1c064c0bb0b22163c357849709220f743fb885f01ba1b6438340c78b2201e42ca831b0622135c10781e501f501e62c7859100f20c6c2ca83110616135c1078ac90e02089c3e687ac80f3126c18d831d019600e42c8859509220c44185836f009e12f43dd8381014e29a411387010ce5014e2fa81be8077083c0294039807600e451a833b00eb02ec2c8858f063a))) (q (q (ReplayFast.packedGroup 6 0x164c46940f78602065c0cc80f68a930c3c24985930a760c042a4854d11a5152646684a5061e124c2c9853b11a60c042458315032e066418783190612152405a853d0972140426884cf1116127424984a304160c8c1b7473994a2172c0004705832e066439c45938e0a15fc18081970332127452d88c706460c844618683117e0ddc2c946df833a065c3b086df011e1e5a30bc4b90a0213ca301c3ed0785031e11e80c68baf100430b4519897a012c1b4835a8603065c0cc814910f505de0ce819b03ca00fa0bac1e50365056629f84ae82af14fc25841118c060cb207fc37b043201aa07ec175074208f428c830102ae056407f85d701fa05bc0884175847a05dc0ba8173060203fc2eb873e85cb065c3aa819905ce0b9405a85290f711d0e28585388e63035c12d852d013d15360cb81990252049c2a687188deb065c0cc8759024a1cc20afc1970332057a376c1970332066c37681250de91cfe07e815302211ce639f81230ecd1cd60cb819903361bdc09186f08a97065c0cc854f0a9603da2a4c197033215240afc15f0eb51a4e13e84bf0d261ccc12b469384fa15fc298829904fa071c13e857f0a6212fc39a82b30d26144425581d7094613c40d58ab306460c8424e838c8e6b09f412d8733801a128a349c2ad0d260b6412a472993820f2c4b0472381a60aac12c471b8432138a383c333074a0cd216dc2db047e083a382c4bb0ac51c061fd841b153d1bf625d856f0ac10b4e29d82d304ca1942293c37b06a5126e1348526881f034c12c828f04b50e8e17481b7093606d2185c3a306160f0c20783c08dcf0acc13c86528dcb007c51746e381a62b12370c57f09e11b760ce819701491b5e0ce81970702029236ac33700811b4e29f85228d8714fc25a46ad833a066c0e5802b008a202a353c37101491a5e2ab853c876b03741da4693855a156a339c293038d199614a828f038d1976011820b036d18f6026817f096e03340a28449017518be19d83308c5b0de40c84619851e06d22f0c00b0492090405345bd86420c8c1d2838c8b2b0e7421d858288ef11dc0c645938d2e1a9c0928692841310242018332840f082410181aa8403080410381aa8b23011c10f80a305e607221acc04f07020d6227bc3350a5a13da0e9c3e3076900ee0e98021038a06d401d858f838e0bc4147802681931194064458d882e18f22bdc4530175113e22780ba83c300840f081b48a2308840e444ff83aa071a27ac4170771137e239853c8063043c0184487882e121a26ec4210785032620280c889b70dec1a6449f888a0dba24dc2910921040e179810308e2063224bc37b069a16f404d4491848a0b3c0d54489833a066c01081d3007d11fe1f18a6688f7134426982d908a214ea207c40308da06ba1f7c57f0a5d0eee210835a873709a412a439981a20fc41df432f8152029c238810305e601340c4429f881e0a7c08f431f87ea0cd218dc50106220be427843118a0213d2185c44508960f02168c50109a507660ec8275038d009e01386728593009c31642b5804e0ad2064c027019101e601380788173009c05c414b804e052a143c0270af5094601382d0835f009c24f41ab804e0c7a07bc0f70ed1057e092873282871c243a681270e9104fe05e804082770aa40f9411d866e0ca207dc04d0a1d03de3ea81230e81038e20e82a914e9032e00f84de813b10641db407386f2166a01dc02103a606ca013c02704220c6c185803b0592089c0398371059223045358898807700ec3808a6111a222ac2ca8593095e0cec40c84b1004e00ec0e18211092e12443e283d510be194c15085dd145901ce2ca858f0b5d01c6137825d04ad01be25c84a280d718641a4403b804e16542c7831b0616089c2f0822480730e043574033835e07ca013c027097a00ca01bc21b037900ce058815e804f009c0af8321094612ec46a402787de232401b8033004e09440d5402782be009c24485470b2a1644248803b09b61e9c2a480390f3d00ee0af849b07de122401b80330722034c2a38321028603ec37e827d013900e651b8428806f009c2a385950b220c4418582b901ee00dc09f85490fb213743c840378b220e6426e83bb0f1d00ce0af83210b26163c069804d001e00cc053832f0a5d00ce24d831b006600ec01080ca806716542c8847a804f057c51b854706160c4409d82b90dfa093c24884890852034c013803302be0c842ca85930b1e125c01b808d009a003c07d805507aa01bc038807b00d600e427f855d08fe1b8436b86e50d86038c143858c8073199432e80ff027a03f437080390dad01be02a8027006616542c8858f09ae01cc037843f073601ac27f86650c5e0d9a07dc5950b22126c248836f007603ec26b403781a6009c0af83ef0b1e126c24884890722047413e81ab013a1e8c3c4879d06de00dc2888073068a238a18bc13d0aed0276190831b062e01240078023003e027209dc5930b1e04ec298447b80de01c426b413b87de151c0af8491091228dc13e84290f9a04ea1ddc4dd07750a2e5208600823b04742ca85930b1e0a2a1ddc54b0f4106ae18d831706220c2c42386d5152103ee0d580fa865f16542c9832f095d057e356815f0da50e5620b839482f30b740df415f88f60fbc35688dd059222840bc88530b261654257849b09120e2c523815e82f30eec0bc447b8d5a) (ReplayFast.packedGroup 6 0x18a42ed85c08a730544075435b884e0d6a272c57909c910062d084008a6b02f40414517843219b228ac59f0261143617882248193057c06444df8a660d6617a84de81930d641c0833101920cd2209c0d70825142e067895a899b035c4b643b787960eda264c37906a50f6e06783da898f033c4c4447d86f228e223bc35f019511ae1f185c088b7110448c418988ea06220a0c371028111662bf85628883006c00c8960887f00644b34439925200644b941d38796074a21bc0d7137a10d600e896c8867265400e895c8637002418d835c886325c400e89c0882b0df410d81128827033c4c544018c02181a1cec37107390f6e069897887b302f404040e9821a03a21e9c1cb007d0f3e1f1817a8777106411a43b38906123c1c543a1823600fa18dc009017a0c6c23580a4873f005c00e88ee8637002418d439d8422291a1cdc3e306590d9610b866c866707d4065431b817a291c05282f785ee062218bc4190abe18ec1d9411b8232046c20680428623020404284530d110c2e1b681ae860306640ce808085ff0b3432942f984fe1902172c53501110b8617c853085bf0ba417581c88597120c24283dc8593123c24a83dc841b0efc10683c2831b0bdc0c6420d88860f72102c20d040a06aa163c0d704fa095a161c0d704ad0afe1548a1e857b0a84328416188420584185835c85770cec19942a588322932146c3db091a0f62144c26f0a6508f61b8821109f10326064835c847305440fa8088846b18dc1db41938326175a0ffc049059105de0108176816f08f405b41fd8522186209fc01f027d074625f86e0832b12e4188418f89720c6a0b0c4c307750496067812482bf013c36b415d85f611da01dc4890075056e06b83be807b103401e415584d20e6c12b82a1000a19d20a1c50109610406166826c818f0df410d815c816f0e8405b8101018d04de21984830861049e14181c8824b09fc12b40fd847e089207bc023157d03b6234853c816b0c040ce8197031e06640cd81370a161bf40e8812502c2162c09380ed0d4a1d5437f86db0472100405a846301ee0b1c161815b02aa0b2c3be87b10faa147c26687cf0f9616542d483ce81ef04940cb80ed0eaa066418081370dfa1a9411c80b505ce07440b0819b0dfe0a34200819d0db6162c285818f01ee1df411a860e81ef0494076818f0602065c3aa819d0db6049c0cd86ff03a205842c5828d033204dc37e86a5047202d4173840101fa1f44231850b0992132c07b87cb088215b41ce831681db049c0e8812502c204dc28583010e6a100414680ed05fe03da076c301024a063c0e88161024e0afc39a828d033a065c09186cb033204dc37e8699047202d417080ed0512162c26384c90ebe050c0438059046a20d42b582a90b5607f2076c58b047a0e84076412783a204940b0858b026e1bf42858301033a065c0c7819903361a5439686bf0de21c4c200828d047202d42318127057a0b0415d871f0e821c9c266851f0e6e1cec3338594824f057c0cb8199024a1c4c18081370dfa1a5411c80b508c61cb416f81d102c2066c378828d0802067435f858b0a16063c0ff8235047a049c38f828901ee132c0ca8737027a0e7421f857683ff162c0c7860e82bf065c0cc8301026e1bf40928695047202d4396871305be07440b0819b0de20a34200858b0a16063c152854b0c1e049e0cc819d0d7e1cb41808235047a1c7c2648288824b04dc37e83010916065c0cc8309024a049c094869102be153c0ff80b482bf0c040928127032e066c0cc81290dd2074438b828d0802162c0ce86b5026e1bf4285848b031e0c240af870f073a10d429c866f0ce216b4324855d08b21c5405a85010a79057e0cb819b03321ba438b828d0802142c29c8199033a065c35a86690cde04f42d6839f0e32131c2ae8714824b074409b850b060206740cc86ed0dea100414681250d720b941b2872b0a7219a4337813d0b5a157439784c702be0e7e21b856686cb065c0cc870d08b6067435c86ed051a10042c5818f073a10d43df42e5832e0664092870d08b6067435c83010dda074437a828d0802162c09b850b031e104c172872b073a1efa172c3010826065c0cc81250e1a116c0ce86b90dda074437a84010b1604dc285818f05ca19a4338813d0c920e8439784c70996057c38e856c85cb0c0437681d10dea0a342008743026d049618086ed03a21bd414684010b1606740cb818f024a10e436382e502be0e7c20e841506ca1d4c263847d0ead0d961ce80590aee16941b2439f832e067436381370dfa142c18081990a7219bc2d6855d0eae131c26480870ea6050c02d883485cb0c0437681d10dea0a3420081370a160bfa144c19703321cf409187648473122c18481ff80de14f20e8c53f026f0c54187849306320c242c9853b119a12942a480f70a1a145c0b08137111e074413687b083a30c04154888682c30c0438287d2826f233418784930b2614ec2a480f70a2a145c2c484a5060206740cb818f0332066c1e980b50a9a1cb437f86db05ca1ec416581610eea12b40f281370f9200b440f4161847200ac144856b02c2074209bc19d0db6066439680f7095a12ac0d487c90fa204dc1cf805703fd15360cb81990602164c2a488cd061e124c29d80f70a2a0f4c05a854b0a990f4e24c848b09260c2429e84b909460c941e986a88a9b)) (q (ReplayFast.packedGroup 6 0x17ec5158329065a0cdc01680f10082204a1c7c3190612089c0cc819b11b60e3c43087250df6036428b428b8722235c14588da87230de41be88de871b0c641848227091612741c581970332066c45788b3115a21a442d83790b361c9437d874f01b203c40c84315832e066c082810704de0f7c0f688b3018e22b20f6c607144a185208ec19d032e122c24e838b06320c2411380a9108221441c8884481ff002c037407384fe0412035c897005622fc039806b03ea06740cb80a3014a0844274837109de03fc08e80b50542229c0f6866f0bf504762458493023a28fc215411d832e06640a28a3f0dbd03fe039819d032e028c03580a509de1cca047c19703321c94047871080e700ac245849d071a0c2407e819500d700ac036848b062a06740cc830f093a0c64184819b0716089c36e820b00d622bc4598a91115a2114415828b04361c9436880af00b2205403980210da901ae036820b09161274015838b0dba0c64184822703ea06740cc80ff00d6047446d889f10a220c41bc82150d59047603583190612089c0ce8199051604744208821042e1ab639280590da1047618c8309044e06740cc819b0b3607bc39286fb0da217ec02c8a2b144620a441781bd023a1ab207fc48b093a0e2c3b488de80d701ac42580ff11b51da60cc819b11ae2274426837d0436100439286fb01b2218a1e9c48b061e124c18483d2805700ac46383f3864201ba015c32109160c3c249830907e600ac02684a309760f4e15c842f016900ae0fa802b07a50fce0fa802b06320c2426c8227033a065c05183d3908a21041c8c839042e07bc2fd8a230c0206740cd85dd06ca1d14407801107a500ae1908a5b0916127426c808d07220fcc184848b09b2127404683910b360c6411381f5032e06641878493085202d404982a10572034c0a38003005609bc3b481ed115e22c420b88b88ed317ec5118a55112d00ae036859b03ea06740cd8257035200fc01581ef0ebb180442e85dd102d1b7e245849308560adc214459b862a0c3c18c83090b3500ae245849d09b202341c883190612089c18a830f115e2054548837b043600aa2cdc21904362a42015c19d03361bec368802b0ee1024e0ce819701261b7a145c37706f6212a03ec28b03dd01b60368319061e083c0fa859b0016012452d807c8b37230c453819d032e06640418005000e128c25d84b90ebe01f44638411028a0a840f886010c4e0d341b8837b014a212203ec48b092610bc3af406d86320c3c107806d00fa0d7c3ae8817118606740cd8041066e0cec45f80730b3621241b886dc8ebb222400b81f506be230c453855f0b4218a4300875c8ecf0df4196476587c62b1a3afc0b50932122c0cb830f093a0c243af47618b4601a23afc2b901a607fa3aec34b03e21d6e20882a1016901ae3ad88511082085c1bb806a8eb70de407f806b042a227a2edc6390c4e176c1dc475985de0ae217fc27d05fe0b1a3abc27d089b071c12081c88807100c22681ae8eab0124025842e88a30dbc22884d08ea7140425947518096003a3a6c0210365197e134865e8e930b5c227474780320b123a2c21703791d0e25c850308f511a62b784bb0dfa156c234844308551d06006825704b20a44128473f8506071a262c321098a128a39ec73d0e7e106420d8a028e7f282420e89fc8e7b269c4d08417133d1cee4ed8999083a276239bc0d707811cd6130827305851cbe13481b08e5b09fc29b472b84fe042a393c27d0a6d1c7e4e889d50796258a138c271052e041238ec0d3028a0bcc12d418981460624053465f87460962262c0210cbe079426281b28aa3105c2a8471993c6086c4e4471788361452230ca8508c115ee0fa81cb036101ee03d857a806300540184161898605821adc05106b5092e00f80bd0085053e125829503d1026e04d8411054205b40a74471864228ba1c3c0bd008e13f41c380a5148e11c417b4715867612d2064c4bd01911c360ed81c68e0b08441b881948deb0cec2ea46f183ca00840da46ed86461f1a374c3810669032602780c88cd319a433746e18ade2a6a36dc501095d0b96002800905c91b5e2b784d08d97298c195466f9456288c194866f03790d6e261835a8d8f0974528421f8502087c0e446bf882e0ddc23f446b8c6e11aa35cc4c10945148629f85208d53079407b4333866607ba352c4b909a91a662b784ce8d2b072c361469188320d3228cc00d01650b9628c836904160b9432e46898bca18ea1acc53f06b11a16134865c8ceb084409d4671801a01ba337c1cb0d0919a627d84e284431404110466785ba2952324ca9d14b1186616e86148c1f043c07945d782de04c22e8c21903e517262af8ac70c52176a2e0c41906a516b62d3853a8a4f105c29345ab801a296a2d4c46f0a79164e29f85930a4611341ea452f8b5211e228ac16f0a2a11e226fc4df0a5d16a62e880f48b4b14fc29845958432097a2c4c2170b4217cc30085888b2714fc292458f81a6257a0aac26f02a9162e10b858983de18140de456b8a7e14ba288c2a90a9d13de20e834a83ab0e1c31741c5838a07540da858f03650d66299852f06b20cd2110c387044213dc28845678aca126a2a7c5a3143d0c2e1b5830a8a9b07d423b41138432044a1f9c3ed06690e161f983850669152e23880a486db0db4041454983ea172229dc4190c76) (q (ReplayFast.packedGroup 6 0x212202cc05b00b21b54416405b80b610440cb819900d6024c02b8499091606740cb8199093a124c1b7802b03fe0014326406b80b6015c24e849310f601ac1b788c30056107435d8a5b11a501ae43d806b06e2016c20880b5061e0c2415c84c306ba012c02780dd105901ce25e8323094501ae249849d00ae01ac1b7855f0c3a016c2088073012a021c0af88bf03220e6c1ef809f1189025602d8411032e0664049c0510239021e424806b024620b2035c06b00b2230a035c05706be179a02dc05b105a015c1b4806b00ae0d7c52688c280d7217400a801d102e05dc444406590ba02340cb819906320c240cd8015003a205c4448489114e089444b82150e160364379405b8daa016c4628065117e124c24e805700aa0dbc211887b02be0372032c06500b62314249849d00ae01541b7842301ae12f421084dd016a0f7c1508607009e0b8c1ae4065914e124c24e805700aa0dbc02d88c508461b7c04a860680b701ac36a80730926127402b806b00aa0dbc02d815f0eca22fa02dc09300ae01ac02a8493093a0dbc02d884906be07d40328817010e1b54078409380ae01ac02d835f03ea21ec36a867f10b9021e187831906120d441aa8093041e1224112405b8926127402b806b00aa0dbc1d78073010e0144027835510f621240b7805a810f02a4249849d00ae01ac02a836f033a065c095815f117e05c4052808700e505c600d8013111205d440b412b80d61b54035884901e2048e095887a81e301ac249849d00ae01541b78123069e03c2091c19703320476069814681e303c403940a98926127402b806b00aa0dbc03981970332004400180050152051c1a780f1958e0f7c1f18335117d02a6008806b10f602a406ec12b109102a600180110926127402b806b00aa0dbc039819d032e057c05288bf010f0dc411d406b8932122c0cb849d105a01ac0548087005601b400280dd03fe21ea036c073033a0664326830110f6011c03640dd905a01cc054808702de2124023806b1186015c1af819d032e0044052837114960d1a054c49300d620b41d7848b032e0664215842900921b8a043c3af00b501ae02c882c80b706640cb871303361bdc24c849310ba0f5406e876280b30da402bc06b14ba122c2498515023a10ac06b8411033a066428688490056021c41686d500e621ec02c817102e6230c4538809032e08342af85a105420a8c09186290c02096c02b834b069a03c41b0836306e202a410881ef03ee016c0c986bd0a561b0208ec19d033201ac28688490056021c41686d51186229c28a8499092610bc08e83dd1189015e0ce81990336015c375805b0d6110be21780b48a1b145443d807302de00ac02c412b8a1a04aa02cc19d0332021c02c882c8a2b01ac461819703320c6418486e3056e002c024804d005602d441688490daa1b3a286c15310b904ae03984790b3e04aa09cc54f042e0b141508a2300bf04e412d405980be016202bc1990336015c377442f85420832096c2a104bd015e0ce819b0df2015c359412b82de04ac3ad812c80bf06740cb819900be1c3c02b86c880bf06740cb819900be016c35a43dd8e6e1b841ee43d3804205d2196c41d1499023e20e851480d701ac453406d82de2122035c08f091606740cc849300d620b4043875f0eaa07d428b875d03e101ae04786d5065a0f4c46180d300da21240358411041b06740cb855f04be18a4108834d06e202a2036c32d07a601b436a808f041901660ce819703321d2c38480590d890cb6047809510920c8c36a820d84be086403788c6812b057c45f804f091606740cb83190612029405183710706084429e822703e617ec515832d07be1c9a047c48b09260a8405a809501ae1944329842f0eaa1b7c21186b70df600ac13780d700e6126418c882d11122124461826910ba083400c83df0abe17dc3148817011e122428646fb854202d404a80d7085e122c24987550dbe108c35b802b064a0c64184882d1092230c00d86cf94961b3a36fc87b11a60aa4453442f8916124c15080b5032e066404a80d7028a10bc216c325016504b60b7812c812b02d424581970332124c216842901a60252230c46107ad1b7600e8ac68dab006442e46d18b4219ea367c08f00de08aa366c1cb0e5d108e06a84228d77002c00383008847065c0cc842280e701cc43646b7832e066402681448847108c02881468d5b034c390460780e621ec424851510d917d613781788b7f072c0bc45a38bea07022cdc2dd0379145e0ce8199003e020a27fc37b0d2101ae0cb819900d513a615083cd803607e434043918b4604ea039c0cf00e50e3e19186b8811f10441a5834d06e2023a1c6c26f0542194a18ac1cd03790a2e0e68178823b21ec20c88c2812b01440a2409183960cdc0294073832e066c039408f833a065c0478091023a017c36280950d9904760ce819703321adc04a86b48123065c0cc805b01220164384408f823a0164047411d833a0664367805f0d7501b624581970332124c005800d064a10a40a3402b805601b407fc27d09fd01ae0268146805700ac07f806a805b0d7c099402b80d600ac0fa811d0012065c0cd802d020e0c541ef889d1126227c44d85bf0b360f32016c19d032e122c24e838b06320c2411380a9023a0a2c1c6838f005a085410c889e805b000c0ce8197033607bc37d86d10e9e) (ReplayFast.packedGroup 6 0xc7c1fa84eb0ad5137e18f83f509bd180e31b818a80bf0a8402f4301860214c21f6c5f7134226544cd832500de268c4cf80d70c0626741f685d68c3f025413f83548c07085c30783770bf618841a681f308220a8404f845504b50fb61f680ed0c0517de4ca899f133612ec058899d066a268c1bb82170bee17ec52b81a50589185613f85328c1f085c1bb85f68a4714fc2b780cd0a460acc2da43358afe14040d7861706e2084433785fb0c4207cc19a834c8c0f12ec10b83770bee17ec31081f314ae0d241a682a103ea0d7c2088a990456142424a45f782d219a22f8c1cd05bb0b743a245e78e6e056c20883df1475019615d83df00c916c620885b0857b097415e45d7894a26922dac4bb06ba098c133851d0a121b5c258812b112116ce19b824a8b5f0d7c2d745b187be027a0ebc1cb0ea5049e39f8127024a02540eb84c285c31604298427584ea02a417081c882bf09f40af45af83ea0b422d6c26704b10a061fa828088c7150c136426b84d6118c054850902ad155e06b850f0ca614c42ab875888170b2c35041078586041c328440980221722018c1bf0be616cc2da80310cae183a020c40b08120102257c541067e12ba0c2c185014901ee03d89ce86b707e41ad41ed834a07b22c3c37706a515f6544818a8aeb0f7c1b884868adb07e42f64405881210140ad456982a606622a7ca250e89152e154813b151e175a103c4b905a20654280818f023a081a296c2a90a5911f61f1847c8a5b106c11845218542096a28fc309158d145e20d82a907f608c431a85790bfa19d427c451585521c5a287c25b059a095a213c4270036004c47d44279232005c47341b3836602a21adc217144e295a0ffc24503fd0d6649480d3122e19c449283590c020afc48e435981a6245c06b89231252106c48780cf122a18e41fd83b707be0f8c4938359123d013e06b804e80f7275c20b89d0806b096c29680348007001400182b70b860d6c213807b0299143653c860d0c29035639b80d50ca21d240a644d3803e020a0afc15f04ad130e14a81c4804f0a5c01344b5852e047a24ec04d01550fde20283f689230c1c24842d189720b42041c3230ea1020610a859a805b020404181f5005912661bd821914e9125612d856104b20b6414780a88927043409f429b85360462248c24903110a6e14d8672891b006423c448b8b5a04ea244c1cd006111ce00b88f688df16b4034446d88320eda234c0cf12fd0cd6150841102ed0bb617680a2814f002419a854b014d10be234842f128111a638c82150432274a076c53f0ad614cc17a80ec82bf057c12d44678a0a12c2231c26b03c6077c05440f381e617c40e042838506042a22fc259020e095a1d6c53f02ae12d41d68340819b11a41ae406b819a01aa140c0cf050109c6067827088b70ac438e404b8646012a173c46305cd0256067809488b314cc237853084d709ac2ba86d2865728ac1958a230b9e03cc01781be889b00140b043398876187c19c4443803a116a1f3c46d08de13c21c5c46d016a0f9c1c5442f885e253a21ec4a512b110be10b8942885712944f4420f814a0e24107436f839a0bde0fc82f685f70f141ae42ef894a282a107c37f016906a6246849506dd01fe16a80d903520034005830705de0bec107807f02890d762b78520858f0b1c13e835c860315fc3ac4281864209fc04a8301094509d614082750151099e13182670151108e21286870b860adc28f87310069108620d864908ad066603482a90331012e025802305ca003a203c5010396055a201c64b13510f7602380bd0311070e12082f10386089a02bc01500ad0bde3a28a2514ad029e05282f7014d0efe192806e8747263c4c583cb12b50da621e856c855f0abc2ad43678b0e117c2be42e785ce15a203dc2d700f50d8e069802a86bb057c32943558a6614c417785a882bf11340e486650389013e027815e86a309f4320434f803a23b20c6c33b11fd028623a80a103190d1e0678109053e14ca18cc0470c890c3e06b802a8617101c116416b82d6050411641238152048c0d9c1df03650c2618488ef0026243a184c019002a239a181c905002a25b206ec37d022502fe023817f019a02fc05480dd0c8502fe023821d017e028a104c3ed07860efc19a870708ce110c10480b486030cd429b847305de13ac34b42eb80321ce2171c303061a089216dc16f07c61c0215ac3fd01310a8e546894c853b034c12c840f004d0a1e2bf84bf09e508ae159856305ea096a106c303061a08aa103c4cf05b6134a102c00b0a1d00ae0158660840312cc257824103ff0a7405441c5859a0bac05441af8a0216ba0d5c377042e29d203ac55503e615e41088074820b05fc082419d83f2006c336419b8e5226f20ccc6010b6e04ba0cbc5b106cd064e2de819480670aa40194177897e11620bac007094500ae015865e82e700ac201417180560c2a0b0c02b0389057e0158160825700ac10241238056080208ec02b040d041e01583a281e300ac24840278056009a06ec02b056901e60158078817300ac05c40d980560a1a05ac02b035d02a601581aa812b09fc12d409386f205f2043c01f156d01b6067872a80d705fc11681070526047a032c417158d016e1bb831c80b3105c1a54057821e18fc2ce80e48057015c24e849300b6004402c836f00560c04036804700ca))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc1f185a104760b142f983710b9e070407a814b842205b424e40cd846600d205fc6410b860a3c026817f04ee033405f8087017a052c0e180a28467190413785c3094a08cc2d085f3037e072c09c80ef13f227dc1738142846703bc4ee418d94ba063401a42058296021a0c6c6410b860adc252818c829702f400f86410b860a3c15b804d04960e8419f833d02fe12dc102814b0dc506361d88a00819b0adc2e1804d02fe18f416b86e2806b03341cf800f019a006c00e8035086a0c94372890e819b294c119818d006a29744f08327094a281c06680f982722812066c501097603341ae856f0dae0acc15684cf0ab203e2143c1cb0b6508ce52e803513c2168402f8a050c9e140425d80cd06ba15bc36b82b3055a133c07c844b067e0f520c6c0ef006a27d44ee80c7864a04e403789f6806b00d40c680c6840308742828286831b007452e828112d603bc4b48093066a25ba063ca5d050200d4063818d054a0d7c20c835306e21684300855f0c76024c100821b832a15241684201875e25bc23685231415063601a80c714ba0a04077818d01de08020c6c501031a25a2100c3f513ed063625d855f054a18ec1af846d099e15bc4fc40c794ba031c0c6896b0abe18ec1d7898903a6148c50041ed8b42017c4ff418d81de27ca063c0350b42017c52e83af13fe049404a827f0afe148c15684630a6100d60568035018e29741408419031a157c31d81ed12ce0edc4f241ed8abe18a429b82c512fe278c1e78141066e1a520c6ca5d050227740c68966818f29743328a5d075e148a01ac96703da297414080c7031a00d2063ca5d050210642af863b0c520edc29b827f13c6031c4f2418d8a7617542f2818c806b297414083bb078a0f2c01a41ed94ba277a0e8c53f04d9003e2d5800e82cf005c1a740fd845e1a7201ac35d13d1003e01a845514ba003c1408035015a190413781ec81b712fc2bf816702ed02661bc8501042a19bc2fd862103de16bc1a4403594ba003c14082b70c8206e406d809901fa297400782810b86190415b83b1006a0744303843c83a312944a340fd94ba003c14085c30c820adc1d88099006a03bc119403594ba003c14082b70c8206e401a80db80de140413c8177050e074420f82e30b7a080201ac00f14ba0a04320826f01b618641938035056e170c0dc8229045e0ec432584bb06f22974140864104de0adc11d8619012a128c4c2821b0d39036e0078a5d0502170c32082b7037203bc1c9850104f205dc0e8828701fa036c16843b1897616d42b782f50ab50e4e07784bb037208a41178279094616d421582150d3a0dec2eb409994a6026201ac679084a108c2e18641056e00d414783ee8133297404c894a85cf14741ae40c78afe169204cc56b14ba27f452e800f0502190415b8099150615fc0bb8617035e107c2808abb0b7a12ca04cc54704de026430c89ea81330df410d8a55018e17cc2f783e307fa0e4c2f6871b01320ffc273855d07620b9a2f6c095130115ae52e856b01de25522b5ca5d0ad617b430489f28bdb03bc508456b94ba003c140864104de199a007c5ab001d14de1bb86908a1b0ddc30a44ff894a263a272c06f131900de03789fe801f294c01b800f08ab007449a409386ee024c02f42fb8a7e15ac22a8530806f003c21a800f14ba0bec01b44a9834a068c2f642fb803a04a41bc841912ce05f6520831a806f00dc0078609021900de0078a5d025200dc25d80b113ed04a600e896a821b00744b440938c4e1a4201bc4ff0c42288c0d18036801f0bec4a6850d14ba0bec0be8093066e0b142af865b001e075c0a0400f8c5a0f7c1bc800f06f204344f789830436139c2bc872c801f08541a9800f0252097a1f7c57304d905f616284a5142e139450a817d0d2a050217dc3ef14ba252c25283bb05f625421f7ca5d0cae14320bec33702fa05ec1b883df03a212a41f744e58b421964162837d0436199c0c8866f04de0f7c27d84e50a6d199625289ec8cbf106426444158976105232bc5a10636157c31489df06f21a42286c50d01de2522286c0ef0b420c6c4ee4233894a255a0ffc4a5140103e63a981ff0db501461be82330635000e02880d30005003e10a80f880070c8c001800e8a07004c09c441584ce140c36b431b8be618042864041817a0102086c945082a27ba056c01d12cd0186191831b0dc9017e30085f3042e017c50f4045821a018405680448c9f1294503464b894a27c2324c06f129d191625289e48c6f15bc13641a18802068404045d7894a284a2c3c01b12390bfe20b85868503267c17f82810bae267432189a70c8a268c25c86368c8b1afc09389788c8712ec31bc73302bd175e17f84330162267c1d784bb0e7a172217fc9a114a62654140827d05fe194c3ac85310a7e175a30ac1910c9e0d4a2fbc3771442193c1a641db83b61c5227cc01d0b410a0614089968283288c515857f097e06fc0de826f04222a040a084f88b2f09c413644eb882e1d9226fc35504b50fb630782c4850317dc1f683af133e1cf4140448987be13d21f0c06f13450c7e29f831f09bd0a064ca85d70a7e269c4ca895d08660a044ce8765158e25e419cc3df0c290a0643c887d064e0a044bc82c507ae0d4c2af8ac70b2e188c1b8845d0c760f841a5862f03160e5c19c848911f10fd61628365144606843a2431f8162) (ReplayFast.packedGroup 6 0x20e3218082843f007400b88f283d701444d9413b8ae60aba053c1eb0d35020e10f89e10276057c10f822101060e44069828101a604dc21a80cf141227f420984cd0e7a0aa413d8923014e0a6c1c289050422043c0e482530dfd0e46064813a870b28241c889a08277057c338821f13c2087c22a815f01a601cc14089f5040a04ec50c8a1512ee10742af84f9089618a430083d709ee176422b413b84fa07241088a0902761804313805b0709020e04189c688ef107427b845786be00221c2c4f912e9087e22b8221090611dc1408489070a087c13e853d038e14c429f84ad0baa07fa244c083137d11de064845782be1244069873d08ae27ec4ee89f3050200ce13e85c70065115e0af8491001a01bc069873d019e1124140827d0392084422b847707c60fec31a85fd02760ec423589de88ef11a401984c688af25cc22b8990806704ec01986010af218e42448726869711dc1a544918a32057a22bc01d0ec908e600d801d122100260028009055201a411c812e84ef115c537806880eb09dc03a448b8d7e249222ac0511389112e4bb827b12610b5e05e801f007d09ee0fc85688107020c07a84d9089105f60b68411159505be22582808107136422480ef010503a60b782d6810726f44d8817d091609ec4e18083068626a4140821708aa0dec0714083938626a410b8455092200441a389bb132a020c20d854b01d112461c8899488ab24cc49c841b092105f613d848b08aa05f44db893d082e0dec1d8835282fb034c4d489c3082e05f449f44559362122c4d489bb01a6112c1a384d30115112e069813884f7122c224827b089626c41a18281138614ec2d382bf135109ee22483210d5a004413d845504f6112419086ad0022034c2458437027226ba13dc44904f603244da427b88920c84356801101a6122c064827a8917125424189b106860a04224827d13860724108848a892b120c24a815f136203a449f89c3132a086420d854a892b11244dd838106621ba413e821f038e16a455442d985b218da249c41709230aa415f86010b6e18e4097845701c214420bec37b02f9120e069815e88c7106453b4455886e26da225c9bb0192112602889b885fb292c02d42fb861a09b20e0c1c105f60bf42f7401380260d4a1f6c3770b81014601485ab00a10e361bb85d280a300a406b89bf005226c44de89c301a603a44ca83e308360aa41fd852d14ce18d4270868c805326fc4d883ed08c600a40af893f13520e342d8805087db118c01483ed064a1b941a3819186ee11540c843ed864a14340088a2f084d0df615486d10aa909ee09c89ac805326fc4de8029136225ec1f1827b13761afc51d8a211386106430e899514e619041378a1d02be26a213dc97b07c6057c4d48051127e112c376409382da1a9a014c9bd08c60ddc014844913260ec42e0402988c60d0c014827b08920a0404989a88507099c12b427b84f61c32014c9bf1362118c0148377137a25ec045823a8053118c1bb8343137a23ec14182810a6e17043108a2b14460ca4014874509050a0e2318283011624fc1be85a10abe0b1402486010c5229b404d4283850626a404583ec8357105c0d5428382fe0ddc141808b0321120e09389a888c701cc4dd437d923223ec49f837d0432110a141c3df0505118620c847c871b0ddc1a68621144606ac1c68a1c88ab16c41a944518bfa188c04d444b802204e2224c2f90201111e20b8498888b14fc26f41d38d12074a221c01308c111061be823a85fb15e417e43558a7e0d52080c61f024a02542a1853f02010c2e20d8a7684c709cc131427181a6049413f817f04e20c2a168c50108a20b4204dc4db06f6086404d85d0887b0aec2ba862e886f105c2e441db85761c3429581da886329bc50f442b808e11142248534883f054c02b440b883a10061548a7687ff10741548a5884c7098c12b41dd81ae04e2090c1dd0e99029e09080bd014e16441b883dd0422038a1fec021061d02ce19080b287e3248400d89ba8207040c12d43ef898a0c22081c10302910c16136830505710f5604f840b02b50f3e4bd801d12b50ed600e896e876302b44d84399921600544b94393952623f2045c39f01150cf619e89c286db115449f434f91fa004c48d43478882110c487433f921a006449a433d802e007447a4335883a152a18ec5f30c02162a040c4010c0a0202171c4ff12f50b5e10c8496854b07d4366427786e20c72125c22b092908ce12084908213120c08442098b0e26c2102c19f086d070e25d86d6831b0904261400f833e003a0a5c27f068d042622381730e6d03d606b8208811f0aa404740e9819e25ea066c3f1073204241e280e880cf247437288fe801f16ac0074041866e124a01ac01d002e23c2007ca5300ce007400d8011001e00d4026839f121e02f425280410861019e033803501ea03340c688ff02720cd448340cd806a033407ac1cd0bea1902066c0ef120102fe22583d480830d7402083d502ca0db2033c0cd031a00d4320826f001e02fc03380f5124616fc10240f5801e00d406680bf094a190413782b70b861684162824b0be6173c1f1823b038203d41b8814a80cf19042e182b700ce12941d88a0680cf190413785c3056e070c0fc826f0abe0f5c252863b0b3208cc12583e304761d942f483b5068a019a125c3b1131d08ce1d889708387)) (q (ReplayFast.packedGroup 6 0x72c0ef825d04ca02a402b89a10b120f5c03a8a0480af00bc02480d30562015c4a68099155a28141a285ee80af01244828183159605140a8816500ae10a44c5848508ca01aa047c02f13fa00bc504802f12da023c01080e5005e0c2c1e9811d03ea00841b28081140a253425c85010b02088c279408f811e001c017830b13ea0b14307806f1409023e0178a07005e248c04780af93421cf4200408f805e24144fa8923011e262c073894d015e026450240e781ca027c31e82b10365039613081e30369023e069802f061606e4087863f04fa1674026808f08be054404f826108b606ca070c27701c2066203bc2a300ed000610a8611000103561e5860280bb04cc3b0805d0331033600c87470b42288c3008155037d01d615485fd0c4619dc03a40c78e0a097a03bc92b125e24b447489130836037202dc41701b900be03b802f013e016c06b82b70d0e109433c80d5089e0134081405b805e1cd41d1826b005e027c07a8735074606cc054811d0042016c28484b1096615041a0848f07520b4c26b409f84ca1c8a02dc1ad03be1c8c054404f84061d0a022c3c5093500be022899b008a03d44ee8077008a0b7c017891d009e259a022c0f5008a26740178045064a016c4ae8077122e0064073405b80b601cc4cf405b864a0d0c1f083fd0042048c30d831c808b011406b80f500ee0cc4063404f8de207941e9825d013d0116017805b009e011202fc0a9023a0482022c0d7004201dc19286f103ca0f4c541825d03ea017c02280cc80bf1624492404f804201dc06b83251506039400c896f00be076430d804f12d503961928a8300ee035c492805f03b2186c490804f809e137419f83df0ecd016e02d802e813f07d4022405b80b601dc37881e507a609740fa80eb008a1d844b9404582a6123404f83d70b3a0cdc2cc804501c903ae3b0892880b701dc21c8077064a0f4c0fa80690c02189c03780eb003225bc02d807312d503ae492805b00e6248204fc48d02f616741ef809e81cf2a0c06b81391345033609c896e805f294c017409f82a6056c04f83c5082203ac15e8a76811f039c28d80e4805f023c4cd808f01ea27740478077123a259c017860b04ba17cc0d8408f811e01dc18480cc82470f5432a899e819b035c192813907c1023e03b80d7064a023c1848122811f023c03b83090b4217cc066825d03631944161826f05d206fc15c81cb059e06c2066c4790b3a09fc066408f80ee0c2406b81390b4217cc047825d0ca20b0c150826f0d0215ec0df408f864a13941df808e805f0c2406b891d12ce23fc246860b02a616742f980e501d60f1439b815b08220f7c53b817b0a4200bc33141238272041e037896e811f25bc483841f124901de011807700960c94011830f0946041c13281230dce09e41ea808f0aad0e8e06b827906a1048e011810704c2048a047c54107d603dc10581710956135c04782d286f7011c51943518562096a19ac927003225c2198c91f003225a2185c96d0032248a16fc43f12390ad652c8a9d01390a9e02680a302fe0e82110c22114ad0a8e154830a84fb191c4a6892308860a8c4fe4275882e0eda12ac3a30316264201ec6db007a050a0fdca0d086e27fa0fbc58504a9073e2d086010be6085c52b874504be07ec0fb84a7039e0a9c28942558abe18ec0c58357078e0f241ba83730b0506a62be8058817f06a405f40ed81da0f0a110c60f0bf508661bc837b13ed08360fa8760840b160430b41db8416076c32e41338552107409941db8972140423d406780ce250a0ecc31d0c36189c2fb407d842e0ddc03e40af815e085418e837b056906ce08e81b283a308440b541c9863a189c0e3c4171435057e0238534824f08844e1410989761a62068c01f0855023e24781088067067c01940838106023a066c0d10199026e49f809b13720fcc24440dd8bca18ec1db409b811e026c1c78050813701444d489b1013226ea047c033127e1224349827d011e270c4d8838f0392057c4dd821101a60cd4140408f824e25ea019c2c700e603744a689fd0066049c0e3869313162784504808f03a100ce01980dd129a01cc502812704fa262c0e3809b13c1071e102815e81bb01cc01980dd1296049c49b83e3038e253c3498953082e1b7449a41c7824e24dc1f186bf071a254c1a8893a81bb01cc01980dd0d26076400e81c683b3076432f81d083b31a4c0938a031312277c28a81d189060a0206ec0730066037400e8643038f04a40e3850b02bd071e1bc83e308c2121c2c7815e81bb09f409381c701a60d4412d82a101ba0de411d898d1322111c4bf41c78502197c06ec9ff0882262204dc0dd0502034c12d82a10b2900ce019801d12d200cc0ed839e8067026c0e8838f129a252c349815f12a6250c0698417006624ea04dc1c713ea071c04d812713f6261c4ee8515090626720e3c1d1016209f40e481c709da13bc29884ad0661074613e81d90eae0724345820d05be09d40e8825481371a4c52e80ef13e627dc4fa837b0b820b142d0855f0502277453686010c52034c10c809b033a012448f439187c60fea1a2ca8508a106be27d8158812f0dc40d7406386f20d5a000c411000216e41628a6d015e110c04b834502da018c0a88148870b15e40d7413b897604ea157c01712010a6e00d891484a728844f14221803624a203ac41d00e9) (ReplayFast.packedGroup 6 0x9e430982110972185c28081950a520dfc25880d905a100a60008081005202bc1c78047000200a44de89b91376015c092827f012a0b3406f80bd01ca03842bf853105320332070c0e501ba045407040e584460bb2070c2b9015208742f140df812a0a8400089bb0052037c25f82f90afe022c140825f047a170206fc095024a0b3406dc27f0196037204bc11f053e025a065c29f096a025e1f4853280af00044de897b07c6037c51880cb138615fc02b819b012e044202bc057017a007c02382630742072c0a0862101c2036c10e85ac81c30ab415b80f10621032e05e801f008e121c1ca837106be291c28b80a502be032c1118995026a0a7206fc3e3000223ec06f89c301160b14195814104de06ec096825a81bf00041f1841701162b1a066c201015102be0008029137202044de8919015e26ec066827f012a0a8406f82f90502118c4b040df8542000448c89c312c20d1c3a3840b04be28ac0e8899481bb037c08282b8819b00044bd80cd13860d1c2358765132a104415b8176819b105c1a38764815f0c8c05740c3824a025406180cc81ab0f343068178819b0b3418240c3824a02540bf82cd0b2d030605a80c3041d02060398080815f000435c802881030204007832500022a0c2244081877e033404083250002035c37280af01ae0372057c32501ae1b9401489ff13ee2834492801b03f21d8414083a3033a0f3430a821105420dc407686530b5a03041974081819a0efc00080d7010200a4057839f03b902be0008029120e005c0578178819b0efc192800101ae00a406686e501aa0bba06ec00101ab0d1c09c40cd877e035c000802905de0e7c09c4029805226e2057c26f088902060e586c3080a0eb2030c4c10706018203bc377042e01dc2fd862103de15341a4407d809202f41c4818480ef288c5158329050e06f2034c04707b10006000805d8976128c003800d00ba177c02b81b280bb09840fe825680af0acc13c825a809f1064098402f81a6266a009c66104d20964174826304d5004609c8a0c800301cc00089e700221a1400889df005e278416f801301a611a44cd846b002b157c29d89dc802709a401789e1082e259c015825900420a8447f85e50c7619f403b818a8023277c01789e1082e27940088967005e278407b81e501ba23fa008c96713be279413a863b05be157a000c001002209a401789fd12d6280c00a892100460d8c0db80130e7a267c0fa80e0802b25ac00c8013000a001c01089030a0600da009c26906c606dc106899e802300040088269005e25b44b984170026008c1b181b712ba07d4154806904ee17fc1e283bd00ad004e017896d121e01f4017896d082e09a41b181b712ba07d402e4011800200543428269009e00440028259054201f4009892880fb105c134800504b20a8400883d70c0619dc03bc3c500af159c2a9404f805619ac1ac81cb019900560008685005e0004134830b1246023c06982590542004e06682a50d01000601780130002013c02b828d140225ac1e58023064200bc26280e512060054040894b08e21ab41bd84c7026e1cf408c80f8802700040278057002625cc20b802303b625bc2ed831c8027008c0098a0f082e01dc2d08ac7063a0f7c0408a0b09fa254203bc013002a131448440138026035401180e68027004c26283988027005401182750c720c74262807c8003013c262800112d6015c4908019140600bc027832100ee267c069806f03d900060278057000225cc1f7890f002613144774013882e1b6400985a10c520dc4300805906be102410d831d12dd00060008927141e0cd419080af004202044a886ad134a0ffc2dd853a815f283c20b89271196233c19a819f1212147c0e783df141613f44a88409010100061f7802f01aa24a400084c5121500061e580dd0b421cf4300862b01a602bc0008952815f0f7c27e850303f5013e02b804f015e25ac3548903002a03dc0e581db05ba27fa057c0af12d225cc01181db039225ba057c055015e27e446788cb141e03ac1e483c702060d5c2af837506e618a4240819700b1040e00a86a9121103ae2c6818b0c060dc41bc8635002a25442fe86231212291c02c821106be0cca057c0af13f6105c06e86a9120102be1e58023015e180c073c5a1063a076c50640af802a02bc3548398815f0f2c2c683770d5201f60ed8906809f00bc02b807d13e624844b58a0100320f2c3a3855f0b4218ac515863b07c60edc26389890e7a04e418d8125012a09fc4ff804f129501f6057896912e6105c03e897312d2039c003897305fe041a073c0e5082e25a417f83530abe25bc1b88629040e02661af805880fb004418480e507a607d408e807d12de02642c089350446185a057c19f015e27e419a88cf119607dc507404f84c2013c0e2816a815f0f2c0738011004202ba073c02f0796039407586f107a6097408180810c0627ec49489530abe0bac315863b134e0f8c0738254820707d419884390032105c2c6811d00fa0dc40c7892481d70f2c18480af81aa27ec48581d30c5626441ef814a80af015c07580ae81f3043c38140eb804600bc26283030b420c740ed8a04810f034c04340af805e248c4b68057011e034c18583f301f1023e0578a0880af00bc04789fd005e015c4b6406b84c2078202bc02f13ea1aa401180e5005e282418180f70cba))) (q (q (ReplayFast.packedGroup 6 0x1dc038801b0c5e0aec1ef800f010206844a9408181660dc40d08487129501c648684a900e101de003804100a60184007800100ee006c0ea862f070202045068a030dea05ba040c0070082014c03082bb07be18bc1c0837103aa0204003804100a6018400780770c5e0dc419d81f9042e295c2fd816909c613ec25981cb05ed020624389fe80ef24a431782bb01660dc41ef8487124101861908001084e01840388077039a15b417b864880ef0684475407183422432030c001084e003c1908071039a0fcc03b81f905ee28343b08061134501de000842707ea2492038c00f0642000448588e703f20324481846f11f2018601286ac80a70104007800701ea0c841f9805300c2021c5048a051342085c31783710166038c4fe4061800e01041f980f5140a087c2f8890480a70fcc07a806100a607e4502864f042e295c317833b0bf60dc40b481af09c501861f980f5140a24141b7892280af007c190808706f60e1a029c0f5124501060208001091101061f98006805b01bc29f86db0286049404a827f005a063422c8192802f09fc00b40358a7e03b426f83df07d60f9413780b50a0e05640488156805b09fc04a82710a1e0292004c55f0c3a14040ac8157066e072c19487050b35001e0398001000e026c007803501ae034c0678009005a25244a5893b126e0db423540358002026c01a802d129500d6000809b005a01044a68035006f000404d800f12a60fd401b894e808300d419281390c9100d6000836c805b12a40d04007805a003c003808101a600d4020805313f625a44ce801d0a220e3c4fb4053819e034c007805300ae16842af86010c760e3c03083f51419018615f83911319015e0078001003a022c1a383cf12e601841c882a9086225ba029c0d3000210cc1fa838f13450106069800f141210d44d08511071e281201ac007010200b4069800f0e7a002401a89fb117a25a44ce89f305520074249832d0b82180c563837d04be0e5c1e483c704260d9a01ac0d3019e003c00080350082157c31d867100a6280c1f68a0c80a70aa41c880cb098d01060068001003a04a4045834700ee041a01ac3db08661d92004c73d141227f44b68435011e268419685a107ae248c1af86010bb20022016c007000219c42244029805a054409781990b3e07d4312834a800f02040148073000d005e287825b021608b40c382b8800f001c00b89f7021a0fd200bc00713ea27cc01a805509b2003c4fd8417011a01bc02080bd00221a3c05b80168083003c4fd82af006f0d5c2af85a106e218a43008099043500d600789fb123e08e40ce870506ad001e0398006802f14043554011826e034403e8428800f003c003801104fe025400b835503fd005e0928095059a003c13f80dd052e005c0528096802f025415083cd1241004602b800f000e26241f1801113fe085c0ce8921002e07fc29f84df04de03cc02085a2802f00d41fa401180ae001c4c480170022096c13c81ff0b5a14fc06f401187c6004409482a10185005e26c898907c6240c0e681ff0a7e00dc36d833715560fdc14480528023000449083f102f6035419b81d6800f015c0038071015e011c00b825b04de004405e8077131a031c0494011800200444c682e3042e0ddc0e04017801e0a84065801100ee0ed40614011801e000400b8765082e004200bc01708e60cf435f890680e301c4057c00f00020402038c0710542096c13780af122a0d6c4c640af800201c4150825b04de0392038c001001e01c405780cb931a06ac4c84071824e006c245829a800f015c0078071000e049413f8095059a037406580a5808e036a003c0470002001c12c825b04de09e405280bd018e0364049c3e30476024c29740c7801e06940d18613037e08442f98a470c36189c1b8839b069a105c4c840a584b609bc007839f01c20a2c47b4007808e003c00082a1000e1b94518801f017a02940618991082e00b417182630a7e050c0f38741038a081413340c384760e7412f40a5800200741e780bd003e003c00083e312e60a840238417090e00b41b880a50a2e04d414040078542011c26c800f000206e406380c313220b8c272841704c614fc003814303d2092410e8233046e00b2061c4eb0185031e239833d07c6105c243823106e20e12061c00f00020cf4063823a80e3003c000807104fe0334061853f0a62160414180df83ce119a038c00101be01c4150825904b609bc13c80e501b3036417140e587c60d1c23587650a5e05f414040718002003c072829b122a07e41428071080e0b8a072c347015d037e26c800f0002109c06f82a104b2096c137827901c2139417184a10a02055c1338159048a17841d282d081c30f8c16287650656105c48540df801e000421380af122a23dc0fc8285039a01c2057c765079a105c494405793fa015c00780af140a085c1bb864f0a7e070413784de815f011c00780af024a09fc04a82cd019a036e05e80e0819b049404a82cd001e036a057c0af04b2096c13c80cd0c9e0366280826703ce055a066c25b04de087c1458904815f02bc32785010a7e055c25781e70b26093c1708266815f011c00081b90972193c280817504c6055c0f48249048a08741198237063101c62fd85f9144617ac0df8071034d015e49189fd015e015c50240af83f2088202bc92303f213a412c825b04de) (ReplayFast.packedGroup 6 0x1c4e6406781ea2732009c3b1000e100a002c005002500d6002803480c30014082405d800a019a029c00509bd00ae002802a809f0014238400b800a002a026c00504b1010e002804d154d00e603989ce805b00544cb40298006265a00ac00313ad003600089cc800b035c0028053001a013c00a80cf01a6265c4be89cd07c61ccc25e8043139d003600a806101a6013c00a899712c6003448d81531392035c002841b055209ec21089a90e3e09a42e28198801b0054006802900de274a014c0d3009e00544cb89c9019e25f401c89cf08320174016802900c303bc4eb403985ca1abc01c838f0806018202ec015019e034c4e48393132e25f402e89cf0d5e00e41c7806186e2250408989d280bb034c00a89970726272447e855f0c52258c2ee86010c7e167c006847714b6275a027c015009e035c4e8404f81ae013a029c1610105013e2268082802b001c00089b1000e034c4cd80d713c200041d8800f13ce003403789e300e6277c17e8014808f03bc00b4043871a274c20c83b90ba6173431a837106be17f410d89c8802f01cc4e689cf002e010c4a040179392273c4e689a9002e274c29b83770c4218943148a2b0b3e169c1cd897d019e09fc04a82a1009e0a140f9816d1236084408580470156028c1d983a70715005e00b89d709760ebc39980530806015c4be83e3062d014e13f81250afe143c298829905ce09b200bc54700a6272403a863507f60e441ef897d019e005a029c5471352274c35f897d094a09fc04a835513a9010e201865e807f12944ea80070c8900ee1df89d2803f1aa41c940198032258a001c4bb0076170c320828f00060adc02e803f05b2156c17a801f00860b5405c824704da042405f835c8087135426883ab093d007e32084bb056e170c147805d05b2156c17a85c30c820a3c095805d097602c400f857f082a04ec136401f856e170c320828f025612ec01d805d0106000c0698449001e015c00f82270b5a0a3425189c90d3e029c351401f8892003c14784bb061a09b42b786e10386156c1b58243049a1a0c2518a45003d00fe25d85c30c820a3c15b80d30dfa158c2b0822b0ae215cc136803f0176008c0d9403f856e034c0a68149009a02540ae403b856e034c211842500a61582008c9d5094a0042016c0e91281009e13c807080171b94354800a803f08a41908323045e25044e7842f04321a72008c0511355002e190800b0022010c0368027005a02f401f8189001202f401f83250076002c113830d047e007a016c007064227740308007064a0c8c39e894313c2277c23e897e804f01b4021800706460044140800d04b60a84016802700c20c944f3894313c20b6c4bf4027801a096c2878257001601a4119830705ae0f74013801e805b00b4021406d812a010c003832100da00240f5406d8086001c190800f04fe00241aa864480870c8c192803b139e0c8c008828100860c9401d894100da0c8420c89cd08061322021c04300d20044189830d060e002c095801f817a007c1884069801a01dc12b806905260a4416b406985d2007c12880a9059e01a203bc0bd00160b3403b81c505da02a203bc297052a0b5a021c04300db0c9401d89d080870c9401d83210086273201fc00b007d010e192803b012a25f419180110502010c006825b04de11844a080bd0806002c049403f85e20bcc0514011802200fc021c32500760c8c4e7403f807e0c9401d801112820c844e6837913a2100c031835313ae10442e182b7081e0034250824b0dfa0bea008c007007e0c8c008807713be0de4016c007010d0046003832313be00fc030809b00220c9401d8321064600b421780fc805b001c192800d064227744f089e7082e11fc322802d12fd00fe01f8313002202f400f81e7054d00fe008800b017a028c0c1800d003e00fc12c840f0152058c16a8068807f004400580bd0146060c52384750bc60c94190801f055604d4054815f02e2045c09f82730a8a0fdc299401189420c9401d800d00160c8c00f8081007e0c4c2078225044e0adc03e801100da010c0af814702e2132c0bf80a1022e13c416b807f0522095a021c081064a00ec1898225044e01f4207800b02ca010a036c081064a00ec1898225044e01f405e840f0016007c042864d08a6010e09a80c1022e0b5c0c68740807f0204192803b003e00fc11280a90556058c14e8068807f1284192803b0016007c1208243018a08fc01f8043010a193408d840d0752114c05a818100f208a41f3806c810f0c844ee4079875202d40c080fb00f201b2040c2f100e101de003894280e3034c1a840618002003c04d4057878a0d7438f405380a60b241e0405387820f0c1658172807700ec0414041823a0f4a017c6cb09e900260048007071e277a004c041000e00040298009005e11a44ee83b108d500262808009001e279c4ee84170c8a14fc0ac833714ca25fc04a827f024a00b416683008013000410489dd00121912029c007077e2782020c007006f00044d84029817a007c023841d055200a2003c04100a6001c01b800109520db2003c0070082014c03080770642021c02b8081019201c2040c00f00020074219897312de0afc0d1854e80ef01dc040403787ea00dc0d0838f129d02061cf80b3006f068401b894a80ef03241cf83f300e3003c1fa81fa80c3014c020800700c2)) (q (ReplayFast.packedGroup 5 0x274200bc0050002000c02b804d132e1b1c4b14015800a0004150800f13aa01cc4e789d112c609d4236802c801300140008073139e274401589d5002a275c03d80090c6a09d44b14009800a00244e885fd0c4619dc0f881f300b20d342aa855303ea0d7c27085650d4a274a00ac005000201cc4e7891b13a2000c02b8997002a258a009c0050002258c03989cf12362744009800300ae265c00ac4190569004e002800112c623f44e789d113ae01ec009867b0aa61594344800104ea062c02289d48027258c2ee88fc801f09a4026400b800a001c04189a8800f001c004c009003e00dc4e44009800a22a400c800b00e6067c04180110026002447f800f13ce277c20b8235158e0fe4452835708ba247436c862900b210ec1b08577027a16842f983710cfa0c542528211032a278c27085510aaa0b041b44009800a00640cf80830022002c009800f13ce01cc4ef8065001a0bfc00489e280170014005800d0642067c00c86450106004400789e700aa0c7c29f807300de25fc4ef89e3015a149c4b3805d039a00c41378052801700140cf80190106004400789e70016250c03989df0762018a005c0190c8a002c002819f0106004447f8167001e279c29f807313be105c00a83c50a4a005c19b8a65005e0ce44bf4017800a020c361814f02b10056002819f010600440e683270776062c14086331456288c18a81bf042209bc0b5853308b20f7c1fb86db04a50046002803512c6007403984a513aa273c00a800d033e009c00b899713ae01ec0318765002225f413f81010a7e00f403040158166273c00a803512c6007401989d712360fcc4e984170a4e0044204804e802b258c0598055139e00d44e4801b033e0fcc00a80ef13ae09ec14089d3087a067c0128527005100564e7819f0832105c00a4035800a2742019c005033e27440018047132d00a60218010804f067c00b8028802b0054140400d801a001c4ee400d800a003404189cc801b003400fc00501fe020a00cc00513c1004e0008208802300cc4a04005858e00d4003842d139e00140098067032200d4003803a800b00141638035000e00e401a8007058e275425280350022001c163806713520efc4e9801f032100461df8019058e00d4003801080330b1c01a80071236009c1df842d14a600d400382c713ae00644cc873b0802259200cc2c7006a001c21689cf00ce00640c84027858e00d40038735004e027c02f834f077e10b44e7806d00cd00d601a82c7139100d60008067077e01440dc803f00ce0efc52989e300e600d44ef83d10bcd019e03381b900d1019e1638066802303d4008406d8322274a034c0f513ba) (q (ReplayFast.packedGroup 2 0x14e2006c00500020024342871f12c6012c4e7820b13a2027431d83d30bca23f2004c00f00420024002800f000201cc4e7891b13a20a8400a86350c6201ac31185cb002e275c03d834d06e21314020818f001a071c4e9400f800201cc48d80130542003c4ea80150c62172c00b8963000a275c47e89cf00b6) (ReplayFast.packedGroup 1 0x1c00f8011003e0014005800113a20024011804b041619744e7825d0d0a27544b1871f001a265c001804913ae09d40d4863106be0f4c2e580890726))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19105 : (runProg 6 (evenMask 217) (s19105,get4 s19105 0) p19105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h85 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u123 (R u113 (R u89 Z2934 89) 113) 123)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s19105 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5868,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1133,(R (R Z7745 u34 34) u98 98),Z1133,Z1133⟩,(R u48 Z2261 48),Z3524⟩,⟨⟨Z294,Z6320,Z294,Z294⟩,(R u123 Z1404 123),(R u48 Z2471 48),Z3875⟩,⟨⟨Z548,(R (R Z6839 u34 34) u98 98),Z548,Z548⟩,(R u32 Z1642 32),(R u118 (R u116 Z2867 116) 118),Z5028⟩,⟨⟨Z763,(R Z7335 u85 85),Z763,Z763⟩,Z2016,(R u123 Z3255 123),Z5501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6030,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1193,Z2338,Z3663⟩,⟨⟨Z346,Z6436,Z346,Z346⟩,Z1466,(R u113 Z2516 113),Z4512⟩,⟨⟨Z618,(R (R Z6993 u34 34) u98 98),Z618,Z618⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2993 u114 114) u121 121),Z5100⟩,⟨⟨(R u50 Z896 50),(R (R Z7446 u34 34) u98 98),(R u50 Z896 50),(R u50 Z896 50)⟩,(R u48 Z2050 48),Z3325,Z5579⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6118,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1232 96),(R u48 Z2364 48),Z3758⟩,⟨⟨Z385,(R (R Z6536 u34 34) u98 98),Z385,Z385⟩,(R u32 Z1523 32),(R u113 Z2719 113),Z4765⟩,⟨⟨Z659,(R (R Z7097 u34 34) u98 98),Z659,Z659⟩,(R Z1866 u98 98),(R u123 (R u116 Z3086 116) 123),Z5185⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7528 u34 34) u98 98),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R Z2134 u121 121),Z3388,Z5701⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6198 u74 74),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u89 Z1335 89),(R u48 Z2408 48),Z3829⟩,⟨⟨Z477,Z6616,Z477,Z477⟩,(R u32 Z1576 32),Z2807,Z4888⟩,⟨⟨Z697,(R (R (R Z7205 u34 34) u74 74) u98 98),Z697,Z697⟩,Z1928,(R Z3156 u121 121),Z5287⟩,⟨⟨Z1029,(R (R (R Z7645 u34 34) u85 85) u98 98),Z1029,Z1029⟩,Z2193,Z3451,Z5788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5915 u34 34) u98 98),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u118 Z1139 118),(R (R Z7753 u34 34) u98 98),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u112 Z2279 112),Z3564⟩,⟨⟨Z298,(R (R Z6362 u34 34) u98 98),Z298,Z298⟩,(R u32 Z1430 32),(R u112 Z2475 112),Z3880⟩,⟨⟨(R Z562 u67 67),(R (R Z6845 u34 34) u98 98),(R Z562 u67 67),(R Z562 u67 67)⟩,(R u96 Z1646 96),(R u118 (R u116 Z2879 116) 118),Z5058⟩,⟨⟨Z773,(R (R Z7354 u34 34) u98 98),Z773,Z773⟩,Z2023,(R u48 (R u32 Z3280 32) 48),Z5520⟩⟩,⟨⟨⟨Z157,Z6050,Z157,Z157⟩,(R Z1197 u85 85),Z2342,Z3670⟩,⟨⟨(R Z351 u67 67),(R (R (R Z6455 u34 34) u85 85) u98 98),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1486,(R u116 Z2671 116),Z4656⟩,⟨⟨Z634,(R (R Z7000 u34 34) u98 98),Z634,Z634⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u123 Z3032 123),Z5137⟩,⟨⟨Z920,(R (R Z7491 u34 34) u98 98),Z920,Z920⟩,(R u112 Z2067 112),Z3331,Z5583⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6130 u34 34) u98 98),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1244 96),(R u112 Z2378 112),Z3762⟩,⟨⟨Z404,(R (R Z6556 u34 34) u98 98),Z404,Z404⟩,(R u32 Z1534 32),(R u118 Z2775 118),Z4775⟩,⟨⟨Z667,(R (R Z7128 u34 34) u98 98),Z667,Z667⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3108,Z5211⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z7568 u34 34) u85 85) u98 98),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2143,Z3397,Z5712⟩⟩,⟨⟨⟨Z276,(R Z6246 u85 85),Z276,Z276⟩,(R u89 Z1342 89),(R u112 Z2430 112),Z3859⟩,⟨⟨(R Z483 u9 9),Z6723,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u96 Z1599 96),Z2823,Z4904⟩,⟨⟨Z721,(R (R (R Z7248 u34 34) u74 74) u98 98),Z721,Z721⟩,(R u118 Z1960 118),(R Z3180 u54 54),Z5305⟩,⟨⟨Z1036,(R Z7657 u85 85),Z1036,Z1036⟩,(R u123 Z2225 123),Z3462,Z5815⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5964 u74 74),Z35,Z35⟩,⟨Z1148,Z7772,Z1148,Z1148⟩,Z2295,Z3617⟩,⟨⟨Z309,Z6400,Z309,Z309⟩,(R u96 Z1444 96),(R u112 Z2479 112),Z4124⟩,⟨⟨Z588,(R Z6908 u74 74),Z588,Z588⟩,(R u96 Z1651 96),Z2959,Z5065⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7361 u34 34) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2027,(R u112 (R u96 Z3306 96) 112),Z5540⟩⟩,⟨⟨⟨(R Z165 u3 3),Z6086,(R Z165 u3 3),(R Z165 u3 3)⟩,(R u32 Z1209 32),Z2346,Z3697⟩,⟨⟨Z356,(R Z6466 u85 85),Z356,Z356⟩,(R u89 Z1504 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4733⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7018,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R Z1814 u67 67) u115 115),(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5145⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R Z7502 u34 34) u85 85) u98 98),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2084,Z3339,Z5603⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6154,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u89 Z1283 89),(R u112 Z2388 112),Z3783⟩,⟨⟨(R u65 Z447 65),(R (R Z6560 u34 34) u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1548 96),(R u118 (R Z2782 u114 114) 118),Z4818⟩,⟨⟨Z671,(R (R Z7134 u34 34) u98 98),Z671,Z671⟩,Z1901,(R (R Z3126 u53 53) u57 57),Z5230⟩,⟨⟨(R Z1015 u52 52),(R (R Z7590 u34 34) u98 98),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2168,Z3427,Z5743⟩⟩,⟨⟨⟨Z286,Z6280,Z286,Z286⟩,(R u89 Z1389 89),(R u112 Z2434 112),Z3863⟩,⟨⟨Z519,(R Z6756 u74 74),Z519,Z519⟩,(R u96 Z1603 96),(R Z2834 u115 115),Z4916⟩,⟨⟨Z736,(R (R (R Z7254 u34 34) u74 74) u98 98),Z736,Z736⟩,Z1977,(R u118 Z3192 118),Z5332⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7670 u85 85),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R u123 Z2231 123),Z3503,Z5836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5992 u34 34) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1164,Z7829,Z1164,Z1164⟩,Z2313,Z3644⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6412 u34 34) u98 98),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1452 96),(R u112 Z2483 112),Z4236⟩,⟨⟨(R Z612 u74 74),(R (R Z6949 u34 34) u98 98),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u96 Z1655 96),Z2965,Z5071⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7419,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2038 48),Z3319,Z5563⟩⟩,⟨⟨⟨Z185,(R Z6102 u74 74),Z185,Z185⟩,(R u32 Z1218 32),(R u48 Z2352 48),Z3704⟩,⟨⟨Z378,(R Z6490 u85 85),Z378,Z378⟩,(R Z1516 u85 85),(R u118 (R u113 Z2708 113) 118),Z4757⟩,⟨⟨Z651,Z7068,Z651,Z651⟩,(R (R Z1839 u34 34) u52 52),(R Z3075 u59 59),Z5164⟩,⟨⟨Z936,(R (R Z7522 u34 34) u98 98),Z936,Z936⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3372,Z5658⟩⟩,⟨⟨⟨Z262,(R Z6176 u74 74),Z262,Z262⟩,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R u48 Z2404 48),Z3824⟩,⟨⟨Z470,Z6572,Z470,Z470⟩,(R u96 Z1558 96),Z2787,Z4848⟩,⟨⟨Z680,Z7167,Z680,Z680⟩,Z1920,(R Z3152 u121 121),Z5265⟩,⟨⟨(R u116 Z1024 116),Z7608,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R (R Z2186 u74 74) u98 98),Z3445,Z5748⟩⟩,⟨⟨⟨Z290,(R (R Z6309 u34 34) u98 98),Z290,Z290⟩,(R u123 (R u89 Z1399 89) 123),(R u48 Z2457 48),Z3870⟩,⟨⟨Z541,(R (R Z6783 u34 34) u98 98),Z541,Z541⟩,(R u96 Z1607 96),(R Z2839 u115 115),Z4957⟩,⟨⟨Z747,(R (R Z7297 u34 34) u98 98),Z747,Z747⟩,Z1990,Z3211,Z5417⟩,⟨⟨Z1101,(R (R Z7738 u34 34) u98 98),Z1101,Z1101⟩,(R u48 Z2243 48),Z3517,Z5859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5870,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u118 Z1134 118),(R (R Z7747 u34 34) u98 98),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u112 Z2269 112),Z3525⟩,⟨⟨Z295,Z6340,Z295,Z295⟩,(R u123 Z1406 123),(R u112 Z2472 112),Z3876⟩,⟨⟨Z557,(R (R Z6840 u34 34) u98 98),Z557,Z557⟩,(R u96 Z1643 96),(R u118 Z2870 118),Z5037⟩,⟨⟨Z764,(R Z7336 u85 85),Z764,Z764⟩,Z2019,Z3261,Z5502⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6036 u74 74),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1194,Z2339,Z3665⟩,⟨⟨(R Z347 u67 67),Z6440,(R Z347 u67 67),(R Z347 u67 67)⟩,Z1474,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),Z4528⟩,⟨⟨Z621,(R (R Z6994 u34 34) u98 98),Z621,Z621⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2994 u114 114) u121 121),Z5101⟩,⟨⟨(R u50 Z899 50),(R (R Z7449 u34 34) u98 98),(R u50 Z899 50),(R u50 Z899 50)⟩,(R u112 Z2058 112),Z3326,Z5580⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6120,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u96 Z1236 96),(R u112 Z2375 112),Z3759⟩,⟨⟨Z386,(R (R Z6538 u34 34) u98 98),Z386,Z386⟩,(R u32 Z1531 32),(R u113 Z2724 113),Z4767⟩,⟨⟨Z664,(R (R (R Z7108 u34 34) u85 85) u98 98),Z664,Z664⟩,Z1871,(R u123 (R u116 Z3087 116) 123),Z5186⟩,⟨⟨Z967,(R (R Z7530 u34 34) u98 98),Z967,Z967⟩,(R Z2135 u121 121),Z3392,Z5704⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6202 u74 74),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u89 Z1337 89),(R u48 Z2411 48),Z3830⟩,⟨⟨Z478,Z6620,Z478,Z478⟩,(R u32 Z1577 32),(R (R Z2810 u51 51) u53 53),Z4900⟩,⟨⟨Z705,(R (R (R Z7217 u34 34) u74 74) u98 98),Z705,Z705⟩,Z1933,(R Z3157 u121 121),Z5293⟩,⟨⟨(R u116 Z1030 116),(R (R (R Z7648 u34 34) u85 85) u98 98),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2204,Z3452,Z5795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5954,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u118 Z1140 118),(R (R Z7763 u34 34) u98 98),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u112 Z2281 112),Z3613⟩,⟨⟨Z299,(R (R Z6364 u34 34) u98 98),Z299,Z299⟩,(R u32 Z1431 32),(R u112 Z2476 112),Z3881⟩,⟨⟨(R Z564 u67 67),(R (R Z6847 u34 34) u98 98),(R Z564 u67 67),(R Z564 u67 67)⟩,(R u96 Z1647 96),Z2946,Z5059⟩,⟨⟨Z774,(R (R Z7355 u34 34) u98 98),Z774,Z774⟩,Z2024,(R u48 (R u32 Z3283 32) 48),Z5531⟩⟩,⟨⟨⟨Z158,(R Z6054 u85 85),Z158,Z158⟩,(R Z1198 u85 85),Z2343,Z3672⟩,⟨⟨(R Z352 u67 67),(R (R (R Z6456 u34 34) u85 85) u98 98),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u89 Z1498 89),(R u116 Z2672 116),Z4696⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z7009,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u123 Z3035 123),Z5139⟩,⟨⟨Z921,Z7492,Z921,Z921⟩,(R u112 Z2070 112),Z3333,Z5585⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6134,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1245 96),(R u112 Z2385 112),Z3763⟩,⟨⟨Z405,(R (R Z6557 u34 34) u98 98),Z405,Z405⟩,(R u32 Z1535 32),(R u118 Z2776 118),Z4779⟩,⟨⟨Z668,(R (R Z7129 u34 34) u98 98),Z668,Z668⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3109,Z5213⟩,⟨⟨Z989,(R Z7569 u85 85),Z989,Z989⟩,Z2146,Z3412,Z5720⟩⟩,⟨⟨⟨Z277,(R Z6248 u85 85),Z277,Z277⟩,Z1351,(R u112 Z2431 112),Z3860⟩,⟨⟨(R Z484 u9 9),(R (R Z6738 u34 34) u98 98),(R Z484 u9 9),(R Z484 u9 9)⟩,(R u96 Z1600 96),Z2827,Z4906⟩,⟨⟨(R Z723 u74 74),(R (R (R Z7249 u34 34) u74 74) u98 98),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u118 Z1966 118),Z3181,Z5306⟩,⟨⟨Z1044,(R Z7663 u85 85),Z1044,Z1044⟩,(R u123 Z2227 123),Z3488,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5966,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1159,Z7791,Z1159,Z1159⟩,Z2305,Z3618⟩,⟨⟨Z310,(R Z6402 u85 85),Z310,Z310⟩,(R u96 Z1445 96),(R u112 Z2480 112),Z4160⟩,⟨⟨Z591,(R Z6909 u74 74),Z591,Z591⟩,(R u96 Z1652 96),Z2962,Z5068⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7399 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2028,(R u112 (R u96 Z3309 96) 112),Z5541⟩⟩,⟨⟨⟨Z181,Z6092,Z181,Z181⟩,(R u32 Z1210 32),Z2347,Z3699⟩,⟨⟨Z359,(R Z6478 u85 85),Z359,Z359⟩,(R u89 Z1505 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4742⟩,⟨⟨Z645,(R Z7039 u74 74),Z645,Z645⟩,(R (R Z1815 u67 67) u115 115),(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5146⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z7503 u85 85),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R Z2105 u9 9) u33 33),Z3341,Z5624⟩⟩,⟨⟨⟨(R Z244 u85 85),Z6156,(R Z244 u85 85),(R Z244 u85 85)⟩,(R u89 Z1292 89),(R u112 Z2389 112),Z3820⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R (R Z6566 u34 34) u98 98),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,(R u96 Z1549 96),(R u118 (R Z2783 u114 114) 118),Z4821⟩,⟨⟨Z676,(R (R Z7136 u34 34) u98 98),Z676,Z676⟩,Z1905,(R (R Z3130 u53 53) u57 57),Z5259⟩,⟨⟨Z1018,(R (R Z7593 u34 34) u98 98),Z1018,Z1018⟩,(R Z2183 u98 98),Z3428,Z5744⟩⟩,⟨⟨⟨Z287,Z6296,Z287,Z287⟩,(R u123 (R u89 Z1390 89) 123),(R u112 Z2435 112),Z3866⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6757 u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1604 96),(R Z2835 u115 115),Z4923⟩,⟨⟨Z737,(R (R (R Z7256 u34 34) u74 74) u98 98),Z737,Z737⟩,Z1978,(R u118 Z3193 118),Z5362⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z7733 u34 34) u98 98),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R u123 Z2232 123),Z3505,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6004,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1167,Z2314,Z3649⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z6414,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1456 96),(R u112 Z2484 112),Z4344⟩,⟨⟨(R Z614 u74 74),(R (R Z6961 u34 34) u98 98),(R Z614 u74 74),(R Z614 u74 74)⟩,(R u96 Z1656 96),(R u50 Z2966 50),Z5072⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7424 u34 34) u85 85) u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2044 48),Z3320,Z5564⟩⟩,⟨⟨⟨Z186,(R Z6104 u74 74),Z186,Z186⟩,(R u32 Z1219 32),(R u48 Z2359 48),Z3706⟩,⟨⟨Z379,(R Z6492 u85 85),Z379,Z379⟩,(R u32 Z1520 32),(R u118 (R u113 Z2712 113) 118),Z4760⟩,⟨⟨Z652,(R (R Z7072 u34 34) u98 98),Z652,Z652⟩,(R u116 Z1854 116),(R (R Z3077 u52 52) u59 59),Z5173⟩,⟨⟨Z941,(R (R Z7523 u34 34) u98 98),Z941,Z941⟩,Z2110,Z3375,Z5679⟩⟩,⟨⟨⟨Z263,(R (R Z6186 u74 74) u85 85),Z263,Z263⟩,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R u48 Z2405 48),Z3825⟩,⟨⟨Z471,Z6586,Z471,Z471⟩,(R u96 Z1560 96),Z2795,Z4854⟩,⟨⟨Z681,(R (R (R Z7178 u34 34) u74 74) u98 98),Z681,Z681⟩,Z1922,(R Z3153 u121 121),Z5266⟩,⟨⟨(R u116 Z1025 116),Z7629,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R (R Z2187 u74 74) u98 98),Z3446,Z5749⟩⟩,⟨⟨⟨Z291,(R (R Z6310 u34 34) u98 98),Z291,Z291⟩,(R u89 Z1400 89),(R u48 Z2458 48),Z3871⟩,⟨⟨Z542,(R (R Z6796 u34 34) u98 98),Z542,Z542⟩,(R u96 Z1608 96),Z2840,Z4971⟩,⟨⟨Z748,(R (R Z7310 u34 34) u98 98),Z748,Z748⟩,Z1993,(R Z3234 u59 59),Z5453⟩,⟨⟨Z1103,(R (R Z7740 u34 34) u98 98),Z1103,Z1103⟩,(R u48 Z2248 48),Z3519,Z5862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5871,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u118 Z1137 118),(R (R Z7750 u34 34) u98 98),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u112 Z2273 112),Z3528⟩,⟨⟨Z296,Z6348,Z296,Z296⟩,(R u32 Z1420 32),(R u112 Z2473 112),Z3877⟩,⟨⟨(R Z559 u67 67),(R (R Z6841 u34 34) u98 98),(R Z559 u67 67),(R Z559 u67 67)⟩,(R u96 Z1644 96),(R u116 Z2873 116),Z5053⟩,⟨⟨Z765,(R Z7339 u85 85),Z765,Z765⟩,Z2021,Z3264,Z5505⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z6040,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,(R Z1195 u85 85),Z2340,Z3666⟩,⟨⟨(R Z348 u67 67),(R (R (R Z6453 u34 34) u85 85) u98 98),(R Z348 u67 67),(R Z348 u67 67)⟩,Z1476,(R u50 (R u49 Z2531 49) 50),Z4536⟩,⟨⟨Z622,(R (R Z6997 u34 34) u98 98),Z622,Z622⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2996 u114 114) u121 121),Z5107⟩,⟨⟨(R u50 Z902 50),(R (R Z7450 u34 34) u98 98),(R u50 Z902 50),(R u50 Z902 50)⟩,(R u112 Z2061 112),Z3327,Z5581⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6122 u85 85),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1238 96),(R u112 Z2376 112),Z3760⟩,⟨⟨Z391,(R (R Z6542 u34 34) u98 98),Z391,Z391⟩,(R u32 Z1532 32),(R u118 Z2764 118),Z4769⟩,⟨⟨Z665,(R Z7111 u85 85),Z665,Z665⟩,Z1873,(R u123 Z3088 123),Z5189⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z7532,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2136,Z3393,Z5706⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6224 u74 74),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u89 Z1338 89),(R u112 Z2428 112),Z3831⟩,⟨⟨(R Z480 u9 9),Z6692,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u32 Z1578 32),(R Z2812 u51 51),Z4902⟩,⟨⟨Z706,(R Z7223 u74 74),Z706,Z706⟩,(R Z1948 u54 54),Z3158,Z5303⟩,⟨⟨(R u116 Z1031 116),(R (R (R Z7649 u34 34) u85 85) u98 98),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u123 Z2218 123),Z3456,Z5810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5956,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u118 Z1141 118),(R (R Z7765 u34 34) u98 98),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u112 Z2286 112),Z3615⟩,⟨⟨Z300,Z6392,Z300,Z300⟩,(R u32 Z1432 32),(R u112 Z2477 112),Z3884⟩,⟨⟨Z565,(R (R Z6891 u34 34) u98 98),Z565,Z565⟩,(R u96 Z1649 96),(R u50 Z2957 50),Z5062⟩,⟨⟨Z775,(R (R Z7358 u34 34) u98 98),Z775,Z775⟩,Z2025,(R u48 (R u32 Z3284 32) 48),Z5534⟩⟩,⟨⟨⟨Z159,(R (R Z6062 u34 34) u98 98),Z159,Z159⟩,Z1199,Z2344,Z3675⟩,⟨⟨Z353,(R Z6458 u85 85),Z353,Z353⟩,(R u89 Z1499 89),(R u116 Z2674 116),Z4720⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z7013,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u123 Z3044 123),Z5143⟩,⟨⟨Z923,Z7493,Z923,Z923⟩,(R u112 Z2073 112),Z3335,Z5586⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6138,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1247 96),(R u112 Z2386 112),Z3764⟩,⟨⟨(R u65 Z443 65),(R (R Z6558 u34 34) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1546 96),(R u118 Z2780 118),Z4799⟩,⟨⟨Z669,(R (R Z7130 u34 34) u98 98),Z669,Z669⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3115,Z5217⟩,⟨⟨Z992,(R (R Z7588 u34 34) u98 98),Z992,Z992⟩,Z2159,Z3417,Z5724⟩⟩,⟨⟨⟨Z283,(R (R Z6254 u34 34) u98 98),Z283,Z283⟩,(R Z1359 u74 74),(R u112 Z2432 112),Z3861⟩,⟨⟨Z512,(R (R Z6752 u74 74) u85 85),Z512,Z512⟩,(R u96 Z1601 96),Z2828,Z4910⟩,⟨⟨Z724,(R (R (R Z7250 u34 34) u74 74) u98 98),Z724,Z724⟩,(R u118 Z1970 118),(R Z3184 u54 54),Z5309⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z7664 u85 85),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,(R u123 Z2229 123),Z3500,Z5832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5982 u85 85),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1160,Z7799,Z1160,Z1160⟩,Z2311,Z3619⟩,⟨⟨Z320,(R Z6404 u85 85),Z320,Z320⟩,(R u96 Z1450 96),(R u112 Z2481 112),Z4172⟩,⟨⟨Z599,(R (R Z6922 u34 34) u98 98),Z599,Z599⟩,(R u96 Z1653 96),(R u50 Z2963 50),Z5069⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7401 u34 34) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2029,(R u112 (R u96 Z3310 96) 112),Z5558⟩⟩,⟨⟨⟨Z183,Z6098,Z183,Z183⟩,(R u32 Z1215 32),(R u48 Z2350 48),Z3701⟩,⟨⟨Z366,(R Z6480 u85 85),Z366,Z366⟩,Z1508,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4751⟩,⟨⟨Z647,(R (R (R Z7043 u34 34) u74 74) u98 98),Z647,Z647⟩,(R (R Z1817 u67 67) u115 115),(R u123 (R Z3050 u115 115) 123),Z5147⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z7504 u85 85),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3352,Z5649⟩⟩,⟨⟨⟨Z247,Z6160,Z247,Z247⟩,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R u48 Z2402 48),Z3821⟩,⟨⟨(R u65 Z450 65),(R (R Z6568 u34 34) u98 98),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1556 96),(R u118 (R Z2785 u114 114) 118),Z4825⟩,⟨⟨Z677,Z7137,Z677,Z677⟩,Z1906,(R (R Z3131 u53 53) u57 57),Z5263⟩,⟨⟨(R u116 Z1019 116),(R (R Z7594 u34 34) u98 98),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R (R Z2184 u74 74) u98 98),Z3433,Z5745⟩⟩,⟨⟨⟨Z288,Z6300,Z288,Z288⟩,(R u123 Z1395 123),(R u112 Z2436 112),Z3868⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6763 u74 74),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1605 96),(R Z2836 u115 115),Z4926⟩,⟨⟨Z739,(R Z7265 u74 74),Z739,Z739⟩,Z1988,(R u118 Z3202 118),Z5368⟩,⟨⟨Z1095,(R (R Z7734 u34 34) u98 98),Z1095,Z1095⟩,(R u123 Z2235 123),Z3506,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6020,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1184,Z2315,Z3651⟩,⟨⟨Z335,Z6418,Z335,Z335⟩,(R u96 Z1457 96),(R u112 Z2485 112),Z4392⟩,⟨⟨Z616,(R (R (R Z6972 u34 34) u85 85) u98 98),Z616,Z616⟩,(R u96 Z1657 96),Z2988,Z5091⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7444 u34 34) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2045 48),Z3321,Z5565⟩⟩,⟨⟨⟨Z187,Z6108,Z187,Z187⟩,(R u32 Z1221 32),(R u48 Z2360 48),Z3710⟩,⟨⟨Z380,(R (R Z6533 u34 34) u98 98),Z380,Z380⟩,(R u32 Z1521 32),(R u118 (R u113 Z2713 113) 118),Z4762⟩,⟨⟨Z654,(R Z7083 u85 85),Z654,Z654⟩,(R u116 Z1863 116),(R Z3078 u52 52),Z5183⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7524 u34 34) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2113,Z3384,Z5686⟩⟩,⟨⟨⟨Z265,(R (R (R Z6194 u34 34) u74 74) u98 98),Z265,Z265⟩,Z1307,(R u48 Z2406 48),Z3827⟩,⟨⟨Z472,Z6588,Z472,Z472⟩,(R u32 Z1573 32),Z2796,Z4875⟩,⟨⟨Z694,(R (R (R Z7192 u34 34) u74 74) u98 98),Z694,Z694⟩,Z1923,(R Z3154 u121 121),Z5267⟩,⟨⟨Z1027,(R (R (R Z7643 u34 34) u85 85) u98 98),Z1027,Z1027⟩,(R (R Z2188 u74 74) u98 98),Z3447,Z5752⟩⟩,⟨⟨⟨Z292,(R (R Z6311 u34 34) u98 98),Z292,Z292⟩,(R u123 (R u89 Z1401 89) 123),(R u48 Z2462 48),Z3872⟩,⟨⟨Z544,(R (R Z6808 u34 34) u98 98),Z544,Z544⟩,(R u32 Z1629 32),(R Z2865 u52 52),Z5001⟩,⟨⟨Z749,(R (R Z7322 u34 34) u98 98),Z749,Z749⟩,Z1996,(R Z3236 u59 59),Z5459⟩,⟨⟨(R Z1119 u54 54),(R (R Z7741 u34 34) u98 98),(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R u48 Z2254 48),Z3521,Z5864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5872,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1138,(R (R Z7751 u34 34) u98 98),Z1138,Z1138⟩,(R u112 Z2275 112),Z3531⟩,⟨⟨Z297,(R Z6354 u85 85),Z297,Z297⟩,(R u32 Z1426 32),(R u112 Z2474 112),Z3878⟩,⟨⟨(R Z560 u67 67),(R (R Z6844 u34 34) u98 98),(R Z560 u67 67),(R Z560 u67 67)⟩,(R u96 Z1645 96),(R u118 (R u116 Z2878 116) 118),Z5056⟩,⟨⟨Z767,(R (R Z7353 u34 34) u98 98),Z767,Z767⟩,Z2022,(R u48 (R u32 Z3274 32) 48),Z5508⟩⟩,⟨⟨⟨Z141,Z6044,Z141,Z141⟩,(R Z1196 u85 85),Z2341,Z3668⟩,⟨⟨(R Z349 u67 67),(R (R (R Z6454 u34 34) u85 85) u98 98),(R Z349 u67 67),(R Z349 u67 67)⟩,Z1481,(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z4632⟩,⟨⟨Z628,(R (R Z6998 u34 34) u98 98),Z628,Z628⟩,Z1765,(R (R Z2997 u114 114) u121 121),Z5122⟩,⟨⟨(R Z904 u17 17),(R (R Z7452 u34 34) u98 98),(R Z904 u17 17),(R Z904 u17 17)⟩,(R u112 Z2065 112),Z3328,Z5582⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6124 u85 85),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1242 96),(R u112 Z2377 112),Z3761⟩,⟨⟨Z403,(R (R Z6554 u34 34) u98 98),Z403,Z403⟩,(R u32 Z1533 32),(R u118 Z2774 118),Z4773⟩,⟨⟨Z666,(R Z7115 u85 85),Z666,Z666⟩,(R (R Z1893 u5 5) u33 33),Z3105,Z5192⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7548,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2140,Z3394,Z5707⟩⟩,⟨⟨⟨(R Z272 u5 5),Z6244,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u89 Z1340 89),(R u112 Z2429 112),Z3854⟩,⟨⟨(R Z481 u9 9),(R (R Z6721 u34 34) u98 98),(R Z481 u9 9),(R Z481 u9 9)⟩,(R u32 Z1582 32),(R (R Z2813 u51 51) u53 53),Z4903⟩,⟨⟨(R Z720 u74 74),(R (R (R (R Z7228 u34 34) u74 74) u85 85) u98 98),(R Z720 u74 74),(R Z720 u74 74)⟩,(R (R Z1950 u34 34) u54 54),(R Z3179 u54 54),Z5304⟩,⟨⟨(R u116 Z1034 116),(R (R (R Z7651 u34 34) u85 85) u98 98),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u123 Z2223 123),Z3460,Z5813⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5958,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R Z1142 u85 85),(R (R Z7767 u34 34) u98 98),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u112 Z2287 112),Z3616⟩,⟨⟨Z308,Z6398,Z308,Z308⟩,(R u96 Z1440 96),(R u112 Z2478 112),Z4032⟩,⟨⟨Z567,(R (R (R Z6907 u34 34) u74 74) u98 98),Z567,Z567⟩,(R u96 Z1650 96),Z2958,Z5064⟩,⟨⟨Z777,(R (R Z7359 u34 34) u98 98),Z777,Z777⟩,Z2026,(R u112 (R u96 Z3300 96) 112),Z5537⟩⟩,⟨⟨⟨Z161,Z6066,Z161,Z161⟩,(R Z1200 u85 85),Z2345,Z3677⟩,⟨⟨Z354,(R Z6462 u85 85),Z354,Z354⟩,Z1502,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4732⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z7015,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1796,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5144⟩,⟨⟨Z926,Z7500,Z926,Z926⟩,Z2083,Z3337,Z5597⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6140,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u89 Z1281 89),(R u112 Z2387 112),Z3778⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R (R Z6559 u34 34) u98 98),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,(R u96 Z1547 96),(R u118 (R Z2781 u114 114) 118),Z4805⟩,⟨⟨Z670,(R (R Z7133 u34 34) u98 98),Z670,Z670⟩,Z1899,Z3121,Z5227⟩,⟨⟨Z997,(R (R Z7589 u34 34) u98 98),Z997,Z997⟩,(R Z2162 u34 34),Z3424,Z5733⟩⟩,⟨⟨⟨Z285,Z6260,Z285,Z285⟩,Z1360,(R u112 Z2433 112),Z3862⟩,⟨⟨Z518,(R (R (R Z6754 u34 34) u74 74) u98 98),Z518,Z518⟩,(R u96 Z1602 96),Z2829,Z4912⟩,⟨⟨Z735,(R (R (R Z7253 u34 34) u74 74) u98 98),Z735,Z735⟩,(R Z1972 u98 98),(R u118 Z3189 118),Z5312⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7669 u85 85),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2230,Z3501,Z5834⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5990 u34 34) u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1161,Z7800,Z1161,Z1161⟩,Z2312,Z3620⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z6410 u34 34) u98 98),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u96 Z1451 96),(R u112 Z2482 112),Z4224⟩,⟨⟨Z611,(R (R Z6936 u34 34) u98 98),Z611,Z611⟩,(R u96 Z1654 96),(R u50 Z2964 50),Z5070⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7413 u34 34) u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2032 48),Z3317,Z5561⟩⟩,⟨⟨⟨Z184,Z6100,Z184,Z184⟩,(R u32 Z1216 32),(R u48 Z2351 48),Z3703⟩,⟨⟨Z377,(R Z6484 u85 85),Z377,Z377⟩,(R u89 Z1511 89),(R u116 (R Z2680 u114 114) 116),Z4754⟩,⟨⟨Z650,(R (R Z7058 u34 34) u98 98),Z650,Z650⟩,Z1818,(R u123 (R (R Z3051 u115 115) u121 121) 123),Z5160⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z7511 u85 85),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3357,Z5652⟩⟩,⟨⟨⟨Z261,Z6168,Z261,Z261⟩,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R u48 Z2403 48),Z3823⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z6570,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,(R u96 Z1557 96),(R u118 (R Z2786 u114 114) 118),Z4837⟩,⟨⟨Z678,Z7142,Z678,Z678⟩,Z1907,Z3146,Z5264⟩,⟨⟨(R u116 Z1022 116),(R (R Z7596 u34 34) u98 98),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R Z2185 u74 74),Z3437,Z5746⟩⟩,⟨⟨⟨Z289,(R Z6304 u85 85),Z289,Z289⟩,(R u89 Z1398 89),(R u112 Z2437 112),Z3869⟩,⟨⟨Z539,(R (R Z6769 u34 34) u98 98),Z539,Z539⟩,(R u96 Z1606 96),(R Z2838 u115 115),Z4932⟩,⟨⟨Z740,(R Z7274 u74 74),Z740,Z740⟩,Z1989,Z3207,Z5414⟩,⟨⟨Z1098,(R (R Z7737 u34 34) u98 98),Z1098,Z1098⟩,Z2237,Z3512,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6026,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1191,Z2337,Z3656⟩,⟨⟨Z340,Z6434,Z340,Z340⟩,(R u96 Z1458 96),(R u112 Z2487 112),Z4396⟩,⟨⟨(R Z617 u74 74),(R (R Z6992 u34 34) u98 98),(R Z617 u74 74),(R Z617 u74 74)⟩,(R u96 Z1658 96),Z2991,Z5097⟩,⟨⟨Z883,(R (R Z7445 u34 34) u98 98),Z883,Z883⟩,(R u48 Z2048 48),Z3323,Z5577⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6112,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1229 96),(R u48 Z2362 48),Z3756⟩,⟨⟨Z382,(R (R Z6534 u34 34) u98 98),Z382,Z382⟩,(R u32 Z1522 32),(R u113 Z2718 113),Z4763⟩,⟨⟨Z658,(R (R Z7085 u34 34) u98 98),Z658,Z658⟩,(R u116 Z1864 116),(R u123 (R u116 Z3080 116) 123),Z5184⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7527 u34 34) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R Z2133 u121 121),Z3385,Z5692⟩⟩,⟨⟨⟨Z267,(R (R (R Z6196 u34 34) u74 74) u98 98),Z267,Z267⟩,(R Z1330 u25 25),(R u48 Z2407 48),Z3828⟩,⟨⟨Z475,Z6614,Z475,Z475⟩,(R u32 Z1575 32),Z2797,Z4878⟩,⟨⟨Z695,(R Z7201 u74 74),Z695,Z695⟩,Z1924,Z3155,Z5280⟩,⟨⟨(R u116 Z1028 116),(R (R (R Z7644 u34 34) u85 85) u98 98),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2189,Z3449,Z5785⟩⟩,⟨⟨⟨Z293,Z6316,Z293,Z293⟩,(R u123 (R u89 Z1402 89) 123),(R u48 Z2465 48),Z3874⟩,⟨⟨Z545,(R (R (R Z6819 u34 34) u85 85) u98 98),Z545,Z545⟩,(R u32 Z1633 32),(R (R Z2866 u52 52) u54 54),Z5007⟩,⟨⟨Z761,(R (R (R Z7333 u34 34) u85 85) u98 98),Z761,Z761⟩,Z2013,(R u123 Z3248 123),Z5463⟩,⟨⟨(R Z1121 u54 54),(R (R Z7744 u34 34) u98 98),(R Z1121 u54 54),(R Z1121 u54 54)⟩,(R u48 Z2259 48),Z3522,Z5865⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19105 ok19105)
