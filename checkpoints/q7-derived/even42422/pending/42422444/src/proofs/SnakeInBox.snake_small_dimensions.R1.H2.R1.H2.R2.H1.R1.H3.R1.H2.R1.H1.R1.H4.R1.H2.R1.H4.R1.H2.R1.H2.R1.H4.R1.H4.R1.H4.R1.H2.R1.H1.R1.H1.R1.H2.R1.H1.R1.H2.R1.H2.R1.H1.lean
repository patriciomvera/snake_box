import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s15726 : Store4 := (node (node (node (node (node (lf 90117) (lf 9076653869361651925142) (lf 8255283307) (lf 7305712376390724501526)) (node (lf 936845489248256140) (lf 614467) (lf 140204578889951) (lf 127557442535506)) (node (lf 87421577519247) (lf 113813078204559) (lf 3293523) (lf 87421577519247)) (node (lf 34637770711055) (lf 67626072629275) (lf 78074720927756) (lf 34637770711055))) (node (node (lf 109962438246537) (lf 1531963) (lf 132507057856721) (lf 135250265948186)) (node (lf 116558702772370) (lf 14027399367) (lf 3178761) (lf 2015350)) (node (lf 10773132748219717271556) (lf 1522266157846519874) (lf 3457393) (lf 10773132748219717271556)) (node (lf 11879653521) (lf 6241820701) (lf 7305712370893166362636) (lf 11879653521))) (node (node (lf 13624369291) (lf 4094124077) (lf 2023543) (lf 115459861659686)) (node (lf 963870386419859607) (lf 50033081278475) (lf 3195173) (lf 111063962566726)) (node (lf 31338833174565) (lf 2007253) (lf 7895990169053459496976) (lf 31338833174565)) (node (lf 31339638579237) (lf 17114587351) (lf 129751902421006) (lf 31339638579237))) (node (node (lf 43433863667727) (lf 12819325087) (lf 2056315) (lf 137450899849266)) (node (lf 10404369013426501148682) (lf 14027432139) (lf 3350935) (lf 127557442535506)) (node (lf 8560118005452542083208) (lf 5973401685) (lf 108860778528776) (lf 8560118005452542083208)) (node (lf 31339772796967) (lf 1908935) (lf 135249460641806) (lf 31339772796967)))) (node (node (node (lf 872488965) (lf 3825655861) (lf 62129722712109) (lf 9076707893861119770646)) (node (lf 1466515) (lf 1671368) (lf 3162371) (lf 135254024044626)) (node (lf 122608365592727) (lf 7583965201) (lf 3473761) (lf 122608365592727)) (node (lf 855780697969049742) (lf 122610245066955) (lf 6567779557548658819084) (lf 855780697969049742))) (node (node (lf 1138699) (lf 11585104751533025091610) (lf 2007157) (lf 115459056353306)) (node (lf 1237015) (lf 114912455614601) (lf 3244303) (lf 137455463252086)) (node (lf 12080971941) (lf 119861130453138) (lf 3211639) (lf 12080971941)) (node (lf 1378131176279400482) (lf 14832804045) (lf 5682272792713718054926) (lf 1378131176279400482))) (node (node (lf 112709673787531) (lf 12685107373) (lf 16712130775) (lf 134151559610406)) (node (lf 1261056277933662216) (lf 99740291179273090748661770) (lf 3211559) (lf 9002956972751445442630)) (node (lf 57727112224777) (lf 47834326425623) (lf 6567671468958578475016) (lf 57727112224777)) (node (lf 101716973740197) (lf 1585318752055656528) (lf 137448483930126) (lf 101716973740197))) (node (node (lf 87420906365067) (lf 12819226783) (lf 139654890217658) (lf 129755660517446)) (node (lf 102814874558603) (lf 130305886871693) (lf 3162439) (lf 102814874558603)) (node (lf 59927477723173) (lf 14564384969) (lf 129751499767816) (lf 59927477723173)) (node (lf 65424633258023) (lf 1630375) (lf 91269531746326) (lf 65424633258023)))) (node (node (node (lf 40134926082057) (lf 12416639129) (lf 132507057627309) (lf 97866870046746)) (node (lf 14161207443) (lf 47834058006599) (lf 3252619) (lf 134155988795496)) (node (lf 999903581552427150) (lf 14027432137) (lf 3260771) (lf 999903581552427150)) (node (lf 7583703087) (lf 138003407855819) (lf 111060070252556) (lf 7583703087))) (node (node (lf 1812062219) (lf 138001528610995) (lf 1675407238955171892) (lf 115459727441956)) (node (lf 100615582834835) (lf 15638143177) (lf 3293463) (lf 8707773027779420438578)) (node (lf 1324083581899038754) (lf 14564368595) (lf 3449251) (lf 1324083581899038754)) (node (lf 100617462112403) (lf 14832738461) (lf 82472901722126) (lf 100617462112403))) (node (node (lf 112711552868493) (lf 12685058205) (lf 66528440393833) (lf 108863597101106)) (node (lf 972878684850667656) (lf 120410416439435) (lf 3359023) (lf 9076861042636729712710)) (node (lf 97318121824393) (lf 119311441649815) (lf 7748272096877392019464) (lf 97318121824393)) (node (lf 134702322573477) (lf 1810649) (lf 7748524301755060109326) (lf 134702322573477))) (node (node (lf 927837190414786698) (lf 1564861) (lf 68727732084845) (lf 137452242026566)) (node (lf 8043618172539944263826) (lf 14832738445) (lf 3293511) (lf 8043618172539944263826)) (node (lf 103915460010125) (lf 14564368537) (lf 137448081276936) (lf 103915460010125)) (node (lf 101717107957911) (lf 1621361843598065704) (lf 111060741341206) (lf 101717107957911)))) (node (node (node (lf 9740205152083657170948) (lf 16711622837) (lf 131957301805228) (lf 127553684439066)) (node (lf 12147990675) (lf 117661570236615) (lf 3326211) (lf 134156257230956)) (node (lf 1351717) (lf 14027399313) (lf 3211625) (lf 1351717)) (node (lf 11879702673) (lf 9224371956933029675162) (lf 1146892) (lf 11879702673))) (node (node (lf 10403029131) (lf 1126004373065261210) (lf 138555110105268) (lf 7748524313849688014884)) (node (lf 118209782210711) (lf 1663051) (lf 3244315) (lf 9224434984231558283314)) (node (lf 11745435815) (lf 16443416787) (lf 3277179) (lf 11745435815)) (node (lf 100067639189650) (lf 14967070927) (lf 108861181181966) (lf 100067639189650))) (node (node (lf 43433863553039) (lf 4228341815) (lf 136905641238745) (lf 129754318340146)) (node (lf 50029859659787) (lf 119860459298954) (lf 3326259) (lf 9003056054142271029322)) (node (lf 128105521160357) (lf 135804653068439) (lf 9224065665972369047560) (lf 128105521160357)) (node (lf 16443220149) (lf 876611) (lf 8560235084195285319694) (lf 16443220149))) (node (node (lf 9346855575561) (lf 1548465) (lf 1139548161054572732) (lf 1654858)) (node (lf 12684861581) (lf 43435743043599) (lf 3342667) (lf 12684861581)) (node (lf 1062946280693858444) (lf 1794139) (lf 9002902895471056437256) (lf 1062946280693858444)) (node (lf 135801968418967) (lf 15638012073) (lf 1228822) (lf 135801968418967))))) (node (node (node (node (lf 1161964990027087876) (lf 9076626847213796245654) (lf 7315742795) (lf 7748434234160559046678)) (node (lf 936845489248239752) (lf 680003) (lf 140204578889919) (lf 129756465823826)) (node (lf 105014032031895) (lf 122609439694991) (lf 3342675) (lf 105014032031895)) (node (lf 1360121175547961358) (lf 121510733439179) (lf 82472767504396) (lf 1360121175547961358))) (node (node (lf 109962438312073) (lf 67623924949019) (lf 132507057856689) (lf 137449289236506)) (node (lf 116560313385106) (lf 14564270279) (lf 3211529) (lf 2048122)) (node (lf 10773132750418740527108) (lf 119861130461395) (lf 3178869) (lf 10773132750418740527108)) (node (lf 16174686377) (lf 14832853205) (lf 7748524300655548481548) (lf 16174686377))) (node (node (lf 909811796654784651) (lf 4094124061) (lf 66528440148023) (lf 127554489745446)) (node (lf 963870386419851410) (lf 58829174300683) (lf 3309861) (lf 9076707920249398837318)) (node (lf 22542605918217) (lf 1761367) (lf 8043618178033072422952) (lf 22542605918217)) (node (lf 33538661834789) (lf 14967038111) (lf 1163278) (lf 33538661834789))) (node (node (lf 9961448981879765196810) (lf 17114325179) (lf 13946306041455445885018) (lf 111063962566726)) (node (lf 87421711769739) (lf 14832738507) (lf 3375425) (lf 134154512400466)) (node (lf 8560118009301034123400) (lf 5973385241) (lf 111059801817096) (lf 8560118009301034123400)) (node (lf 31339772698647) (lf 1908903) (lf 137448483930126) (lf 31339772698647)))) (node (node (node (lf 2483101701) (lf 3825639465) (lf 68726792233005) (lf 9224434968838395494422)) (node (lf 1728659) (lf 1736904) (lf 3195139) (lf 137453047332946)) (node (lf 999886538786652302) (lf 14027448525) (lf 3162467) (lf 999886538786652302)) (node (lf 104465417232550) (lf 138003676356819) (lf 91268860657676) (lf 104465417232550))) (node (node (lf 1006739467) (lf 138001394393267) (lf 68727329169461) (lf 91270471270436)) (node (lf 1252030385236410391) (lf 119310502125705) (lf 3293455) (lf 7748524321546269409330)) (node (lf 12081004709) (lf 1744981) (lf 3252619) (lf 12081004709)) (node (lf 1378133375302656034) (lf 16980353237) (lf 82472901722126) (lf 1378133375302656034))) (node (node (lf 95118293049483) (lf 12685107357) (lf 16712130743) (lf 135251071254566)) (node (lf 10268893321) (lf 99740291233316286277107722) (lf 3260711) (lf 9076743949046417866822)) (node (lf 97318121824421) (lf 65426781003799) (lf 7305541231908302716936) (lf 97318121824421)) (node (lf 12416622771) (lf 1827037) (lf 7305712371992677990414) (lf 12416622771))) (node (node (lf 96217938927759) (lf 17114325167) (lf 138555311210682) (lf 1622086)) (node (lf 120407060603019) (lf 15906513101) (lf 3211591) (lf 120407060603019)) (node (lf 59926403915789) (lf 14564384921) (lf 1114120) (lf 59926403915789)) (node (lf 65424633258007) (lf 1908841) (lf 91269531746326) (lf 65424633258007)))) (node (node (node (lf 9740061028098951421956) (lf 16711622839) (lf 139104127393965) (lf 108861986488346)) (node (lf 12013756563) (lf 1468216364308684866) (lf 3260675) (lf 135255500439656)) (node (lf 303139) (lf 16174948557) (lf 3309923) (lf 303139)) (node (lf 7583703057) (lf 138003407855771) (lf 115458116829196) (lf 7583703057))) (node (node (lf 5033287691) (lf 138001528610971) (lf 136905641074869) (lf 1343524)) (node (lf 100615985504407) (lf 14564270217) (lf 3326231) (lf 111062620389426)) (node (lf 1324087979945549858) (lf 14832804051) (lf 3187075) (lf 1324087979945549858)) (node (lf 102816485367955) (lf 16980353181) (lf 84671925010446) (lf 102816485367955))) (node (node (lf 112711552966797) (lf 16980091061) (lf 13872496543863466033208) (lf 111062620389426)) (node (lf 1269787) (lf 119860593524939) (lf 3195187) (lf 9076897071433748742214)) (node (lf 101716168335497) (lf 135804250415255) (lf 78074452492296) (lf 101716168335497)) (node (lf 16443154611) (lf 1810641) (lf 8707754993589701623822) (lf 16443154611))) (node (node (lf 927837191354318991) (lf 1564857) (lf 139105067245805) (lf 115462277578826)) (node (lf 8043618172539944263818) (lf 15906480269) (lf 3342663) (lf 8043618172539944263818)) (node (lf 130304812884133) (lf 16711885001) (lf 7305712368694143107080) (lf 130304812884133)) (node (lf 105015642841255) (lf 16712081641) (lf 115458787917846) (lf 105015642841255)))) (node (node (node (lf 110512261243017) (lf 12416524441) (lf 138554371571884) (lf 129752707727386)) (node (lf 14295670937) (lf 1646665) (lf 3350935) (lf 135255768875116)) (node (lf 29139809902597) (lf 1728595) (lf 3309929) (lf 29139809902597)) (node (lf 11879686313) (lf 9224362949183415074970) (lf 134149814779916) (lf 11879686313))) (node (node (lf 13624254603) (lf 1126003273486450842) (lf 136355885252788) (lf 97867675353126)) (node (lf 819742003801809042) (lf 58829979623499) (lf 3277083) (lf 137450899849266)) (node (lf 100067236446375) (lf 1777877) (lf 3416479) (lf 100067236446375)) (node (lf 102266662445202) (lf 17114587355) (lf 111060204470286) (lf 102266662445202))) (node (node (lf 25840603750411) (lf 4228309039) (lf 1121531563521802424) (lf 1458226)) (node (lf 50031738740763) (lf 119860593516682) (lf 3391797) (lf 129755928952906)) (node (lf 128104447385737) (lf 9076798002144061571270) (lf 6567779555349635563528) (lf 128104447385737)) (node (lf 16443154597) (lf 876579) (lf 9002956941965119864846) (lf 16443154597))) (node (node (lf 114908697059465) (lf 1515697) (lf 1139548160517701820) (lf 134153975529546)) (node (lf 990895282651873420) (lf 114912858300615) (lf 3195219) (lf 990895282651873420)) (node (lf 1062952877965025420) (lf 67626072694859) (lf 8560199052099731406856) (lf 1062952877965025420)) (node (lf 105015642742935) (lf 132506789159081) (lf 134150485868566) (lf 105015642742935))))) (node (node (node (node (lf 1204363) (lf 9076653869361651826838) (lf 8255266891) (lf 97866601611286)) (node (lf 1237139) (lf 14295867593) (lf 140204578693311) (lf 1720402)) (node (lf 105014031999119) (lf 8191291231262545068174) (lf 3391829) (lf 105014031999119)) (node (lf 97318524477583) (lf 138003542139091) (lf 84671790792716) (lf 97318524477583))) (node (node (lf 900812294652559497) (lf 11584834534455804051482) (lf 132506990739632) (lf 97866870046746)) (node (lf 116560313417874) (lf 15638012103) (lf 3244301) (lf 135256305746036)) (node (lf 98967590600869) (lf 117661972979858) (lf 3309941) (lf 98967590600869)) (node (lf 1466419) (lf 14832853197) (lf 9076689873965052117004) (lf 1466419))) (node (node (lf 81000834017446539126980612) (lf 4094074925) (lf 1684412239320891446) (lf 129753513033766)) (node (lf 1253401) (lf 58829979607051) (lf 3326245) (lf 9224281872839343685702)) (node (lf 57727112241189) (lf 48934106587207) (lf 7896026213243641315372) (lf 57727112241189)) (node (lf 64324987412517) (lf 17114587343) (lf 134149948997646) (lf 64324987412517))) (node (node (lf 9961593097067841052682) (lf 12819292319) (lf 13946297033705294348346) (lf 115462009143366)) (node (lf 102815008792731) (lf 15906480331) (lf 3408193) (lf 137454792163436)) (node (lf 1417261) (lf 8120901657) (lf 115457848393736) (lf 1417261)) (node (lf 34638307680295) (lf 2023623) (lf 84672461881366) (lf 34638307680295)))) (node (node (node (lf 2483134469) (lf 12416639157) (lf 13429788191944845393964) (lf 137449020801046)) (node (lf 10403111059) (lf 1736908) (lf 3219847) (lf 129757942218856)) (node (lf 999903581552459926) (lf 14027448521) (lf 3195235) (lf 999903581552459926)) (node (lf 104465417232526) (lf 138003676356811) (lf 97865930522636) (lf 104465417232526))) (node (node (lf 1812045835) (lf 138001394393243) (lf 1675407239156768820) (lf 91270471270436)) (node (lf 1252047979033067543) (lf 15638077641) (lf 3211543) (lf 8707755013380910923826)) (node (lf 1368103) (lf 64327672045651) (lf 3277175) (lf 1368103)) (node (lf 1378133375436873762) (lf 14832803997) (lf 7305586271203111387150) (lf 1378133375436873762))) (node (node (lf 112710479093899) (lf 16980091067) (lf 1144050661371592886) (lf 137450094542886)) (node (lf 12416393367) (lf 99740291233317385788735498) (lf 3309863) (lf 127556637229126)) (node (lf 101716168335525) (lf 65426780905495) (lf 78074452492296) (lf 101716168335525)) (node (lf 103915996995749) (lf 1827033) (lf 7748434229762512535566) (lf 103915996995749))) (node (node (lf 96217938911371) (lf 17114325151) (lf 139654822838458) (lf 134153707094086)) (node (lf 102815008776331) (lf 14027432077) (lf 3227975) (lf 102815008776331)) (node (lf 97318390243469) (lf 14564368585) (lf 134149546344456) (lf 97318390243469)) (node (lf 65424633159703) (lf 66527500509225) (lf 97866601611286) (lf 65424633159703)))) (node (node (node (lf 9740205143287027277828) (lf 12416622761) (lf 138554573168844) (lf 111061009776666)) (node (lf 14161240211) (lf 1468220762355195970) (lf 3293443) (lf 137454523727976)) (node (lf 319523) (lf 14027432081) (lf 3342691) (lf 319523)) (node (lf 11879702701) (lf 138003407790235) (lf 127552744914956) (lf 11879702701))) (node (node (lf 5033385995) (lf 138001260109979) (lf 139104664330421) (lf 135250937036836)) (node (lf 118208171548823) (lf 15638012041) (lf 3408153) (lf 8707809056576439468082)) (node (lf 1324087980348203042) (lf 16443416787) (lf 3219847) (lf 1324087980348203042)) (node (lf 837769598330101906) (lf 6376054863) (lf 91268994875406) (lf 837769598330101906))) (node (node (lf 918828892453707914) (lf 12684992669) (lf 136905775554793) (lf 115460666966066)) (node (lf 32437673631771) (lf 981897982156300426) (lf 3277107) (lf 115462277578826)) (node (lf 97318121808009) (lf 122609976631447) (lf 82472499068936) (lf 97318121808009)) (node (lf 12416622757) (lf 1777873) (lf 9002902898769591320590) (lf 12416622757))) (node (node (lf 927837191354310794) (lf 1564849) (lf 139105067180221) (lf 127556905664586)) (node (lf 8043618171440365453450) (lf 8707854109071898132620) (lf 3244363) (lf 8043618171440365453450)) (node (lf 130303739076749) (lf 14564270233) (lf 7748524298456525225992) (lf 130303739076749)) (node (lf 105015642841239) (lf 16175145161) (lf 127553416003606) (lf 105015642841239)))) (node (node (node (lf 92369178460297) (lf 16711622825) (lf 62129722695729) (lf 1261594)) (node (lf 14295670941) (lf 48933166964745) (lf 3449251) (lf 137454792163436)) (node (lf 10773132750418941878306) (lf 1522263958689046594) (lf 3178861) (lf 10773132750418941878306)) (node (lf 11879686289) (lf 9224371956382669815962) (lf 135249326424076) (lf 11879686289))) (node (node (lf 10403045515) (lf 1126004372998078618) (lf 138554908508340) (lf 108862791794726)) (node (lf 963857191877664914) (lf 58829040082955) (lf 3293467) (lf 7748542346939895201862)) (node (lf 1384489) (lf 16443449557) (lf 3383707) (lf 1384489)) (node (lf 102266796662930) (lf 14967070879) (lf 115458251046926) (lf 102266796662930))) (node (node (lf 43432789794827) (lf 12819325111) (lf 1121531562716496056) (lf 134152364916786)) (node (lf 50031738707979) (lf 1679437) (lf 3359035) (lf 135253487173706)) (node (lf 8560118009301034123428) (lf 9076770979996205891734) (lf 91268592222216) (lf 8560118009301034123428)) (node (lf 9002857885867424759972) (lf 194620672196642) (lf 127552879132686) (lf 9002857885867424759972))) (node (node (lf 792713258540826760) (lf 104466222612656) (lf 1139544861982818492) (lf 135253487173706)) (node (lf 1302559) (lf 114912858300559) (lf 3227987) (lf 1302559)) (node (lf 1062952877763625100) (lf 50033349713947) (lf 111059801817096) (lf 1062952877763625100)) (node (lf 135802505322647) (lf 136904835670185) (lf 135249997512726) (lf 135802505322647))))) (node (node (node (node (lf 1196170) (lf 9076653868811560468630) (lf 1941613) (lf 111060741341206)) (node (lf 1269907) (lf 14228750536) (lf 140204243140798) (lf 134154512400466)) (node (lf 122606218043535) (lf 999913480378695822) (lf 3318163) (lf 122606218043535)) (node (lf 105015105872015) (lf 138003542139035) (lf 9224065668171392303116) (lf 105015105872015))) (node (node (lf 900812294652559497) (lf 11585104751533025091634) (lf 132506722107568) (lf 8707773014585280905242)) (node (lf 116560313417880) (lf 13490512009) (lf 3211535) (lf 137455329034356)) (node (lf 11544101029) (lf 119860996235410) (lf 3162487) (lf 11544101029)) (node (lf 32439284441139) (lf 16980353243) (lf 9224281840953506480140) (lf 32439284441139))) (node (node (lf 81000834017453136196747268) (lf 12685107381) (lf 17114800375) (lf 1359910)) (node (lf 1261056277933662230) (lf 99739700883462732043010058) (lf 3162407) (lf 8707809067571555745862)) (node (lf 57727112241161) (lf 65426781003847) (lf 76974940848136) (lf 57727112241161)) (node (lf 11363464596172608782372) (lf 17114587295) (lf 135249460641806) (lf 11363464596172608782372))) (node (node (lf 9961593105863934074890) (lf 17114325175) (lf 139654890217690) (lf 127556637229126)) (node (lf 102814874558611) (lf 13758980237) (lf 3440961) (lf 137455463252086)) (node (lf 59926672416805) (lf 14564384981) (lf 127552476479496) (lf 59926672416805)) (node (lf 30239992635415) (lf 2023591) (lf 90170020102166) (lf 30239992635415)))) (node (node (node (lf 1122313) (lf 12416639145) (lf 139104396091597) (lf 91269800181786)) (node (lf 12013723795) (lf 1630279) (lf 3227907) (lf 1900648)) (node (lf 999903581552459918) (lf 16174948559) (lf 3228003) (lf 999903581552459918)) (node (lf 3288719405) (lf 138003676356763) (lf 108861046964236) (lf 3288719405))) (node (node (lf 5033271307) (lf 105015911276699) (lf 1675405039931916340) (lf 108862657576996)) (node (lf 1252047979033116695) (lf 14027399305) (lf 3277079) (lf 9002902918560800620594)) (node (lf 30239724216359) (lf 1531287651155116117) (lf 3424633) (lf 30239724216359)) (node (lf 102816619602099) (lf 16980353229) (lf 7748308128972945932302) (lf 102816619602099))) (node (node (lf 112711552835723) (lf 12685058221) (lf 2039929) (lf 115459861659686)) (node (lf 14563877015) (lf 120410416455883) (lf 3326247) (lf 129755660517446)) (node (lf 92919941079177) (lf 119311441748119) (lf 7305550239107557474312) (lf 92919941079177)) (node (lf 12148170917) (lf 1827025) (lf 97866064740366) (lf 12148170917))) (node (node (lf 927828394321764490) (lf 1441185969646010416) (lf 2072701) (lf 135253218738246)) (node (lf 6862900449933387776138) (lf 15906611405) (lf 3260743) (lf 6862900449933387776138)) (node (lf 130304007577765) (lf 16711885013) (lf 135249057988616) (lf 130304007577765)) (node (lf 101717107957927) (lf 1621357445551554600) (lf 108861718052886) (lf 101717107957927)))) (node (node (node (lf 9740205152083120300036) (lf 12416622745) (lf 138554573168812) (lf 115459056353306)) (node (lf 14161436819) (lf 1468220762757849154) (lf 3318163) (lf 1933420)) (node (lf 417827) (lf 16174948553) (lf 3178857) (lf 417827)) (node (lf 11879702697) (lf 8191345281055680184474) (lf 129751768203276) (lf 11879702697))) (node (node (lf 9597722763) (lf 855787295844221082) (lf 138555110105300) (lf 137449960325156)) (node (lf 118209782161559) (lf 8560262142083443769480) (lf 3424537) (lf 115460666966066)) (node (lf 100617059377319) (lf 1745107) (lf 3244411) (lf 100617059377319)) (node (lf 102266796671155) (lf 14967070935) (lf 97866064740366) (lf 102266796671155))) (node (node (lf 1171471) (lf 16980091053) (lf 136905775554777) (lf 127555295051826)) (node (lf 32437673615371) (lf 113263389532298) (lf 3309875) (lf 127556905664586)) (node (lf 101716168319113) (lf 122609976533143) (lf 84671522357256) (lf 101716168319113)) (node (lf 12685058213) (lf 122060556402896) (lf 9076689875064563744782) (lf 12685058213))) (node (node (lf 1187857) (lf 1548473) (lf 1139548161054703804) (lf 129755928952906)) (node (lf 10537361549) (lf 1695823) (lf 3293515) (lf 10537361549)) (node (lf 846773498580074636) (lf 16711884953) (lf 108860778528776) (lf 846773498580074636)) (node (lf 100617327796375) (lf 16712016073) (lf 129752439291926) (lf 100617327796375)))) (node (node (node (lf 109961364504713) (lf 16711622809) (lf 1657386792527724592) (lf 134150754304026)) (node (lf 98966516727954) (lf 57729259986953) (lf 3482023) (lf 1998964)) (node (lf 10773096719422698307588) (lf 1522266157712302146) (lf 3285391) (lf 10773096719422698307588)) (node (lf 16174686381) (lf 6241869909) (lf 137448349712396) (lf 16174686381))) (node (node (lf 13624270987) (lf 4094124085) (lf 1135043461982617780) (lf 111061815083046)) (node (lf 963870386017198226) (lf 58829979639883) (lf 3178789) (lf 8560199086184591867974)) (node (lf 26940786663461) (lf 1810645) (lf 7895918111459421437968) (lf 26940786663461)) (node (lf 1482805) (lf 14967038159) (lf 127552879132686) (lf 1482805))) (node (node (lf 43433863536651) (lf 12819325103) (lf 1121530463204868280) (lf 135251876560946)) (node (lf 10404368998033204142090) (lf 59928551710733) (lf 3391803) (lf 9076897073632771997770)) (node (lf 8560081976655523119240) (lf 9076798001593970114710) (lf 97865662087176) (lf 8560081976655523119240)) (node (lf 1499191) (lf 2023657) (lf 134149948997646) (lf 1499191))) (node (node (lf 936828446616682632) (lf 581699) (lf 2089087) (lf 137452510462026)) (node (lf 17044242358287) (lf 122609439695047) (lf 3277139) (lf 17044242358287)) (node (lf 26941189316623) (lf 67626072694811) (lf 115457848393736) (lf 26941189316623)) (node (lf 135801968320663) (lf 1117024664621220008) (lf 137449020801046) (lf 135801968320663))))))
set_option maxRecDepth 524288 in
private def p15726 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1fe040807f0342008a3fec0fb04a2028a3fdc0850ec11fe612a817a812b0e4c04a832689d713ac14947f780ea01bc0ccc19901051fd628083208fe707a409947f183da04ca205c165025606fc16e840b0fdf0a3419584308fdb0e4c04a83288fd707ac0d647e9821a01d23f3c24f032a09f23f2c45107e11f8e0f486e88467114421641cd839a08ca3f0c1bf02511f7e0f4850f826604f428781288fbb04f40ef81328f7f0d2c3df47db868e0a523ecc2f70faf0d0c14c47d583a206e23e9c3150f051f461a1831c8f9f0b7414647cd89aa124a37ac6f5023d1e06235846904ce1e023e5c46d08ce093423e44e384a611f2103c2f909c5080e10382730405138e27182928717051c0994385870a0e2c1eb451d8a3a142a3e4c3350519143e0df86e885930b2427a850e89c308d427047378e6e0c7a3e3c4f105291f160f587ac8f870ad414547c1851a0cac18f47bf83da02ba3dec2a705151e360a1878c8f77002c24b47b9895a02ba3dbc2dd06560a323dac37906411ece26f84e48f631c5424f47af8196008a3d6c1c50dd11eae14d87a986560a2a3d3c1430e550fb622283ed02651e9614a879985361e64145473d84a61cf23d1c29f052910be228842e8a3314641ee47a185120a3414d832b0f3f0a5438e831c8f3b125c3cdc4d70dd11e66195831c846708ac0dd422d845a08cc13e479783ae04aa178c2f105191e5613281108f2706fc0d54791837e10ea3c7c1490f1b002c08f453b811e07dc0de453583ee1d42299c00d023d14ae28685290889148e124817a8a3f032c0504093846a024c0dd45198a020c7228bc03d0a0f023400344e385920a6c16e828889c300e404384e2893f0df4190441f85f20a5a1e4c41f093e0f2208fc113023d0a5613f82948247044c091412182260482164c28105910b2e14082ca858f0a0416342cd85020b32001c4e10005136627084d88967138425944bd8a0e12f2258c5070961137e29d84de8977147c25d44a58a561292289c5350a31128e29a84a28a1314cc29144998a66145a1eec51307b90f2628483c880071264001448b8916000a18ec28306390c8614183208357045c0d54133822a04ca098c11502610a5e13f82968f170924282405384aa014a271c0f701e909be271826e8e1704543854719880a100433b453d80661c62267c27f099d134629e84d08f131bbc26044cf822a133a387c1170e1d047608b81c5023912ae28384aa8a7f1144222452d84fe0a5c22284ef0a3e14b229cc51f0a7114de02c80610a7d06b608b81ac852709fc1494491892214da24ac003092a13323c3c3dd00061254289478584fe0a5c275c00309d614d424546f9899204ca28ac51507b9143e28786f88e5704543954783833a02023c0c3bb090d1dfe18883a507ad1df618c8080886b10d43bdc3ab08f11de60ce817a8eef025c194477587960f3c17a477386d20efc3b8c30d07ad1dbe209828c86730ce419344cf899e04ca3b6c34105151dae01c852e8ed30a9c144476783a606ea3b2c30105b51d8e153801e804f026c0134531811a03ca25bc531096d139e273826e81d303a41374761807e001a3afc087093902de05b80d08ebb022c192475b89a614a629a85288eb3053c09444938926000a0d4c11503511d5e0658085017d1d561a0828c8a430ad4144450b8a160f7224fc49f0a411d4e0208006809f013c0034751846a024c0de474f850200cc1644725864213fe00184ff0a3e124a250c5330941133e26787250529127601e8006878b0f141eb40ed84c203b408740e9893a139a073c0e901ce001a3a6c03b000d1d2e12e827c8a0b06540bd40f38072001a078c0f3000a03c2182c30d0772141418283d7059e1d261b6828c8a5f021c003450587460e9414644e589ca09ba182c30d07ae0a8c182449d893a14ba0e3c259038d014e1d8805301f5136e29d8504895b14d425641c7847e08240d3826f038e136c29d84e48e8f0dcc22e474581c213f425cc52b09711d0e11881f303791d061fe845e8e7f0754095473d875e11f239dc25d046d1ce60ea814d02511c6e38d84ac86e30dc4068473789ea13f2254c52b0951137629e84dc8e63022c398473587ca1a82399c17502551cc619b83268e5f14ac29b451d8a661472396c1db02551cae26481308a1b14341ee4729899612be28f84ae89e3141c278448f891e000a393c089000d125e0018495892e125224dc49b099d1c9624d84f2891b123413f84eb052d1c7e141871e894f14d4253471984fe0be438c472389e2141c266472185060d1c38fc29706421c76275871b8a6a13ea38cc4030df513d629584f4891312240014707822a1c1a262c49b09891c5e173828c863f0a0c18f46f380061bcc09145018a0e1402215c283085614461ee831f0a221c5628f84fe89930f7426485350a191c4e04280068e230b9420a470f85060c840d6870d8a02141c26b470b828a04ca384c6eb09a506a60d484d3091a1324099470783d206b2382c51107b912fe29984be8e031c1438083dc8e0b07140d547038502100c37e47018a22135628f84d48dff0b2c00184f50a56123a37dc6fb059913de28384f68dfb0b2c37dc49109e91be614083dc8def023c00346f580061bce25f853309111bc601b80068ddf14d4275449189221bb628783dc8dd714d42644135822a04d2374c1170351) (q (ReplayFast.packedGroup 6 0x7c0d0815c91ef0d2c0f5811709261c9425784d5015e036c3f548f588e610f2479c02b0b0523c61b7845c91df02142fe48e586960c740f388e48f9b140440446e58ce6101434546db8db61014372473786fa1cdc447460d822e1f32303c60d080a181a260c4c1023d23b6074845291d7136441248cf919e1efa469c03101fe234c24948e9810e188a473c0890cb5181604280890c09239627d85030dd6136409987e10fc51e46227879091c70f4c1e7831107320b5222ac455087521fe180887f10a923860448660904f209c09944c9822e13240f3852b0fc204ca46cc3430f0516c604285b08f3b079c3ce47cd83ce1f3235bc0890d6d173604485cc8c4f236431348df806a194a46ec0350ced236e201867891b300d430d48d7872a0b6246ac4cd0265234e25d80e08e8b03fc3a248d188a20d2c28c47458e8a0c7a467c0d90641223e01a888e8deb051437a48cd8112194a160c34904fe1e1c1ee84f10a02226c16083209197021404585f2919302142f848c7810a021c2f247b98f7206b2462c349093d230e04386188f630d243d848c1811619ca45fc0ff117d1c7644c871d109d124608b837f0446100424888928efb00743be80228e13209438488ac894f129c032452d88a20d340f5852c917f0d3405748bd899a04d245dc39505b522e62608120916f04f403b8020916b113c1f848ad828a22b23dcc7b909a522ce0308134916309fc43848af827a1fca456c1e7026522ae0df8120915302142fa48a789e6140c44248a583d2133a44fc349113e2262451c0850bed228604285f88e1f13ec38784ad01ae02ba44fc71d0641227611184010e0122261a4827f1111102620483ee89ff0df401a84fe91370d2414b448d86921234427410d84d204321e3c3c70f0122661a48294912f16ec44ac4030b81224e23884648e1b1c3418e489189e60a52447c37d059522360fb839c91170e8c1d482d891132224281849e911300d40014887838a1f8a442c2970f6b0bdc3da82da847b0e443a0823d05b51bfe1be80350dfd20960e28824857b045428a42bb85760af427f488386f610142884881838a2016111837f100921fe3bf82da90eb172420085c086e3027c1b880a4903f140c42c44ff89fe0c7a103c033040d14ae08b881e8a33045c295436385061462064c36301911c9608b872490bb00cc42e470182261c02424c03b10e911de0a7847684b308fc12c42a385420a8a3ddc84905ad0f6608987ba822b09fc08a435f841e0d7a1dcc2e50771058601583d882bf058413d815e90c300fc43042cf80760b3a166c035059912d604784b489cb0dcc272482f875e20ba221c44307e121f6172876890f70cd4145439d811e06e21cdc39d07960e6a076c00501961d5c07680ba89b70d3414a44b583f206e2197c175024d0326064832f09b612d243cc7090265149e01d82d887930d1c3d043098a12149a0c9c19306120f2243bc15b024d12de20084b690eb0b9c40d82d910aa0c1414448738972037a438c031000521be17282d8822b045400140ab81fe02aa436c2d906160b6a419c47308d50c3e1878426881f05d439982f305a31064207841a859f0b9c16a425d859e0b44424411184ba04ac0888128847b0c2c11e832910660c9a1dcc83107720b62288c2830a2121ae1108804891b123427d486982d614ca433c1d10251219611081aa90c70d240f3870e90c30c0403744e788aa10e225bc4710819031e06384b709cd1f363e681ac90bf073c094478386fe0c820bec01d00460c643c1417982f209e40be485d85f21e121afc20d02510d761af83cd06b9216e1b4835a90b30dfc18f485785ce0a220b8c03b0e4d05b60b9816f04f902660b6817104f9015604c805490ab00fc18082d690a7076c094476f86821cb40ed876f087d052e0a5814d04f921462508016909f0d2418e451d822e196a077c0f701dd11de23b8217025111de00e877d0a390f1e23b847d07960e9c243846c84db09b41e3810e909b0dcc1b7828a90971dcc1df828b06ce0f5a424c28d05b20a241b683b907461dc23bfc3b70efd211e1bd831e8a4b07540ab442f863e1494217415782ae04a2422c317084d0f6e12983da9087053c420c127049e04a241fc253025520f6228883707e120ee1c883288eff0da43bf42a385c60a8c1eb4111841e20e205cc26501720f0c08848398336092413e443586921c7a207c253081e10d4146483789e2146a1edc41b082e0c4c21343d987b60f64004848a906b02bc14b84b309e520ce1b383bf07ad1d061c882d8859b10141c082cc8df70a0437d44438dd61bbc14a84430265125608a81e70929139610e874084b3096410484e490630b9416b482f84ae104c23d40ed878603b2416c39105b20014193482b85e60a2211ec3a507520c9a11dc23b04e208f2414c02b092d14962808524904f04f409446f9822a1be2412c1e70dd1019e253806690470df418f4821806a0b3240fc70509aa1ba240ec0f7010e029240dc03b05ce0b5a40cc09b017914ae0f5852a902f00a4003451d829e008a206c51d081920560a281309027053c0934805900a06aa37ec2810df920460ef880f837e06e23f0c13d0fc12036261811e9017045c1ee480986f60c82403c1150dd92016386831e8983130437581329007144c1f84495892a04ca400c4bf0a651ffe01d82e905ad) (ReplayFast.packedGroup 6 0x49204cc26b029a065413e816d01321e2c3f381b7026e21023fec4f109ee081a253c02b00f2129c245476581fa0d0c0614763807e1d921edc27d02da0f6c095474b848e1d2a3a3c2830915130625784d5098108f601d823c8897249c18e443d86ae0bfc14c4433830a04ea1d9c2f30a410626138827903110e2e20087050a72224a126c005086621ba109c21308960e2a073c43d011206ec052824d01ce0eca1c5c3f70e8d0e0622888030a190c2e20283810df9016602c813080fb068403e428583d20e2a078c21b02c50206144828b0616147203dc28501961d8c07883150092020428e83570196247400f810700f614723eac2690175077613c827b03b918e631c81c50d910cde19b809481431ff4050436b86d6028202cc059002d0c9e1c8832688b30a0c01680090925099e14082df096d08c6118846d04ce06f20c6c505032a09c40c6419d833a1f521fdc1a307f62112158c2b105150dde22c83d6843f087c1bb80d0816302c4003462f8c5e19a40b5858e89cb10f4272494f86f61bf2437c83110de0c14496494d86620f5a498c2e70f75180e13f89310fb5180630083470c05252e1e1835a92271474145410f85021e1a085c10b021d0e4e32c81c50d3109560458337122502761c98751013a024a025c0050196027c02582548e5304d439480ae923b021448e4799868e134c26b86ef0a021e620a9c15102a609f24a4c2ad0511251e19a8912928b09dc10a83ac8e330d9c1ad46fb86f61bea36dc7190db6100c33f491580020482489c91306491c8e391829685430a8417082888f5300fc14c891505b50eae17f83d707561ea24a1c2e505191ea620a841b08b7067c4224433860220c2208c7a906c50ffe0fc81bc86df049c0948289051610441ff83df06de10cc10c845a91b700fc1dc474f85f21d3a46bc8db11ad2506498889a927f10041ee478586921e1249ec34b125d21ce07f8873091d1e663cc87da9277100c39b4939898a145249bc00d0de522f624b88bc926b1284244493380620dfc497c283125d24c6377850c925f249c190489184fe22423cdc4970f3524b617282889257002c0a181d183a20482494c009092d249e00185029123000c448492585be1c0a491c293000613ca490c2f905252466179817683a3125c261411382260742414c11310512376089892089d7044c27542bd82260af2441c11311051bd608986f48583044c1604871822621c2379c1130de522c608988b091a7044c46e46ff82261bfa27fc11309fd22260898888896f044c25b42bb82260aea206c11308191e1e089878690bb044c42e45118226144237dc1130df50d8e08983628dfb044c37e42c982260b22245c113091512260898488891f044c24744938226124a28ac1130a291c1608987048a17044c28546ed82261bb21eec11307b91436089850c892f044c24b40038226000a3c2c1130f0914f6089853c8e07044c381442b822610aa3fcc11311a50cf6067833d0141147619d833f07ad087610e81c98336058a0a6c14d039204a2089c51d0226073c3fc48d5868210ea41bc29f07e220dc14a40f182aa03c40124839825220e40954125839e0492089c1130c651fe628e8089123509960d080828217099405f810a8423038c08741d1905223520cec1d1123103d60cd87f881e3067409340b980761c4a04ec1af012e1ddc1ce809d01e203d401e80b8816f084405b425584aa0eb23a5c20d0e9524861418496874711cc419846907760e8c1cb43ed8a521bac377834703d20fb43ed48a5819605f21d6c09f01460eb407d44df868e229205bc36b016d0e7604b832683df07bc04784df0739072e04781ca89bf07c411fc2170175072e0f881cb0369082e11f820a844b137c11243b3876603ea48fc0890369082e105826e923b032c05e491b8372246608881ba89b71ba426986ef09b5245e21e843706e6086422e42578832105412b877a89d70a7c275491587460d9c1db83d69227244c14543c590da0f1416d477f8efe0b8c3b982da92270a343bf83269223077c3ab481d83a6207247bc3e50d251246141849091c70c3447148dd84fe125a1d0c3a10191235e45d867690ff00fc43f462791ba189a23bc27b08ed22ee20186968f73010446b4725808222ea38dc0410c1d1c3e1ef866e898302b438d86e8835304ac0d481268493092411b411788e6119a06ec1450981036e17b82d281b30d240f380db0e1e037406c87b881b7079c1a4811709261c9406d860c8e3706fc06280a281af0d2c08b871b11ee135c3f580d701ba12b427d832081af1efc06b88f6921f03441e880fa8f3b045c3ce490d82b604a23a2c22306fe00c43a2490b88e6106a02ac00500a9242606280c0920f13bc27984d50fbf126c3ef4827868e209a482c275046d240e1a4890305860b1421a4903822e1e1415f872481b712bc06d80ae92030f9c33e470f86921c3c19048ff87be19f23adc48308d111163ad8444904f1c3418e84fb0a061bac26c88270fc523f626e82288a1f079c2874827837e069c413470d868e1c3438348fb85362262478c347063918d631a869b0e661672449c4011125233e33884050cc520861bf837d0d891c6e46784968d77101435d443986fa2082174c71b0639055e21c815711e101560ba873305d201520d4c1bf027a06a2467c34b0962140446748f98046))) (q (ReplayFast.packedGroup 6 0x1454262814300161e7c40881208f9b1f3449347ef8656220a380c2830e011fa60df88b88fcf0afc3fa470d8636045c1d1832b04421c323e9c14505651ea60a181e905651e7e0a182b28f130d0408b44c186561304277405380a604aa37fc3470dfd147e17987a08037076c396876d0036014a22ac283096e11c416e87ee84a3076c1a084550439028e0658713010a0d04146851f014609440264767856a1db237cc2830286145415984c503be203c210407b8ed21ef403d87128a570a9c1ab404980922562125c90704950f161a3829f107a1e8a029c34100a60a32125c8270f561f6a10fc8ab0371074e1418939061d02c60448373036e074c3b3834101460294125828d043e013405843b1868e23c43cf84fb05361bac45787ae834325640d087ae86af25643d7835703430684107815c86af001c3ab880306ae008a159c2830df10abe141852a84f7053c409827b0275096615982ae81f70bd419a8331078a1f2a026c3b1009a03ea112c22504b11dfe202837b12a91cae141872a8ee3079c0854723838a070c476410b8e4604ca05ec10b01791d761958312870f1c541c34317862e24b2253c22303550bf617e84a6886f00fc1b74425925a10921c1c03b10dd0ca6199838307ae0b641df800506510ef61d4894c84a710ec129843680df1d8c1de806f0ec111ee417883f08f50a8e151829884a7094c23d424f849e05ea3a4c3350645148e1b3891c8507095414186848783066c29143b78116001a1cac3c10f950d46150803f0ec60c0442a887f072e0edc1ca881b06a21ef404142af855e0f5a1ccc75d06661d243b8828883330e643e4877f10f5020e0868083033209d43f4475d85c6254a06dc37901b50efe1db83bf05a51ca601f891a887b0bac1578288874b21541d2876286a30c0421e82e106a20a6237fc3630f56180a1a8c35107ad0e161eb838506aa0ca2087c403021d1bee15387bd013623e2300c05302551526153876c848f08e40de8247037113fe0b5859289db1a2c238868687131a0c200868a87070e241c143ef828e0fba18ec31d0d0512be04486f0886713b427e88990f56213a20fc347083d0a5e21082818f121e8a10ac149106d08461408033092d01a601982f90829008e065895900460684034815d04e60854108809e84ff10142c840e783a6039a0c4c347124e14043c1415182a210ca077c347114d02be1a480ae80c30624282405f82d61662028c0510fa5017601c80ee80b709fc02d8729015e20d4257805f0925016e13f805b09e60a5c030805d1179016e24d811500b604d2174c0ff05d113ae002871710ae206c445836d094f0c0c1eb4487926a0062229c00b001a1522224c27504011116228834b03d611143e2441d805a1122074c3f107de114c20e80e888af07a422b4485869607ac057445d828a115e43c87ac88970a042018514889305ac49b40a785ba1cda029c0a3014e021c029438387060f5a223c1c50841110e14f81470a26110a213c005017d108e0ff80c28273022409c44218292105e0058120882b09fc49143ff806221ca1d1c3a3022d0fde13f84ea87e70a0c468430b806a0c2a1eac009094d0eee202894e872f0c043d440d78506035a06cc27f01b10b46168812a870f09fc382437784fe24a2073c34101cd0cf6042833c81ef021c07b437383a623521b5c08f07fd0aee14082ba857b09fc15e431985021bfa189c28109fd0a5641582f302ea0cbc1fd841880ff0a0c22540758ec2001c00f803b00fd01be002807500de0c4c37d819880231bbc00882948627001418c87f680231bac25680ad002204ca187c16b0f1909260b58696845b0d9c1b5419786221db20c5c197031508660f481ed0c01076647e826e833f0a0c46e880a82ef0e14194411788e610dc0ec8249033e045c1f9830e822f076412488f5049e11cc21b8219033e09f411683f3084e0f4c1e783d508ba120c2248117049e076c3ae81770ffe0e5a124c24908e610dc1fb876c84f7097c3f3424988e6092448b876c849311cc20a824911ea076412781db123109260ec827508e610dc22b841511ea0bbc17583d7090211a408b838f0491098e0cf84268493074c124422d88e6067c116827d08d611a42428483070e098c1ea842108b9098e1bb842683b323d40e981d904f6242c2398417062610dc13183a507ae0dcc3b6426388e610dc08b883304c6111c243427b921611cc20b8313086e23d410c83cd0776045c242827b084609f21ddc90b08e6105c1898437071e0eec23483f3120a109a3e3c7c7124d009e15a87c3121a056c013474987220b4a1dcc2e50e9224b21b7c2e510620ee417fc28d05120c3428e40558076015400342fb82b60ad41b7408185fe0bec28e808105460a3222dc4730512242c22d841492b3032c00f410d80de04340384399800a251a16bc2d305ae01041cc427b8902117413d842692af050c0a2856692ab00bc37e495385c20f5a45cc14511712546141850a92830a0c4a0492784fe0f7210ec1db0e5a214c10e843a81ef03dc04f491d86660f5a18cc30d063201ba1a9c35306b20f5a48dc2fd05ad200e06580ba8fab04ec3ea87e684c3098441c47bf807624c23c5c0850de10ba61a582e90f7d1bee18a828889b70be437d41b783a606e20cac3e70add04e60e7891a826f073c446412583d6136a04cc0990272) (q (ReplayFast.packedGroup 6 0x1c3439385af112a0af22d7c03506260cac08b85dd0b9e16bc2ef47278af20aec02285bb0e1a00d435985dc8e1b0f7c2dd803506fa21ec2e346d9808a19e215dc045057615e2273c1df0ec910e6329843907be1b7221cc70d074611cc33e82210f26139a15dc8b109f200c433c82f900d20df421c829b058e0b7415d832b050d1ace24b86b28af315e434246b3899a1aca369c3e10cc915e602285790da616ec0228897006a1192053c769014e1ef2369c6d30db201142dd85798af20114087c6790062043c34b46f585ba0c622bcc6d3008a1b7c37a82f3051a0cac18983e50062237426b80d30e4e15e436e47278062237426686d70d67051435946f58cc61b6617986d88dbf0f8433546dd8ca619f4443867a8db31d7414646d3808a034c0218006814f0cac05346b3826620440e846af8db21b7c2edc1450fe515e61d183e504421acc38386dc823b1abc369811d0af10c8e16f83228b5f0514439432388060c6207dc391000a1d0416d80fb05c60c8c3b9828a8a8b00241fb4527801201e414f8147098321442444305860a215a246c44f08990fbe1a481e71136130424643bd855e046c1594075856a032c29082e100e90c3e187856e808b01141d4c0410a5d0e960208712808b011430e435d853e0fba19cc50109e20d1c4424045808a18ca17fc5af0e12176a0ccc4d90266046c3744045808a0b9c40d8527071a0bfa0bcc3df0cbd030607e80c0808b01142cc40718fee151a022c045074a01c4016800d033209341d4407180e201141d2833902f1080e0f4879a82f30f7c01f828f025a0dbc12a871302f21a0c32a86890be6080c1ae84ff03d20d342a243a9807e0dbc34184ff0de90e9602283a500e20ea41de452383c200621dec00d005a2374261803f0ec210dc38983bd028a21a432c80d90bed0ef632b80d911510ec60b586f287530034016803f022a03bc1ef865f01b223bc3b043a5867201121b3c8ad11950ce601f8726866b13c42808350808b011405a4199849a1a02022c071008a06642cc42e983be1fa2126c3910e6109260a2886883330034394819904921a3a0ccc1150a060b94496828d05360cac20a80db81b60c7a022c335008a1ca42db8581001a0f7c24b85c7099a135c0f487f30f5a050c2e287670a99011619a807105d2011439486850722066412642e980e20cd402283df0e520ba42c685470b3a050c1ec874885d301c41ef8729001a0e92126c24d0d3d01161ef87290a421f0c15a82dd05ca0cac022868501f70b841d482e507220ce400280fa808b01142c6859d05d20ec42c14045801a1fe408a848f0986140c25288f10d3605ac43488b700890cd63b1833504aa16f219ac3350ec6166400687f909861a142b58367061e1a5a076c1f901d90ce61c8833910760e5429143358ec614843e182e507520b843428391066a0ef41ca8776907f00342a347638ec601c23e6c00d0b011d8e39483df101a0e9608a83858d42140c27983518fb61eac47842a384420e12038c071109219aa126c56b0ffe071432d40718cd601c40dcc763071a0e94180885506a20a8a038c071037200340058546837302d433583e100e21ca4347895711ba074426681bf0266077c1f2885b0f9a09340dc40718cd604b4069883f007e215418083a50ec60e34038483f8cd602d4394887d107e216e124880d801a1662124c14511ba1664124880c907f0f8434747cd828a2374350865b0e9313343f94729805a00c42c044eb85ce1ca427545ad838a1ffa1e8c7090b590e7641a831e804b216c01242ab828a23740e882a9899a06fc099818b83be06e2086c85705ce206c1828526816b0954342407180e20f5c1558351053101c618082a9062a0a64430810d00e202d4082818b004906660cc874886cf0e443bb839d06ce0b941df8398870b051441f81bc867b0034469431181220e1208ec1430fe503e60178584819f05ac08e40a186921f32026c76d0682021400380a3051a0c4415b83d1019e0cf405080f9009921ee1a3892e8feb1fd4493478f80161192140c2810f1d21e6006846490e707140e847238e2a1bda215c2dd08560a321b2c34101ce0646179828c80330514005829f084200641f783f106ca064439144c5888e131428a48718dde143241fc1df056520f615a87ae906f0a6c45a44178286105a41ac715092520ce24b84cc890f06fc25a42838506121a0e8c28303a11e9e14187a6883b0a0c20e4829850622721c5c28307150f5614183d487030a0c1c0479b85061e6a403c283127d0ffe14183fe82270a0c08947f9850620a23cec2830ff11e1e14189028e5f0a0c3ce460d85061832264c28309911bd614186f48e0b0a0c43846f385061bca25bc283096d1036141840c892b0a0c24a4519850614621ecc28307b1122e141848a89130a0c244448f8506123a249c2830925145614185148def0a0c382450b8506142a376c2830dd90f7614183dc8a1b0a0c28644978506125a001c28300050d4e1a9875688cb0a0c3c3442b865614421b4c2830a2a1314403872f08421e7c0df81df036a0884215846483430a6c3b6402381121bdc401875700460da44a540238342008a418c3bb0f6e220a3f7c7ef0f85209e16e852081631db415a80b08787032c050402390061d5c1e18022901f0d1c1f684fb1011202e0a382b28fff0a0c49547f78506) (ReplayFast.packedGroup 6 0x16c34240ab88061b3a02dc61d003e037c055800d02f2066423e83df00b506661f0818180160dca0bcc0ab001a011407f801e8157037c30e817903020df401a811d10f602aa08ec0350626237419584cd09ae1f0c1f0870f034a1104443811c830318740bc8035008a0c4c001832b09f2045c1be803511ae1f3c165417981be011430e801f0e1a05e401680fe82f3067c46e84d7034a0c6c21c88d682830d1c1c3849e81bf007c09a80de827f1bc42c14135801a03ce378859881bf011430e80df01e60f843358115911217e2079c3e10cc6205c3a380030dde03ca07fc6f10b21037e022861d01fe037c1be80350dbe21ec24784b90d420dac0fc822101c203f440182a90ad503fe38983e10052198c08a84f301e7140c1a888fe81bf0df401a83e10ca221ec0bc405b8de2167200fc01f0c3a021c02d801f0c3a03cc40640a9834219ea04ec00d0b21016e02d85c280bb0b14161872080b70274022801f0c3a037c054809d00ba016c36c803305f2084442e84cd06861a3c2fc83f70e1624442b540a9808a007c30e805d013a02a406fc67910ba0d0c3f68684815302a4055c3df0d4102a619a81e908c2133426b87f3026a1f8c0548706813b027402e801f0066084426684d701561cd433540ab88c207a410187f30e0e04d4054c1c3027e060411484dd0415027602e8045003e187404e802b008a02a204ec5af013a198c0e280ab07ca19f2055c497099a11043f985db0d5e05140a185490af5027624b84d708c21bcc0e886e90356050409f81e504820762034c66d022e19a2032c7af0fba1d5a02dc1e700b5017600f861d00d20174079800d0b190176034800d003e187403282350ea21604270805d0a6202aa032c045003e18743a881df00d204b403283eb028a04cc26684f10016003405480930ea2083404e823501e6164c2a386fb0b1e0be420f889b0b3a0dac2c140a981e61642032c01f0c3a01a4006806501e61652032c0450cf2007c30e809d07be1a14049875107c20834096866b00ca02a421a820506f208c2055c38f0f2901a632d8069003e18743a881df012606fc45c868e80d3196c36c80690b8501de438841e80d3007c30e86df013a1a1417c80330c3a1e141ef80658ea20be40ef8065068e1a82032c10b027a050c2fc883d0ad5016e1a4805a803f07b4045819903da011433c80df03c6007c2de85dd0b620bfc456401f80d2002c0f1803505f20f6437088cb03ce03fc45684cd09e212ac258892100ca02ac14d8077018a007c2bf406983c600d403482270bb901a601a8497099a078c121806905360be401a811509f20df418982c706560b7414341e383c615d217fc4cd0a0223120f1c6b706fa10d430240df83da06640f1800b01be0d9c2e885d90b9a1544042854905fd0d9e06f81e3001601140f681990cf200d41be85750bba0d9c1d088ad099a140418f832b0f7a154a1d0c5b103d90d9e2a78469010a0f442ea40df83c6002c02281ed033219e41b380df11961b84456870909360e842bf85490dc50e8622586c881bf002c01a837d0d1e22840f380ff115a1c2426684cb096212f428084d50156037c18f86e903820e821b3c8e703d9078e0f185c2844f051424a85b083c701140f681990cf2089c0f1424386ce1a02113c211099a1a3c45688a083c71a140f680450cf200d410884cd08c20df4302893d07fe1e74121842b102a1c2c0c0817f03c61ecc113442b833223dc36643b38016232436086d70ba615f20ccc1ed011607b402283b3085611742b985bd0aea16c40f388c509f6140c37581988aeb02242e7457388ba10ac2de803506fa21ec1ef85e088bb16ec215c6790d0a0f661be843511410ece02285af076618e41ec83e1001617442a7842b0b950f661ec814307c200d424b84cd0b961fcc1ef85d687b30f842e886bd0a9d0ece02285af07660f8401a800b0916128c00184f907b213340a1866506fa0c4c195828b051a0a6c16e8059058d0ece31c80450b5e0f8435f800d07660dcc22e857486e70dcc2bb43b38ae61aac2d085210f860ecc16e832b12761ab235fc3e10d7d1b0e1a1849e8d7f199439883128d7b1d743e14639811207b2154c00b0286125c15487fe87030a6c1c041ed84aa07b22d1c5a30ca5176e36185db0d7d174e38485490cf516962f888250cf5168e359867482bb05743be41dd84f207741d6447d868e046c24f44698a921e241a085d308d20a32215c3e106e70f7c23e41ed83da170a109c42b0df906de1b981b704261db2225c341022e112c363445d808a0f8429082b507be1af42d182f30eda1b2c363863903d2100c15742bb8d0e1c242f941ed8d0a0aec0f686d906fa10d417c80d30b4a1c7c1a1800b001a16642b585f9000e028c3ab80490d3e077c22e868e8b4b0aec0f686d906fa0be4390800b0ad60df421a85f90cb603b435040498a420ad402440ed86d603b4003443585f210d223ec37d001a14843e182dd06561cdc18f8403023616941d986d08237140c26c84fb0dd61fcc08d87e288d30b7438143a788d20e9c23e473186561f0c2b041ed8e4e07b415d472787ca19aa386c0450b5d177e16e87c083db011436f800b001a177c46b800b025a1a3c33586a10ad6051429582b303da17e22efc66b0b3215ac153882a8b5f0f8433145798ffa0f7215dc6850af2011415d85bb006a)))) (q (q (ReplayFast.packedGroup 6 0xf7427a850100be0ef4464405f867a231a023c66b042a0f9c3198005086e13ac0f188a1069210cc45387a1094a136416e86970d42166402f87eb01de003401680d5008d0ef6447837d0bbd0cf61a483dd06c613c41de42158d0a196c3358633067a0f443af83e70c3a0df41f183d90d421a3c34f834708a211140e282150bf210bc2b5832b0de20f0a1ecc78901510f461f386330ec219f43af861d0de2037c2c8800d00fd0f0e14682ef078501fe1a3807f0f56224219ec3e70ec2235c319875f0c3a0f441ee86f101be0cf42c843d186fa076435042db80162372131c38d05b5035e06b82630e210506179875481531a141f48141011202a21e2c035042502a6054866a87670dec10940a98d4618cc1d98141078a196c1bf82030446021405480a10bf102a6464889f0e0202a21e2c1e302810ef619588fb05150ece33586a3086e0e8c1de83e7076618721dec08702831a141f4875f0ec218cc30e820307ce001c378802902820dfc1d982130cc50ece0c486a08283080c0a086c51042084a0a0c3b302821b9a1d9c8790b4d037e01a80de87571aec3294203840619e21d1c69708021a8a1d0c705103d0c06180803f072e2124041439f85ca116a1ccc03510610e5e15387bd05420e5a077c0ef096612120f5c1eb117d019e0158066870f123421642c980560dda0b2c1650591019e004807900ce122a0ccc2e5105a06641e781aa85fb00ec1b742db807e0bf416d404d8a2e01321b9c00905750d9e195885886af0b943aa4335800a0dba198c29b0c050ca617287c88637051c1e24177866205da18cc3dd0a020d243da894080b30a7c0a3800900b20a4a17fc2f708290b2616e84b6858f002423242bb853e2242108c723108d07e60068210836f00d402d4157880a15c2089c03511b902ae32d8679015601ec05582c7016a0a9c145832b07ca17e447286a0819313242f940ab858e04b41f082a7036e055c16380c901561d7c30e40ab8c3a044c153840507ca0a2c19580690c0e178c37381f900660d2c055807e82270a9c145876906560b7408b811282af032416482c7025a0f840ab82c707c20a9c12a876d0d020aec31842c984aa18a2163c3e90c8d044e08982c882af023429540a583b6029208bc0290a5d044e3ec83628193032433c40d382261f843cd40c98cb602d41f4864706fa0f84153803501a609541f2828b014e1da419588bb04060b7418f87350d1e004427d84fd03d218cc29484f501920b1c34f82f70fae14fa064c0c9022e11cc0df81568193045c06483a285d313643ef41dd8e66010a0aec1dd02ba060c3be42c5805e162a161c1470e550abe2fd85f50bce13142aa42ab82aa049a154c76b0b310a1e00487f884df00ac2c242518056162a121c009044d08c60048230848303ec41d42358ed6162a118c03104461832114c2b30fc20aba055c2030155089e24a87e10e5d072609481c90255029605280f5825203d4095420b83aa04a2102c7f70a99080e20286a283f3101431b41d1805e00cc2c041c386be08120e0c1eb0a321e4415741b7810a0d5a0d5c33107310666198832881db00ac293408f811e03b20c7c2e504ad060e10d89448303006c128411b908a109207fc3af08f503e604481b681e700d407c401b8036214a06bc2e5083502b60428802802304640084093861a0eaa034c633002309540088684808b1e2c2c6401f8fee1592008c045015a03cc0f38011069206040a280928023007c0f180ad01e6011400881e706fa035c34781450e1222b415984cd080601a206bc34b01ae046c19040f391ce007a064c32b10d502b6450801e80d3140418f832b0e6a01a202dc37d04250116079801f008a03fc005805b1192079c38488ad099a132c258850109aa1ba40e081830692213c19080ad073e03220c1c0f3003e011400883b301ff03cc00f804500b6051446481e70e1222b445c867b098e06fc1a0876d0876126441b40f38356007a049c8ad01e60aca00fc01f026a0604049801f00ae205c0a281d1092e07040e184c3099a047c40a8133031e07940c184d104dd03ce3b887e70999024e049800d01e6007a049c0930cb5036618c87b70625024e07f8011003e0364049819903db1bc42ca4199812600440cc8667003e07b401787b1092506660498011003e1bc42ca819903db127430e4199805e0df449e88f681271acc01a809281ff03fc32d801f030204d40cc41d9868e1fd207fc0450ca6016c00f80450be203fc0ec800d005a0aaa0ecc5170c39066604980350555024e30e809305d21d420c0c0110d1d03660088045000e00a42d1405b8022011433a40118022022c02d40ab83ce0ef2008c0d901560764008805b03c60df423e88a1118a227c281829b09b21db4412819881b3016c06c808b81161a1206cc0ab03b2004402d81a1118e036445040ab80b6078c02d808b0155047646b8464815700440ec86d307c206041f0811d06260cac08b828d01561bd20ecc8e700b500460f6804511fe0764008804507c211040d286630f321b720f6c1ed00b5004602d801103db011446040118ece011402d81d9002216ba0f1c0870c390046042801083b3016c0d5c045119906863c382c08023158c2f8814303ce0d2400884cf09a60a6c3b685a483330f7c352405b803e127402d41798de2164a02dc25500b5037e016859080b7) (q (ReplayFast.packedGroup 6 0x1bc20386db025a0f8402780f702161d7c20386db023a13242f885e502cb00d41d9411d8ca60e64308410b8b6e13242d540f7825a101c02780bf8db602de33084c90bfd01be03780af8b7a145c3c5868b0c2e164c33982df061501be3898029025a101c1f0804f00f61b6c03785170f1602bc059c02901660ecc30a84910cf502ce0148831017d02be28b84070db601f603e805b0cfd01f62c382c70ab101be3898029080e1b6c2e48061876616ea02cc397109201bc3af803f0e26047200ac0af00c2042c319840701ee005400d805900fa1004059822280fb006c28685150dee1bbc38a807d099202cc17486890d4a17f424883a50c4102ce354867104961a2a03ec6550cbe0d443284059880e1b6c0b280b7016500563198061015e042c07b812d01e201f400a80590076215c3b5871711c60cec15b4015880e100411180150ce10166286851507ba1bbc25186eb041e066c14380590496110c2b240598ade01642ce419b8caa197c2af865d0636194203ec12d0c66018407880af0216101c36d807d02c903de203812d0112073c07b812903361d340aa81cf0256022407a83c102f6027c48f82710196070a0cdc1cf025204f4044819d080e1b6c0b2857900ee1994336837b03b1042e09684070c66018402783a3015e145432d82e90d41013e04481cf01ee04ac0948769009e0f040dd40f18e5a214c029819b01e101f6019812d080e18cc03080f7015e143428a86eb0216083c03e83b30d120a142b2407d80fa1952107c69305d2195a085c6a90cc21a54142857081ef02240e7812b025207240cd820f043609cc13b817b036a03dc11c40af8c660f943518401021604b40c081390a1a12b437586790cd61a1434f865b092202bc30e83a50bf109660e38289051a0cfc12c41c785c60b8412c89128317213422f410b8166100c05bc0330af20ecc33240b3880609ba03ec65d06f600cc20186330abe195c161880b02fe142c1dd838b0a12102c0e3845480c318cc1ef8685080e03fc154805707c20594013806100fa1a94336856d068e092c32e80890f7e166c00489330ea6187a03ec40701fe0f84154816500c201f4148865a80fb100404481cf10be04f40c582b280c3015c013840701fa04b435485710ce20d1c125866111c2073c42f87bf025604f42cf80f500c20f0403e807906e2027c0da81df016e02cc08585370a81059620386db0cfa19fc33186730cf60d1c12587c70ca60a6c0e7828902ca04aa154c3e108060aa42bc866485530f8403b837b0066100c10941d985660e2c0ef81d880ef100c354868b00ee19c2148c057004e201c248856b0cd6187416482a8833f00ac004819e850f1584143858e80a300cc26d40158db60e242b887bf0b3e00ac0b0800901a61bbc24982270e2a0ae400a87a4804f148443b8051004d09be2bc867081ff0d043b688530eaa076c1fe80ff087d082e0178924823b0a8418040c188a6030208dc11b02390566162863e825f03f441c411b806209ba029c1db00a5043e23b810c80bf017c08640fd82b2082a012c025021901be181806e81270db404940c1821e156a03ac2ef067e0a32033c943031e0f8408d80d704f21dea031c08500e900561a181df0912128424784a900f2019c1488017002a04bc06280c100c5019e0ef802b00121224250807900ce0f5409780fd1212004a057c94103ce22cc05742cb85c20b8c158c51d05620f5a15fc40501410176160805d127a0afc3c242b98bfe10042fb415782ae158a0ecc2210369035e388831701ad043e0048588821b18cc077c255021a03bc06a82cb0ed616f415c861d06fa043c1f3889703b2171a087c2f307ce0f242e3410d81de043c08687cc81df095416580ef01aa0b3417983e70d0a0f2435042cd91ae15e433c42cb901a043a14bc5930b3e166c44085848313164c2ce859f03121612120c5970802167a077c10f001a09040778598848300343a68598842f0d241a38608835b0ccc1c88241072a06aa06dc5790ca5000e00184150a06036a087c2550b86035408782170d09043608685ba821f043c2e1411d8e5216ca087c11d0ed6047406a810f07061b54179838307922402087c11d01aa043c0868672821f06b4087861c835b0b9c144828d05360cac16580030a060c7c1bc82ff059d047606a8297023a08ac3398117045606b208ec297075207dc08e42978d0a035414b800307ce0e12165c0310c390aee27f8682852f1ca4137422b808221ba111c6610802196210bc03309161bbc20f821587ce1a820fbc02b0b2107be0b584b683c700ac1d841ad87ce01fc33e4153838a15b20a8c2f90599038625d84d501c104d642387b7059504561ba82b681c31c54111837f0f0606b427380e0820f20a430b40ef800a206c173830505b103561f4866a817f00fc32940a98ae20b1c2cf406b807e0eda02fc255004b0fa40124047801a002c2a540258d0a19ac0128089008d00961f386a10c6600943b081350ebe187408a8678804b0d1c054804707c61d0c319853b0a6a223411581bf0ec21874012805f001615aa012c1f707ce05440a9827d0276085c0f780bf020e01ac012405f81aa00d402f40d58cea0a5c2b1405f8d1e0aec2b540478d0a196c10a8633008e19ac054805f07ce22841a4851f0f12035440681a081ab19f433d87990f89017e46b833d0dda) (ReplayFast.packedGroup 6 0x19cc2bc85bc839302c404481a70fee158a0d3c3dd09ee14343778197040e08120cbc50b097e19c4336856102cf0dec0a1800b01cf22ac0ec40b18682039c40e80b081a318cc1f080d1032e0d042a4871702cd065e1d186f70e2a21240b382a70ed21ef416e832b01020a641a1831d06c613fc34584b70d0d059e4ab81338746142c25f859910d21a5a068c3e10c661b6c06880ab0266057e4ab850b037612fc24c815f06821db43aa819705360bd41f883af089e10fc0df8121084220fa0afc15f001a21a41c9812082bf151c2c684c50b3504ce06883e101561b6c31981330ad21e3c3b58626826702ac3198957016a04b40af850b0a2a12fc24d81670eaa1dac16e839b0476070c000802902421c4c09981c903ce069c2f885ff06f6150a0e4c8df0c49070e0e183bb0f1e158a0b3c6f70a72145424d850b097e02ac4ab80b5039200040148121023e1c4c099872b048a059c12d81cb03a222b415741d18ca6198432e88df06f6089444941cb8d22071432b41c987ba02d4055876b038607243c7856d1052155a0e4c2db0abd070e3c7857081fb1e3c2b340d18c6603e407e80d10d061a2c33981358d0e164c15d826681a3022436d8135000e1d7c06841bb8ace1a340e98594826b1b6c06988790b2220c42cf40ff92ae21a42ca85910a8e167c2cd842106f606fc0ec40fd8d0a022436d80070ed6034601480d081cb17fc3f886a881a319e402d861c8153012c078840f00ea03f417d80ff05620f3406880a911b60b9419a822b125a0a34168825705360cac0b983fb075a217c0df80e5026a1a2c2f985930aca16f430b82310ca904d638e85ed0bfe20142f240e58ce217bc33285b90ca21d1430940a985f6012c20780a90be619cc2c98565005e002411381390ca902a6101840f00960bec03980a901930cf42f840a9881e012c17d80730d460afc2fc40738ce2163c3328663119e15841bd802f0012123c24984f50e2a04d2025c07301ca080c207807301ca06d4025819b015219fc339865304960324114867d025f077c05f40a9833604b4097868b0caa15e437b85bd09aa145c0548617037e129a0dac0290e2502fe03a80be825f066c0ce87130a2e00a41d9812e833f0ecc330419d81a60ecc2bc85c880a31a5402885be833719c42c786650cc6042601783b281cb03c4172892d051a0b4412b816f108902fe21e8352809701cc042840f025a073c095804b017e07240f880cd0396027c07280ba8097073c2928713009605b40fa80f7845e247a054c12b010a1c4c28b804b017d01ce054820300e619ac05482fb010a103c07b87130a2e00a43428109033619fc2c885630c2a038422c419b8b3215ac00480d90c39055e2cf85710336188a084c6530b1a157c0cd861081ef1a1407b865b021216442b1819f0b75042602885c281ef19842e4859f033e15c2039c0ff01520bec07e8085081e01d40e7885f01ee04ac132816d03ea247c12f8261021201cc42580c28213077438940ff85d6252207bc0fd010a073c07b812b036a07d40b640a981fa021407882e5125a02a414682d104ae0efc0b683fb0212206409440f186821cb43b688530eaa076c3b7882f09c901f6019807d0cd21a0c2fb83a3067901f603e8139010a1d8434e86590d06170405c859700560e9430d80e107461bda054c2cb05120a34156851c80fb00cc36d80618d3a018403dc6690d060cf42fb40618e2600a4030404f801201fa019c033009e0b94033c75500cd013e0968033009e0e8c03d85f70992196203dc03307461c4c03d8029007615a41638596809f02240ce83e100ce013a019c0a90066080c207807d027202ac078875f01e603fc2f986550aca090c2c940ff81e6055c07f40f381be03cc30a415789920ecc2f840ff8b1a194c01780fe81e302ac07883ab04fe055c06982430c0d03c605580d30376034c05580c880fb103c09c80ab01e21d7c10180ab0cfe1a2c079807c81e3167c33085ff01a6090c2b8403387c202a4096804f0db603c4019875f0c4e070c26485f683871ac441886b48067018433b80330b8103c630584c90d71034e0e881f70b7502de00480d281531c4c03d80b7081e03c405441bb8aca0b1c2c9419b8012036207fc61100b6194a078c20300521a14064c3b308ca158c00485908153080c03d8713005202a205bc71300521b6c34e80618d060ecc33b4059805e084a00ac12d080e005431980f100c203fc096840701e21d84043803f0e2602dc02c8401099203240dd85fa80b302dc2008139007e1c4c02c810b023902de2038139007e1c4c1d180b6830702bc2fe410b8bda0cf432840bf817e04a207fc5bd080e21d409680f100c204e42e485c501fe143437b86eb09aa16dc2878491075216a207fc12d080e03c403081390b9216dc24883a50b6503c600d80ff01e102fe0c181c8815f077c403850108e210041c5832108c6069c1a1847f070d01be017837680c3101c36d806f0272018408e406f80c201bc20386db027202bc085875f017e066c0dd85fb014219b20ddc4c9092217920cdc5ed0142194205fc5f10992194a059c20b0b1902be20380be80c302bc20386db0272066c0598713005201820cdc5c90e26145c20386db005204be33f805b0c4502ce3898517016503de0e7822f025d01be20386db025a01bc07b83e1009e0476064865481ef))) (q (q (ReplayFast.packedGroup 6 0x2bc19e88ad0d0102be2fa82490b05028e1d280a2815b023c09680a1015a22b44128690815b17d42fd8583028a033a050c0850ec20e94065815c811f195c124858c80e3145424d850b093212fc250895703761cac159886904b616342a387f30a4501263df8000808b19c433286510cce10044a881450a2a12fc24d8869115a163c05c85ee804700ac31980010046011402483890caa164c15d850b001a074c25f856502460ad40e2876d0d0d012602482b50a421f0c031876d05ba0cac038833d109e1004111850311d61a9a038c0710bfd0126047876d07be0a6c0508401044615c402486a88143142c30184bf061e1672047c08f0802088c12086a7001a07140f1841d10ea23a43b0408f8a1612fc03b800d02d6074c09181530abd01de2c6859b0162151a022c03b05ce1dac38b885707461d54195829b0a1a1bbc14982f705aa0de4288868b0caa041c3434023805618cc0688671004610041a083df0f86036a015c02b0c66028402283890d02164c15d850b028a2002022c089000218cc01580d100ee02840228761015a10044a88515067a12fc047800d10d205142fa85bf074a22c430c408f81121d842c1808f074a0622056c695028a04ca050c171000101de33886650cce10044a88145097e21a43df858e805703e43198001004600ac1c4868b0d0e05c42c982bb03a612dc4138564805703e40448171008a14843e180630ec20b74195802b08020cf4038c5fb03de160a015c5c90b3e17fc015800d106a213a022c0f9011201142008951067a12fc038800d02d6074c091856d0aaa06fc25b84b505ba15bc198828880e3100403840458ae2050c09940238c66000406886710cca19b42008951100e11c425f85010046069c317852105ba1032011c76b0e2e0d9c309401f8ec221d2000c01f0db6034431980230a16145437b84a1097e126424d871500021a3432c869d0d0619dc3348145115a203c3858131101217dc0ef81e503c20d0c00c87570ad1000600f86db00460f7427b85150936142c25f80d10c66000434586650d0219cc32a8145115a21a42f985930f1616f429881510c2d000636d801f00461bdc38a85150936142c25f80d10c660114214876d0eaa0a6c16e8051028a21a403b80ad0002198c2c8833d0be214c40514001828a1bdc38a850b093212fc1dd80010052047c09087130fa6220c40481690412042c0f28361043203a203bc6db00a205143b6829b0a1612641f8844f0682057c178825280a3199c33a8051067a01342fa40458db61bdc38a85150936142c25f80b300ee051443480ad008a194c33d8591115a20a42f885310c29011628584bf028a21a437b85390e2a145426c849b0a120dec057870b014214f40ef8045101e20241a18757030617ea022c5ed008a16da057c6510cda221c3d680af0cdd02b633f86610b3e22b438585ff03be14c43ab86c30c4501de34a86570d22039c41488c280cb198435384470ae101864ab80fd03962452011c01f0db60344319812d011203e428a849b00c21a3434e86830cee19a434c837b01421c2c2fb81df06d215a401180ad011e0dac0828101048d018600f86db0a1612fc04480d10c660184340814510d205e40e840618cf218cc00f86db01f2142c25f80d101120194073814510d21bdc38a850d0dde145424d812d00ee0dec07f80a10e1614f40ef80610de2127409f858511b21d5a030c0610b5503fe33682a3071501de04486710b3e1bc42e482f900ee226c04785fe81cf199c33a869506f6082c29e81ed0b7d019636d850b097e03e404480ff00ca039c37c856281cf022407c80e70a1612fc4ab886906f6065c050853d02ae1e2c09f41578df21532073c6f90ae101964ab850b097e19d434a869101ce159a030c08f0045007e3198061056a1db43e1832b003e1b6c068850b0a120194341865509da1a1c0e2843080cb1bdc38a851509361f0c19582b5019201ec19e861d118e12740b387d100c9018636d80d100c2007c36d80d10c66055c33286730caa15942bc81d30f3e16f42c981e70f1617ca0abc6db0a1a1bbc059876d07be0a6c06d833d0fb61aa433e85fd026b06d41d940db8ac219443d4866e81671b6c28584bf026a0cf406d80b302ae05942f8878b039105961bd83b3078a00a401788c70e2604fa0abc6a70ae217fc0da85ac8167194c330810b06f61e2c05940db8a1612fc06d81570ac602c433d41578dfe1bdc29c850b0a1215e42e4854d0b8a171c1bd80af0f3d036e06d85b6826b19b42b086510163071420b40498286137a00fc0d10c6602240588049003e0ad429087c30eea0cfc158831512b21f0c195852105ba1b6c37b871502ce127430e807b0d0613b415d840c80f7208c42c867e803f1b6c0e4801f0d0604d4345401f8db6142c25f81a7039201ec19e81570a2e007c2fb41578c3a05940ab41a78c5e1e342b0407b8db607440d3807a8393158c33b81d30b21069e1ee84f70a1a1bbc0d382070b8101ee36d8669034e198a024c0890db6034403d86f10092059e1ee81d109ee032419e81670be10126024871282cf148416e87ef0e9e1722064c6710fde198a03dc0b10c66022436d80d103921e2c03d801f803e059c064866282cf142c25f8197067a15542fd81670bfd039e005837b01cd072631986db01a207440e486770b8215e433441d18cca) (ReplayFast.packedGroup 6 0x204c29283e7065e214c09d80330cd61a8432d868f0d3e061c2e188a505f214b42fc4061829605b43cb405191ae01442b540598a9a1d7c2ab405180be0fa40ef814f07c604a4093852507ce214c34781bf02de05b4101866b0d421a7c3a581fb0f0217e4237834d04660c2429f4015902605bc0a7832f07c614941ed814f005e032c0fd8014809b1ce40b6812a809705dc1924049804a18aa023c5170bd10116240838d08d900de1e381bc806709f40b682aa80430bec010402b8c3a00b42cc402182b621dc15a88410ef20082011c0fb128e066407d81ad064d007609388410ef2007200fc3ad121e0dc200bc8f30b55005608280ba80230e9c236400184aa00440348000802304e432d8011000204e400a81b901560f8400b812d006e004400a83e10ebe000409c81b9015603cc01985990d1e007c2b54015800204b400a80110046011404087250f7e046c01981e90055011604080450f7a0a9c12c833f05320e341ca40458542250c172851d071a0b4a019c0170d41008e00b8011004604e40558033025a00de023803703d2235c11440378d1219f434d8403099206dc2fe85310c4100ce00b80110d4207a40698139015600ae2cc85c3016e15aa011c3e10021007e142800910650046008866a802f1c9c008c0010022005c3194019879a098a00bc1390cb600040088633002e006401b8931002e006414a88d70f1613242fc4019800200440968019002a18ca00cc0170ebe000400886330032069400b828f0002007c21b803f0f7601141ef871305c60b840e3851d0516045430081d709c6020c12e87cb08d6120c11b401f800203cc00f840707be19e430e868506fa1a7c0118525009617e40f3834910c606a43d0822102da104c3ad40238d1e16642b5802300de00240a3829f00560dca00fc0f311ae19e430e805b0d09005e00f876b000200443198139025a005400b865a802b0054019402f914a049a00bc0170b86007c017822b000200443198049010e034c33c804d0d0a0be402583ef0bf1013617c80228097149405f81df03fa05b40d4402f8002007c147802f0f720b8402283070e4901261ef80010022006431940338682006c10e401f800200cc00f404785e605d4197873f0832068c0b14033802218cc14a87bf005f0b342e1401f802e0004017801f002218cc09c812d030200cc2928259079a0e34240804508be11b423382e508ea0efc39d844c808b0f2c1c684810f9500ce2e1801f0d1e15ac0768598805f19e402186850c3a170c389837d086a17e2015c3b5068a0c4c260851b065a064c1ae40238d1e16642a2856a803f0f7c00bc001002218cc09c801680331a1412586a0802f1a14350824b0cb500563b683f910a500361a685f080030954000840700ea003407880330152011c000800d002a101c019804b081e080c08e8017099217c42c181090bfd005e1d58016802b04e4006c00100ea005400682e5125a0a343aa801e801b005400c8633000200340a080b50eaa0b74017802304060f7428a80510056126c456804d0bf100be0558203005e1d7c07981c2805f080c022402b81a600bc2dc858f03f2198a011c6530cc21dfc2c6400d802a006431980010092080c37b850b0a2a1c5425f849b0056008c055895700c201dc032800d0242196c45681c5055e04d433d4049802a006431980010dca1a0432a8687028a13143848457056615942f9812f0d11008e319819b067a008c01780df01e6231c24e402f857a00342c883b30b3d008e069819d013a0af200bc6530b1a00bc0cf4015803218cc000801505ca10dc43782fd045624b41f0828d0eaa1484014829b0656005c3428023052e003400140238cc216dc06083a10c210066000807506ca0064011804785ca24b4146801f803e095a011c68500020d9410180190dee1c5404486330d1e051402384af0092008c24e861d00f60dfc19583c5051619ec1c0867c8047080c28a849b00460f72024c1450406142c25f83e50d4601242c88663001a0cf409084870be101261bd83c500b212742c2404784061bdc38a802b008b034c33c83b30d4500ae0c8876b065601ec30e40238cfe167c072800d0a2e044c311401f81ae211413c8478803300041b2801505ca24b414683f504ad005e2dc86130ce2199402383a0802b080c3428633002e005400c8591001a0f7419e85f1036a237200cc599001a15e406c82c10b86187428b85f8802f1b4c00b83e10191005e00a83e100e50056000882b03220a9419580150d0a0644195882b05361c7433c85f90f1615e42e140158ce2199410886628003000408c801500f9000631980d10002007c3418669002e008c1d186590d1a0514096850b0a1a1f4c39584a1097e12641f681e503ce078400c85f70ad202e405180a0804718cc00f80170d1a00041d18089028a142c3e984bf03be05c42cb800d043d005e068801f0cd21a0c00086330d3a005c0118597001a0e8c1ee833d0ff2228c3b085c080471964173876b0e2e1d5430d832b0726201200bc08902e2165c1d1800d0a160cf425084bf0bee018c3b085690b82050c3d3879f0f1a01e40bf812104b6091400b801304120a74063401f804600ac319800101a2011402480710802088c1208695001a05ac0a280dd0a66079c26182b90ff2021400f40718a16145425f849b09b201c404780ad0146)) (q (ReplayFast.packedGroup 6 0x17c4036802a80070104002866b00ae000c01d875f00aa03cc00a8591005a002c2f883770012053c06580330039005600a875f00aa00ec079805a802b0104001803b0ebe015c002866b0b0a00b400585e500de01640a7801501960072001c001000a19ac013863f005a000c023400584aa009400280368013153402a8562800b00141f480010b6a01543af803b0c7e183c2c5804b009e1572002c3e90032001c1d48029000200142ae8139015500160028009046900661f480010c1e00c402b80070032162c021800500121574153808105320d0c01e40198002212403240138d1e09541f1802500a6008c1f0866b000201242da801905f60a5421b855d0b16056400940198002191433580190f16018200cc2550c760094024858b00421574004802700320c8c0d08046804f00fc3fd805d0bd1008e36f80230f7e017c00c4023804a18cc0008057004e15742c582510045011e023860e80a704e4020403780020122012c2550232009401b401b80a61d543b6801b06ea0bb415b406d85ca026c14640678682019c039406981ea01a2019c033000d014602f863e8067053c09388410252014409d807700da00ca03bc185030e09f203ac26d089900e63a58110806700e401940738072029200ac0390029007e01c801e80e300e4070406b8072108a034c03906e1015601c8760807700e43784007800e00e603483e500720154000864a8073000402a806b11ce022c450803b00721922035c055000201ac321405587d201a201cc8a101160d2c473803906560152034c0690cd5013e004804e80d7022c450802d0dbd01a6450802d0115019e3c480f080cb000c31f4061805a17aa001c003036d017e001857880bb000c18c405b8006016a02ac0030381013e00180d88097000c053403d8006104201dc00307e500e60018362806b000c37b402d80060cf2015c10f021a053c3ac8813031a093c1f384490275008e004800480270ddc005401180061432007c0030dfd002e00183dc800b1194001c03701aa00440018009000a008c14a8598800b0044001800b0c65000e01b8005000617e41f386a100ba02d2002c005008100360f980f6800b04e401b83e9001e00dc0018011002600141f186750cc6196c350829f024a17c2002c1bf001e001401180410e6603cc0098037000600441f186630d4219d42cc800d06e5004e1f38036801f00dc002802300be01540158003002219ac30e85f90cb61664004848b095a00e401f85c303d60852002c117007a001419b8202800b00f4339803707ce00f4011800f05e60014008400f806e0f9c33186730006085c3d040058b321a8402786628007008c00282ef05d6000c007802d006a00dc1f387130052004a01ac0110012008c00282f30b31004e350866b00fe1a12007c09106220d3c02540038006080a002c28d04aa00040018005001e009431f400f8022000c01182950b32002400980f30c7e19cc1f3867d07d201fc331400584aa000419580030026008c0088005052a187434280f30b320df4004839c800b004c00880250c3a193c316803506fa002c1ce400380460044007800305ca0a341dc8289000a00ec15b806107ea063a030c357004500ee01182e507a60f3c18b830d031e0ca416b400580460b940338003804606643898003004600fc08683e307ce03bc01d8029000a004c2038011001e0b941f4892d07720a341cf82b705360cac1e7830d0e3202f416980c501360de4094813d00c200242c9831f09f6144c2cd86350fca1652030c2830021000e389803b00520004011801105ca24b4146829b065619042c5800900060e741f0837901260b4a001c0030c79004e00980418002017c323403d804601041b7403986de008a009c507006e01940118069002607ec030401380d20194011808d002602ec081806080270314034813d007200f400885990b86002403c801309460582034c04100ca008c0468129024e0f9c028816d07d204ec3ea826b04be09a4101809b08da030c04a80eb071e08b41ad40658a0e0d7c04681d5019a027c07180ba8067083411f402380460f8c01b4023804619ac016c3e9006d008e1d18023006e00cc46b83a50d0a235c1f387bf002218743508599005a013a01bc0010c8d00ce01188d701220c9c41d83550355008e011824d11ad008e01188d70002004434785f90d0a196c14f8349113213a424c8033006e0dcc3df8598806f004414f889909de135444f83790e3a0cac14788d7001e00a443682d90516045402986010e7a06fc432846a8047235c000801100461a3c2fc8685053e0d2444c84e9093204e4019c011053e18cc0128149050210243224023812e08f40114019800218fa008c00100ca0e8c3238019021a0194019856b029e004432d803707ce210c40983e902521a84335806902761efc2824069837e077c37484d706720edc3424037821a004401d810f021a053c1f38843102606340bd813b04ea00bc1004011829e05341f38867002200143a181cd006e04a40d7827a8023053c4338007108604a40d881b3027602640084019806600fc3dd82e3003209642b540658066191c032802500d60432032c647006615ac02a814f102604a41728437051a026c0be40338c8e19e4019856b00be018e0a7885e80a30d7c0fd816c8067235c028856b00be0f8c1f4814f1086) (ReplayFast.packedGroup 3 0x2550d0a004c002866b0002000c00385b500a2001433580410002001c029863b000216d401680350016003c2f4864b0f7e162c12882c90aba1c4c38d802f01960964038815506b2193421380390089001e02080050cd60fac004800700be170a004c01b00cd001e002866b000e00b400480b90cf100263df85f0800f010439c800700c604dc0e7812b00d205cc026800d003d001e020873907d6062c02080050cd600b4008800b0dde002400a87a3001e0d0c003801706ee160a003c00700520ddc2c8859d075207fc03a806a802b003c0ca4009829e1d64409802f02fa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15726 : (runProg 6 (evenMask 217) (s15726,get4 s15726 0) p15726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h55 h57 h67 h74 h85 h98 h115 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u16 := (R (R (R (R Z6477 u21 21) u55 55) u85 85) u119 119)
  have u80 := (R (R (R (R Z6478 u21 21) u55 55) u85 85) u119 119)
  have u64 := (R (R (R (R Z6479 u21 21) u55 55) u85 85) u119 119)
  have u128 := (R (R (R (R Z6480 u21 21) u55 55) u85 85) u119 119)
  have good : Claims4 f s15726 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1409,(R u49 Z2686 49),Z7344⟩,⟨(R Z403 u80 80),(R u49 (R u1 Z1678 1) 49),Z3249,(R (R Z7667 u21 21) u85 85)⟩,⟨Z761,Z2016,Z3704,Z761⟩,⟨Z1165,Z2315,(R (R Z6889 u21 21) u85 85),Z1165⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1466,Z2878,(R (R Z7432 u21 21) u85 85)⟩,⟨(R u74 (R Z507 u66 66) 74),(R u98 Z1845 98),Z3351,(R (R (R (R Z7683 u21 21) u55 55) u85 85) u119 119)⟩,⟨(R Z907 u50 50),(R (R Z2109 u9 9) u57 57),Z3829,(R Z907 u50 50)⟩,⟨(R u96 Z1244 96),(R u48 Z2361 48),Z6983,(R u96 Z1244 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1521 32),Z2999,(R (R Z7571 u21 21) u85 85)⟩,⟨(R Z563 u67 67),Z1886,Z3489,(R (R Z7772 u55 55) u119 119)⟩,⟨Z991,(R u98 (R u74 Z2182 74) 98),Z4820,Z991⟩,⟨Z1309,(R u112 Z2433 112),(R (R Z7113 u21 21) u85 85),Z1309⟩⟩,⟨⟨Z320,(R u96 Z1601 96),Z3105,(R (R Z7642 u21 21) u85 85)⟩,⟨(R Z644 u9 9),(R u98 Z1951 98),Z3613,(R (R Z7819 u55 55) u119 119)⟩,⟨Z1039,(R u48 Z2243 48),(R (R Z6820 u21 21) u85 85),Z1039⟩,⟨Z1362,(R u115 (R u113 Z2604 113) 115),(R (R Z7168 u55 55) u119 119),Z1362⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1414 32),Z2738,Z7375⟩,⟨(R u74 (R u65 Z440 65) 74),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3317,(R (R Z7671 u21 21) u85 85)⟩,⟨Z769,(R u48 Z2050 48),Z3761,Z769⟩,⟨(R Z1195 u85 85),Z2332,Z6948,(R Z1195 u85 85)⟩⟩,⟨⟨Z194,(R Z1490 u21 21),Z2946,(R (R Z7470 u55 55) u119 119)⟩,⟨Z512,Z1851,Z3385,(R (R Z7687 u21 21) u85 85)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z2135 u97 97) u121 121),Z3852,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1278 u9 9) u57 57),(R u112 Z2385 112),Z7053,(R (R Z1278 u9 9) u57 57)⟩⟩,⟨⟨Z277,(R u96 Z1547 96),(R u115 Z3033 115),(R (R Z7575 u21 21) u85 85)⟩,⟨(R (R Z591 u10 10) u16 16),Z1894,Z3500,Z7779⟩,⟨Z1005,Z2204,Z6720,Z1005⟩,⟨Z1335,(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7117 u21 21) u85 85),Z1335⟩⟩,⟨⟨Z328,(R u96 Z1606 96),(R (R Z3153 u117 117) u121 121),(R (R Z7655 u21 21) u85 85)⟩,⟨Z652,Z1960,Z3642,Z652⟩,⟨Z1113,(R u112 Z2273 112),(R (R Z6824 u21 21) u85 85),Z1113⟩,⟨Z1375,(R u115 (R u113 Z2617 113) 115),(R (R Z7320 u21 21) u85 85),Z1375⟩⟩⟩,⟨⟨⟨Z161,(R u96 Z1445 96),Z2776,(R (R Z7423 u21 21) u85 85)⟩,⟨(R u65 Z447 65),Z1770,Z3322,(R (R Z7675 u21 21) u85 85)⟩,⟨(R Z775 u80 80),(R u112 Z2067 112),Z3771,(R Z775 u80 80)⟩,⟨(R u32 Z1210 32),Z2338,(R (R Z6974 u21 21) u85 85),(R u32 Z1210 32)⟩⟩,⟨⟨(R u1 Z205 1),Z1505,(R (R Z2971 u50 50) u57 57),(R (R Z7505 u21 21) u85 85)⟩,⟨Z541,(R u98 Z1858 98),Z3428,Z7707⟩,⟨(R (R Z959 u3 3) u51 51),(R u98 Z2164 98),Z3861,(R (R Z959 u3 3) u51 51)⟩,⟨Z1283,(R u112 Z2389 112),(R (R Z7064 u55 55) u119 119),Z1283⟩⟩,⟨⟨Z289,(R u96 Z1557 96),Z3054,(R (R Z7634 u21 21) u85 85)⟩,⟨(R Z616 u80 80),Z1912,Z3536,Z7789⟩,⟨Z1021,Z2224,Z6741,Z1021⟩,⟨Z1342,(R u112 Z2477 112),Z7138,Z1342⟩⟩,⟨⟨(R Z349 u67 67),(R u96 Z1643 96),Z3163,(R (R Z7659 u21 21) u85 85)⟩,⟨Z667,(R u98 Z1968 98),Z3649,Z667⟩,⟨Z1138,(R u112 Z2281 112),(R (R Z6828 u21 21) u85 85),Z1138⟩,⟨Z1389,(R (R Z2652 u50 50) u51 51),(R (R Z7335 u21 21) u85 85),Z1389⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),(R u96 Z1452 96),(R (R Z2783 u114 114) u117 117),(R (R Z7428 u21 21) u85 85)⟩,⟨(R u74 Z491 74),(R (R Z1813 u67 67) u97 97),Z3327,(R (R Z7679 u21 21) u85 85)⟩,⟨Z883,(R u112 Z2074 112),Z3794,Z883⟩,⟨(R u96 Z1235 96),Z2344,(R (R (R (R Z6978 u21 21) u55 55) u85 85) u119 119),(R u96 Z1235 96)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1516 u85 85),(R (R Z2994 u114 114) u121 121),Z7532⟩,⟨Z557,Z1871,Z3445,Z7726⟩,⟨(R u115 Z969 115),(R u74 Z2172 74),Z3870,(R u115 Z969 115)⟩,⟨(R (R Z1304 u81 81) u121 121),(R u112 Z2429 112),(R (R Z7109 u21 21) u85 85),(R (R Z1304 u81 81) u121 121)⟩⟩,⟨⟨Z310,(R u32 Z1573 32),Z3092,(R (R Z7638 u21 21) u85 85)⟩,⟨Z633,(R (R Z1922 u97 97) u117 117),Z3561,Z7805⟩,⟨Z1030,Z2234,Z6792,Z1030⟩,⟨(R u74 Z1352 74),(R u49 Z2500 49),Z7152,(R u74 Z1352 74)⟩⟩,⟨⟨Z354,(R u96 Z1649 96),(R Z3207 u128 128),(R (R (R (R Z7663 u21 21) u55 55) u85 85) u119 119)⟩,⟨(R u74 Z714 74),Z1990,Z3670,(R u74 Z714 74)⟩,⟨(R Z1144 u85 85),Z2295,Z6853,(R Z1144 u85 85)⟩,⟨Z1402,(R u115 Z2664 115),(R (R (R (R Z7339 u21 21) u55 55) u85 85) u119 119),Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z1410,(R u49 Z2687 49),Z7346⟩,⟨(R Z405 u80 80),(R u49 (R u1 Z1679 1) 49),Z3250,(R (R Z7668 u21 21) u85 85)⟩,⟨Z762,Z2018,Z3706,Z762⟩,⟨(R (R Z1172 u21 21) u55 55),Z2326,(R (R Z6920 u21 21) u85 85),(R (R Z1172 u21 21) u55 55)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1485,Z2879,(R (R Z7433 u21 21) u85 85)⟩,⟨(R u74 (R Z509 u66 66) 74),(R u98 Z1846 98),Z3352,(R (R (R (R Z7684 u21 21) u55 55) u85 85) u119 119)⟩,⟨(R Z908 u50 50),(R (R Z2130 u97 97) u121 121),Z3842,(R Z908 u50 50)⟩,⟨(R u96 Z1245 96),(R u112 Z2375 112),Z7002,(R u96 Z1245 96)⟩⟩,⟨⟨(R Z244 u85 85),(R u32 Z1522 32),Z3009,(R (R Z7572 u21 21) u85 85)⟩,⟨(R Z564 u67 67),Z1887,Z3495,Z7774⟩,⟨Z992,Z2189,Z5368,Z992⟩,⟨Z1312,(R u112 Z2434 112),(R (R (R (R Z7114 u21 21) u55 55) u85 85) u119 119),Z1312⟩⟩,⟨⟨(R Z321 u3 3),(R u96 Z1602 96),(R Z3126 u57 57),(R (R Z7652 u21 21) u85 85)⟩,⟨Z646,(R u98 Z1955 98),Z3614,(R (R Z7827 u55 55) u119 119)⟩,⟨Z1040,(R u48 Z2255 48),(R (R Z6821 u21 21) u85 85),Z1040⟩,⟨Z1368,(R u115 (R u113 Z2605 113) 115),(R (R Z7169 u55 55) u119 119),Z1368⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1424 32),Z2754,Z7391⟩,⟨(R u74 (R u65 Z441 65) 74),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z3319,(R (R Z7672 u21 21) u85 85)⟩,⟨(R Z772 u80 80),(R u112 Z2058 112),Z3765,(R Z772 u80 80)⟩,⟨(R (R Z1196 u85 85) u119 119),Z2333,(R (R Z6959 u21 21) u85 85),(R (R Z1196 u85 85) u119 119)⟩⟩,⟨⟨(R u1 Z195 1),Z1499,Z2965,(R (R Z7489 u21 21) u85 85)⟩,⟨(R (R Z533 u3 3) u9 9),Z1853,Z3388,Z7698⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z2136,Z3854,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1279 u9 9) u57 57),(R u112 Z2386 112),(R (R Z7056 u21 21) u85 85),(R (R Z1279 u9 9) u57 57)⟩⟩,⟨⟨Z281,(R u96 Z1548 96),(R u115 Z3034 115),(R (R Z7576 u21 21) u85 85)⟩,⟨(R u74 Z593 74),Z1896,Z3503,Z7780⟩,⟨Z1016,Z2205,Z6722,Z1016⟩,⟨(R u74 Z1336 74),(R u112 Z2472 112),Z7119,(R u74 Z1336 74)⟩⟩,⟨⟨Z334,(R u96 Z1607 96),(R (R Z3156 u117 117) u121 121),(R (R (R (R Z7656 u21 21) u55 55) u85 85) u119 119)⟩,⟨Z653,(R u98 Z1962 98),Z3644,Z653⟩,⟨Z1114,(R u112 Z2275 112),(R (R (R (R Z6825 u21 21) u55 55) u85 85) u119 119),Z1114⟩,⟨Z1376,Z2628,(R (R Z7328 u55 55) u119 119),Z1376⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R u96 Z1446 96),Z2780,(R (R Z7425 u21 21) u85 85)⟩,⟨(R u65 Z449 65),(R (R Z1788 u3 3) u51 51),Z3323,(R (R Z7676 u21 21) u85 85)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u112 Z2070 112),Z3773,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1221 32),Z2340,(R (R Z6975 u21 21) u85 85),(R u32 Z1221 32)⟩⟩,⟨⟨(R u1 Z207 1),Z1508,Z2988,(R (R (R (R Z7508 u21 21) u55 55) u85 85) u119 119)⟩,⟨Z544,(R u98 Z1859 98),Z3430,(R (R Z7708 u55 55) u119 119)⟩,⟨(R (R Z960 u3 3) u51 51),(R u98 Z2167 98),Z3866,(R (R Z960 u3 3) u51 51)⟩,⟨Z1286,(R u112 Z2390 112),(R (R Z7070 u21 21) u85 85),Z1286⟩⟩,⟨⟨Z293,(R u96 Z1558 96),(R Z3075 u64 64),(R (R Z7635 u21 21) u85 85)⟩,⟨Z618,(R (R Z1918 u97 97) u117 117),Z3555,Z7794⟩,⟨Z1023,Z2225,(R (R Z6744 u55 55) u119 119),Z1023⟩,⟨(R u74 Z1343 74),(R u112 Z2478 112),Z7140,(R u74 Z1343 74)⟩⟩,⟨⟨(R Z351 u67 67),(R u96 Z1644 96),Z3189,(R (R Z7660 u21 21) u85 85)⟩,⟨Z668,(R u98 Z1969 98),Z3651,Z668⟩,⟨Z1139,(R u112 Z2285 112),Z6830,Z1139⟩,⟨Z1397,(R u115 Z2659 115),(R (R Z7336 u21 21) u85 85),Z1397⟩⟩⟩,⟨⟨⟨Z187,(R u96 Z1456 96),(R (R Z2785 u114 114) u117 117),(R (R Z7429 u21 21) u85 85)⟩,⟨(R u74 Z501 74),Z1818,Z3328,(R (R Z7680 u21 21) u85 85)⟩,⟨Z897,Z2083,Z3799,Z897⟩,⟨(R u96 Z1238 96),Z2346,(R (R Z6979 u21 21) u85 85),(R u96 Z1238 96)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1517 u85 85),(R (R Z2996 u114 114) u121 121),(R (R Z7567 u21 21) u85 85)⟩,⟨(R Z559 u67 67),Z1879,Z3446,(R (R Z7729 u55 55) u119 119)⟩,⟨(R (R Z983 u67 67) u81 81),(R u98 (R u74 Z2177 74) 98),Z3875,(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1305 u81 81) u121 121),(R u112 Z2430 112),(R (R Z7110 u21 21) u85 85),(R (R Z1305 u81 81) u121 121)⟩⟩,⟨⟨Z314,(R u32 Z1577 32),(R Z3101 u128 128),(R (R (R (R Z7639 u21 21) u55 55) u85 85) u119 119)⟩,⟨Z634,(R (R Z1923 u97 97) u117 117),Z3564,(R (R Z7808 u55 55) u119 119)⟩,⟨Z1031,Z2236,Z6795,Z1031⟩,⟨(R u74 Z1353 74),(R u49 Z2501 49),Z7155,(R u74 Z1353 74)⟩⟩,⟨⟨Z386,(R u96 Z1652 96),(R Z3208 u128 128),(R (R Z7664 u21 21) u85 85)⟩,⟨(R Z721 u80 80),Z2004,Z3699,(R Z721 u80 80)⟩,⟨(R Z1145 u85 85),Z2312,Z6857,(R Z1145 u85 85)⟩,⟨Z1403,Z2673,(R (R Z7340 u21 21) u85 85),Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1411,(R u49 Z2698 49),(R (R Z7349 u55 55) u119 119)⟩,⟨(R u74 (R u65 Z434 65) 74),(R u98 Z1749 98),Z3253,(R (R (R (R Z7669 u21 21) u55 55) u85 85) u119 119)⟩,⟨Z767,Z2025,Z3708,Z767⟩,⟨Z1180,Z2327,(R (R Z6934 u21 21) u85 85),Z1180⟩⟩,⟨⟨(R Z192 u67 67),(R Z1487 u21 21),(R (R Z2888 u119 119) u128 128),(R (R Z7440 u55 55) u119 119)⟩,⟨(R u74 (R Z510 u66 66) 74),(R u98 Z1847 98),Z3375,(R (R Z7685 u21 21) u85 85)⟩,⟨(R (R Z931 u81 81) u114 114),(R (R Z2133 u97 97) u121 121),Z3848,(R (R Z931 u81 81) u114 114)⟩,⟨Z1254,(R u112 Z2376 112),Z7007,Z1254⟩⟩,⟨⟨Z270,(R u32 Z1530 32),(R (R Z3023 u51 51) u57 57),(R (R Z7573 u21 21) u85 85)⟩,⟨Z565,Z1891,Z3496,Z7775⟩,⟨Z993,Z2191,Z5448,Z993⟩,⟨Z1316,(R u112 Z2435 112),(R (R Z7115 u21 21) u85 85),Z1316⟩⟩,⟨⟨(R Z322 u3 3),(R u96 Z1604 96),(R Z3130 u57 57),(R (R Z7653 u21 21) u85 85)⟩,⟨Z647,(R u98 Z1956 98),Z3615,(R (R Z7845 u55 55) u119 119)⟩,⟨Z1095,(R u48 Z2261 48),(R (R Z6822 u21 21) u85 85),Z1095⟩,⟨Z1371,(R u115 (R u113 Z2615 113) 115),(R (R Z7295 u21 21) u85 85),Z1371⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1440 96),(R Z2759 u50 50),(R (R Z7394 u55 55) u119 119)⟩,⟨(R u65 Z443 65),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z3320,(R (R Z7673 u21 21) u85 85)⟩,⟨(R Z773 u80 80),(R u112 Z2061 112),Z3767,(R Z773 u80 80)⟩,⟨(R (R Z1198 u85 85) u119 119),Z2335,(R (R Z6971 u21 21) u85 85),(R (R Z1198 u85 85) u119 119)⟩⟩,⟨⟨(R u1 Z199 1),Z1502,(R (R Z2968 u50 50) u57 57),(R (R Z7497 u55 55) u119 119)⟩,⟨(R (R Z536 u3 3) u9 9),(R u98 Z1856 98),Z3424,Z7700⟩,⟨Z936,Z2142,Z3855,Z936⟩,⟨(R (R Z1280 u9 9) u57 57),(R u112 Z2387 112),Z7059,(R (R Z1280 u9 9) u57 57)⟩⟩,⟨⟨Z282,(R u96 Z1549 96),(R Z3048 u121 121),(R (R Z7577 u21 21) u85 85)⟩,⟨(R u74 Z594 74),Z1897,Z3505,(R (R Z7783 u55 55) u119 119)⟩,⟨Z1017,Z2209,(R (R Z6736 u21 21) u85 85),Z1017⟩,⟨Z1338,(R u112 Z2473 112),Z7121,Z1338⟩⟩,⟨⟨Z340,(R u96 Z1608 96),(R (R Z3157 u117 117) u121 121),(R (R Z7657 u21 21) u85 85)⟩,⟨Z658,(R u98 Z1963 98),Z3645,Z658⟩,⟨Z1133,(R u112 Z2279 112),(R (R Z6826 u21 21) u85 85),Z1133⟩,⟨Z1380,Z2648,(R (R Z7332 u21 21) u85 85),Z1380⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R u96 Z1450 96),(R (R Z2781 u114 114) u117 117),(R (R Z7426 u21 21) u85 85)⟩,⟨(R u65 Z450 65),(R (R Z1789 u3 3) u51 51),Z3325,(R (R Z7677 u21 21) u85 85)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u112 Z2071 112),Z3774,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1229 96),Z2341,(R (R Z6976 u21 21) u85 85),(R u96 Z1229 96)⟩⟩,⟨⟨(R u1 Z212 1),Z1511,Z2991,(R (R Z7510 u21 21) u85 85)⟩,⟨Z545,(R u98 Z1860 98),Z3433,Z7713⟩,⟨(R (R Z962 u3 3) u51 51),(R u98 Z2170 98),Z3868,(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1301 u81 81),(R u48 Z2406 48),(R (R Z7095 u21 21) u85 85),(R Z1301 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1559 96),Z3080,(R (R Z7636 u21 21) u85 85)⟩,⟨Z621,(R Z1919 u97 97),Z3559,(R (R Z7799 u55 55) u119 119)⟩,⟨Z1027,Z2228,(R (R Z6767 u21 21) u85 85),Z1027⟩,⟨(R u74 Z1347 74),(R u112 Z2481 112),Z7142,(R u74 Z1347 74)⟩⟩,⟨⟨(R Z352 u67 67),(R u96 Z1645 96),Z3193,(R (R Z7661 u21 21) u85 85)⟩,⟨Z669,Z1974,Z3665,Z669⟩,⟨Z1140,(R u112 Z2286 112),Z6849,Z1140⟩,⟨Z1398,(R u115 Z2660 115),(R (R Z7337 u21 21) u85 85),Z1398⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u96 Z1457 96),Z2853,(R (R (R (R Z7430 u21 21) u55 55) u85 85) u119 119)⟩,⟨(R u74 Z504 74),Z1827,Z3333,(R (R Z7681 u21 21) u85 85)⟩,⟨(R Z905 u50 50),(R (R Z2107 u9 9) u57 57),Z3810,(R Z905 u50 50)⟩,⟨(R u96 Z1241 96),Z2347,(R (R Z6980 u21 21) u85 85),(R u96 Z1241 96)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1518 u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z7569 u21 21) u85 85)⟩,⟨(R Z560 u67 67),Z1881,Z3447,Z7769⟩,⟨Z989,(R u74 Z2178 74),Z3881,Z989⟩,⟨(R (R Z1306 u81 81) u121 121),(R u112 Z2431 112),(R (R Z7111 u21 21) u85 85),(R (R Z1306 u81 81) u121 121)⟩⟩,⟨⟨Z315,(R u96 Z1599 96),(R Z3103 u128 128),(R (R Z7640 u21 21) u85 85)⟩,⟨Z638,Z1924,Z3589,(R (R Z7813 u55 55) u119 119)⟩,⟨Z1037,Z2239,(R (R Z6806 u21 21) u85 85),Z1037⟩,⟨Z1355,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7159 u55 55) u119 119),Z1355⟩⟩,⟨⟨(R Z400 u80 80),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3210 u128 128),(R (R Z7665 u21 21) u85 85)⟩,⟨Z724,Z2007,Z3701,Z724⟩,⟨(R Z1146 u85 85),Z2313,(R (R Z6859 u55 55) u119 119),(R Z1146 u85 85)⟩,⟨Z1405,Z2674,(R (R Z7341 u21 21) u85 85),Z1405⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z1412,Z2734,(R (R Z7373 u55 55) u119 119)⟩,⟨(R u74 (R u65 Z437 65) 74),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R Z3262 u119 119) u128 128),(R (R Z7670 u21 21) u85 85)⟩,⟨Z768,(R Z2028 u119 119),Z3756,Z768⟩,⟨Z1191,Z2331,Z6945,Z1191⟩⟩,⟨⟨(R Z193 u66 66),(R Z1488 u21 21),(R (R Z2891 u119 119) u128 128),Z7463⟩,⟨(R u74 (R Z511 u66 66) 74),(R u98 Z1848 98),Z3384,(R (R Z7686 u21 21) u85 85)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z2134 u97 97) u121 121),Z3850,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1255,(R u112 Z2377 112),Z7015,Z1255⟩⟩,⟨⟨Z272,(R u96 Z1546 96),(R u115 Z3030 115),(R (R (R (R Z7574 u21 21) u55 55) u85 85) u119 119)⟩,⟨(R (R Z588 u10 10) u16 16),Z1893,Z3498,Z7777⟩,⟨Z999,Z2203,(R (R Z6719 u21 21) u85 85),Z999⟩,⟨(R Z1328 u10 10),(R u112 Z2437 112),(R (R Z7116 u21 21) u85 85),(R Z1328 u10 10)⟩⟩,⟨⟨(R Z323 u3 3),(R u96 Z1605 96),(R (R Z3152 u117 117) u121 121),(R (R Z7654 u21 21) u85 85)⟩,⟨Z650,(R u98 Z1957 98),Z3616,(R (R Z7851 u55 55) u119 119)⟩,⟨Z1108,(R u112 Z2269 112),(R (R Z6823 u21 21) u85 85),Z1108⟩,⟨Z1374,(R u115 (R u113 Z2616 113) 115),(R (R Z7308 u21 21) u85 85),Z1374⟩⟩⟩,⟨⟨⟨Z141,(R u96 Z1444 96),Z2774,(R (R Z7411 u21 21) u85 85)⟩,⟨(R u65 Z446 65),Z1765,Z3321,(R (R (R (R Z7674 u21 21) u55 55) u85 85) u119 119)⟩,⟨(R Z774 u80 80),(R u112 Z2064 112),Z3769,(R Z774 u80 80)⟩,⟨(R u32 Z1203 32),Z2337,(R (R Z6973 u21 21) u85 85),(R u32 Z1203 32)⟩⟩,⟨⟨(R u1 Z201 1),Z1504,(R (R Z2970 u50 50) u57 57),(R (R Z7503 u21 21) u85 85)⟩,⟨(R (R Z538 u3 3) u9 9),(R u98 Z1857 98),Z3427,Z7702⟩,⟨Z941,(R (R Z2162 u10 10) u34 34),Z3860,Z941⟩,⟨Z1281,(R u112 Z2388 112),Z7061,Z1281⟩⟩,⟨⟨Z283,(R u96 Z1556 96),Z3052,(R (R Z7614 u55 55) u119 119)⟩,⟨(R u74 Z595 74),Z1899,Z3506,(R (R Z7787 u55 55) u119 119)⟩,⟨Z1018,Z2219,Z6739,Z1018⟩,⟨(R u74 Z1341 74),(R u112 Z2474 112),(R (R Z7124 u55 55) u119 119),(R u74 Z1341 74)⟩⟩,⟨⟨(R Z348 u67 67),(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3158,(R (R Z7658 u21 21) u85 85)⟩,⟨Z665,(R u98 Z1967 98),Z3647,Z665⟩,⟨Z1134,(R u112 Z2280 112),(R (R Z6827 u21 21) u85 85),Z1134⟩,⟨Z1388,(R (R Z2651 u50 50) u51 51),(R (R Z7334 u21 21) u85 85),Z1388⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u96 Z1451 96),(R (R Z2782 u114 114) u117 117),(R (R Z7427 u21 21) u85 85)⟩,⟨(R u65 Z452 65),(R (R Z1791 u3 3) u51 51),Z3326,(R (R (R (R Z7678 u21 21) u55 55) u85 85) u119 119)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u112 Z2073 112),Z3793,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1232 96),Z2343,(R (R Z6977 u21 21) u85 85),(R u96 Z1232 96)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1513 u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z7511 u21 21) u85 85)⟩,⟨Z548,Z1869,Z3434,(R (R Z7714 u55 55) u119 119)⟩,⟨Z967,(R u98 (R u74 Z2171 74) 98),Z3869,Z967⟩,⟨(R (R Z1302 u81 81) u121 121),(R u112 Z2428 112),(R (R Z7107 u21 21) u85 85),(R (R Z1302 u81 81) u121 121)⟩⟩,⟨⟨Z300,(R u96 Z1560 96),Z3081,(R (R Z7637 u21 21) u85 85)⟩,⟨Z632,(R (R Z1920 u97 97) u117 117),Z3560,(R (R Z7804 u55 55) u119 119)⟩,⟨Z1029,Z2233,(R (R Z6781 u21 21) u85 85),Z1029⟩,⟨(R u74 Z1350 74),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z7143,(R u74 Z1350 74)⟩⟩,⟨⟨Z353,(R u96 Z1648 96),(R Z3206 u128 128),(R (R Z7662 u21 21) u85 85)⟩,⟨(R u74 Z702 74),Z1977,Z3668,(R u74 Z702 74)⟩,⟨(R Z1142 u85 85),(R u112 Z2287 112),(R (R Z6852 u55 55) u119 119),(R Z1142 u85 85)⟩,⟨Z1400,(R u115 Z2662 115),(R (R Z7338 u21 21) u85 85),Z1400⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u96 Z1458 96),(R (R Z2864 u55 55) u64 64),(R (R Z7431 u21 21) u85 85)⟩,⟨(R u74 (R Z506 u66 66) 74),Z1828,Z3335,(R (R (R (R Z7682 u21 21) u55 55) u85 85) u119 119)⟩,⟨(R Z906 u50 50),(R (R Z2108 u9 9) u57 57),Z3823,(R Z906 u50 50)⟩,⟨(R u96 Z1242 96),(R u48 Z2349 48),(R (R Z6981 u21 21) u85 85),(R u96 Z1242 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1520 32),(R Z2998 u114 114),(R (R Z7570 u21 21) u85 85)⟩,⟨(R Z562 u67 67),Z1885,Z3488,Z7770⟩,⟨Z990,(R u98 (R u74 Z2180 74) 98),Z4778,Z990⟩,⟨Z1307,(R u112 Z2432 112),(R (R Z7112 u21 21) u85 85),Z1307⟩⟩,⟨⟨Z316,(R u96 Z1600 96),(R Z3104 u128 128),(R (R Z7641 u21 21) u85 85)⟩,⟨(R Z640 u9 9),Z1934,Z3591,Z7815⟩,⟨Z1038,Z2241,(R (R Z6818 u21 21) u85 85),Z1038⟩,⟨Z1360,(R u115 (R u113 Z2603 113) 115),(R (R Z7167 u55 55) u119 119),Z1360⟩⟩,⟨⟨(R Z401 u80 80),(R u49 (R u1 Z1675 1) 49),Z3211,(R (R Z7666 u21 21) u85 85)⟩,⟨Z735,Z2014,Z3703,Z735⟩,⟨Z1154,Z2314,(R (R Z6865 u55 55) u119 119),Z1154⟩,⟨Z1406,(R Z2680 u114 114),(R (R Z7342 u21 21) u85 85),Z1406⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15726 ok15726)
