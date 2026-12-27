import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s18742 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 5829873772398985314328) (lf 286731) (lf 286731)) (lf 1482805) (lf 138003676356811) (lf 3162443)) (node (node (lf 113811198713999) (lf 84671790792716) (lf 113811198713999) (lf 113811198713999)) (lf 4228309039) (lf 15638257831) (lf 783705503086960656)) (node (node (lf 120407060603027) (lf 111061009776666) (lf 120407060603027) (lf 120407060603027)) (lf 12175256455500754599946) (lf 66528440148023) (lf 1134993975837745182)) (node (node (lf 22542605918217) (lf 115462009143366) (lf 22542605918217) (lf 22542605918217)) (lf 8929206032956583854226) (lf 3219847) (lf 1144014369366392867))) (node (node (node (lf 1188989885655154697) (lf 7896026204447548293148) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 135802102669463) (lf 14832853205) (lf 3318163)) (node (node (lf 936845489248256136) (lf 9076473702282449567758) (lf 936845489248256136) (lf 936845489248256136)) (lf 1564861) (lf 9150666052579048063176) (lf 783709902542848024)) (node (node (lf 990895282651873420) (lf 91270471270436) (lf 990895282651873420) (lf 990895282651873420)) (lf 5302214727) (lf 2039929) (lf 918828887084392492)) (node (node (lf 128104447385737) (lf 137455329034356) (lf 128104447385737) (lf 128104447385737)) (lf 103367511432038939215151174) (lf 3162383) (lf 1144024264971190339))) (node (node (node (lf 5033271307) (lf 8855355989767643299894) (lf 5033271307) (lf 5033271307)) (lf 12416639129) (lf 14967070935) (lf 3178861)) (node (node (lf 1252030385236410391) (lf 127552879132686) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1468216364308684866) (lf 8523472943) (lf 774704900767768604)) (node (node (lf 303139) (lf 135251071254566) (lf 303139) (lf 303139)) (lf 999913480378695822) (lf 68727731871803) (lf 927837185984806947)) (node (lf 11879686285) (lf 9076798002144061571222) (lf 3260709) (lf 1135020364117164099))) (node (node (node (lf 774704907479523460) (lf 135249057988616) (lf 774704907479523460) (lf 774704907479523460)) (lf 16845856923) (lf 1777873) (lf 3424633)) (node (node (lf 101715094462601) (lf 111060741341206) (lf 101715094462601) (lf 101715094462601)) (lf 128107132035271) (lf 16846348531) (lf 878300893987373086)) (node (node (lf 1026915284316102788) (lf 134153707094086) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 14027432081) (lf 139105000128732) (lf 963877534721294388)) (node (lf 7583703087) (lf 16711885001) (lf 3375425) (lf 1080983770423492698)))) (node (node (node (node (lf 1597573) (lf 6715425574329711493144) (lf 1597573) (lf 1597573)) (lf 134702859460773) (lf 120410684874907) (lf 3342667)) (node (node (lf 113261375783055) (lf 108861046964236) (lf 113261375783055) (lf 113261375783055)) (lf 12819325111) (lf 1108013067185733798) (lf 900799095143424016)) (node (node (lf 120409073868947) (lf 135250265948186) (lf 120409073868947) (lf 120409073868947)) (lf 119860459299010) (lf 1684415537855774774) (lf 900812289283219496)) (node (node (lf 89464347826477860678582308) (lf 137452242026566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12544308438262711230546) (lf 3293443) (lf 963872580610580538))) (node (node (node (lf 92918464454789) (lf 7822230222052832739358) (lf 92918464454789) (lf 92918464454789)) (lf 855785096552431766) (lf 14832804045) (lf 3473761)) (node (node (lf 14161240211) (lf 90169483231246) (lf 14161240211) (lf 14161240211)) (lf 1548465) (lf 9150666052579047833768) (lf 837753098071392280)) (node (node (lf 10551960982613777399830) (lf 134151425392676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 100948774286038799349235726) (lf 136905775554745) (lf 981879282807103532)) (node (node (lf 8560118005452542083208) (lf 9224317901636362715206) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 135804250415315) (lf 3522833) (lf 1080976068271767587))) (node (node (node (lf 1155085) (lf 9150666041026793046100) (lf 1155085) (lf 1155085)) (lf 16711622837) (lf 14967038159) (lf 3162479)) (node (node (lf 100615985504407) (lf 7748524301755060109326) (lf 100615985504407) (lf 100615985504407)) (lf 127007486189767) (lf 201219084238894) (lf 918820090991370268)) (node (node (lf 1315075283132653602) (lf 135251071254566) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 7583965263) (lf 139105067229371) (lf 981880382318559267)) (node (lf 846773498580074636) (lf 1777753) (lf 3211559) (lf 981901280086278228))) (node (node (node (lf 1171471) (lf 127552476479496) (lf 1171471) (lf 1171471)) (lf 8389107741) (lf 1990885) (lf 3219847)) (node (node (lf 101165338640520) (lf 135249997512726) (lf 101165338640520) (lf 101165338640520)) (lf 128106595147913) (lf 68727597867093) (lf 900806791725080606)) (node (node (lf 1324083581899038754) (lf 127556905664586) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1728595) (lf 2089087) (lf 1116991671687995444)) (node (lf 7583703081) (lf 67626072694859) (lf 3522881) (lf 1144034165206794330)))) (node (node (node (node (lf 11074084997) (lf 7896026202248525037592) (lf 11074084997) (lf 11074084997)) (lf 134152768102564) (lf 9224371956933029675162) (lf 3227987)) (node (node (lf 10035389090457605750792) (lf 135249326424076) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12819292335) (lf 62129453998121) (lf 963849490866397200)) (node (node (lf 981886983818403986) (lf 134150754304026) (lf 981886983818403986) (lf 981886983818403986)) (lf 114912724082829) (lf 140204310323415) (lf 1080956277062172707)) (node (node (lf 128104447402149) (lf 127557442535506) (lf 128104447402149) (lf 128104447402149)) (lf 134154915848402) (lf 3449251) (lf 1135009369000796218))) (node (node (node (lf 110512261243017) (lf 9371927861033094037534) (lf 110512261243017) (lf 110512261243017)) (lf 1107989974220062870) (lf 14832738461) (lf 3228003)) (node (node (lf 5704687645) (lf 111060204470286) (lf 5704687645) (lf 5704687645)) (lf 581699) (lf 7583932461) (lf 963853888912908312)) (node (node (lf 122606218076303) (lf 127554355527716) (lf 122606218076303) (lf 122606218076303)) (lf 122609439695047) (lf 1121531563521933528) (lf 1135001672419213347)) (node (lf 12483674284) (lf 122609976631447) (lf 3211543) (lf 1144026463994478659))) (node (node (node (lf 9887797121271134789642) (lf 90169080578056) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 9150418326558640242840) (lf 14966972575) (lf 3285391)) (node (node (lf 118209782210711) (lf 84672461881366) (lf 118209782210711) (lf 118209782210711)) (lf 1035941177416278210) (lf 925745) (lf 981870486713819164)) (node (node (lf 95119098552453) (lf 1720402) (lf 95119098552453) (lf 95119098552453)) (lf 7583965257) (lf 1144052860663513274) (lf 1116988373152940067)) (node (lf 11879702671) (lf 8120901657) (lf 3326247) (lf 1080981565829988387))) (node (node (node (lf 43432789811215) (lf 5682236762817187397644) (lf 43432789811215) (lf 43432789811215)) (lf 16980091067) (lf 1990851) (lf 3383707)) (node (node (lf 118759605084296) (lf 127553416003606) (lf 118759605084296) (lf 118759605084296)) (lf 1044949476249747592) (lf 1675407238955171892) (lf 954849988058832926)) (node (node (lf 127005338443943) (lf 127557442535506) (lf 127005338443943) (lf 127005338443943)) (lf 120410953392339) (lf 140204310257855) (lf 927841584031383587)) (node (lf 11879702673) (lf 121510733439179) (lf 3260743) (lf 1135039055815114819)))) (node (node (node (node (lf 22541666230281) (lf 6715326497336932417564) (lf 22541666230281) (lf 22541666230281)) (lf 11437260579666835849238) (lf 8389369947) (lf 3391829)) (node (node (lf 114908697043081) (lf 135249326424076) (lf 114908697043081) (lf 114908697043081)) (lf 17114325167) (lf 128108608430249) (lf 1134986279256350736)) (node (node (lf 103914386186381) (lf 7748524308352129875994) (lf 103914386186381) (lf 103914386186381)) (lf 990906280989769868) (lf 9372063017957968232630) (lf 783720897659125804)) (node (node (lf 128105521160359) (lf 134155988795496) (lf 128105521160359) (lf 128105521160359)) (lf 65426781003847) (lf 3293449) (lf 1080973869248479299))) (node (node (node (lf 900812294652502148) (lf 9150539916047970631720) (lf 900812294652502148) (lf 900812294652502148)) (lf 8120639543) (lf 6376054863) (lf 3178857)) (node (node (lf 30238650343447) (lf 135249460641806) (lf 30238650343447) (lf 30238650343447)) (lf 1663171) (lf 200119438377004) (lf 1116976278525206552)) (node (node (lf 999886538786652302) (lf 111061815083046) (lf 999886538786652302) (lf 999886538786652302)) (lf 999913480378728646) (lf 1121530463204868280) (lf 810743593928343587)) (node (lf 1417261) (lf 135804653068487) (lf 3359007) (lf 981897981551394894))) (node (node (node (lf 112711552868493) (lf 111059801817096) (lf 112711552868493) (lf 112711552868493)) (lf 138001394393243) (lf 1827033) (lf 3211639)) (node (node (lf 963870386419859607) (lf 91269531746326) (lf 963870386419859607) (lf 963870386419859607)) (lf 57729259986953) (lf 132506722107568) (lf 783713199668355102)) (node (node (lf 99517413499013) (lf 2048122) (lf 99517413499013) (lf 99517413499013)) (lf 16174948559) (lf 2072701) (lf 1144009971319816227)) (node (lf 12819226767) (lf 14564384921) (lf 3391797) (lf 1135024762163740739))) (node (node (node (lf 9961593097067841052682) (lf 7748272099076415275020) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 16980091053) (lf 16443547813) (lf 711647908310794256)) (node (node (lf 50031738724379) (lf 91269800181786) (lf 50031738724379) (lf 50031738724379)) (lf 1663051) (lf 9298262528114529304756) (lf 1080950779503992862)) (node (node (lf 126455515512999) (lf 134155988795496) (lf 126455515512999) (lf 126455515512999)) (lf 133605361344659) (lf 140204243140798) (lf 1080963973643681827)) (node (lf 16174686381) (lf 138003542139035) (lf 3408201) (lf 1144050653250650147))))) (node (node (node (node (node (lf 548875) (lf 6715317487938654404632) (lf 548875) (lf 548875)) (lf 7852171301) (lf 122610245001371) (lf 3195211)) (node (node (lf 113811198828687) (lf 7748326142271943819276) (lf 113811198828687) (lf 113811198828687)) (lf 4228309023) (lf 16577781959) (lf 783705504496336912)) (node (node (lf 102815008776339) (lf 115459056353306) (lf 102815008776339) (lf 102815008776339)) (lf 120410416455883) (lf 69826975031351) (lf 1134993975838007326)) (node (node (lf 57727112241189) (lf 127556637229126) (lf 57727112241189) (lf 57727112241189)) (lf 8929206034056095482002) (lf 3227907) (lf 1144014369366499382))) (node (node (node (lf 1188989886728896521) (lf 9371783744745506291740) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 105015642742935) (lf 14832853197) (lf 3375457)) (node (node (lf 936845489248239752) (lf 84671925010446) (lf 936845489248239752) (lf 936845489248239752)) (lf 1564857) (lf 9150666052579048063144) (lf 810731499300347928)) (node (node (lf 120958896808076) (lf 1343524) (lf 120958896808076) (lf 120958896808076)) (lf 43435743043599) (lf 66528440393833) (lf 927836086473162787)) (node (node (lf 6789194545579406164104) (lf 137455463252086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 103366625961301253300994070) (lf 3211535) (lf 927853678659469347))) (node (node (node (lf 1812062219) (lf 9371927876426256826426) (lf 1812062219) (lf 1812062219)) (lf 16711622839) (lf 14967070927) (lf 3195245)) (node (node (lf 1252047979033067543) (lf 134149948997646) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1468220762355195970) (lf 201219084517454) (lf 810733698323603484)) (node (node (lf 319523) (lf 137450094542886) (lf 319523) (lf 319523)) (lf 999912930287337614) (lf 69827243499579) (lf 927837185984978990)) (node (lf 12684992677) (lf 9076770979996205891734) (lf 3309861) (lf 1144027563506122787))) (node (node (node (lf 918820095555379332) (lf 137448081276936) (lf 918820095555379332) (lf 918820095555379332)) (lf 1126004373065261210) (lf 122060556402896) (lf 3449251)) (node (node (lf 119307280507017) (lf 115458787917846) (lf 119307280507017) (lf 119307280507017)) (lf 114912455614601) (lf 16577880275) (lf 819741998096760862)) (node (node (lf 1026919682362613892) (lf 135253218738246) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16174948553) (lf 1139548161054572732) (lf 981891933230809140)) (node (lf 3288703017) (lf 14564270233) (lf 3408193) (lf 1135026961187029059)))) (node (node (node (node (lf 1597587) (lf 7822230218754297856024) (lf 1597587) (lf 1597587)) (lf 103366442524836) (lf 138003407855771) (lf 3359055)) (node (node (lf 113261375897743) (lf 111060070252556) (lf 113261375897743) (lf 113261375897743)) (lf 12819325103) (lf 1908841) (lf 927820693310300176)) (node (node (lf 837756402579759250) (lf 137449289236506) (lf 837756402579759250) (lf 837756402579759250)) (lf 119860593516738) (lf 136905775538391) (lf 927833887449874467)) (node (node (lf 97318121824421) (lf 115462277578826) (lf 97318121824421) (lf 97318121824421)) (lf 134704738771155) (lf 3318163) (lf 1080966172666970147))) (node (node (node (lf 110511187370117) (lf 7896017198347805163550) (lf 110511187370117) (lf 110511187370117)) (lf 1107989974287311014) (lf 16980353237) (lf 3539297)) (node (node (lf 115459056910483) (lf 91268994875406) (lf 115459056910483) (lf 115459056910483)) (lf 1515697) (lf 9150666052578913616040) (lf 918817891968114712)) (node (node (lf 87421577519247) (lf 137449960325156) (lf 87421577519247) (lf 87421577519247)) (lf 114912858300615) (lf 136905775456441) (lf 981891932693938220)) (node (lf 8560118009301034123400) (lf 135804250415303) (lf 3178773) (lf 1080976068271767619))) (node (node (node (lf 24740957921293) (lf 76974940848136) (lf 24740957921293) (lf 24740957921293)) (lf 12416524441) (lf 17114587351) (lf 3211631)) (node (node (lf 118208171548823) (lf 8560235084195285319694) (lf 118208171548823) (lf 118208171548823)) (lf 127008023109831) (lf 1974385) (lf 954848888547205148)) (node (node (lf 1315079681179164706) (lf 137450094542886) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 5436448841) (lf 139105067032763) (lf 981891932828155950)) (node (lf 1433647) (lf 5973401673) (lf 3227943) (lf 1080980466318344227))) (node (node (node (lf 25839664226315) (lf 134149546344456) (lf 25839664226315) (lf 25839664226315)) (lf 12685107381) (lf 1876163) (lf 3244411)) (node (node (lf 118757524684936) (lf 137449020801046) (lf 118757524684936) (lf 118757524684936)) (lf 128107668906121) (lf 68727597867061) (lf 918821190502998046)) (node (node (lf 1324087979945549858) (lf 134153975529546) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 1522263958689046594) (lf 8523833463) (lf 1135006070465789987)) (node (lf 7583703057) (lf 50033349713947) (lf 3162439) (lf 1117024657037197347)))) (node (node (node (node (lf 11074117765) (lf 9150404799263056248856) (lf 11074117765) (lf 11074117765)) (lf 134153036538020) (lf 9224371956933029609626) (lf 3277139)) (node (node (lf 79724190736521) (lf 137448349712396) (lf 79724190736521) (lf 79724190736521)) (lf 12819292319) (lf 66527500509225) (lf 981863889644314640)) (node (node (lf 981886983952621714) (lf 135250265948186) (lf 981886983952621714) (lf 981886983952621714)) (lf 121509793849485) (lf 140204310323383) (lf 1080956277062393896)) (node (node (lf 97318121824393) (lf 134154512400466) (lf 97318121824393) (lf 97318121824393)) (lf 134155184283858) (lf 3547567) (lf 1144016568389754938))) (node (node (node (lf 756688309946753156) (lf 7822320299542938452008) (lf 756688309946753156) (lf 756688309946753156)) (lf 1515577) (lf 1826911) (lf 3260771)) (node (node (lf 151738242203672) (lf 115458251046926) (lf 151738242203672) (lf 151738242203672)) (lf 614467) (lf 8389238829) (lf 981868287690825752)) (node (node (lf 105014031999119) (lf 135250937036836) (lf 105014031999119) (lf 105014031999119)) (lf 113813078204559) (lf 1121531563521933496) (lf 1135001672419401772)) (node (lf 1425580) (lf 135804116164807) (lf 3293463) (lf 954876383787122766))) (node (node (node (lf 86321394720901) (lf 91268592222216) (lf 86321394720901) (lf 86321394720901)) (lf 1531963) (lf 17114587295) (lf 3309935)) (node (node (lf 819742003801809042) (lf 90170020102166) (lf 819742003801809042) (lf 819742003801809042)) (lf 1035945575462789314) (lf 16175136976) (lf 1080949679992365084)) (node (node (lf 125905692598437) (lf 1900648) (lf 125905692598437) (lf 125905692598437)) (lf 7583965201) (lf 1144052860663316666) (lf 1116988373153112110)) (node (lf 97318524477583) (lf 14564384981) (lf 3375401) (lf 1080981565829988419))) (node (node (node (lf 43433863553039) (lf 78074720927756) (lf 43433863553039) (lf 43433863553039)) (lf 12685058221) (lf 133056343867586) (lf 684626310546522128)) (node (node (lf 1269787) (lf 134150485868566) (lf 1269787) (lf 1269787)) (lf 1044953874296258696) (lf 9298276040563618513108) (lf 963857187447529502)) (node (node (lf 127005875364007) (lf 134154512400466) (lf 127005875364007) (lf 127005875364007)) (lf 133605361377491) (lf 140204511772894) (lf 927841584031490102)) (node (lf 16174686383) (lf 138003542139091) (lf 3293511) (lf 1144046255204073507)))) (node (node (node (node (lf 40134926016521) (lf 7895918118056491204636) (lf 40134926016521) (lf 40134926016521)) (lf 11437512784544570728486) (lf 6241820749) (lf 3473749)) (node (node (lf 792713258540826760) (lf 137448349712396) (lf 792713258540826760) (lf 792713258540826760)) (lf 17114325151) (lf 136904835899593) (lf 1134986279256612880)) (node (node (lf 121506572230797) (lf 9224263834251578359834) (lf 121506572230797) (lf 121506572230797)) (lf 120960038027404) (lf 9150697582724241866934) (lf 810742494416699427)) (node (node (lf 128104447402121) (lf 135255500439656) (lf 128104447402121) (lf 128104447402121)) (lf 47834326425623) (lf 3178765) (lf 1117002666804314147))) (node (node (node (lf 900812294652559497) (lf 7822230229749414133804) (lf 900812294652559497) (lf 900812294652559497)) (lf 8120639513) (lf 8523604055) (lf 3211625)) (node (node (lf 47830836387863) (lf 137448483930126) (lf 47830836387863) (lf 47830836387863)) (lf 1728707) (lf 8523751503) (lf 1134990677303123992)) (node (node (lf 999903581552459926) (lf 115459861659686) (lf 999903581552459926) (lf 999903581552459926)) (lf 8191291231262545068174) (lf 2056315) (lf 819750793317302307)) (node (lf 3020201997) (lf 135804116066455) (lf 3178789) (lf 1080977167783411747))) (node (node (node (lf 95118293049477) (lf 115457848393736) (lf 95118293049477) (lf 95118293049477)) (lf 12819325083) (lf 1827025) (lf 3252619)) (node (node (lf 963870386419851410) (lf 8560036930209727168534) (lf 963870386419851410) (lf 963870386419851410)) (lf 12101532535098593321030) (lf 16577896691) (lf 783713201077731358)) (node (node (lf 125905692565637) (lf 111063962566726) (lf 125905692565637) (lf 125905692565637)) (lf 14027448465) (lf 8389615733) (lf 1144009971319988270)) (node (lf 105015105872015) (lf 14564368585) (lf 3359031) (lf 1144031961552699459))) (node (node (node (lf 9961593105863934074890) (lf 82472767504396) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1564735) (lf 134155989721252) (lf 711647910458277904)) (node (node (lf 32437673615371) (lf 91269800181786) (lf 32437673615371) (lf 32437673615371)) (lf 50033081278475) (lf 2023543) (lf 1080950779504255006)) (node (node (lf 126456052383911) (lf 135255500439656) (lf 126456052383911) (lf 126456052383911)) (lf 8929206034056162730178) (lf 3162371) (lf 1116992771199516707)) (node (lf 11879653521) (lf 122610245066955) (lf 3424585) (lf 1144050653250650179))))) (node (node (node (node (node (lf 141841429446666) (lf 7895909108658213191704) (lf 141841429446666) (lf 141841429446666)) (lf 11363716799950966136868) (lf 138003676356763) (lf 3244363)) (node (node (lf 95668115996815) (lf 91268860657676) (lf 95668115996815) (lf 95668115996815)) (lf 8523341879) (lf 16577781927) (lf 810727101253836816)) (node (node (lf 120407194820755) (lf 127553684439066) (lf 120407194820755) (lf 120407194820755)) (lf 981897982156300482) (lf 1684415537923154006) (lf 1144001175226966046)) (node (node (lf 57727112241161) (lf 134153707094086) (lf 57727112241161) (lf 57727112241161)) (lf 1744981) (lf 3252619) (lf 927843783054671907))) (node (node (node (lf 1188989886728962057) (lf 9371927859933582409756) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 135802505322663) (lf 16980353243) (lf 3408225)) (node (node (lf 10403111059) (lf 84671925010446) (lf 10403111059) (lf 10403111059)) (lf 1564849) (lf 8855486620552901755048) (lf 810731500307120152)) (node (node (lf 1302559) (lf 108862657576996) (lf 1302559) (lf 1302559)) (lf 5302214671) (lf 13872496543862660726840) (lf 927836086473351212)) (node (node (lf 8560118009301034123428) (lf 7748542346939895201862) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 103367511432038939215151126) (lf 3244303) (lf 963882476215304259))) (node (node (node (lf 5033287691) (lf 8855392028460266979400) (lf 5033287691) (lf 5033287691)) (lf 12416622761) (lf 17114587355) (lf 3244397)) (node (node (lf 1252047979033116695) (lf 135249460641806) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1468220762757849154) (lf 201219084517422) (lf 900805692213190684)) (node (node (lf 1351717) (lf 115459861659686) (lf 1351717) (lf 1351717)) (lf 1712209) (lf 1702428837122097210) (lf 963865983540641827)) (node (lf 11611185293) (lf 9076798002144061472918) (lf 3326245) (lf 1144027563506122819))) (node (node (node (lf 918828891648401540) (lf 108860778528776) (lf 918828891648401540) (lf 918828891648401540)) (lf 1548349) (lf 23757078562) (lf 3187075)) (node (node (lf 119309428007063) (lf 127553416003606) (lf 119309428007063) (lf 119309428007063)) (lf 128107668906183) (lf 16846315731) (lf 837756396606275614)) (node (node (lf 1026919682631049348) (lf 137452242026566) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14027399313) (lf 139104999932092) (lf 1080962874132037667)) (node (lf 3288702993) (lf 16711884953) (lf 3440961) (lf 1135026965952036954)))) (node (node (node (node (lf 13020315780) (lf 7896017195049270280216) (lf 13020315780) (lf 13020315780)) (lf 1098981675520925860) (lf 138003407790235) (lf 3162451)) (node (node (lf 1187857) (lf 127552744914956) (lf 1187857) (lf 1187857)) (lf 12819325087) (lf 66528037642313) (lf 927820693310562320)) (node (node (lf 981871590655615122) (lf 108861986488346) (lf 981871590655615122) (lf 981871590655615122)) (lf 1679437) (lf 140204444672231) (lf 927833887450095656)) (node (node (lf 101716168335525) (lf 135253487173706) (lf 101716168335525) (lf 101716168335525)) (lf 134705007206611) (lf 3326211) (lf 1080966172667043898))) (node (node (node (lf 110512261111941) (lf 9297969747952281223198) (lf 110512261111941) (lf 110512261111941)) (lf 1107989974287310998) (lf 14832803997) (lf 3162467)) (node (node (lf 3557007385) (lf 1163278) (lf 3557007385) (lf 3557007385)) (lf 104466222612656) (lf 8389533773) (lf 954846689523949592)) (node (node (lf 122606218076311) (lf 108862657576996) (lf 122606218076311) (lf 122606218076311)) (lf 114912858300559) (lf 136905775325369) (lf 1080958476085461027)) (node (lf 8560118009301034107016) (lf 119311441649815) (lf 3277077) (lf 1135019264605519907))) (node (node (node (lf 9887652997286160605194) (lf 78074452492296) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 16711622825) (lf 14967038111) (lf 3244399)) (node (node (lf 118209782161559) (lf 6125012669280108625942) (lf 118209782161559) (lf 118209782161559)) (lf 8486466157489772093634) (lf 925801) (lf 954870333855924252)) (node (node (lf 1315079681447600162) (lf 1622086) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 7583965261) (lf 140204578660539) (lf 1080959575597105187)) (node (lf 3154436111) (lf 8120901719) (lf 3260711) (lf 1117009263874179139))) (node (node (node (lf 43431850270731) (lf 135249057988616) (lf 43431850270731) (lf 43431850270731)) (lf 12685107373) (lf 1990887) (lf 3416479)) (node (node (lf 118759605084310) (lf 108861718052886) (lf 118759605084310) (lf 118759605084310)) (lf 1044953874766045382) (lf 66528305913909) (lf 927828389891694622)) (node (node (lf 1324087980348203042) (lf 135253487173706) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1522266157712302146) (lf 8523833439) (lf 900819985864613942)) (node (lf 11879702701) (lf 67626072694811) (lf 3211591) (lf 1117024657037197379)))) (node (node (node (node (lf 90169349832837) (lf 9371765728147973521432) (lf 90169349832837) (lf 90169349832837)) (lf 1499191) (lf 9224362949183415074970) (lf 3293523)) (node (node (lf 97316511015053) (lf 108861046964236) (lf 97316511015053) (lf 97316511015053)) (lf 17114325175) (lf 1621361844068098120) (lf 1080943082922598416)) (node (node (lf 1286173) (lf 137449289236506) (lf 1286173) (lf 1286173)) (lf 120960239378634) (lf 9372063017957968363734) (lf 1116985074618228776)) (node (node (lf 128104984289447) (lf 135254024044626) (lf 128104984289447) (lf 128104984289447)) (lf 134155184308437) (lf 3383707) (lf 927851479636181059))) (node (node (node (lf 900803498022609028) (lf 8855337967672552390696) (lf 900803498022609028) (lf 900803498022609028)) (lf 3825655861) (lf 6376087639) (lf 3309923)) (node (node (lf 151738242203676) (lf 127552879132686) (lf 151738242203676) (lf 151738242203676)) (lf 680003) (lf 200119438671948) (lf 1080947480969109528)) (node (node (lf 122606218043535) (lf 1359910) (lf 122606218043535) (lf 122606218043535)) (lf 122609439694991) (lf 1121531563521802424) (lf 1144008871808172067)) (node (lf 1523884) (lf 118211661586583) (lf 3326231) (lf 963883575726948419))) (node (node (node (lf 95117487743109) (lf 1114120) (lf 95117487743109) (lf 95117487743109)) (lf 12685107355) (lf 1585318752055656528) (lf 3482023)) (node (node (lf 963857191877664914) (lf 90170020102166) (lf 963857191877664914) (lf 963857191877664914)) (lf 1035945575865442498) (lf 16175136944) (lf 1134992876326117404)) (node (node (lf 125906229469349) (lf 1998964) (lf 125906229469349) (lf 125906229469349)) (lf 14027448525) (lf 1135045111048782010) (lf 1135002771930857507)) (node (lf 12819226791) (lf 14564384969) (lf 3457321) (lf 1117010363385823267))) (node (node (node (lf 43433863667727) (lf 78074720927756) (lf 43433863667727) (lf 43433863667727)) (lf 16980091061) (lf 16443580645) (lf 684626312694005776)) (node (node (lf 32437673631771) (lf 135249997512726) (lf 32437673631771) (lf 32437673631771)) (lf 8560262142083443769480) (lf 9298276040563618513076) (lf 963857187447791646)) (node (node (lf 100067236446375) (lf 135254024044626) (lf 100067236446375) (lf 100067236446375)) (lf 120410953375891) (lf 140204511772862) (lf 954863182198366262)) (node (lf 11879686313) (lf 138003542139083) (lf 3342663) (lf 1144046255204073539)))) (node (node (node (node (lf 40134926082057) (lf 9371657643955939688476) (lf 40134926082057) (lf 40134926082057)) (lf 101717107859607) (lf 6241820701) (lf 3359063)) (node (node (lf 936828446616682632) (lf 82472901722126) (lf 936828446616682632) (lf 936828446616682632)) (lf 9371806279240076607646) (lf 128108474212521) (lf 1143993478645571600)) (node (node (lf 121508719730843) (lf 9076843004048964386842) (lf 121508719730843) (lf 121508719730843)) (lf 120960239378572) (lf 9372063017957162926262) (lf 819749693805658147)) (node (node (lf 97318121808009) (lf 137454523727976) (lf 97318121808009) (lf 97318121808009)) (lf 65426781003799) (lf 3244301) (lf 1117002666804314179))) (node (node (node (lf 1006739467) (lf 7896026217641687826484) (lf 1006739467) (lf 1006739467)) (lf 12416639157) (lf 6376054815) (lf 3228009)) (node (node (lf 47832447000599) (lf 108861181181966) (lf 47832447000599) (lf 47832447000599)) (lf 1630279) (lf 8523751471) (lf 1143997876692082712)) (node (node (lf 999903581552459918) (lf 127554489745446) (lf 999903581552459918) (lf 999903581552459918)) (lf 936862535504150670) (lf 69827377979483) (lf 819750794189783086)) (node (lf 11068316686594672459788) (lf 9076798002144061571270) (lf 3195173) (lf 1080977167783411779))) (node (node (node (lf 112711552835717) (lf 127552476479496) (lf 112711552835717) (lf 112711552835717)) (lf 16845889723) (lf 1810649) (lf 3277175)) (node (node (lf 1253401) (lf 1228822) (lf 1253401) (lf 1253401)) (lf 12101460473106039095304) (lf 16846332147) (lf 810734797835231262)) (node (node (lf 810742502202318980) (lf 115462009143366) (lf 810742502202318980) (lf 810742502202318980)) (lf 14027432137) (lf 8389615709) (lf 819754091852234787)) (node (lf 855780697969049742) (lf 16711885013) (lf 3473719) (lf 1080983764853276707))) (node (node (node (lf 9961593105864873598986) (lf 82472767504396) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 4228341815) (lf 16577798375) (lf 756683904920084496)) (node (node (lf 50031738740763) (lf 1261594) (lf 50031738740763) (lf 50031738740763)) (lf 12175202411205714526218) (lf 69827109511255) (lf 1116979577059827742)) (node (node (lf 126456052433063) (lf 137454523727976) (lf 126456052433063) (lf 126456052433063)) (lf 8043744303020015894674) (lf 3187075) (lf 1116992771199623222)) (node (lf 16174686377) (lf 138003676356819) (lf 3457353) (lf 1144052852273938467))))) (node (node (node (node (node (lf 1204357) (lf 6641539518842936737816) (lf 1204357) (lf 1204357)) (lf 134702591025317) (lf 138003407855819) (lf 3293515)) (node (node (lf 113260302041231) (lf 1146892) (lf 113260302041231) (lf 113260302041231)) (lf 8523341855) (lf 15503777959) (lf 819734300642795536)) (node (node (lf 120409073901723) (lf 134150754304026) (lf 120409073901723) (lf 120409073901723)) (lf 113263389532354) (lf 1684412239320891446) (lf 783718698635870248)) (node (node (lf 57727112224777) (lf 135253218738246) (lf 57727112224777) (lf 57727112224777)) (lf 7852433491) (lf 3260675) (lf 927843783054745658))) (node (node (node (lf 84122371432581) (lf 6715425577628246376478) (lf 84122371432581) (lf 84122371432581)) (lf 135801968320663) (lf 14832853149) (lf 3440993)) (node (node (lf 14161207443) (lf 7748326143371455447054) (lf 14161207443) (lf 14161207443)) (lf 1548473) (lf 9150634525732254580904) (lf 878300893584719896)) (node (node (lf 17044242358287) (lf 111061680865316) (lf 17044242358287) (lf 17044242358287)) (lf 5302181903) (lf 136905775554793) (lf 981879282806915107)) (node (node (lf 8560081976655523119240) (lf 9224281872839343685702) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119311441748167) (lf 3293455) (lf 981896882039767116))) (node (node (node (lf 5033385995) (lf 9150539933640156676168) (lf 5033385995) (lf 5033385995)) (lf 12416622745) (lf 14967070879) (lf 3309933)) (node (node (lf 87421443301523) (lf 137448483930126) (lf 87421443301523) (lf 87421443301523)) (lf 118211393167559) (lf 201218144714798) (lf 900805692213452828)) (node (node (lf 29140078370853) (lf 127554489745446) (lf 29140078370853) (lf 29140078370853)) (lf 5436465225) (lf 1702429936633724986) (lf 963865983540813870)) (node (lf 12684992653) (lf 9076798001593970114710) (lf 3162407) (lf 963886874261880899))) (node (node (node (lf 918828892453707908) (lf 115457848393736) (lf 918828892453707908) (lf 918828892453707908)) (lf 8389107765) (lf 1892581) (lf 3195259)) (node (node (lf 119309428007049) (lf 134150485868566) (lf 119309428007049) (lf 119309428007049)) (lf 119310502125705) (lf 2007157) (lf 900806791724818462)) (node (node (lf 1368103) (lf 115462277578826) (lf 1368103) (lf 1368103)) (lf 16174948497) (lf 139104597278908) (lf 1116991671687872547)) (node (lf 7583703085) (lf 1794139) (lf 3473729) (lf 1144034160575987779)))) (node (node (node (node (lf 9463472261) (lf 9150395792063801491480) (lf 9463472261) (lf 9463472261)) (lf 134153036562613) (lf 9224371956933029675210) (lf 3195219)) (node (node (lf 9346855575561) (lf 134149814779916) (lf 9346855575561) (lf 9346855575561)) (lf 17114325179) (lf 66528037642281) (lf 963849490866135056)) (node (node (lf 981886983952629915) (lf 127553684439066) (lf 981886983952629915) (lf 981886983952629915)) (lf 5167996941) (lf 136905775308983) (lf 981891932425502760)) (node (node (lf 92919941079177) (lf 137452510462026) (lf 92919941079177) (lf 92919941079177)) (lf 120960776315090) (lf 3350935) (lf 1116994970222878778))) (node (node (node (lf 92919001391241) (lf 9371783745845017919518) (lf 92919001391241) (lf 92919001391241)) (lf 1107986675685179542) (lf 16980353229) (lf 3195235)) (node (node (lf 5704491033) (lf 108861181181966) (lf 5704491033) (lf 5704491033)) (lf 1597507) (lf 8389533741) (lf 954870333587488792)) (node (node (lf 105014032031887) (lf 115459727441956) (lf 105014032031887) (lf 105014032031887)) (lf 114912858267791) (lf 136905641238745) (lf 1080958476085649452)) (node (lf 12550791341) (lf 122609976631495) (lf 3293461) (lf 1135019264605519939))) (node (node (node (lf 9887797121270329483274) (lf 82472499068936) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16711622809) (lf 17114587343) (lf 3260783)) (node (node (lf 118209782145171) (lf 84672461881366) (lf 118209782145171) (lf 118209782145171)) (lf 963883583378350274) (lf 925777) (lf 963856087936163868)) (node (node (lf 99517413531813) (lf 1654858) (lf 99517413531813) (lf 99517413531813)) (lf 5436448785) (lf 1144052860663513306) (lf 1080959575597277230)) (node (lf 11879702695) (lf 5973385289) (lf 3309863) (lf 1144030862041055299))) (node (node (node (lf 25840603766799) (lf 137448081276936) (lf 25840603766799) (lf 25840603766799)) (lf 12685107357) (lf 1892547) (lf 3359103)) (node (node (lf 972878684850667656) (lf 115458787917846) (lf 972878684850667656) (lf 972878684850667656)) (lf 972891882211819656) (lf 68727329169461) (lf 927828389891956766)) (node (node (lf 100617059377319) (lf 137452510462026) (lf 100617059377319) (lf 100617059377319)) (lf 1522266157846519874) (lf 14093884496544902398014) (lf 918834384642531382)) (node (lf 11879702697) (lf 67626072629275) (lf 3227975) (lf 1135039055815114787)))) (node (node (node (node (lf 1122313) (lf 9298275989428408090648) (lf 1122313) (lf 1122313)) (lf 65424633159703) (lf 9224371956382669815962) (lf 3342675)) (node (node (lf 114908697059465) (lf 115458116829196) (lf 114908697059465) (lf 114908697059465)) (lf 12819226783) (lf 1621357445551554600) (lf 1116971880478433296)) (node (node (lf 1946378253) (lf 7453376403172240179226) (lf 1946378253) (lf 1946378253)) (lf 114362968260748) (lf 9372063017957968363702) (lf 1144006672785104936)) (node (node (lf 101716168335497) (lf 137453047332946) (lf 101716168335497) (lf 101716168335497)) (lf 1761367) (lf 3178761) (lf 1080973869248479267))) (node (node (node (lf 900812294115631236) (lf 8855392010868080934952) (lf 900812294115631236) (lf 900812294115631236)) (lf 3825655849) (lf 6376087583) (lf 3342691)) (node (node (lf 1237015) (lf 134149948997646) (lf 1237015) (lf 1237015)) (lf 1630403) (lf 200118633070636) (lf 1116976278524944408)) (node (node (lf 855771350710796430) (lf 108862791794726) (lf 855771350710796430) (lf 855771350710796430)) (lf 122609439662223) (lf 1121531562716496056) (lf 1144008871808360492)) (node (lf 1523886) (lf 135804116164759) (lf 3244315) (lf 981897974504865859))) (node (node (node (lf 95118293082253) (lf 108860778528776) (lf 95118293082253) (lf 95118293082253)) (lf 16845873339) (lf 1827037) (lf 3277173)) (node (node (lf 963870386017198226) (lf 91269531746326) (lf 963870386017198226) (lf 963870386017198226)) (lf 1646665) (lf 16174940336) (lf 1144000075715338268)) (node (node (lf 125905424130181) (lf 2015350) (lf 125905424130181) (lf 125905424130181)) (lf 14027448521) (lf 1144052310303523002) (lf 1135002771931029550)) (node (lf 11745419407) (lf 16711885015) (lf 3391789) (lf 1117010363385823299))) (node (node (node (lf 9961448981879765196810) (lf 7453124193896525578252) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 12684992669) (lf 15638241445) (lf 702640709056036880)) (node (node (lf 50029859676187) (lf 137449020801046) (lf 50029859676187) (lf 50029859676187)) (lf 1044953874766045320) (lf 9150688575524852891828) (lf 981871586225709086)) (node (node (lf 1035927981531660455) (lf 137453047332946) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 133605092909203) (lf 140204511576254) (lf 963877534855512118)) (node (lf 11879686289) (lf 121510733373595) (lf 3375433) (lf 1135043453861691459)))) (node (node (node (node (lf 1188972293469110281) (lf 7822230220953321111580) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 135802102669479) (lf 8389369885) (lf 3424599)) (node (node (lf 936845489248256140) (lf 82472901722126) (lf 936845489248256140) (lf 936845489248256140)) (lf 1441185969646010416) (lf 136904835670185) (lf 783709901133471768)) (node (node (lf 120958896808090) (lf 9224416956638909235226) (lf 120958896808090) (lf 120958896808090)) (lf 1695823) (lf 9372058511608756486326) (lf 918828887084204067)) (node (node (lf 101716168319113) (lf 135256305746036) (lf 101716168319113) (lf 101716168319113)) (lf 65426780905495) (lf 3326221) (lf 1135017065582231619))) (node (node (node (lf 1812045835) (lf 7822257255745224917044) (lf 1812045835) (lf 1812045835)) (lf 12416639145) (lf 8523603999) (lf 3342697)) (node (node (lf 47832447049751) (lf 115458251046926) (lf 47832447049751) (lf 47832447049751)) (lf 47834058006599) (lf 7583948847) (lf 711654507528044572)) (node (node (lf 999903581552427150) (lf 134151559610406) (lf 999903581552427150) (lf 999903581552427150)) (lf 999913480378728590) (lf 69827377979451) (lf 900815587818102830)) (node (lf 11879686309) (lf 8191327264458147414166) (lf 3227941) (lf 1135020364117164067))) (node (node (node (lf 112711552966797) (lf 134149546344456) (lf 112711552966797) (lf 112711552966797)) (lf 138001528610971) (lf 1810641) (lf 3309943)) (node (node (lf 1677910025) (lf 108861718052886) (lf 1677910025) (lf 1677910025)) (lf 12101532530700077023240) (lf 16443662547) (lf 810734798842003486)) (node (node (lf 1026919682631073957) (lf 127556637229126) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 16174948557) (lf 139105067245757) (lf 954870335466537012)) (node (lf 3288719377) (lf 14564368537) (lf 3350935) (lf 1080983764853276739))) (node (node (node (lf 113810124972175) (lf 84671790792716) (lf 113810124972175) (lf 113810124972175)) (lf 4228341791) (lf 15638257863) (lf 774698303698001936)) (node (node (lf 10404369013426501148682) (lf 108861986488346) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 12175256454401242972170) (lf 69827109511223) (lf 1116979577060089886)) (node (node (lf 1384489) (lf 137455463252086) (lf 1384489) (lf 1384489)) (lf 8929188018558074372242) (lf 3195139) (lf 1135007169977434147)) (node (lf 16174686353) (lf 122610245066907) (lf 3539273) (lf 1144052852273938499))))))
set_option maxRecDepth 524288 in
private def p18742 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29c253cc0d314ef0f641de4a47873a291a53ac399058529ce1ac82d094e306440bc4a6f941218ea2d4c2070b5129b61b08a0694d711dc0d082e9094929a61cb82d294cf0e5c1624a6588fe0b42531c5570a9e09c42b34a6184ea159a118c2430a6908be11882a3045d0ff60c2816a87e70fcc1fe846294bf092c0d24a5d8c8212aa52dc5bb14892966272838294ab120452a4a578ba2290a52ac199043a05ea529c35f09ad29461ac84d6949f0a94155822c949b133424b4a4b832a05e2524c4dd08ea11ca4eec3eb13b9291e10b80c4847708ec2f44a4583020522521c3210589290610b89ac8c4319743104a3f87ae14d251ec3e706dd28ee16c82c29473063c0ae46518ca21192301c32305fa180c1624a378256021251ac17d02f204bc12fc23f0459096612c825e9467081c0c685a894630d84050425f84be0ab24ddc323137528be0c38148945b05fc0a44a09872e0c7c16a49dd8602184431d49b382fe05e2334c6150b85199613c85668cc70b5c18f82d08cb705fc0e581788a0f18742834657856a0012328c61506d5191626e89dc8c770fac1b7463986460b12310c50906de15a41f385568b1f0ad42c745df869626ca0a4c14102910b0e15882c2829705040a542fd85660bf217fc2b305fd0c061598300800b177c00245b58bbe16d22cfc5df0b3d16ce31085b28b5f18842d745998c42166230fc6630c3d17ee33185fa8c6b194432b45ad8ca216b2314c65b0c89167632d859c8c4f19a431d46258cca18e2232c63508c9115631484548c47189c22a45e78c4a11522c6c62308a90a7e2f3829e800b1634002436b856a0daa1b7c2b506dd05ae0a1816a82d3050c0b442c585620b12501c44d1405277e02d8a08850f0504143462b8026277a106c24504190c1e15c830686ff0aec1bf437d85760df21bdc2bb06f50b4e15b82d2859f0adc16742d1856e0b421c0c2bb07010e0e15d8382860b0ae4182430985720c222f4c29f08aa18ac2f445e18bc20a7a4e4c12b010d26c604980648c9b050c4e445ed85620e642f6434388ca26c4326433d8686116c19e4a2b839a0c9c2c14a1383ae022a2f6c3e90bd90c2e15c8a130615273e19389ce945306b40148084944f075c4dc4a2583ae05f2511c2b908e5288613081b68b0b15ac2c24a1f839619b24eac215072e27522d3c6210b4d28761cf82c48b07010c2c14a1b88120c2a4f0c0a701b51976328865c829b05040a642c185620b02318c2b1058a131c33585ee8a8b156c232854513c218c250cc0550391275615889d51359132626485ee8cd7196c32645858a8e16143354a17822e013250ac31f13c5132632d864d0991284e083808a9423029409580da941f0294095811293770ac44dd4a0d939605aa505c56b099126e6095808a8c9719a432546378c6e11922f9c1430be5169623289b90581160e093807d000a160c2d24a0984ee048a503c1f7013d0bce1b381ff01410bc6178846105e528161ae842308c5280e065813e94030d9404f49ff89c220724fec0cd0482210a18cc45708b60c624fdc3d5089227e61ab84628cdf0aac151866e93670f3c16e484387b203b2418c1d7036d20be007800c904b06e4033482389b611d440ec47d08e5126624c84728ce311fc17b462d89b611ca07ec62d104a208c07e881c8c5b18b441780f7108519be24381dc8cb30adc199830a8cab0adc05384df136518b607c80f51061175632a85d48bb719c42ed461d8cd219622fec47909e916a623c81628b27164c2d444ab8c5a1192254c4ab08ce12a22f2c6550bf916e6009800c8b2f00440064595814a00322c8c4df08e515be095810c8a4b19942cb43cd876a0b521d2c0a900190a1e101814c82530f3421e84fd050e0a7c2f085950b7218743378129074a0fb42b74281879a08e41408501053e14942c885e485ab0adc16a49f785760efa4fac26f13e70a2415649f189ba11ca26cc36309b1178e2f1829e8cdb13342634661834606b428ec48102f9146628c846d0a3918ae2c9862a8b23164433045d78cda175a30cc66d0c3116c633485b08bb319b42ec49ef87c214da2dbc65b0b6d27b622e82f693d71384239420d829e09cc10649e9885e159a4e6c9cd0b6117264e685c88c23181430849e780fa172c4f2c65b0b49278e15c830a859b0adc16649e18cb619aa4efc1c500c1277623c847293b719c430e460b8ce2182a320c6650c8115f62be8641096917ce4e581688ba318842f9458f8ba20dbc2c7861693b316ec2e349d78b1e17424eac5d1058a163c2fa49d3856a17b22d1c6690b4527461da80da8b0f161c00249cf856a0e642f6c2c506de17b44e6c6690c1d181632d86048af715ec00245c58b1e17121b6c2b506d9014601f8050937f00144df814c8b5719942d5416d828605b230ac6210c2918ce232836d0c66184e32886128b0317b42c0862f8c5e11924e5c4650b9219a4317416d839a05b24e4c18302d5271e31984648b7719942dd459b8cca166a2c1c65b0b05271604980889383270418046078c42181a4e1c583000927062c286048c0726dc301458b88ca18d42c4c58b0b1200124dfc5bb0cca15ea4dec04703760c3c028c11700a126ee16285ed0b0215fe2bf8004937318bc4dbc6690bd916162c289b58c6211924d9c3b5070526c632d8630935f19a42e449ad828605b24d5c2c705d9) (ReplayFast.packedGroup 6 0x136417882d507aa0bdc1ae81bc840b05c410246c1838602c40af45d78022063c2eb41558c8e070c2f181e708ce2894154817b02aa06d4137802f0136095c138825508d6055c006847709aa11e4004831f054e0a840de81e313c6108c18e845b08c20d742bb84110a722c541ba86c1116e0c9c4b046c188ce11a428d864708ee1b4c36089528da725fc448804b8ab6012a360c5230fa9012e39886d500961a622f1c143126917864f18423063917662f586251499175e0b0827302c513fe0c8848102f50c6e0e181b4862f09c40da428582ca02c613581b48013191c0e182a90012294426b84d50e460d7c3d184b3016209d43df400980122d2a102c1c30365079e55f818f03cb119c0bd41e38636117c18b41bd83c61ea438f84af0f59002632381c3001206d20d0c011147100be315801300ce05741b0818f0141002612b827104d609bc32381c3054e0a84004857503c606843bc872d0fe607940eb802f0a0613fc3e88b0103222bd20d0c647038609c40f18257054215d4135825504de0aa40de84af0e461c7c38d86c10e3a1cd41aa8235050a07940eb81e7034214f4393844306060cfa0d0c8930c56004c26680a102ba06844be41e7895e099415481410092027c33f81eb0bc61764102855b022e242a0f2c143128615ac4a041bd83c60aa436a87310f7e06f4591804b01021a620f1c1e3096212b439841e383ca1cb2058c64702862bd40c889348013095c138826b04aa09bc32381c309f6002405881e30962079625987ee8013191c0a1847715ea05940c88009002623e44a18823110a24fc08b855b0da9078e12b827104d609bc32381c3028602c401781d7127a13343dd86d301021a54315804b110902c613282a102861c8c396871b0e3a2d2411a8735050a086c2ed84d10bc100be153826505520a840a18b23037a1de43dd86d30eca2d2411a87f3050a086c2ed85e1015a078c0f280b10d6a1c4434a87cb07be00bc07841bd84ca0a840a081e7095e06f43b587bf0efe175c11a8b490bc60a143fe4b2380922c8c25787ad0daa1efc0258355013e1a62591c0490f761ea45918355013e1a525abc6530cd92d5613780608ff3113c2bc47d58ef61f5428187f896a7133427fc7790fe613fc3f54b51832e05d25a7c48702f9009606f802486030fa4180403187c600c25a6c48114912d2e0db826d036507e60e781f903652d262278576968f0954085827703692d160cd817896870d9c0ff84d696830fc42314b3b9676278a59fc28904592cf62b5850896770c1c58a861187aa2812180c3010c220dba332c2610aa6155c0da84dd0cc92ce612b81b48fbb1f743f985430f15006600c86b4966f19f424786969667121c5994b3583660a2411f8b28966705e411f81b705122cae59581b69663121c16a40d185260344597c44d027d2cb61498451067a0cfc09f848706ae03441694929870e24a2555c1c70369191e0a089228a83000424584cd09aa1e2c3f784b70a822aac3234b2b83662ca60fa826d05592c9e2668b22964b064424084a696471b4c025872c96430634233847908ee05ec45b88b509aa087c12184cd1172148c3f54b1f82ea2c7614481b6963706fc0d94b19824e023c33c4b1783ae021257bc48315ed296e0c0816914b6171a58ac48705a12c4e22681389623031416285b50be92c3e1e98b0d8892118a585c28d088e041c09d4b0987de0c0250cc1f714312c1e15989c09363024c00789b100c609dc08f4b0581462c0e0f881b28463143c1184b0187ae14da57fc0a7076e138c1bf4afd836e06cc13681f703912bee13c856487cb0f9412780f095f30f541f180d6893b0f940764499893a126257bc3bb05a92bd623b815e95e7101c1844af183660a2c0da4aef884610a41c04a098b4616c403e8a090189084e0cc821f02f5084610982a704212bb600780e315c5287e54c862f0372192c50f81b2942b0f9c50a4aeb84a606da574c03d0b112b9e334836c9037148c40d4ae5837206ca40dc4cd0fd5206631786271499201640d80b91009200e40c80bb10052b8e049803495c309840da4adf856e0032506c14314192b0e180831f15860b5256ec00f07492b6e1da838295b3168c03d4ad78c8218024d8c00f13612b56023830086870d0c5054633856a18ca569c1cb0365272e09281cb011505b60a189cb02d92b46158858a959f169c03e4acd88120c22565c033093a00d2564c1c500260582563c011031e00e255fc011157d2b16272847295870e5c1b745058ad6141252eca5d09712b060c18168957f063c0b04abd8406052a2f7c5ef05812116247884493b3060c0a489d902d12aee0b489d70c7d28f651e89e29573048c0864ab78ba20b0255ac1b902912ace116817a956307340b44aaf80861622556c01500192aae30382fe9553042c0298084954f0fa41b74aa5828626d2551c18f02f1104e2108412954306dc183808315392a7e0f984d6953b0a5c09e40318062092c0784a9b87b60f4c1664a99899a297425b4a9789ca102c0548380952b15a42614a9385ae1292548c08b010e2a3e0f880a2951b18541b74a8b87320b122cfc59f0c1129ae23b81a105d229ac0b082d103f22942544c21702d52a1e20580a914b10e9615d83a4950b04ec0454a8384e607b41564a8182fe05a253fc30f110d29f60fc84d694f719742e64a718902)) (q (ReplayFast.packedGroup 6 0x5ec13381cf03aa0ab4120821d0c8e08f433f81d700ea071404d8163000e0adc239821f03f21354025831f162a0b541ea80d105ee117c22d81230af20f04085837309ca03f40d0c2050032218a07ec27b097603f20c4c1f90c8e178c13381cf03aa012c00484d506360ab40eb8171090e05ec11e8075038a087433f82410252078c15b84730372087c0c487f9009e13942a98443067e11841ab83c105a506263df87bb095a1e8a0b8c5e304ce00240eb804b0c8e0cf41408171128213ec133800903f2178c0e784d50f761c2c0f4804b0f0a05040a18233043e1dc413e821b0bba175426681888013178c13381d5039e191c0c6816f00120ab20b8c04b02e206d42f1826703ae0a0419e81f9039e13543dd81d50c8e070c0e282ad043a06820b8c5e302f6178c13381d705020cf42338171090a05cc3b885e304ce075c140833d03f2073c26a870b0c8e2b242f1826703ae0a0419e87bb03d208dc025878504fa07e40a081430342133405b81890432176c2e9428191460c94193895a834306842668001111a25a4472897b12be0c3c1cf860284f713344824267809606da027c1f909aa012c133804f099a25a2027c04b03f2000418782fd0c02166c320804f0972156413d808f116a150445d427b809607e442e854110c5099e000820512de0c3c17e8ad7096d08163c587dd037b10942b24121811e1b54090885c83430cf445a88a3024313343dd407386b6028a025c1f90bc6191c03981cf03aa075c0d78075055a0024135826f04e2095c0b781a102be00bc23c809b09aa012c10281bd09b2023c13381211119099e1ae89ed0639012e42f88630096212a03ac5e30c8e063403a81e705e6026c050801308be0d84519815d14c206f20f3c1a1047a079a03ac6470bc6099c0c68075002200ca03ac6470bc6063403a8013159205742338235847a05ea03ac1f900e903be11a88b480eb191c2f18267031a09a40af823d0492081c0bd8487090a0bc403a885d111a007445a407580ea215400e80ee80eb212c444889100ea223a134c5e30c8e06342338479164205ec26a8243043e0874094823503c2023c59b8018846b08d44724267831a091c12081e502bd08d642e808f01be19ca00cc69500321c420f0c8611036217a090c4cd03bd03be45788b9116e01d616c85230f3501ce32385e300ea06340d981c5054e0aac15181f902ea05e41218b33047a090410f821d08ce19fc26a82f101de01cc18f85e302ea2ccc0fc82f1042a191c0d981c5025204844568b17024a078426687eb0e22124c3cb41e192f623944af839f1621077e34a871100361e5a094c84b10f6223426680df0d6904861788855003b023c3398689003a19f2039c1f901121dfc2bc857508ae114c510812300e61b1443940ef8c8e178c03a818d02f2119c0ba823d0cfe06cc0fc82ab09aa087c0e282a30146116c1ad85790efd01d60d985e30c8e070c0df82ad051205d432381c3037e0ab4144825d051a096c1478537038a07e42f1818f02a6053c0a8867708da11bc242800d09aa01d40778b1701460d6c50940ef916a2d4c45c407589aa178c5a782ad04f601a404d807300ea115c22d843308b21124221856502420bd40f080ef00de1d543ac873b0e721d443a687450e9208d413381eb017e04a2077c6d90df21b9c37983cb03bd01d62f18b4f00d201cc19e834108be11841aa83570aca048418484f508220dd405381e101de0a0413485e9083e01bc275870080e701d437680730cf101d6342868100ea1a2a342c06f00e61d0233bc5e30c8e070c0df82ad051205f220fc6dd0d461a1420f875c8bd31a5c37e877b0d6e107e03780b911390a0642f888f116e239c58c890684d31d5439d86d90e721a7c3a880b909d6239a0efc1df06a609a425e87fc84d3107c140826904ce1b0a20fc41f08321b42140c5e9046a12f43c04235846a08e43b341e18d2a1a0434386770d121a6434b868f03c209a424682808a6f178c32381c303f21f440a9814f02fa11b424285370a6611741ee856509f11f460ba85e283f3178c3238477032212040fc84a30fde25043e887d503651f460e781af0fa125060da81b7038606fc49ec1d50559228e4578321116107e632385e303f211dc3e881c30faa06dc0ea82ad0fde2a7c1b18b248fdf12040c8824302f51f560d78a708fa30644393c1b3036a13fc57a81d5047a1c9a38dc1c50e351f2e1ac84d28f871ea42bb462d88f218b238dc1b3036a2bc438d4317885e0c5a3c5c78b0fe614fc3f7477f8efe1f0c3a684c10f751f0e25e84bb0e811eb622b831c8f530a6414781b68eff1f0c3f984bf0eb11dae1488b1c8ecb0a643fc47358aa6155c26e8566862f2bec18b85648e630c1c4f182d105aa1846220861080e701cc03886d88e5b2bc40ee471b8026071456482850e360592393c26b05591c8e23f801114d51c6e135871a8e3f0984088471d836a06cc145871b83de0ab2369c43102451b06008819f02c119fe008819f02c50a160e28013159209140b2415587020f4c1e240098bc6191c0e1815500120a1226cc873164e22d2102c67f0d3212bc34a40098c8e05543608205144a13fc00486470386175c009831f055206d4137825504e2136458a86d30d8a0c9c4a646c5916a228c42688af05b2045c36246d5811e0c9c42b46d391120c9c43944d9863e) (ReplayFast.packedGroup 6 0x1c10181149403024c4e289ed810e0a5c09d49df873627761f589c18642274a08fc11f00be109c18449bb81d203b41f18036871f0f4c1c749b388ae11741df497f80c20194218811e92c307040da493d8886104a483c397166107ce10c819b02f205ec11881f291470ed4169488f8e02118c195830690f70d5418a483d93c60c1c2208423082120ae1988700905301845188066904f18d42784825800212aa40dc45f068109ce13980b08b7f18a42df4195854a0aac0ca8ab2901b0a6428b470186221c02405c331075e0f0a404c2a105520a9c11681ad02f504a623484670251201e137811e829717140e589b30295158e2a5856282530e9c094837e8ac709c42b147fd93c613ac58647f988ae11641ca47eb907a209c05d880881731fac41580b910191fce12080ec8fd702fc05e88068fbb202c05d88288f370dfc3cd83828fa31d9c1ca47bf81d6202a3ddc297027d07ce16381f3058e294425447a3840622da3cdc42107291e5e181837a8f170a642bb41f383e612a23c2c4250ac11e061ad83408eff050431b85c5030229143a285f28ef70fd4184477985ca0eb416947718b86052a3b3c42108520c223aec04700091d66572814c8eab174430a874c8ea3271c23286130ba21d36162831f14791d260c08a4502d21d160dc8ad286e7101c579837313c51d0621084628b9317241b5473b85d20b4a1c9c3bb05a50e461c9845d0721155e13085568e73072c560473587d218ca388c5210a291bce23486f306111c2e0e38b388e030c4c23146fd8c22278a37cc40715e61bce1898a62822b02d41438115104900be0e2802e8ca30ad432846ed808a26ea344c4290d1103f60c780fc8dcf2cec59846dd8282271a36cc1410b11170615885c08dab075458f46d18baa2c12362cb33169d1b0e0e78b1a8d6f003c5714673856228720d4c47d0ce5069e0d482ab034d1ad60538ada842711f410946a3808e2c2234fc47716491536147854c8bb709dc2ed421988fe08620b8c29b02e11a6624382d284630f5c118449d849e127234bc42f15f51a5621689de8d1f0f9c1cb8382831705ec0be818d031624f2345c24b01d91a261c7868788c20c72342c2790856159220bc2b7090e11ca104c4790412057a20ac41708ae1052340c3870c650b0e1cf82c28cff1214113817c8a9309c42a485628a9b153422285768cfb121423946798aaa154c27087f88cef0c7c58343d189c60ecc1c1423b87a208ea339c4750a4e1282262c64b098919c62b5855b0ffd191e2e085f5058119162038af306f610a4318c12908c5180e0f681c88c03109c08f45ef856a219a2f4c2b5132107a62b781e88bc711041df4247848e0f7c07845dd83ae05e22edc05f0da517560fb80a28ba7010c00245c1828600122c7c04713b915d619589e28973011425c456f85a60d5c16a45418282119229bc3d909f70f7c1bd44eb86120d544f144d994060f6406582a301d912e61598325138110ce003856e883f0ae450d43c783b2074415643c388b2116c16a8671059d0dce1aa84e515de139452c8b0f07010d3e2d685c086370a8412e87a90e690bd64da827d8cd619b213dc58f02d109a626b84a884cf0ccc043423789c611ca11ac55b14b908ce122823484470fb41b7421b8216109c091421985d20b42102c03900660f541b2846283f311c423584f309ee09d412282ac83cb0f1c22c83c283c30adc22e845f05d9077e15d82b707aa0ef20d0c34f0836188a0c4c2b708b61164176417188a604fa0adc3ed06d904a61ed83d305a5048622b845f067d03be199830681371204252407b890a27aa027c22302f9012e1b280a0803b0d7c54f401982f60a4411e8a8280132b3c32940018bc6099c0e781d70c8e012c0da81c50012250407e809b03f21354000824107ca05ec24382f100321c440ef87eb0f2e124c42e40198c8e178c13381cf03ae00240258941036a071407e81f90032133442e401983f2191c02581b5038a013c2f1826703ae00740478018809f1334446401d899a22d200cc6470bc6099c0e781d70012012c4a081b5038a03f400081f907ca026c33e8697091e254a000c5e30012013c0bd8487090a006426685e304ce073c0eb8647009606d40e28009128203f404d81cb03f2000444688b510ba257c047801d064e01ec16b89e50bdd00662f18267039e075c323804b036a0714004894101fa026c0fc84d503aa072c3bc869500322134425886110ae1b5409086310ff2140c3f9404f8bc6099c0e781d70c8e012c02781b5038a00244a080fd013607e426a82b903aa05cc10f821d048603bc266801903c219142ba815a81df07e4323804b036a07142f18267039e075c004894101fa135404d80ef0251056e2f18267039e075c323804b036a0714004894101fa026c0fc84d50386068207ec0110312091c12081e502c501d60e281b4809f00242f1826703ae07540e7804b0c8e05c4243817b06360ab41208075038a013c0ad80fd031300cc5008ac681fb178c13381cf03aa191c025800903f20c6c15681d702e2121c0bd8075009e0714120809b04d1013e32385e304ce073c0ea804b001207e426a831b055a075c0b8848702f608f403a81c50372090410e821f056e11cc33f812901fa06241028575009d081615b864509ca159c22b845d08be0f040f4c2f705a503f62f184870012))) (q (q (ReplayFast.packedGroup 6 0x60c2f545578eca10342ab4877807e21da4ecc1b90396276250fc2790aa1287623389ec87eb285420083f5111d0026004866c83e707cc39d4a1593c620ac18449ed86661cc2499c39d0ca124164f18835060d125624a84c30a4215a428a48db93ea20a214ac51b052a2d2241ac303162a1844598471185ca0eac16946fd81de0ccc58a86fd1661018e2ed810e80431c4437980210e22018c4a785b707d611e4000868112a91dc622e846114d51c46010894f0e22254405488fd008e12aa388c39b00c611e40008955070e1942379c8dd014e25422cfc38706d9018e031892285ff0c3c4de859f05fd1b76146813a8c5f18bc48240638042018c4a787710b6f1c4446e40798de602a403c40639266018c273847b091602dc0a082b113da254436e80a9110e23f402382030b1226fc2e181b9157a06cc0e588db115a047c2db8935030221523b8c1411069018e49981410562255423a895313da254405488fd008e1d742bf87710c12168c49a811f00c622b24f6c14105fb0e6c17e45418c2a1502481c90312cd24ce010894e920702a448048d5925e029c46a42fd856211942e8861514360dbc17d858a80f3029c4684063808e119c0038323024e0bf403c807d061a02340e581b3036e2d2c0be817903ea072411f89f500c5236e15883230b05186e2f2861a91072d544bf487b8736290a3b8c2b10ee120d60238ad08b6f008415e887b1565008601085b7015212ac443882d807e23f22dbc5b712a11e061b0875193da02223a2c14315a11ce602188828de7238c05289028dbb05044a880a911fa254c01f84750af625542dd815c8c6b114409d462b863e299a2dbc5450042221c46e80a511fa00fc255c00115a105760dd828681ff06cc0a98178818f101c4f1402f9472278a010c0210e8a02a406381c500ea05740d98af10956201c01740c78e8a00840548001014e0ac449188fd11ba255410180ff115a031c08f88550efe24d207fc6350086049c18f89c3137e278c2db81b907ce06d412980fe82bb07140d984ab015201d4403862b03e22bc423b8007023e024c04089e3080e098c1538273035605720f3c2b1145503e626681851576125a017c62b03e2071400381dd105200bc0f38273041d019620689e28043019423a8479057a03e405480210622134c49884cd0de6047c36e892105e2069c42882d9030a20d2379c06508f211d449880f90e72008207cc47900ca03e4497406588f21d143798021857a0c24183802100ca0fec03487808de71d1405486f308ea11e415e831109a61d4408f86dd034e0bc42668a1d10a91d46379873980021ce44564635808618d239cc3270e711d1607c89508e730ac452c46f388ea254a36ec0a71596278c19a831308d21c041c5837b07b228c231ac9bf0e8a160a317c0a912e113c61c5837a81f303e40e281b3039611e423b8001056225544a982f5142a1a02255c00706260c24213806681f3248c39c84ab056213c205ac0f9016913c600089550dba0e1c10186810c6e18bc31a8a3307ce171432584f112b2278c3798287095e0c7c54a47398ea21c4605288fc895711d43a880010e7224c425582b108ca18542e883270e9a0bd41cc81cb039a24cc33f89208957000415884650c2a17442558625099a11a42338021061a2a6450f81b9063e1d340da89e3072e0e6415f854d12661c4424a473988ea1d4400080a5056223f44a984650c6e1e144eb88ad00420c3454c81b9023e06cc39c89348f0b0ac455747718b1218ca3a8c54511b918ce0c185c30b9e17ae0a48745158117660be823f02f1174e15885d280c3024c03045a5856200042c0c0430b1515161cd800105621d42292c21f02f90d3e2fa86170e99047e233811583ae28942ee8b351061008e0eb867e804322b4183831f022a008c23a834f0b4a047c0538065011a02040108854823f219c08f8990869f0c1c18f8001125e02a43b885d881f705e40be823f035901fe00085808047045445682b100fe248a010c63308ce0b042f585250b76008c010834f02fe061c0bc80df11b501fe4aa830706120f9c4a880a915e60844032878500fe00044ac88fd0ab61514101858b01f620b2569c2b1159f00042324a61860e0c7c1608a03936e0ac429bc0010c5d04564568307063e045423a85a5000214dc42a863385b2254a2ecc2b110a2298449845bf83ae06ca2d2c09300c9047e16c81870bb20b0208ac30907ce047c08a89548a6f0ac42d2434f800e06045228a030045047e00089290c6504162df84b68203089c0bd4065800e0404032806304ee047a063c007018e02a44568093020211ec51e80dd020a278c19a870105d600dc0bf8951124625541018387069d04161818105010d040600383090202018a063c8ad08d2024c3b880c708f602ac51e8acb13c60cd429b870095970c0c51c40c781261dc423d8a3d018e038c04383350e0128f60038aca8ee3024c0038309147a26c236cc1870db21dc21a7c0b3069e2af2563c9b714852ace500845708b629ae18a89b08d17024c003868a94c30b642d2468b8d6e1a2c01b487b94ba21ec4d84a5d88ae117c19c49bb937600ca52cc30d143d28f6213806293d327a42aa4a3981262804223808694670fb43194a3193f61ada50ec2d9030e20d250dc39b0589280e0dc808d00c904561c3830907ce0db430685ab0b76) (ReplayFast.packedGroup 6 0x4a41c1404b83e2012a14dc29b17512eee23083d70d320d025dcc443067d2ede131828b03652ed61ea846297670aec15c8445081d2ec60058451089203525d7c60314412eb613683c384ba0ab219bc045138d0ca615f832885df0bbc19b83c297570a3409f4ba988a604ea219c4330b292e9e214835d08c5281e1b08a0681230d4c048463d875e029c32a844701a90c3e135828b055904160dd830f099a0412314c4cd149a12dc314863c95670a445594ba580ca1034130867894eb1b0c156825b128101fe158807f14e9246e1ad891a974704cc0958ba181062e7e0db8b4b04c52e765b284eb076a0ccc198837d0ece2dba4fcc3e113f12e6e09580d29733254c5cbc2d912992e560c1885c97270acc5184919923204f24bcc20312f102460f580909723110c1e149e79482049c4f340f181aa036c1ef80f0960704ac06a44c5804211ca0cbc4cd098a14da0c9c193032e0ab242fc20310bd24f61bf893d070500de1748036948f0fa44e34741808a0012094c46705aa110c2b7837f02521d024e5ca4713962902503c0590ba9027e04f8a0716052e3e0958a1117130354078c24101e120865c482d0900b20144104b8d89ca0dea5c5c07f14351a8e19086a29713120c1e04b87856a28c22cec1270ad61c12026c59d0099288e23f8a22970b171431b4b8389c2146a5c0c57914c52dfe4d7853696fb0acc0208b7b8b1218ca5bcc5cf056601042c44b77807e16225aec043160d05a61588b5d02d12dd61928ad496bb16242e74b4f856a0dbc574c0050c2d204e02185889023204c40884fd102900060008ae8960f00045a74ae380022b8a33bc0010ced1cd60008734926700044994465800211920f3c00103cd26fe00089be8f0b00043c245d38002174a561c00116b91d76000875c8d0300043404235800208d2376c0010dd912e600084b885eb000417a49c780022c1a40cc00110310d0e00083428b0b00042c2457f800215fa2bdc0010af5270e00089c28b0f00042c34637800218da4dac001138d26ae00089b48b0700042c1458980021622421c6150c0e2b0a125c24b108503661ef80d89353064c0e98178934f0f641ef837e934b0f544d5491b83f6028a48cc29301ae04e248bc919122e269c4d24919923626a41f7891892370fac1f4891a96e7114409f43678452149411641ff86ce07fa0cec1bf033a05825b8c48714e10e361c68b6893e708f44f94b4f856a16223f5c47f08e502e605c87ea965b10842228462931f2cb41f583ed131d2cb64cb83ef13150cf619e8b2d08a22a745a74b6f8c620d025b1c76716c50d661ac8a9e96d72dac20a4b6d83ca0f041ea82d096d71044211830680af07dc02b81c88c6b021431a808883ff07fc04f4b6989be0e025b3c3e10a612d96236830907020e0c2148b6387a61ff2539c2e114e612825a9c1ed16a5155e2ab806496c313ac5afc431063906a623e81a8946713945194465856618da0f3c2b308c9050e0a181e696bb0ac42c44195890206523aec2b30eb9191e15886469553001c5544ac585722b125adc2b913d52bc623f8af08df3139437c40fd855603f232bc1430cad076e24281da96b30aec562471188fe1c423bcc47f0ef11cee23f873a8727120c1c94b55801e024c01b4b5382262cee14b81dc88072cec2018a14969b0b945024b3b942a0fdc447425f801a11bc51285dd10621494144825e964b00a407d4525890a075c2928b249673120c5114b3785d2129a1b1c36314f92cce5998b3588ea07ca00cc477003107ce24081f29667120410c873b05d2066c22484a707ae0f02594c2b916992c9e240819b02f52afe2408abe964b17740eb81db16552c8e15c800c95270ccc16a44c7898e26dc4d782c1152605a255fc1d7106217740d9825d03322ca22ebc5d7031e2afc0df8b1c85fb000417e465180021942290c521094d2c861e9851a83b708940ed817c963f112c3c54b1d8daa0ab258dc4a7163307f426b40198902006233ec4db0cf92c4651285dd0ed6097a4e0c39b07d227024eec39913b917b619085ec934f0fb44d345578aae28822f5c9af0b7617aa587c045007a222a56ac3eb15a92c36225857294df0fac30b860914de2b52549c17f15252c2614d8578898f132c2634a09824e2822582c0df018519de23286150c760fac02386768f7f02dc00b80df0f7d19de1cb867705a900c624180a500612c06241800b13d50416082814895f7275c2e285ea8aef112c2bb41b1956a06c257ac3e715192bc6172852f09410a5614a85148353149c0d484a703fa29422e4ca41073a1722572c909014a23a2571c9c715b7197459e4ad78ade07a422c833e95a3136c29384f69597149c28a40cf819e05ea342c4f70d0a13d2560c2e109ad2aee12a81c703612a8e0058a4894e3175c551818f157e05ec0b181ed052208cc156401994e206440b1801902c12ace1198a82955f0a3c2bc4a6b885e0c7227cc1d70d89092627c84f304922c02004c127001116060a18580806300c433f8a6b15ee114454e4a998ece0dea54ac37708e529ae57b8031010619fa018c22707760e4c0bd803101b109f613e85ca94cf119c0f9847a81ff119c07f4a598396002251cc0df016528ce23183f3071a0dea322c1cb00ed162e23382d50ade11a41988644828305042c5400580020012518c0010b1528ae20683088bd7)) (q (ReplayFast.packedGroup 6 0x14e43ee82a316e503761cb846908ce145428d81710fba0f8c3f940b38012080c01b88ad01e616dc010894d000e183430b85ab0b7600140598a39157a011401e80dd10aa05fc4a7888700720b9c20140ff86d2094415a8037115a00844a68bdf129e119c16a839706d6184c0228586801300844a6892308ee254c00488fd015211e44aa825112a203fc49a82b508ce20943288625072e0b4c16a82d7063e196c52640ff924611dc4a9800911fa02a44a882b508f225541288037115a00844a684670ca20e5c16a831f179900de010894d08d2119c50e894f0566047c49a803706d203fc491847908ee00244aa89530b6e2a94335853704a2189c3288397073a0b4c16a895705ae0c7c266849481ff047c49a80ff12aa11d44a98021129a28744a782b315f618da07fc145006e0da4010894d143a253c15984e708f603fc2db8251040626d432885ad072e28e439d885481ff00dc010894d143a07ca01bc11f126a00844a68a1d129e0acc0038951015223f40048047124616242bd85c30b9e166c31989bd12a6221c23a874912aa215455e809302fe00da004c021129a03fc3798325126a13e40044325864a12664a7845f808e2e4a05ac1b3016a220a192c0ff12a21bcc010894d17be287454c831f115a0b464f3895681ff11dc4a98021129a0ad407f89350cee253c5ef831f05ea28740e688ac81ff0ad4010894d01fe07ce33b894e81ff11dc5ef831f17c2072c07f4009915a010c23b8021129a1b140e58009026f0c7c1928bdf129d030642181e6816b0234322407780ee16dc03b80b512a611d423b802111fa2554108894d0152080c12881f307222544499885512ae1c443df40b592a611dc491407792a611dc49180c100ee254c23a86f312aa0da423a839108ee0844010894d08ea001c0f986c509f2073c05a81b9037606d446e888714aa236a05ac38704060a1c573883b0b8606bc2d780b5107d0286403845f0141030603b86f300ee11a4005895308ce05ec24c80c102fe11d44aa82b5170a2af2060c95308ea11dc010892d11aa1a6449483970ca101de4a984771246119c03b81cb02f205fc4a9817d08ea11dc4aa811f157a170c10180b701e622b40938137102501de4a98077023e22b203bc0b701e600842338069024e010c2d0831f0dbe15fc2bd85a30b6216ec03b808d05a205ec10a8a090182037406f8a3d10c90b4623a802108d2119c005817f09322af416889848dbf11d423b802108d2119c0058955040604dc0bd849905a2253209bc2110dbe0a4c09b45a18086049c03480b701e611d423b84670b0601f42d089550b76080c55e817f02f605e4148813704221b7a33bc2b50ced220e003888297cf06ec4df4a6f81262f4c14680848ebb1d745374a098086282233bc4670ced2826504857e97cb01142c44be3844a062a004c8ad0012254a5f0c2f512a52f7e23382d108ce0b544f18611060d2f764f18a13161620c25dfc18515612c6e23b847f09432c6c2504bbb85560a9c0e4858d976e06d215fc2bf07960b7220ec41d0b190bbe5a2845b05dd10962128566973b029c5ce49e78086279a1b6c2b506d92e5e1f08bba971f2e5c42a432988720ca25b8c0a5171d06a623a81a895cf0e1c573449f8062127a2a0c4db0a8110ae23a842a960700445b84af1814a2c0a262c00b098926961ab89a4833b00440ce4a71802229c2568c47515e1152e23a8ad084e309c42a5463189c618c2590c42316412ea60548ba8974f029c5df4b4587b62e9a2b1c4250ac52c262408b4488a7114c5844aaf8a36112c28b4a4580222c8a226c51f0a2e26cc5e8844d07ae118a396c1bb148907c60f8872c834f08440d348698756118a128c38712a1069e0d3825090a7258c1cd8974900b187c1d1413d888e0a34083813c9007112c55748018802278a33fc4230882118a05ec805100602fc05e88008a332144434818310a5127e1c983bb08fe089c33f810101b6127c14b8518844b089410f82ac97b7003c56f49e7839a279a504c04314112a6624182b909c60ecc239858b052a2f641f88a9897b30ecc198848313f20b4a5ebc35f14f915f641284cd0af92f56271838295cf2b9c1434bd3812618d25c1c2a7038e2f0a597c48702f1146657b83bb09062e0c5a485188d2b0aec34a800c94070a5c597493191e60e1c4774921830e25e2473c20311cd21464288931030a2482161ca030585152e2a581bc86332814200831897a3116c23083be979f0acc0208a30979b073417a4b8b856a2e2a32dc65b05e92f2e233846d09ed1eee22880830f752f262198a0f04de048a5e3c3e70d01033e24380cf0d3105ce214846282c305ec0b1817902e605825e2c485031a087c0bb4b2b888e2a72318c0070843120c1d9838306fe0b542b78443084218c24f9c26b13e52c86221835508c52b061f08534894f11fc2538ac109452b2e0f782ab054a2caa215c52709b62b4421584f48fd70adc3f54ab387ba2c822a0c47d15950db61c3854106d91b4e089810d04de1b4a0b9c17315652be6243817a93b32b844ec8a2083d32be40f44bab86b212a21b2c03900660d941764a97821a2eac0884695952e102c57082610d2a04425e1c1b50366096c12a8bbc97830c8455b81e68e3f103438f4ba988d210245d48382977f0ed40944bbd839e0ab25d4c46908122d8c1c0412988d2) (q (ReplayFast.packedGroup 6 0x49c18186f70a7a1c0a106c7ff095e1fd20fec8510fba09cc0dc81b30f1606d40fe83b3074e0ed4380879d113621f444c88810dba15ac3e68705024e21d20fec7dd04e606e40d982b50006225c1888313111e2a7c1ea83d7091e12a44c8416f8ffe12ec3e0414f8a7a12ec3db41418976083207bc4ad0e5d01f642884bb097e1cdc58f87188007053c3ee83d90fe6214413987c300060e9c1d983b5102e23d418b81fd0ad61ffc3fa855b099a23cc47884df08ea288a001c0030fe6214415a87dd04e61f0c0a783d911de0eb41dd899500fa0ccc077883d02561f3203ec56b056a25140bf88bf039a2ac43ad85cb03de077433582a105460a5c505871d0e0a0c7c038830708f61a72001c7f310a20ad43ee82730f86053c1ec800305620e5c37384f90d8a0c7c19582c7039607bc0b781d5163203dc47788bf075a0eec23189950ece15ac50587cf0f061e843fa86530c9e0f3c1a884cd09a2169c32e82db132201f428285e503320a0c11c829f04ca0ab207bc2730dce0cac27c848710a21f0c1ec83a707660ed432d881708c623d43ce8141086215ac46887050dae03dc3f343d990a20ad44cb83b511ed0dde0098b22834b02a4312414f8fba0ad40a783b312a1053e3f9814f034a0ac44c3832b056a21445868995075e0e9c05b88170f3a0d7c1b0875106eb244c05b88c51626049c377870509761bea0d2c8510fe60ad4158814f130e2c344ca83af074e268c05b84630cb6205c3ce83170f7e2c4c48988c5024e1bdc381853d0e09053e42882b5056206944c4814f132d06960d281fd83fa1fcc182ca5114a60c1a0d2c0b70fe605fc42882b5072e2c343ee81a50ad619143fa8945099a121c4c88273078211841ea83d707b22b4435284a084e7115c22d84590882112450a8304841b12fc3ad41a58fba053e1d783a7016e1fcc15788170f3a053c0db81b503de083441a853906061cc423f83750ea2054433781a4841b1fcc0a781b5016e1e7442883a7102e0c5c1d78701055e19643fe84eb13c62d8c58982cb058e054c006838d02a208345dd84ee82a7002454a414f8fe602dc3ce8851074e205c18b83af0e020abc36e87cd04e60a8415182a5176e07240a98151029e0dd43fe84eb13c62d8c16582c7152a13ba1bac375001909ce1d38817016e0ebc3ce86dd0f9a214413182a9054e09cc1bb8b4a8f9b196429c826686ef02dc3ce8851074e205c18b83af03ba121c373883506560b1c3fe8b6309de00241bb841689df2144586838d15de28fc2ce8469094213bc29189528f3b0e9c40b83af0152102432c87fd08622a5a274c4e90de11c562ad808f0d351c4e093885e8e1315ac3fa448f891e1fb43ce84910e29123e2478709091a1c4a247c493091e1e623b4c5551006153a274c6ff09d21c0a277c7cd0ed213bc3fb43b9877221a2352cb1b14ce0ad4433892f1326080c06f82110d4921960e6894490bf045c35f48518562207c3f9840706e600244f18ac505962532421c603036d20fe260874e90771d440518a8f054a2a12410c31d060d207e15a8950903311fc5244817860e0c24195865a902715ac4ac459d922226842ce88c28fe70acc4a747dd8562253235dc6bb0a7a1af2349c2b50566262c32c809f0d251efe07784230cb11ad635a83b508da0b523a0cad3064e2ada388ca21168e2ef236fc17108990f4e23f856f07a60b4a312c40916c914661fb89e2830f14644288625030e251a36cc36f139a2c1233bc25112e5198e4f1865b87f62d02328c67f13c518e610b86391481191610b8a890c7329ec284430588c60c7422083048c4f248442f46258302214224bc185092d0f4e17284628187009406f82d714d2030a06cc3d301b118361cc8638805700ac1f182f689db13bc27688168b5f1d9c1ed8462815707440ec8a83015516b6023804510e1065e2b581968b57112404345a385662f922d0c00908d6165a2cfc0090b3d088e1cc8ad30c2a088a1a7c399069d167e1d981288b23170c2e787488b0f003c591453986c219fa24dc2b713ed1256230845b10422f4223dc05914d9119613c860288a30f541df436b88f21642192c3210ce505f619a846282f70e2c1d4837a81f705ec0be817f039603ea0f9c08d142e22220aec68b02b70f6435b4141962604e422882d4826f0acc0a040ff8e82119207dc2f50cc6206206ec17d0bb203ec152822c816b00fc5f340b393b60e82055c30f036901de0e586c4806f010c5c340218b8a1192004c021129a00dc45680ab0de6254405488fd0086049c00482b3129e2f7c54c831f12ae279c49a807714b21b12004c0ab0de600dc456800912a202a447e81270086270c2c489e50b8602cc49a8b7b12a611d44aa828702ba06e444380b5036902ce05586f3006e22b44a880a911fa00844a686c5039604dc2c140ab806e22b4010894d026e00dc45680ab12aa11d44a982b50042253417a8bcd03961b1449a40ab806e22b405988fd00860da415a80090042253423382510156080c574836b072e15bc16980dd0ef20b9c4a986d910a90376004820309ce0514108836904a20e4405988fd01fe00844a6859f02b60f9c1f58959129e0fd41988309110e118c08b8431103d02ce07f84e706d20ad40048145006e00844a6846701e602942db839104a2084410180b306d60e5c1ce82d312ae03741f0849d0936) (ReplayFast.packedGroup 6 0x741ae801b02a6031c20f82af056206a44f183fb0cb62cac5a2878b05ce1bec3fa890d131222f4093856b11da2bfc4c341a986ba107c4f1842307f60c7441780a71401054e00d81a9056a0ac44c081bb003a054c00189e303fa1cec17382d50bd21c041fa8483099a11144cb8709132907f600d800305620ad44c08b310376072c0a982d7128a17bc07c899108fe0b520ddc01b13c606ec15a801b02a60d74158898100062cc44a28089117e07343a1868300e21b6c2238b4d0bd2134c266874e837706a402c81b28353054c1ae801b0bc1054e15a82b11302006c00182ce8273187c1d040ed84ea159204fc9e30037006c3ee407d87060df426f87f880ef10c4403401b80060cc403b807d0035027624184e317b20a5203ec45d07a6254a00dc0770606006c5ce807d0a760ccc1988355000620ac231842f08520df41bd80a909c6137c09c8573013e027439d88c111e2243c29880ed13310276075809d02a606a406f889e8353037c43e871511e5054e435867110d9027635d86b280ef006c198830306aa000c2458077013a118c17b842906f611b4169409d80ee0c0c00d8b9d00fa0cc41aa831f000602740a9884f03520f6c34c88d9039a09f45df41a9891614ec1bd846d09c6137c169857311ea2d9c479856b0351054e29d8333066206ec0a983dd03fa120c271829483fb14ec2b9822f12ae053e2b5814f0fb614043c1415388ba122c29d837d06f602a423684e309be04e41698573045e2d9c2b081530b3a148c0a741bb88ba14ec1998331090e2e5c5b7837d06f602a427184df027215cc2b081530ad616740d4c5230ff5054e4cf891301db049c274409d866622b203bc0770396000c00d8303173a01f429d833306620d5418681b3036e2d2c0dc847b013a118c214837d06f6001c054846d04c60b4c15182d701da00cc0bf8628813b1174173831d05a6003c23684fb006901de181807d06620c340a9401b80fa0cc4181830d003601dc04e81530bd1027615a83310006006c19988bf00ee01f429d830306aa1cec1e985ef062610bc04e8896803701f429d833306620ad4181835500060c3400d882b08c622fc4a28897085e07340a989910e7617bc04ec09d011e1a4c341869b0f1614f434e401b80fa0ccc19882b50606000c45f8945039a0ad41aa830d02a6264439d82e50bde06a458c801d05e61a0c39f801b0e0d06a615a899105ca0f2422e853b05622b444c985610ab61f8c3ab87d90f3e1fc43c5843506a21ffc16d856b02df02cc2fb41538a760c7c245866d099a1f2c32487df0e9e19043c584b50a7a1fd20a7c7fb0fae140c3be407d86060d54001807d103e053c4ac845d171a0f6c1ee838b0b162b142418b9d09ca105c11787eb09a6054c3b28a6282a71cfc3a387530e7a1d3c24685011335053e22e833306620c0c0e5814109ca162c5c68ac50716120c0db825d1701050646381cb039a1b144a5407d9056000c181833106aa118c218842900fa207a048c00908e501f6199833106fa2e745c680a911ee231c44d891502721c4a001c2b510a202443ee8003132e0ecc40989a280071f7415a800300fa0b2c198830306660b1c04881bb0ad6053c4ca83ab0772050421781530a7a156c3ef8993099a06a44c841538e661fc43f184bd0a861d5c0d78790829f0abc1d983a7076a231423188f5085e10c40a9838d152e267c48981390ab6049c381407d80060ad43ee80910ad206ec42881fd099601f410689970ad626541d586970cfe053c0b7420d8fba000c10641fd812206ec0fe84c10e4a2f5c3de41fd83760c3425b8643135e1f740488851056a08e42b5899703fa0ebc373423980061f7442882b5041a26541dc8519107908361d3865083fb214415a83d9132e252c52083b31345000e15a87dd012206ec0018851061a0d541ae835f06c22c5403e869703fa0f644cb894b0766268c10684b70f7a190c26089af1481083625d84cd0d1a1c343ca899d0036086443741fd86be0d5404885690376083403e81fd097612f429f8787035e1d0a106c35f06aa02440dd87f10e5e1ef429f878d035e20fa03ec72f00fa1c920a7c53d029e1f7a0fec16f0fe105061af8bd70cfe118c394842f0a7a1cca048c09110a2112c3e1409183761cdc0488bd70fe9024642881bb0e6e1a5c3ff82b5056202444c489810ab6261426f81410bb61b5c5b187cf070202bc00480a70d7a1274279414190a206ec39b86970ffe0ac404889890aba156c15a898100061c5c181861106e21f143d087cf069212441e782db0c360e22048c1bb0e6e000c38b839703fa0c0c30888350f8a1e84248809113da299424185e91336251c1da84bf0c7223c2048c49106920ac423d869d00360b7c2ff8593012201c40a0870503da2cea0fec85103761cdc34b87ff00061c5c15a82b10cb21f9c23d84190d3a0d4c4f182c70f422d8c00d84910f9e0b7c1e785f90bca186422a8389086e156c382886f09b200ea0ddc2b50fba06e40d9801d03fa2144139878b062e000c15781bb041a08e44cb892f0ad62654241862d1326156c3f884cd02de26441638477094908e63ee81b9036600741398851062e06d41d383b50f3a1b743e6823907b2245446381270df612bc38142398fba0e9c1da81b9036a09cc3ce86dd0f9a0ecc428831703661e2c00e820d0ad6244c47a88c506ea))))) (q (q (q (ReplayFast.packedGroup 6 0xd4602089c6869b086c319434b842e29042e6846d0c2618821a4c30315790d1e16c8bc0868b07345054343951a2b4a19fc39f05a1074e0e98a4a8473291c13e831f0c2a08e459841b185620a0c12985bb03610ca61f484b883f72c5c0eb85dd03f62c94006431783362cda188c50704e90bde17b8324858f080c16343038b8a0a5217bc9b704e90bd62cf847285e7073406a42df8436173a0cbc2750bd60a0a001c003032d03ee00180fa816b000c05a42dd80062dfa07fc00301fd0b6e001857c82db000c0b642d380062dda000c00300010b460018ae28593000c2c042c7800626fa11ac00304690afe00182f4856b000c1a142b380062a92158c0030b090abe001857e8553000c2bd429f8006270a14ac0030c6d0a0e001882484ff000c4d5427d80062b3a13ac0030a6d0016001800484e7000c2c142718c96131a132c04110fd092e0bf85208477000c3bf4239872e2a9a061c1810185025604a80848437000c2c4420d842e233a0fec39903d7000c56385368377060c0a941a18302054a0b9cadb0be105be0018b2f15f2072c10a834315c60c7c483416b80062e143964153800628320a7c4e308ee20720a5c2bb06d504e60018343029618da094c4790e35049e5218321099103e600189b481ef0c242758a6a818705ac2e785990b66030a01ac3df07b600d207ac35502e503b606881710a2903662208bb481ab000c2f940c78436044a05fc44f0ae502ce48c80d4815f02a4053868b16aa1adc22e845904960f7c4d88797140102760018a3080970cfc5dc807c80070acc001894e802f09e40de83088007207c00187dd01de2bcc0018309013a02bc00b87dd00060fec183881700960e2c2b181b4815f005c00187dd0612205c0db838b0ac502763ee80f9013a031c19887c3153205f43ad409d8fba031c1ac80f70662012e00187dd159a2a743c581ed06560c7c00b881702a62a642d783dd0d3207743b580d912b2012c0a78912809724d445682d111b9005e0018307000603b41f887dd159a0fec0778af3056a0abc158832b0cb60f241d3809d0ae605bc1298aeb1542005c16482e705ca27e41f1804b0252134c239837901aa02bc37587050dea1bc437f867b087603d2057c00304fe02cc21f80bf024e1e943e387d30fae1ac4348841b069a07ac11d80af04ca18043674127887e000c15a82b101761aac35686b90cea03d627e8139034102fe47b856b11e902ce00182b505621f6c3e787b10d7a1a7421e80bb100a068200bc00315e61f7456680ed0656196c1d38aeb04a606d40f683fb15420fc404e857301de1a640ee82a105461dac09380170fb61c143c180bf11b9005e09383a70792000c30083d3016603d40fe80170ede06ec36441fd8eea06ec36540f58d9e03d447e4017887e180400b876d0d8e06ee28180f51225005e20d82b505620d2c2f386230c3217ec30f83890bbe0e841d184e7002e037c27e81bd041e14cc07484ed101d02ce00182b505621bac37a86e90de21b8c35f843b0696140c059841c82df000c57980ed07f61f741f8832b0cb60e9c04e8573159a03bc0b7869902fa03e43c9875b0516098c0d4c2a903b905f6409895682df15cc1d380f9055e0b2417289f907c604a4269847309be0de448c80d5035205f43a387530d4205bc3ad41a98e0a1bd437286ff0a9213f4274899e82fb05f40d4879282fb05f40d4c549035e03da0bec7890f1e1aa40b7c4fd017623d207bc00301ee05bc25784b30f5505be00187af09621fc20a0c32d02f903de001873301ee1c82078c0a7076204d407840f98fba03e400187f3060e072c15a86c501de2a640dd40f98fe6072c00182b501f21b14077816f035215ac0a08af30377219445f41a980061fcc183832b03960c240db854d03661ec41388a7d0ffe12b43fa416f918a07344a440f98fe6072c0018309036e153412983e7060e0c7c15a82b11302261c07c89890ad6151c333864b0986000c3d88271095a1ffa0a9c3a7102d04f62418236825300240944127814e274207cc00315e503b60018308818f000c183409f9712036a038c0a701e101be1f98b8c803b11b45e580ed09e5006e211842906f9000e3f9801d0036000c0a980c7083e0ac404f80f9036e2d2c0d9826308f61ea4144806f0e861d1c3ad86db0e7a1a0c28180bf00e2231444f8af7117901be001801b003a027c07c8153083e031c0db8b4b04c60a240d9847b024e1ed434686ef0ee601bc05f89e1113d049e00d8153018e107c00e81b71696098c3d481b317ae130425f87f481f3027c00e801b036e04f44f1409f803a006c045801d0036054c063841f013e04cc5cf409f836e2c2c4f1401d8fba000c00d82cf0036000c598815313c60fec00e81cb05ae2d3442a893501f2254a00ec0170036000c0a980c7083e0ac404f82cf121a262400e834508b60d7c3c581270f6a1e541e5816e824f0acc15a82b1035207f41e582bf087217dc30589db024d007600d800302a6031c20f82b1121a262400e866305660ad4158845907921e2c0b781a9068e0b742fb860b13b607f421c812786520e8c0dd8069024e15ac54e870483fb1f6c25d87d283770ad41588439074106a63d084bb0f3105be15a82b10f8a1ed43ca87bd0ada15ac267816f05b9027e00d815306ba06ec158809f0cb60bac0d484cd130506ee17386628353) (ReplayFast.packedGroup 6 0x129a154c59b0551005e34b8016803b119c00e4343973a1ad219bc47f14e50bbe1ed82ee862f11645cb42e188822e42163c5a10bad0a1e271842084ef01042d6405784ee015a080c485020100860a280208503117c47e427188fe0c5a025c3b505aa15bc02542518436194a0f9c0a90d29007e06f801e8347221c417885482f70b8c1674021832e00844a94127911a20bc42e40b587320d0a010c3a300420024005812713fe05ec0d188fd00f202a405a89750b9e0e7c52b41a38746011c255817b824e0e8c0108009001605ec0d188fd00f202a457080b512ba06e42e388190b760a1c4b941a38012002c4ff80f3008e254427280a70fd6068c4b18217055e0aa44d7859b135a2a240e58181036606dc42b81b904ba29bc0f986348347257405388de824f068c09380210012002c4ff820186d22554128893312ad068e01083a30b6e0dec14085b6824f0084004800b13fe0e8c5518201024e0e6c4ef88fd04c228840e5834b12ad049e100802100162064551800913fe0e8c0bd81a311fa258c13081271441068e0d18986840300840058819074607f64a6837b0b6d068e1ce863b0b1e183c18f85b1135e272a093c39d03960d2a06cc4530aa10086163802115c206e451081cb14b62152010c2c715c206e401a894f01b22554010828681b300d40bd82c701b2253c57081b91442072c34a84dd12a20c840fe8385034623741cd85c9024e255c2b4837883fb0c8423a81fd12ae11f42a58271040216f40a641a38d2a28841308a0f06da0fe41c740d9858e2b840dc8a21039605ec13081a306de0adc006801500b60cdc088810b07f2020c1e98a6505c203621b7ca5b10ad068e163817b04c228840d1894c86db04ac5788b4701c20f1a0d1c21917b6020c0d14359886610b45e44337880a04c408643198cd20dba163c8fd08be0e8a140c94d056e20641f5836d12a905ee45682c7063223f40bd8337006a0c6447e817b058e0ea40228280858f00d418c88fd02f60b1c05480090016240c03c85a30b9e02d651089ff039602d2163c035063223f40bd82c7069b01144a742c786b211fc5518ae112aa06e416342818436173c00285f5014a0d3451088e5039629044bd838d12be0a0450d43a993b225a21acc21b0b9e00142fa80a5015200240058a2113fe072c4a783590c1a1bb44298ae486b3237c5208962866f02a44ec897083472d1c063417b863223f40bd81a3063223f44ec817b006a03fc4b441a393b222d20bdc3a3006a0c6447e816702f60af41408a2115c20ea40e581ed07ce102c0ee8299034622cc1b681fd116e22e426e837883470f9c19b417b874600d418c88fd02ce09845108ae102f60ea40f681c707ce07741518299034622bc140833683470adc23f8bdb103210940d1855108d213842538ac1147e12941ac82cc875309845108b5315c10de623e8378874700d44a743a18642271a1c6c00916010dee02380050c120c8456a418383060b7c54443798a4e15044ea851686eb21541afcbdb110d0bce0c182f286370704156431986d600d422f88b086270adc40c42698c122dd20a1c047008621da087c44905960d0202fc37300122b142728143048a09a201ac319006a28ac032840d062609845108ae10106017c087431382ce28ac189840d04c2288418d896103b90d56515871f00be2b821a9c12b0da50c6601a82a1881a09845108ae108ca2e9414c855281eb03d4531427b807a027201ac03511f9082e24189ec834f0b9c502417b836e0a840da414389062d6a0a0cad3012b18542e883990e9901fe23f89ec806f17041a74035924609ec0a1814108b2117401b82bd02ce03cc03f840709ca0dcc05384c5000e1c2c18d813b041612240bd83a90df20dec01a85130a1a0f7c0d383c7012a0ab201ac0930069082e20389e308b2118422e847d041615e437c407f80fe25420a0c141060e278c200870082830cd40a087010ef5050e03f8037063222b40a186f2863309ec03f803706e622cc0218ac30b22161c42d407f806e09ec1a982bd02ce01fc4a9818315f618fc52682d7171e1adc5aa8acb14bd01fe03f831903e101fe079870b069e17140f8800f012601fc4bf82d7037228b45aa4353806e09ec1a9835511590d4e45685d30f0a0d3c18c859110a90c6615c858712ae00244ff427b8712221a05aca4112e900de079894d016a0fd401b837503e308ec42a403786a600dc45640cb83e206ca05ac94d06a6059c06580b513da03bc199865908fe0f9c0c3831906ba0d84167808903960e5c13d43198f7e0c7407740cb929a0de41a980f3016a03bc19987bf0cb20f9c1af846306320d84167826701121d441cb80cb039600ec0bf827a86bf03bc3df8686816b25341a980b5006e0d7a05ac2b908fe29241b588750f4602d21afc87506be23021aac35512a50dd6199845905ce0dd21c4c03f01390a860f682a086a70d4c4a842a183ba0a844214379866220021bacaed14010d4e1a9894d15e611b4241824504d2101c4f184eb05960dec1b8c767063909a620383f50df20c2422c80f4848b11b4203824513c613ac1658331146509161d384f0841711b4233838b0a5e0dec2798bcb13f6157c10582ab048a09a207ac57905420a3c4f4406f81ea0f14037435386a625744f688b306d7010c04e435f807e0d321aac04306990d4e562800906e5)) (q (ReplayFast.packedGroup 6 0x27ac0bf802d0d322c541cb831f0602224c4be81051255037e15b8935090e007c0fd812b016d0366022804110e5035600b89508187125416740c187d2030205cc3c7036d02ce15b80b9105d017e1308a2115c2180c5a3855f01b1013e39d8b270a1e01b2015c2ad03aa013a00fc73b05d2086400f8b26803b2c0c49a4017803a029c1da801700be00ac1998a9301de0b3c23682ef06fd00ae015894e80bf00ac4a7801d076a005c199865902de03ba015c13d02ce00ac1408017003a029c14383b5056e04ac2ca8af11422090411582a505220a24045808515520cbc051402b803a029c00b8bdb056e0ed4143813d02ce030c05982f900be23f44ac83ef138e0c7c00683cd059e00ac23682e70f35030e095859515e22844070802704560a44042402b803a0ed439d805f014e137c32a837f127a104c167845b005618f205fcaf1142209043b5822a80bf017c4a7801d076a2a1c140401d856e007424182f48167011c1324081823a044203bc21705a1007e0cd8b0913fa007a00ec957002e007427c822f017e24d403b847f08ee2d6404080c306de03ac23b847f16b2237410b8855102602ca03bc01d01be253c00b801d09f208bc05f893501862374443885512a6085c03b40c381be0adc39185970012253c0f1819d09aa23744a9821714fe133442040bf856e02f62dc80b980121c6a00ec01d12ad02460c280d4805f0a544eb82171512092c188401d8272007401780910172249c445816b10b102e600b833301de19641fd841f0f0220ea048c94f002e0ccc07786590f7e0fec20f831d012e1d4203bcb7907f900be09c801d005e248c443816b10a900be46e802f0272248c10b873b072e00841688958805f007409c8923110e2df44a9401d8272054c017801d08fe024449388e110b2085c061401d82a600bc46e813902ce005c1178217129e0ccc02f80ef0cb21efc1fd87c3017e107c0da888f00ee2c2c00e8bb7074e084415382cf01d227bc05e80b9015a2042017c01717b602a4017894e82a704e40b6815311ba11fc09c8923042e030c42a4153827205b446e821702ce061c0a9416d85f2005c5ed80a911fa1dc4023868b05d22374491818312a504f600b84f9126900be199802e8273005c05b893481bf005c4f6833301de19643df83fb08ce06943a8871b06c20c7205fc0170666107c077880b140e1d4205bc487162102ce06f8814812301fc00b4081961a02fc16a401d802e27b400b83330cb21efc183824507f61d441b0865b074e0e2c16783e1003901b659a827080d708b40978112803f020401d4017915a01ac00f82b7027201b41da80a7174e02dc1a18a45101600341f880b3059a0f94236848706fe269c0bd8247072a005c27a406d80d60dac09e809112120dac09e806d02f22334106816c82f30dac09e806d070a23e209ec06b003e102456680a91752107c275871b06622d7c54b406d86d601ac0488139003e1b14482817900da072c18f81a1120a0c7c36281cb090e04f415f891c83430afc48f4091856e02420bdc1b3036a0a2c0d48bb682df0b3c1fd81a6827301ac02fc05f080e0dcc57989e30aea0024562831d059610a45c6410f821e0ad415f899a821f0afc4ce40b788120d0a036c06b015201b2035c195129d012e2438ad71661007e0ca810f000e18c400f88b1115201ac025889c80d706544588373117622e40d082dd1155012e16681a5016d007e087804b003e01ac0d282cd11b901ae025806b021e007c05b82c9119d02de00382cd08da0de2035c04b003e043c003806b034a0b3403688d680d7012c00f810f000e01ac236848716ca05ec46b406b80d618c416688d7027a23a2035c00706e6250c1b688ea8097007c0878007032a2384493804b08fe121c4b482f31271007e087801f0c6201ac1c2895680d7001c05b806b126a01b60d2813880d7001c1b9863100da0e8c243813d00d62422036c943121601ae243834b0e61007e0878631032a25b400f83851271007e08781950c6225b41b588fd03e625bc0b7817f04fa086c13e8599161e003c42c801f00da01ac15a437996ca05ee1fd83f1000e0ed405989a70cb6223c00a832b02f504e62048acd120a13ac198813886db121c16642dd890e04f6362813d0e610b3600383b50ade228c1e68331068610241b6865a827b072c18f82b482732a5c2188b6f08c60e9c1be410f82720de4087813d117622a445581a1071e22720d0c2b7034222e4048c48309c6024416641a185ba068209ec13906f20da41d4813d16460b2403c413d856e0e14591800901520b2409e890887532c8c05483a386d623e21c7c0a716450b3624183b309c60f4454c837f07f60c1c1668a9b140904e61bc810f1246121c5918009071e22ec4828417063e138c26f88b90f4604e21c7c0a70012121c4ac838f120a105c18f84e309be23a44738138871f02a424386c50e622a640e5831f04e60ad4484438d86d623f21a5c6c5063e0d2a1c2c21702d90de60ca8adf015223f41b588b0821f0e141bc8407071a00244f1857515e62b14087837117190e361b98378870b017c1bcc379032a249c010893886f32b7c004848716b1068610b82d1034219341cb884d0e7622d21b7c45d08b20e9c1e9436d87c602ca1a5c1cb04e50bd627182f4832b03fc456417989fe11fc0c88179052211dc0ca822d0486) (q (ReplayFast.packedGroup 6 0xe5c5708261056e008c15b8aac804706e4006805b0046044457a85c2818b0adc00684871012280c0e4805b021502be456813d071902264a984870309020615f88ca80df00f439c406b95c228841898baf0096280c5a34031893e00c202ac525004f0054013892300de02a447e8047026d009e013806f05f2005400b8abf03ae06cc0dc806b00aa0314492405580de0be4013806b03ae06cc00a82bb001a2d2c55f8017143209f404485d1063e0152035c1d7036e09740d98b4b002a0aec00681f3002e064c0ba8a19162e18d4064808880ab2154029cb990581009e00a8017129a01bc00a802701520a02013c0150576005c03782f900aa20bc013827d00a6174446e8325158601044484055804e005415d800d03ae01bc17c801700a6020406e846d106206cc0578b1700aa01aa057c0170262041c0aa8382810312040844027802a0aec0068027022901be0378923050616ec10181d70eb101be057896b002a005c08180a7010213942038af313c613ac19a806f08ba03d2081c01506e605ca057c103129e005426f8017080e0dcc5798b2913c613ac053833500de11741c5831d171a269405781a08213075c2ec8a25002e014c59f88308207253c040c173002b13e400a405987f20964040401592a2040c4a6801503ae2884292814111fa01644a741038a4a255a062c95f10ae0c0c51740798a12187413a405993ba255a011c1490c4e053200ac4f90046005402c897712ba259c292897504ea09f44db8607064a04ec03c4059802a01640ae402389f2040c4a6812500460312081c01502f2253429289570a8a088c2db405983ae2d2c0d981b70382016413182a30ed61b54146816f0cc101660eb81b3036e040c0848b1700b20c220bcc525131205044d1413b8d46259a092c95911ba27044a740c592b2255c2f6894e816f11bc08a406b83ae284c58b835b03d10176126824302e900a609d8a12802b13e400a8125005223f422f8966804f075c24088311696031200ac525004e00a400a895d12ce25d417b88e2802b00a4013825f03ae06dc02e8525169605e412d8015055a2d4410a895d12ee25d419f88e2804f009c05b402980d623f422f812511fa075c4b783ed03a6097c0d381db090a18d451285dd005208544ad88e1040221620d3c3ed034d074e09288fd12de0fb401181a79062094c158896c824b075c59181b7022a2d2c24080c584c60a8c15286d5051a28a2035c52500d603141f482f9016e20c412981e7056217444b1887b11d1031603582f9016e259417e88ea80d725640e980b700d61214512821512b623841cd8b8b052a16d409280c480d725640e980b703ae01ac4188b4b02f2096c15681e316a208540d3898c83c725a413e85d112b6038c51d8858816f075c513812b14ba02141ad833908b2110c22480b701262dc20e9c1d7164606dc013805d0a4a2d2c0bc825b002a0ab45a8821512ae069e1688399073a237a02ec1d7036606dc02a805d162e041c18440e392da0e7447040db8126003c019406b83a6120428e85d91612038c0fa8b3f14ba036c03540e38256069c07181e284030e6c36c41d38902074a0fdca8b12ad07de28c882083eb28d404541e9810a246c0518a4f02e9078e08989f5021906a622d83351521038e071840f08b22dc20d3c45708ba0ef404f4105814e04120d0c1d7036620c412e81f306e62bcc0538a070c6901b6036873b165208c459341858d8a1cc40e581848107020c3694187802e01f20c2c31f057d036e221840e816f02dc0894097884e103a029c3a500a604ac58b81850052025c23685dc812f289c09580db08862c5c04b8338830b284c58b818386b61b42029c12b057616545098b1706b6014c19c83ff086505ee02286ed0d1e271a0bcc83104b6075c0d982ab03ea0d9c0ba407d8152102420f84eb0682112403e41739062075c08a81b316960694240826305460a9436a828d035a07240b7c093162d05b618489e309d61eb41a0416b838206ca09cc5770a2d032609a80c906720d5c01d402783ae2d2c0d98831004e1dac10e8263055a04ac0fb8b16804f045424081d7169606cc4188525164604e40ba826303ea0a8c14680270359049618f8125142500de01e803682d30e7c10b81730ce501de1cf807680572954240802a82bb075c4188afd010a0224081828d1741023e01e808e82a7110c40d8410827b0d541504139944e0cd409c40e38882103c22e83bc81b70aec1ac838081a72d8c1c1402781a6036c07180270b560ef209cc12b14f2284208ec36116422722082c3b717a9023e0478ad9055d03ae193834481d300fc0c282d90b82191c0b4863f097e125a06fc2d90e8100c6241803107260eec11381e8805f0e74017406b941e01aa060c047160d02de12a8ab88167016c501810a803b253c00e80b3003f2f3c443401d803a126447e801f014a0354491802112b20fa405b873b05d208641cb831f169e0d44022888702ba22b205bc923005b065c4a9401f979e0d7a00ec01f005a002400e402d856e165c00fc0d5093223f400f8935093216dc05b88870082121c00482b7005a03044ac40b7890e029400482b7005a25641f484b9115a26a40eb8a25016e2aec112402d80f627c4100401f856e126447e882f01aa065400f804109f2221200fc2b7001a20bc06f893509060adc00f811f0bba) (ReplayFast.packedGroup 6 0x71403a8829014225fa011c08f00e100460c785a1058e00440b18023047a02ce0eb817481571b0c055408f857202f4047407180e2248a01ac01f006902ae4a08257078501c6010807081370aec23e8236812b00844914091808e0bfa032c0711245018e515840d00ca09845108ae10f76018a047c3730012023a038c071126a149404d40038006072c0d84071828a009c49a406184de0182037c203019d01b60108051803e248a026caff076e041407880710256104a00fc0910252007a01bc06d0139007e0488479003e00dc02680e3002e27b4199807f01de1efc236830d0d120c741ae82cf0492156416d8952809b024423c801f09b62ce401bc94d012200dc00f804d018a137415c88230aae007c4a8888712ae23f41a7803f0cad00de4a6801f05720244026882300a201bc443801f12a2255c01b88ac80df0144037809504f622ba04ac04d0122007c028814b034a0ae4411895712b201b4456825101d501be048801f029606940288873059221fa028c94d003e0ae4048804d10460144443895112ae256407a8095073203cc32f8b3d042a085c46e85b7025628442cb8b9b035229da028c091003e221c0a581a501e901364a68051129a0244026806f003e03e4443895311fa03a442a406f88f201ba026c01f0122059c0268489029625444a6808d8282255a026c94d009a01464438953015622b2026c01f0122221c059809108f2014400880d301ba06740dc81c3078e0ab40db828d010a023447e803f022e013414f40518122059c07d81b912a6007c5c78051061a2982059c4db016606cc0da81d903a2095415682070a5217f40de80f68167136c23c81c3019a02ca07dc1b30b1a074407d405180a223f2045c3c7011503f6148880c803f007c094809081f70a9c0d5820880df004403740cd840e14a434240ab80020734066406f833a037405581c300dd02ae055816481bb067c2d4408f95e6101c2728b5909d603dc2aa808f171a153c288880281a7067400881b3036a1b0418781648123034c06e871b00120ae441781c50366072c38d847712a6024442a40e381f6221a069c0dd01c6221c06980fb84f622b2069c06901a5038e4a68955110e037407180f501e6151413e868111ba16dc00083e7115a0d4c18440f984c201942068a2101ee05b40ec86788107061c2048acd0106107a071c95101c62532062c0c509ca101c57984eb01ee023c3b48b8c81c7037444380f504fa102456680e309d60dc207ac38911f9014601f82a900a1038e2e882d311fa02a4204841f0c560df206ec94f12aa007c06e81c512a20e1c39a89590d022b841f588fc803f007c4a740dd81ba0aec05e40dd929e005c4a6888700821d1206ac84b068e2232069c01712a225544568bc70cb103460f781dc819f156c41380f8819b0c9c5ab40c9954e253a062c2bb029d02e61e382ad026602e2060c14304ee240204bc29d0226042c2b8809681670f1c05940b98116060c04240b3816606ca036c05900da21d2015c261005501be5d680b8809701bc02540ab815606ca059c1b7037e096c15640af890e03ea04fc4610239008e07e802280ab01540114027804e008a04dc1450045005600a8022811f10a418e408984aa2aaa03ec45b063901b601f88a4808b111c09f4023924622b40368023008a01f4255804301122c3a03ec06d00460af403e838c81132b7447e406d92a2008c022806d069a008c5618ad3004501b62558043007a0ae447e88870a8a003c2ca88dc80b3010c02c4053818209f2022c8ad01fe01140118053057a01f44a7405392a20c9c42a806d057a09f45c582950ba2171402988dd020229540bf8ab5178501b613e85d103f501ae191817a80bf07ac34783a080b704e428d4059807a21fa022c8fd008a22b2025c8a7007e21e2022c5a50047008c4a6403b89be034c5b44023915a00ec00b805b004600ec022894e8077005c4a88059004600ec24386c50e62072c18f804b11fa010c58382730ca62374505849f12ad00ee02c803b10aa121c398831f0d8a072c047888680b3005c044805900b703fc4b3405980460224194894e8047008c4ac404f857e2302022c045047100ee00b804f0e762cd40cd8b2705d22ccc06780cd0076026c2c381fe80971b140e781d5090e1cc45c18403055a0b9418b8199175500c61378828805710345158b610221008e4a68023115a00ac07f894e80571b140ea81cb090e002400589f10e620c7c015806d057e254a015c855011e221c38583f508ba159c5d2838c8047253445680d5004602bc00e802b09c200c4109804b11fa2884570826103aa073c38882ad02e2287a015c023062602bc00e805b11fa2884570826103aa073c02f8a550ef200ac388853500b209e4229812d08c61544234833680bf0984510848701a22cc42b781210eca2ee4332405b808603cc00e80dd000a0e5c3048b310d320cf4172809f16ea038a025c043000a09a44a74023802e2544057801d056e008c02d803100960dac47e8a2115c2098403580b30019016e01184dd015e007415b836b11fa28845708261001a073c0dc804b00be0e5c06480c500b608740888af907ce05fc18c81491245037602180050c2e18ec4a74023815e0dac47e80231245034600b8a0302260b845b683c108c22ee2064ca21039e075438881ad01a22be2011c01d0096)))) (q (q (ReplayFast.packedGroup 6 0x2ac03d806d022a00bc0318059115e05042a288a080db0da400a80ab031a00ac15c807b00ea0044361846d0aae016402980458546075c022817480a705b446283e7016a22f2027c00d0b7e075c0a881c30daa05d41568045843a2f7431a832d014500ae1b480150dfa2414362831f039600ac079805900ce013a015c00706d200541bb80530056011401b40538dfa01644524037800e0ddc3628905090e00241538037018a1eec0d780c6808b001c59186c50396241418f847700ae055c0048af9043e043a01bc487005f0a9c10e818a804f047c45f401992820152002c0070009002e01380be801329d412a8940800f011401b8053129a11fc00c8923000e24d400580090fd608ec42a873b04320ba400e832b005e1284285895680a709f40058037073600644918007126a00840448958808b014c4a94019808a001e029803706d2001c00a801912a5014e036803706d2002c49a801500fa014c42a895704fa0e742e88a3b129a121c0578085042a08fc03c80ab02f9022630a8755019100fe0c08b94806f00dc01f40858012001c0b0403f92a2021449a84ab000e015400c803f00fa022201fc0090c5e00fc03a888c8113254400b8b8f00aa02a4004805300ea20b400582c3112102160548017126e23fc004827d05a601d44444053800e0024361805302ca02c4361848517c5014e2428084806f007c4918951002e05140058009129a015449a802112b201dc4ab809b0059002e37988dd0016014c01b8089014e007c4918021014a23f411d82c910aa22b404983330cb2099c2238b6a8113007c491801d03e100de46e8053001602940538089006a00dc02dc33300b61962044c01f014a23f4491894f110e0fac048400b8016014e02989348017007c49181fd004225342db800b129e25641f68681032e25544a988230119014e02988dd014a029c47e8951129a121c3ae827d129e1bf45ae88ac80a7237415e80a5014e23f44a88053129e029c00a807d014a002403a8087031a08740598036810f005436180ab00c2075c5a580b880fb002403e8010810b070c5f1407d831e2b22036c19700a1019e361805703220c1405084810322128c3ea87ef1281016602b871b00b20272030c16d02a6016e1838b6b084601f202bc009008a047c1bb8036808f0af45c787411159011600f893480871fbc251400f91ba25444a789c112b100160078005001900e601c8839106e123441940398072212424888468073124c422403382220114085400588d61c6c0328005007202540238061008603840194043812611c4237800f008e018411080e10112010c3c58516808f024c4e28ba3010900ce04982bb019e002c06d86b70086077c06b803301a208aa021c1351762021a01cc1950572253a019c00b01c208fc06b40058576033c238846f001e010c15182ab054e011c033806d0112016c002823d048208fc04b8033007202640478515015a077402b40ad976611740f082bb057210545d98b2d023610ac49886cd0ebe02b4357405780da002c0db81b304c6015c086408f8086003c023806700b60014120823f007200cc04482b7057611ac23789b3040a02ec0c44005856e022403682ab05460aec23882b908de146c5578bd11366103c19d849b01ce2acc10281f9052a24c400287c90f660bec470405b801e010c023808900da0a8c238846f00b6003c02180470112019c491847108d6085411e8241047e00e404b80cb05d60f6c1ea84f7011e06ec4bc40cb808e010c0078089048208fc01c803301320adc235846f05da02ee5a184a2812f11c423780ec811f1d8437080bb0d4d022615b824d049e14b4295836480cf0aec23882b708de019c069851b155e0efc228815a80cf093412780da808f0aec06782b703ca08bc033804700ce0aec47182b711be022401088d280cf23d415b806712c60ae417e896c80cf0aec4ba40438086255c15d8043012a033c11782b703ca011c03388df01130ae447085ed11d5019e15d88e2808f0aec15b82170eee0e7c1ce895c8087248c02180470576033c23882b708de00840338093138a0214097822916921132033c04701c600840218047057611c415b846f001e1b7c044806702d60ab2033c2bb001611c415c846f0232042c086826d00ce108c2078bb30882147a044c2bb08e20adc23786df0042010c023800b0572096c04b4043808e0224036804281130aec23882b708de024c5e9808501a20a6c2264043808e23f4021847108de0adc15c82bb082a038c0db8b4b04c60a3c28b851f07ae0efc22480890e8a245a044c74b0fd213043dc40478576033c007806100da011c04480dd036a032c04789ba81bb0aec0058471056e11bc0f681af055a0a4414b829901d1018600783c7038e01840da404785720aec20a846f11fa072c23882b7008e07b40e382ad05220a6428f8bd11366135c2b2831501e21f943f084ad0f4d011e47e8043036a163413580dc80870ae402180471161037616f892311fa0ae415d841501e22a0406e40f185760ae44c740e981fa147c08983d70bc5038e0db8b4b03660a2418d40dd8ec61c3c0a3872a81a7090411f80da81a30a441498084819f11ac2378a71002903360af8233041d03160c6823302bd01be1c3806e814306d427f89f302bd023e14580d080eb1c6c02a4073937201cc51b40718026) (ReplayFast.packedGroup 5 0x6c3e883dd063a1284024803c801b001c00f8923006a0ae40068011104625444ac806f12a900460168006801b001c01a801f12460ae4141827f04ea16ec33589af0e92255c0a0897710b601dc07588e31166012c095802b009e094c15883e7005e0c22005c00b11f900260208046800f02740328935000e1b0c0048011001a047c2d08015003203040e2801300621632006c71b126a008c00486c3000e030405b80330019008e0088009126a001c15182a7050a098c41880c08023002449a800701560a8c0c680151592004406085bf03ae05d410e86350baa116c1ad8028802b24d415380090d86001c08f85a100e20302004c9350d860024240819108ee2b2400a81c30faa008c15681d502ee0a4c027402388ee010c3f783630d3d005649a800903221b0c3934009926a00542df80070046119c38d8008804724d400a85bf000e008c062846b017a0022011c9351786005649a8007038a004400a81d7016e00340a88b2f129a253c02080d4802b07140038009961e0364458400780a6001c032871b1752015a003c0150012015447c80150012014c011894300b224fc566830d046a06e400381b280b3015400a800900a600ec20488fa80ab09f400a800905a62212029c015001224ea003c0070105013e00380c68097001c4174047800e017a022c00700d500ee003803a807b001c0934039800e068a01bc00706e9006e003801a805f001c369402b800e2d1a013c00706f90036003800c8013009c02a86c3060a00ac0338043001100ae0138075005600bc4568115034a00f2017c05500d2061c02c402b932201543618305005e009c03a8011057200dc0048039005622fa01cc00700aa063400681150b7e075c02e846d02b2288434282f1072219dc01c4037805e0154013807500b200f401b827c807b001c02a80110d860ae402740379192012c561402f804e015400b86fd120a1b1401b831f039601640338080804f015423b80571752009c48286c5063e072c13a864b0cda25c2013c05500ae2ea42d08477004e00ae4c0899101be219a00ac369126a0054015802f08ee047c2d0894d008e254a017c00700560da400a86c300ea0044031802f0012021c030825f006716fc0a881c3163900be1b48015005600bc01986c300ea00440c6805303ae20c413e85d112ae2534022807306160c7c33988dc805f00cc1b4801500c601d401584850a4a22f40308545001200bc44f4033800e0da400a807500560ae4034805902da00241f383f705460a9c0c68123007a19f42428101019a2f140d78032807b00f404e4043831a1204021403d807a22544e7889880c70da400a802b0572)) (q (ReplayFast.packedGroup 3 0x255c0b488dd056607ac15a8605072e0734351800b11590046000812b16e22bc4015846108b2039419c808a801b000400e800303e2001a001c051000d0006006894d0006001c00f8923050616ec13a89af0e9209f44568001006d000e0068007003e248c0038035129a005c03f820b066603bc32c83e7050609d42dd89af0e92000c002805b03ee0b8c04f80c28007001c01a8861007e218c001885c801b001c00f8923050616ec13a89af0e9209f4006801105a623f2008c2b900710036003801f12460ae400681871752107c5668409034a0c7c196803b050609d414a85bb136e26bc57d82c505821d241cb82d7004e) (q (ReplayFast.packedGroup 2 0xda4000894f12b2003c1bd832106520fa447e88ad06a2274c4438397000a0042004c00d000600044a68951129e002c2718009008a22b2004c4e3129e25340098009110d004e15d8007004201240028039009a06042c888dd06921664012895510462e62005c001129e00344a68321000e000c0108959003e) (ReplayFast.packedGroup 0 0x6894d0006002400680070042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18742 : (runProg 6 (evenMask 217) (s18742,get4 s18742 0) p18742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h50 h51 h54 h55 h57 h67 h69 h74 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u16 := (R (R (R (R Z6493 u25 25) u34 34) u89 89) u98 98)
  have u80 := (R (R (R (R Z6494 u25 25) u34 34) u89 89) u98 98)
  have u64 := (R (R (R (R Z6495 u25 25) u34 34) u89 89) u98 98)
  have u128 := (R (R (R (R Z6496 u25 25) u34 34) u89 89) u98 98)
  have u10 := (R (R (R (R (R Z7238 u25 25) u34 34) u74 74) u89 89) u98 98)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s18742 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4904,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1307,Z2335,Z3661⟩,⟨⟨Z336,(R (R Z6936 u34 34) u98 98),Z336,Z336⟩,(R u32 Z1577 32),(R u113 Z2605 113),Z3993⟩,⟨⟨Z651,(R (R Z7436 u25 25) u89 89),Z651,Z651⟩,(R Z1897 u53 53),Z3009,Z4245⟩,⟨⟨Z992,(R (R Z7734 u34 34) u98 98),Z992,Z992⟩,Z2134,Z3320,Z4509⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5132,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1396,(R u112 Z2375 112),Z3756⟩,⟨⟨(R Z404 u80 80),Z7066,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1643 96),Z2675,Z4067⟩,⟨⟨(R Z721 u80 80),(R (R Z7491 u34 34) u98 98),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u55 Z1989 55),Z3052,Z4335⟩,⟨⟨Z1031,(R (R Z7767 u34 34) u98 98),Z1031,Z1031⟩,Z2210,Z3382,Z4587⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5676,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1445 96),(R u112 Z2428 112),Z3810⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7131 u34 34) u98 98),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R (R Z1788 u3 3) u51 51),(R u55 Z2807 55),Z4129⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7586 u25 25) u89 89),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2028 u119 119),Z3115,Z4389⟩,⟨(R u85 Z1124 85),Z2238,Z3493,Z4643⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z6837 u25 25) u89 89),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1512 85),(R u112 Z2481 112),Z3860⟩,⟨⟨Z599,(R (R Z7345 u25 25) u89 89),Z599,Z599⟩,Z1850,(R u113 Z2930 113),Z4204⟩,⟨⟨(R Z932 u81 81),(R (R Z7702 u25 25) u89 89),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u112 Z2071 112),(R (R Z3205 u118 118) u128 128),Z4448⟩,⟨(R u32 Z1210 32),(R u112 Z2285 112),Z3614,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4979,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1351,Z2339,Z3670⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6983 u25 25) u89 89),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1599 96),(R Z2626 u119 119),Z4009⟩,⟨⟨Z663,(R (R Z7442 u25 25) u89 89),Z663,Z663⟩,(R (R Z1922 u69 69) u117 117),(R (R Z3025 u51 51) u57 57),Z4275⟩,⟨⟨Z1011,(R (R Z7740 u34 34) u98 98),Z1011,Z1011⟩,(R Z2157 u34 34),Z3325,Z4531⟩⟩,⟨⟨⟨Z179,Z5240,Z179,Z179⟩,(R Z1407 u89 89),(R u112 Z2385 112),Z3761⟩,⟨⟨(R u65 Z450 65),(R (R Z7084 u25 25) u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1649 96),Z2679,Z4079⟩,⟨⟨(R Z747 u16 16),(R (R Z7519 u25 25) u89 89),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1999,Z3082,Z4351⟩,⟨⟨Z1039,Z7781,Z1039,Z1039⟩,Z2218,Z3399,Z4605⟩⟩,⟨⟨⟨Z247,Z5847,Z247,Z247⟩,(R u96 Z1452 96),(R u112 Z2432 112),Z3818⟩,⟨⟨Z544,Z7138,Z544,Z544⟩,Z1797,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z4155⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z7595 u34 34) u98 98),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,(R u48 Z2038 48),Z3138,Z4401⟩,⟨(R Z1147 u118 118),Z2242,Z3500,Z4656⟩⟩,⟨⟨⟨Z300,(R (R Z6842 u34 34) u98 98),Z300,Z300⟩,(R u32 Z1535 32),(R u113 Z2508 113),Z3868⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z7351 u25 25) u89 89),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z1854,Z2958,Z4215⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7706 u25 25) u89 89),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,Z2083,Z3211,Z4459⟩,⟨(R u32 Z1219 32),Z2312,Z3619,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4996,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1357 u74 74) u89 89),Z2344,Z3701⟩,⟨⟨(R Z378 u16 16),(R (R Z6990 u25 25) u89 89),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u96 Z1603 96),Z2647,Z4027⟩,⟨⟨(R Z669 u69 69),(R (R Z7450 u34 34) u98 98),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1954,Z3042,Z4297⟩,⟨⟨Z1019,(R (R Z7748 u34 34) u98 98),Z1019,Z1019⟩,(R (R Z2186 u74 74) u98 98),Z3333,Z4547⟩⟩,⟨⟨⟨Z187,Z5306,Z187,Z187⟩,(R Z1412 u89 89),(R u112 Z2389 112),Z3769⟩,⟨⟨(R u10 Z478 10),(R (R Z7120 u25 25) u89 89),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u49 (R u1 Z1675 1) 49),(R u54 Z2750 54),Z4099⟩,⟨⟨Z765,(R (R Z7525 u34 34) u98 98),Z765,Z765⟩,Z2014,(R Z3099 u128 128),Z4361⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z2228,Z3424,Z4619⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z6796 u34 34) u98 98),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1463,(R u112 Z2436 112),Z3823⟩,⟨⟨Z557,(R (R Z7297 u34 34) u98 98),Z557,Z557⟩,(R Z1814 u67 67),(R u55 (R u54 Z2844 54) 55),Z4169⟩,⟨⟨Z921,(R (R (R (R Z7690 u25 25) u34 34) u89 89) u98 98),Z921,Z921⟩,(R u48 Z2047 48),(R Z3153 u117 117),Z4409⟩,⟨(R u85 Z1177 85),(R u48 Z2261 48),Z3506,Z4677⟩⟩,⟨⟨⟨Z309,Z6886,Z309,Z309⟩,(R u96 Z1549 96),(R u113 Z2518 113),Z3881⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R Z7356 u34 34) u98 98),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,(R Z1867 u98 98),(R (R Z2971 u50 50) u57 57),Z4227⟩,⟨⟨Z969,(R (R Z7712 u25 25) u89 89),Z969,Z969⟩,Z2110,Z3256,Z4481⟩,⟨(R u96 Z1235 96),Z2326,Z3647,Z4715⟩⟩⟩,⟨⟨⟨⟨Z158,Z5061,Z158,Z158⟩,(R Z1381 u25 25),(R u48 Z2351 48),Z3708⟩,⟨⟨Z392,(R (R Z6999 u34 34) u98 98),Z392,Z392⟩,(R u96 Z1607 96),Z2664,Z4041⟩,⟨⟨Z705,Z7454,Z705,Z705⟩,(R Z1974 u118 118),Z3048,Z4315⟩,⟨⟨Z1024,(R (R Z7756 u34 34) u98 98),Z1024,Z1024⟩,Z2203,Z3357,Z4575⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5400,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u32 Z1420 32),(R u48 Z2406 48),Z3793⟩,⟨⟨Z518,(R (R Z7126 u25 25) u89 89),Z518,Z518⟩,(R u113 (R u65 Z1704 65) 113),(R u54 (R (R Z2759 u50 50) u53 53) 54),Z4111⟩,⟨⟨(R Z772 u80 80),(R (R Z7580 u25 25) u89 89),(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z2024 u119 119),(R Z3104 u128 128),Z4369⟩,⟨Z1095,Z2232,Z3460,Z4632⟩⟩,⟨⟨⟨Z289,(R (R Z6831 u25 25) u89 89),Z289,Z289⟩,Z1502,(R u112 Z2473 112),Z3852⟩,⟨⟨(R Z563 u67 67),(R (R Z7322 u34 34) u98 98),(R Z563 u67 67),(R Z563 u67 67)⟩,Z1828,(R (R Z2892 u118 118) u128 128),Z4197⟩,⟨⟨Z926,(R (R (R (R Z7696 u25 25) u34 34) u89 89) u98 98),Z926,Z926⟩,(R u112 Z2064 112),Z3158,Z4417⟩,⟨(R u85 Z1188 85),(R u112 Z2275 112),Z3564,Z4687⟩⟩,⟨⟨⟨(R Z322 u3 3),Z6894,(R Z322 u3 3),(R Z322 u3 3)⟩,(R u96 Z1560 96),(R u113 Z2557 113),Z3981⟩,⟨⟨Z628,(R (R Z7412 u25 25) u89 89),Z628,Z628⟩,Z1871,Z2997,Z4237⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z7720 u25 25) u89 89),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z2128,(R (R Z3262 u119 119) u128 128),Z4497⟩,⟨(R u96 Z1242 96),Z2331,Z3653,Z4725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4909,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u10 Z1327 10),Z2336,Z3663⟩,⟨⟨Z346,Z6939,Z346,Z346⟩,(R u32 Z1578 32),(R u113 Z2615 113),Z3995⟩,⟨⟨Z656,(R (R Z7437 u25 25) u89 89),Z656,Z656⟩,Z1899,Z3018,Z4247⟩,⟨⟨Z993,(R (R Z7735 u34 34) u98 98),Z993,Z993⟩,Z2135,Z3321,Z4511⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5147,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1403,(R u112 Z2376 112),Z3758⟩,⟨⟨(R Z405 u80 80),(R (R Z7071 u25 25) u89 89),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1644 96),Z2676,Z4069⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R (R (R Z7512 u25 25) u34 34) u89 89) u98 98),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1990,Z3054,Z4337⟩,⟨⟨Z1036,(R (R Z7768 u34 34) u98 98),Z1036,Z1036⟩,Z2211,Z3384,Z4589⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5746,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1446 96),(R u112 Z2429 112),Z3811⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7134 u34 34) u98 98),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R (R Z1789 u3 3) u51 51),(R u55 (R (R Z2808 u51 51) u53 53) 55),Z4137⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7587 u25 25) u89 89),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2029 u119 119),Z3121,Z4391⟩,⟨(R u85 Z1126 85),Z2239,Z3495,Z4645⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6838 u25 25) u89 89),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1515 u89 89),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3861⟩,⟨⟨Z600,(R (R Z7346 u25 25) u89 89),Z600,Z600⟩,Z1851,(R u113 Z2933 113),Z4207⟩,⟨⟨(R Z933 u81 81),(R (R Z7703 u25 25) u89 89),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u112 Z2073 112),(R Z3207 u128 128),Z4452⟩,⟨(R u32 Z1212 32),(R u112 Z2286 112),Z3615,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4984,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1354 u74 74) u89 89),Z2340,Z3680⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6984 u25 25) u89 89),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1600 96),Z2628,Z4017⟩,⟨⟨(R Z665 u69 69),(R (R Z7443 u25 25) u89 89),(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1923 u69 69) u117 117),Z3028,Z4281⟩,⟨⟨Z1016,(R (R Z7741 u34 34) u98 98),Z1016,Z1016⟩,Z2165,Z3326,Z4537⟩⟩,⟨⟨⟨Z182,Z5241,Z182,Z182⟩,(R Z1408 u89 89),(R u112 Z2386 112),Z3764⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z7096 u25 25) u89 89),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,(R u96 Z1652 96),Z2680,Z4087⟩,⟨⟨Z761,(R (R Z7521 u25 25) u89 89),Z761,Z761⟩,Z2004,Z3087,Z4352⟩,⟨Z1040,Z2223,Z3412,Z4607⟩⟩,⟨⟨⟨Z261,(R (R Z6720 u25 25) u89 89),Z261,Z261⟩,(R u96 Z1456 96),(R u112 Z2433 112),Z3820⟩,⟨⟨Z545,Z7152,Z545,Z545⟩,Z1808,Z2840,Z4163⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R Z7596 u34 34) u98 98),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,(R u48 Z2041 48),Z3141,Z4404⟩,⟨Z1148,(R u48 Z2247 48),Z3501,Z4657⟩⟩,⟨⟨⟨Z303,(R (R Z6845 u34 34) u98 98),Z303,Z303⟩,(R u96 Z1546 96),(R u113 Z2509 113),Z3869⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R Z7352 u25 25) u89 89),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1864,Z2959,Z4219⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z7709 u25 25) u89 89),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R (R Z2107 u9 9) u57 57),(R u55 Z3222 55),Z4461⟩,⟨(R u32 Z1221 32),Z2313,Z3642,Z4709⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4999,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1358 u74 74) u89 89),Z2345,Z3703⟩,⟨⟨Z380,(R (R Z6991 u25 25) u89 89),Z380,Z380⟩,(R u96 Z1604 96),Z2648,Z4031⟩,⟨⟨(R Z670 u69 69),(R (R Z7451 u34 34) u98 98),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1959,Z3043,Z4299⟩,⟨⟨Z1021,(R (R Z7751 u34 34) u98 98),Z1021,Z1021⟩,(R (R Z2187 u74 74) u98 98),Z3339,Z4551⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5375,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1413,Z2401,Z3771⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R Z7121 u25 25) u89 89),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,(R u49 (R u1 Z1678 1) 49),(R u54 Z2754 54),Z4103⟩,⟨⟨Z767,(R (R Z7529 u34 34) u98 98),Z767,Z767⟩,Z2016,(R Z3100 u128 128),Z4363⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z2229,Z3428,Z4624⟩⟩,⟨⟨⟨Z284,(R (R Z6808 u34 34) u98 98),Z284,Z284⟩,Z1466,(R u112 Z2437 112),Z3824⟩,⟨⟨(R Z559 u67 67),(R (R Z7309 u25 25) u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,(R Z1815 u67 67),(R (R (R Z2887 u118 118) u119 119) u128 128),Z4173⟩,⟨⟨Z922,(R (R (R (R Z7691 u25 25) u34 34) u89 89) u98 98),Z922,Z922⟩,(R u48 Z2050 48),(R Z3155 u117 117),Z4411⟩,⟨Z1180,(R u112 Z2269 112),Z3508,Z4679⟩⟩,⟨⟨⟨Z310,(R (R Z6890 u25 25) u89 89),Z310,Z310⟩,(R u96 Z1556 96),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3973⟩,⟨⟨Z618,(R (R Z7359 u34 34) u98 98),Z618,Z618⟩,(R Z1868 u98 98),Z2993,Z4229⟩,⟨⟨Z980,(R (R Z7715 u25 25) u89 89),Z980,Z980⟩,Z2121,(R (R Z3258 u119 119) u128 128),Z4483⟩,⟨(R u96 Z1236 96),Z2327,Z3649,Z4717⟩⟩⟩,⟨⟨⟨⟨Z160,Z5067,Z160,Z160⟩,(R Z1382 u25 25),(R u48 Z2359 48),Z3712⟩,⟨⟨(R Z400 u80 80),(R (R Z7000 u34 34) u98 98),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1608 96),Z2668,Z4043⟩,⟨⟨Z706,Z7460,Z706,Z706⟩,(R (R Z1975 u98 98) u118 118),Z3049,Z4317⟩,⟨⟨Z1025,(R (R Z7757 u34 34) u98 98),Z1025,Z1025⟩,Z2204,Z3372,Z4577⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5436,(R Z192 u67 67),(R Z192 u67 67)⟩,(R u32 Z1432 32),(R u48 Z2407 48),Z3794⟩,⟨⟨Z519,(R (R Z7127 u25 25) u89 89),Z519,Z519⟩,(R u113 (R u65 Z1705 65) 113),(R u55 Z2795 55),Z4115⟩,⟨⟨(R Z773 u80 80),(R (R Z7581 u25 25) u89 89),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2025,Z3105,Z4373⟩,⟨(R u54 Z1114 54),Z2235,Z3488,Z4633⟩⟩,⟨⟨⟨Z290,(R (R Z6832 u25 25) u89 89),Z290,Z290⟩,(R u85 Z1506 85),(R u112 Z2474 112),Z3854⟩,⟨⟨(R Z564 u67 67),Z7326,(R Z564 u67 67),(R Z564 u67 67)⟩,(R Z1839 u34 34),(R u113 Z2921 113),Z4199⟩,⟨⟨Z928,(R (R Z7697 u25 25) u89 89),Z928,Z928⟩,(R u112 Z2065 112),(R u54 Z3163 54),Z4419⟩,⟨Z1191,(R u112 Z2279 112),Z3572,Z4691⟩⟩,⟨⟨⟨(R Z323 u3 3),(R (R Z6921 u25 25) u89 89),(R Z323 u3 3),(R Z323 u3 3)⟩,Z1572,(R (R Z2574 u98 98) u118 118),Z3983⟩,⟨⟨Z632,(R (R Z7413 u34 34) u98 98),Z632,Z632⟩,Z1886,Z2999,Z4239⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z7721 u25 25) u89 89),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z2130,Z3317,Z4501⟩,⟨(R u96 Z1244 96),Z2332,Z3654,Z4727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4915,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,(R Z1329 u25 25),Z2337,Z3665⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6960 u25 25) u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u32 Z1579 32),(R u113 Z2616 113),Z3997⟩,⟨⟨Z657,(R (R Z7438 u25 25) u89 89),Z657,Z657⟩,(R Z1919 u69 69),(R (R Z3020 u51 51) u57 57),Z4251⟩,⟨⟨Z999,(R (R Z7738 u34 34) u98 98),Z999,Z999⟩,Z2136,Z3322,Z4521⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5186,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1404,(R u112 Z2377 112),Z3759⟩,⟨⟨(R u65 Z443 65),(R (R Z7072 u34 34) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1645 96),Z2677,Z4071⟩,⟨⟨Z724,(R (R Z7513 u25 25) u89 89),Z724,Z724⟩,(R u55 Z1993 55),(R Z3077 u64 64),Z4339⟩,⟨⟨Z1037,Z7769,Z1037,Z1037⟩,Z2212,Z3385,Z4599⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5770,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1450 96),(R u112 Z2430 112),Z3813⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7135 u34 34) u98 98),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R Z1791 u3 3) u51 51),(R u55 (R (R Z2809 u51 51) u53 53) 55),Z4149⟩,⟨⟨Z883,(R (R Z7590 u34 34) u98 98),Z883,Z883⟩,Z2030,(R (R Z3130 u53 53) u57 57),Z4397⟩,⟨(R u85 Z1127 85),Z2240,Z3496,Z4647⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z6839 u34 34) u98 98),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1519,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z3866⟩,⟨⟨Z601,(R (R Z7347 u25 25) u89 89),Z601,Z601⟩,Z1852,(R u113 Z2936 113),Z4211⟩,⟨⟨(R Z934 u81 81),(R (R Z7704 u25 25) u89 89),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u112 Z2074 112),(R (R Z3208 u118 118) u128 128),Z4453⟩,⟨(R u32 Z1215 32),(R u112 Z2287 112),Z3616,Z4704⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z4985,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,(R Z1355 u89 89),Z2341,Z3697⟩,⟨⟨Z353,(R (R Z6986 u25 25) u89 89),Z353,Z353⟩,(R u96 Z1601 96),Z2645,Z4019⟩,⟨⟨(R Z666 u69 69),(R (R Z7444 u34 34) u98 98),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1924,Z3030,Z4283⟩,⟨⟨Z1017,(R (R Z7746 u34 34) u98 98),Z1017,Z1017⟩,Z2168,Z3327,Z4539⟩⟩,⟨⟨⟨Z183,Z5245,Z183,Z183⟩,(R Z1409 u89 89),(R u112 Z2387 112),Z3765⟩,⟨⟨(R u10 Z471 10),(R (R (R (R Z7118 u25 25) u34 34) u89 89) u98 98),(R u10 Z471 10),(R u10 Z471 10)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u54 Z2748 54),Z4095⟩,⟨⟨Z763,(R (R Z7522 u34 34) u98 98),Z763,Z763⟩,Z2007,Z3088,Z4353⟩,⟨Z1041,Z2224,Z3417,Z4613⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R Z6737 u25 25) u89 89),(R Z268 u2 2),(R Z268 u2 2)⟩,(R u96 Z1457 96),(R u112 Z2434 112),Z3821⟩,⟨⟨Z548,Z7294,Z548,Z548⟩,Z1812,(R u55 (R u54 Z2841 54) 55),Z4164⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R (R (R (R Z7688 u25 25) u34 34) u89 89) u98 98),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,(R u48 Z2044 48),Z3147,Z4405⟩,⟨(R u55 Z1167 55),(R u48 Z2248 48),Z3503,Z4663⟩⟩,⟨⟨⟨Z304,(R (R Z6846 u34 34) u98 98),Z304,Z304⟩,(R u96 Z1547 96),(R u113 Z2512 113),Z3875⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z7353 u34 34) u98 98),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,(R Z1865 u98 98),Z2962,Z4221⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z7710 u25 25) u89 89),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R (R Z2108 u9 9) u57 57),(R u55 Z3225 55),Z4475⟩,⟨(R u96 Z1229 96),Z2314,Z3644,Z4711⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z5001,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,Z1360,Z2346,Z3704⟩,⟨⟨Z382,(R (R Z6992 u34 34) u98 98),Z382,Z382⟩,(R u96 Z1605 96),(R (R Z2649 u50 50) u51 51),Z4033⟩,⟨⟨Z671,(R (R Z7452 u34 34) u98 98),Z671,Z671⟩,(R (R Z1971 u98 98) u118 118),Z3046,Z4303⟩,⟨⟨Z1022,(R (R Z7752 u34 34) u98 98),Z1022,Z1022⟩,(R (R Z2188 u74 74) u98 98),Z3341,Z4559⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5378,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u32 Z1414 32),(R u48 Z2402 48),Z3773⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R (R Z7122 u25 25) u89 89),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,(R u49 (R u1 Z1679 1) 49),(R u54 (R (R Z2755 u50 50) u53 53) 54),Z4105⟩,⟨⟨Z768,(R (R (R (R Z7578 u25 25) u34 34) u89 89) u98 98),Z768,Z768⟩,Z2018,(R Z3101 u128 128),Z4365⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z2230,Z3430,Z4627⟩⟩,⟨⟨⟨Z285,(R (R (R (R Z6829 u25 25) u34 34) u89 89) u98 98),Z285,Z285⟩,(R u85 Z1500 85),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3830⟩,⟨⟨(R Z560 u67 67),(R (R Z7310 u34 34) u98 98),(R Z560 u67 67),(R Z560 u67 67)⟩,(R Z1817 u67 67),(R (R (R Z2888 u118 118) u119 119) u128 128),Z4181⟩,⟨⟨Z924,(R (R (R (R Z7694 u25 25) u34 34) u89 89) u98 98),Z924,Z924⟩,(R u112 Z2058 112),(R Z3156 u117 117),Z4413⟩,⟨(R u85 Z1185 85),(R u112 Z2273 112),Z3512,Z4681⟩⟩,⟨⟨⟨Z320,(R (R Z6891 u34 34) u98 98),Z320,Z320⟩,(R u96 Z1558 96),(R u113 Z2550 113),Z3975⟩,⟨⟨Z621,(R (R Z7360 u34 34) u98 98),Z621,Z621⟩,Z1869,Z2994,Z4231⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z7716 u25 25) u89 89),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,Z2122,(R (R Z3259 u119 119) u128 128),Z4487⟩,⟨(R u96 Z1238 96),Z2329,Z3651,Z4719⟩⟩⟩,⟨⟨⟨⟨Z161,Z5072,Z161,Z161⟩,Z1394,(R u48 Z2361 48),Z3716⟩,⟨⟨(R Z401 u80 80),(R (R Z7057 u25 25) u89 89),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1624,Z2670,Z4047⟩,⟨⟨Z707,Z7477,Z707,Z707⟩,(R (R Z1976 u98 98) u118 118),Z3050,Z4321⟩,⟨⟨Z1027,(R (R Z7758 u34 34) u98 98),Z1027,Z1027⟩,Z2205,Z3375,Z4579⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5592,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1440 96),(R u48 Z2408 48),Z3795⟩,⟨⟨Z522,(R (R Z7128 u34 34) u98 98),Z522,Z522⟩,Z1765,(R u55 Z2796 55),Z4119⟩,⟨⟨(R Z774 u80 80),(R (R Z7582 u25 25) u89 89),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z2026 u119 119),Z3108,Z4375⟩,⟨(R Z1116 u21 21),Z2236,Z3489,Z4635⟩⟩,⟨⟨⟨Z292,(R (R Z6833 u25 25) u89 89),Z292,Z292⟩,(R u85 Z1507 85),(R u112 Z2477 112),Z3855⟩,⟨⟨Z565,(R (R (R (R Z7343 u25 25) u34 34) u89 89) u98 98),Z565,Z565⟩,(R Z1840 u34 34),(R u113 Z2924 113),Z4201⟩,⟨⟨(R Z930 u81 81),(R (R Z7698 u25 25) u89 89),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u112 Z2067 112),(R u54 Z3166 54),Z4421⟩,⟨(R Z1199 u119 119),(R u112 Z2280 112),Z3577,Z4693⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z6922 u34 34) u98 98),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u32 Z1573 32),(R u113 Z2603 113),Z3985⟩,⟨⟨Z634,(R (R (R (R Z7434 u25 25) u34 34) u89 89) u98 98),Z634,Z634⟩,(R Z1894 u53 53),Z3005,Z4241⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z7722 u25 25) u89 89),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,Z2131,Z3318,Z4503⟩,⟨(R u96 Z1245 96),Z2333,Z3656,Z4729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4924,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1348,Z2338,Z3668⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R (R Z6982 u25 25) u34 34) u89 89) u98 98),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u32 Z1582 32),(R u113 Z2617 113),Z4001⟩,⟨⟨Z660,(R (R Z7441 u25 25) u89 89),Z660,Z660⟩,(R (R Z1920 u69 69) u117 117),(R (R Z3023 u51 51) u57 57),Z4259⟩,⟨⟨Z1005,(R (R Z7739 u34 34) u98 98),Z1005,Z1005⟩,(R u10 Z2146 10),Z3323,Z4523⟩⟩,⟨⟨⟨Z178,Z5235,Z178,Z178⟩,Z1406,(R u112 Z2378 112),Z3760⟩,⟨⟨(R u65 Z447 65),Z7075,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1648 96),Z2678,Z4072⟩,⟨⟨Z735,(R (R Z7514 u25 25) u89 89),Z735,Z735⟩,(R u55 Z1996 55),Z3080,Z4349⟩,⟨⟨Z1038,Z7775,Z1038,Z1038⟩,Z2217,Z3388,Z4604⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5771,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1451 96),(R u112 Z2431 112),Z3816⟩,⟨⟨Z539,(R (R Z7136 u34 34) u98 98),Z539,Z539⟩,Z1796,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z4151⟩,⟨⟨Z894,(R (R Z7591 u34 34) u98 98),Z894,Z894⟩,(R u48 Z2035 48),(R (R Z3131 u53 53) u57 57),Z4399⟩,⟨(R u85 Z1129 85),Z2241,Z3498,Z4651⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z6841 u34 34) u98 98),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1532 32),(R u113 Z2506 113),Z3867⟩,⟨⟨Z611,(R (R Z7350 u25 25) u89 89),Z611,Z611⟩,Z1853,Z2946,Z4213⟩,⟨⟨Z936,(R (R Z7705 u25 25) u89 89),Z936,Z936⟩,(R u112 Z2076 112),(R (R Z3210 u118 118) u128 128),Z4457⟩,⟨(R u32 Z1216 32),Z2295,Z3617,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4988,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1356 u74 74) u89 89),Z2342,Z3699⟩,⟨⟨Z354,(R (R Z6989 u25 25) u89 89),Z354,Z354⟩,(R u96 Z1602 96),Z2646,Z4025⟩,⟨⟨(R Z668 u69 69),(R (R Z7447 u34 34) u98 98),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u54 Z1934 54),Z3035,Z4296⟩,⟨⟨Z1018,(R (R Z7747 u34 34) u98 98),Z1018,Z1018⟩,(R (R Z2184 u74 74) u98 98),Z3328,Z4543⟩⟩,⟨⟨⟨Z184,Z5267,Z184,Z184⟩,(R Z1410 u89 89),(R u112 Z2388 112),Z3767⟩,⟨⟨(R u10 Z472 10),(R (R Z7119 u25 25) u89 89),(R u10 Z472 10),(R u10 Z472 10)⟩,Z1659,(R u54 Z2749 54),Z4096⟩,⟨⟨Z764,(R (R Z7524 u34 34) u98 98),Z764,Z764⟩,Z2010,Z3092,Z4355⟩,⟨(R u85 Z1070 85),Z2226,Z3418,Z4615⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z6769 u34 34) u98 98),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1458 96),(R u112 Z2435 112),Z3822⟩,⟨⟨Z554,(R (R Z7296 u25 25) u89 89),Z554,Z554⟩,(R Z1813 u67 67),(R u55 (R u54 Z2843 54) 55),Z4167⟩,⟨⟨Z920,(R (R (R (R Z7689 u25 25) u34 34) u89 89) u98 98),Z920,Z920⟩,(R u48 Z2045 48),(R Z3152 u117 117),Z4407⟩,⟨(R u85 Z1175 85),(R u48 Z2253 48),Z3505,Z4671⟩⟩,⟨⟨⟨Z308,(R (R Z6847 u34 34) u98 98),Z308,Z308⟩,(R u96 Z1548 96),(R u113 Z2513 113),Z3880⟩,⟨⟨(R Z616 u80 80),(R (R Z7355 u34 34) u98 98),(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1866 u98 98),Z2965,Z4223⟩,⟨⟨Z967,(R (R Z7711 u25 25) u89 89),Z967,Z967⟩,(R (R Z2109 u9 9) u57 57),(R Z3234 u64 64),Z4479⟩,⟨(R u96 Z1232 96),Z2315,Z3645,Z4713⟩⟩⟩,⟨⟨⟨⟨Z141,Z5054,Z141,Z141⟩,Z1380,Z2347,Z3706⟩,⟨⟨Z386,(R (R Z6994 u34 34) u98 98),Z386,Z386⟩,(R u96 Z1606 96),(R (R Z2651 u50 50) u51 51),Z4037⟩,⟨⟨(R u10 Z676 10),Z7453,(R u10 Z676 10),(R u10 Z676 10)⟩,(R (R Z1973 u98 98) u118 118),Z3047,Z4311⟩,⟨⟨Z1023,(R (R Z7753 u34 34) u98 98),Z1023,Z1023⟩,Z2189,Z3351,Z4573⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5399,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1418 32),(R u48 Z2405 48),Z3774⟩,⟨⟨Z512,(R (R Z7125 u25 25) u89 89),Z512,Z512⟩,(R u113 (R u65 Z1701 65) 113),(R u54 (R (R Z2757 u50 50) u53 53) 54),Z4109⟩,⟨⟨(R Z771 u80 80),(R (R Z7579 u25 25) u89 89),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2021,(R Z3103 u128 128),Z4367⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z2231,Z3445,Z4631⟩⟩,⟨⟨⟨Z287,(R (R Z6830 u25 25) u89 89),Z287,Z287⟩,(R u85 Z1501 85),(R u112 Z2472 112),Z3847⟩,⟨⟨(R Z562 u67 67),(R (R Z7321 u25 25) u89 89),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1818,(R (R (R Z2890 u118 118) u119 119) u128 128),Z4187⟩,⟨⟨Z925,(R (R (R (R Z7695 u25 25) u34 34) u89 89) u98 98),Z925,Z925⟩,(R u112 Z2061 112),(R Z3157 u117 117),Z4415⟩,⟨(R u85 Z1186 85),(R u112 Z2274 112),Z3528,Z4683⟩⟩,⟨⟨⟨(R Z321 u3 3),Z6893,(R Z321 u3 3),(R Z321 u3 3)⟩,(R u96 Z1559 96),(R u113 Z2552 113),Z3977⟩,⟨⟨Z622,(R (R Z7361 u34 34) u98 98),Z622,Z622⟩,(R Z1870 u98 98),Z2996,Z4235⟩,⟨⟨(R Z984 u81 81),(R (R Z7717 u25 25) u89 89),(R Z984 u81 81),(R Z984 u81 81)⟩,Z2125,(R (R Z3261 u119 119) u128 128),Z4492⟩,⟨(R u96 Z1241 96),Z2330,Z3652,Z4723⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5120,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1395,(R u48 Z2364 48),Z3719⟩,⟨⟨(R Z403 u80 80),(R (R Z7058 u34 34) u98 98),(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2674,Z4065⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z7478,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z1977,Z3051,Z4333⟩,⟨⟨Z1029,(R (R Z7766 u34 34) u98 98),Z1029,Z1029⟩,Z2209,Z3380,Z4583⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5601,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u96 Z1444 96),(R u48 Z2411 48),Z3800⟩,⟨⟨Z531,(R (R Z7130 u34 34) u98 98),Z531,Z531⟩,Z1770,(R u55 Z2797 55),Z4123⟩,⟨⟨(R Z775 u80 80),(R (R Z7585 u25 25) u89 89),(R Z775 u80 80),(R Z775 u80 80)⟩,(R Z2027 u119 119),Z3109,Z4383⟩,⟨(R u85 Z1122 85),Z2237,Z3491,Z4641⟩⟩,⟨⟨⟨Z293,(R (R Z6836 u25 25) u89 89),Z293,Z293⟩,Z1508,(R u112 Z2478 112),Z3856⟩,⟨⟨(R u10 Z567 10),(R (R Z7344 u25 25) u89 89),(R u10 Z567 10),(R u10 Z567 10)⟩,(R Z1841 u34 34),(R u113 Z2927 113),Z4203⟩,⟨⟨(R Z931 u81 81),(R (R Z7699 u25 25) u89 89),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u112 Z2070 112),Z3191,Z4444⟩,⟨(R u32 Z1209 32),(R u112 Z2281 112),Z3613,Z4695⟩⟩,⟨⟨⟨Z335,(R (R Z6935 u25 25) u89 89),Z335,Z335⟩,(R u32 Z1575 32),(R u113 Z2604 113),Z3989⟩,⟨⟨(R Z644 u9 9),(R (R Z7435 u25 25) u89 89),(R Z644 u9 9),(R Z644 u9 9)⟩,(R Z1896 u53 53),Z3006,Z4243⟩,⟨⟨Z989,(R (R Z7732 u25 25) u89 89),Z989,Z989⟩,Z2133,Z3319,Z4505⟩,⟨(R u96 Z1247 96),Z2334,Z3660,Z4731⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18742 ok18742)
