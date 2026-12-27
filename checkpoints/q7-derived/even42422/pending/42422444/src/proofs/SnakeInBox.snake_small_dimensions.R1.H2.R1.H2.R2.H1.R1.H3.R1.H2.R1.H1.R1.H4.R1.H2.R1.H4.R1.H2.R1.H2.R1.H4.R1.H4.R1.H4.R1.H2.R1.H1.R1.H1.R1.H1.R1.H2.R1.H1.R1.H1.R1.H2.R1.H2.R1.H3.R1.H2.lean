import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s37791 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3408193) (lf 9224471006431507546150) (lf 2113546)) (node (lf 1035923583082487942) (lf 7600896313666168111132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12101532535098593320968) (lf 9372062994310682837068) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7315742795) (lf 6125057697579801018376) (lf 7315742795) (lf 7315742795))) (node (node (lf 17043571204107) (lf 3211639) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879702671) (lf 8855274911780210950174) (lf 11879702671) (lf 11879702671)) (node (lf 113813078204559) (lf 1098966828892192776) (lf 113813078204559) (lf 113813078204559)) (node (lf 1684412239320891446) (lf 9076545758776975998988) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 87421443301523) (lf 7600842263873569800208) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 9372080988917983051816) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 1157562553255018518) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366109) (lf 9002920913168100835342) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730843) (lf 7379517368183718068248) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341855) (lf 7896107283534492270646) (lf 8523341855) (lf 8523341855)) (node (lf 14967070927) (lf 1044946175029739594) (lf 14967070927) (lf 14967070927)) (node (lf 3440913) (lf 8560181047596826542106) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926016521) (lf 3195211) (lf 134153707094086) (lf 40134926016521)) (node (lf 101716168335525) (lf 9371900838335818137628) (lf 101716168335525) (lf 101716168335525)) (node (lf 43435877294091) (lf 9298140914424935563348) (lf 43435877294091) (lf 43435877294091)) (node (lf 138554573168844) (lf 8707773004689676255240) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 113809185431687) (lf 3391869) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702701) (lf 8043744273325080887326) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 1157552656979132428) (lf 14027448525) (lf 14027448525)) (node (lf 135805189939383) (lf 9003074034455920082956) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026205551422750854) (lf 7896134284241535614992) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639145) (lf 9372080991117006307372) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 1098966830100152346) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634616894) (lf 8707556839604143472662) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798350) (lf 8855401009271242670104) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 9371909859828724056118) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729121) (lf 1157560359734657128) (lf 729121) (lf 729121)) (node (lf 3424537) (lf 129752707727386) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812294115631238) (lf 3490139) (lf 9224480033421971603530) (lf 900812294115631238)) (node (lf 8560118009301034123400) (lf 8043537107742221467678) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14631420107) (lf 9298276025712291807322) (lf 14631420107) (lf 14631420107)) (node (lf 9445818463007429755056) (lf 6051171644292049518604) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 44531361898509) (lf 6715299469142098378768) (lf 44531361898509) (lf 44531361898509)) (node (lf 499765) (lf 7600869298665473605672) (lf 499765) (lf 499765)) (node (lf 729173) (lf 1044923633766301710) (lf 729173) (lf 729173)) (node (lf 136905775554745) (lf 9002686725987477143566) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 50029859676187) (lf 6641530511643681980440) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845873339) (lf 9298086850338686091310) (lf 16845873339) (lf 16845873339)) (node (lf 1126021967399051466) (lf 1098968479837356068) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105593) (lf 9224119716864478986262) (lf 2105593) (lf 2105593))) (node (node (lf 270361) (lf 7895918118056491204636) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 9298086856935755857978) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 17249026170) (lf 1712289) (lf 1712289)) (node (lf 3178789) (lf 9224119724561060380708) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992677) (lf 7896017198347805163550) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323533) (lf 725157614459142152) (lf 130306155323533) (lf 130306155323533)) (node (lf 134706483601589) (lf 8559982881516640485388) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5704491033) (lf 6862900443329807499280) (lf 5704491033) (lf 5704491033)) (node (lf 7986421815) (lf 7896107275837910876200) (lf 7986421815) (lf 7986421815)) (node (lf 65427317907479) (lf 747686058896179222) (lf 65427317907479) (lf 65427317907479)) (node (lf 67627146502203) (lf 9076536752677232869390) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 120407194820755) (lf 8855148807692109463576) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107357) (lf 7822257255745224917044) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 1107976778603741222) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 134150485868566) (lf 3482023) (lf 3482023))) (node (node (lf 12081004709) (lf 6862972507520915324956) (lf 12081004709) (lf 12081004709)) (node (lf 113812943986823) (lf 9371864833728054919240) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 7453124191697502322696) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506477) (lf 137449960325156) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 10134560903) (lf 3522881) (lf 111063962566726) (lf 10134560903)) (node (lf 26940786663461) (lf 8855274910680699322396) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 9150548944137946316878) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712141) (lf 9076536749378697986056) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 43432789811215) (lf 3375481) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015105872015) (lf 7600959365160463040542) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 1157562552315494408) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775538359) (lf 8707754992490189996044) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171548823) (lf 9297942718657935556624) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107986675685179542) (lf 8043618180232095678508) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973385241) (lf 1157516374034399258) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 129751902421006) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 8855256894083166552088) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 7896125297933001785398) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 1098989370558283850) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 9076689881661633511450) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188989886728896521) (lf 3391821) (lf 9224471024023693590598) (lf 1188989886728896521)) (node (lf 128105521160359) (lf 9150566931048665137180) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033081278475) (lf 9372081013107238862932) (lf 50033081278475) (lf 50033081278475)) (node (lf 138554371571884) (lf 9224281838754483224584) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 96217938911367) (lf 3506557) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879686313) (lf 9371909846634584522782) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 1098966829160628236) (lf 14027432137) (lf 14027432137)) (node (lf 9150697582724241866934) (lf 135249326424076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715094462601) (lf 9371900831738748370960) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 7600878309163263246382) (lf 12416622745) (lf 12416622745)) (node (lf 6376087627) (lf 1157562553523453978) (lf 6376087627) (lf 6376087627)) (node (lf 140204578889919) (lf 6125057705276382412822) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 105014032031887) (lf 9372026936926361485336) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 9150666024534118629430) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 17248911468) (lf 1827033) (lf 1827033)) (node (lf 3244315) (lf 135250265948186) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1812045835) (lf 3440993) (lf 134155988795496) (lf 1812045835)) (node (lf 12483674284) (lf 6641611579735509680158) (lf 12483674284) (lf 12483674284)) (node (lf 100344827939109294114947084) (lf 9372063014101892137072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 137455464251635) (lf 78074720927756) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 82209907429036952849072140) (lf 9371630615761105649680) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074917) (lf 7600878305864728363048) (lf 4094074917) (lf 4094074917)) (node (lf 16443449557) (lf 9529729038) (lf 16443449557) (lf 16443449557)) (node (lf 9445854497302006923448) (lf 6125012664882062114830) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50029859659787) (lf 7895909108658213191704) (lf 50029859659787) (lf 50029859659787)) (node (lf 1126004373065261210) (lf 9371909855430677545006) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1126021967331803290) (lf 1125990077601628196) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195139) (lf 108861718052886) (lf 3195139) (lf 3195139))) (node (node (lf 1319065) (lf 9297870667660967264284) (lf 1319065) (lf 1319065)) (node (lf 1671368) (lf 9298122885732774887482) (lf 1671368) (lf 1671368)) (node (lf 1982694) (lf 1126035157578367094) (lf 1982694) (lf 1982694)) (node (lf 3326245) (lf 9002902910864219226148) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9887797121271134789642) (lf 3285391) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 15906349229) (lf 7600878300367170224158) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898132620) (lf 725164211529007112) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664330421) (lf 9076491715581447454732) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 151738242007064) (lf 8043492064049366286352) (lf 151738242007064) (lf 151738242007064)) (node (lf 3691307031) (lf 7896134297435675148328) (lf 3691307031) (lf 3691307031)) (node (lf 119311441649815) (lf 909815645481811990) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204713140467) (lf 9076545759876487626766) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 981871590655615122) (lf 6715371531134182948888) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980091061) (lf 8043708256622689763380) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 909835987185123398) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 7305649328194964455450) (lf 3178761) (lf 3178761))) (node (node (lf 161631296618535) (lf 6862999529118679597084) (lf 161631296618535) (lf 161631296618535)) (node (lf 127008023109831) (lf 9298140907827865796680) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 7453160220494521352200) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195187) (lf 9076689888258703278118) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 11208351879) (lf 3260743) (lf 127556637229126) (lf 11208351879)) (node (lf 26940786663433) (lf 7896107269240841109532) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638077641) (lf 9298140911126400680014) (lf 15638077641) (lf 15638077641)) (node (lf 62129722466349) (lf 91268592222216) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863536651) (lf 3473785) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288719377) (lf 8043699237328807100446) (lf 3288719377) (lf 3288719377)) (node (lf 999912930287337614) (lf 725164211797442572) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905775440087) (lf 8560199054298754662412) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 118208171532435) (lf 7896026197850478526480) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 7896134299634698403884) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 1044919782924886042) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245789) (lf 134149948997646) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 34636696870927) (lf 8043618169236979400728) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 9150512902146787754038) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 1126010968322555978) (lf 17114587295) (lf 17114587295)) (node (lf 3326229) (lf 111061009776666) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110510650499207) (lf 3162451) (lf 9224416983027188301898) (lf 110510650499207)) (node (lf 101716168319113) (lf 9298275991627431346204) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175256455500821782538) (lf 9150666042126304673878) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13577380161132188794928) (lf 129751499767816) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 783713206245908614) (lf 3408255) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16174686377) (lf 9371927861033094037534) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 1157562552583929868) (lf 14027399313) (lf 14027399313)) (node (lf 66528305946681) (lf 9224479999337111142412) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 828750302635278472) (lf 9298140877041540218896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 7600959373956556062766) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 909817295487451172) (lf 8255135771) (lf 8255135771)) (node (lf 1153061708849987774) (lf 90170020102166) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122606218043535) (lf 6346391615862070296604) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548449) (lf 9372080996614564446262) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 1157560360003092588) (lf 1810649) (lf 1810649)) (node (lf 3473693) (lf 9224480007033692536858) (lf 3473693) (lf 3473693)))) (node (node (node (lf 5033385995) (lf 3539297) (lf 134156257230956) (lf 5033385995)) (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 141302814277665) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528305913909) (lf 6124994649384040972300) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697059465) (lf 7822122127965194256400) (lf 114908697059465) (lf 114908697059465)) (node (lf 103366442524836) (lf 9371765736944066543656) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973401671) (lf 1157559254183215118) (lf 5973401671) (lf 5973401671)) (node (lf 69827377979483) (lf 84671925010446) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10404368998033204142090) (lf 6420178589958019465240) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107771) (lf 9150666020136072118318) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 909818394999078950) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 111060741341206) (lf 3260675) (lf 3260675))) (node (node (lf 1315079681447624741) (lf 7379454319987958022172) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 47834058006599) (lf 9298140900131284402234) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 5682227753418909384712) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 9076707901557701165092) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112711552966797) (lf 3457393) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 9150404802561591132190) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104534087) (lf 1157516372826439688) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135041812513849524) (lf 7453223273088327909388) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 30238650343447) (lf 9371657637358869921808) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 9150548923247225389096) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1157554856673509398) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144052860663513306) (lf 8707754993589701623822) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1286173) (lf 9371720692151699734552) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 9298122882434240004148) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 1157554859894734918) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 9002749782979330211866) (lf 3178765) (lf 3178765))) (node (node (lf 96218610196615) (lf 9371756723147742019612) (lf 96218610196615) (lf 96218610196615)) (node (lf 963883583378350214) (lf 9372062992111659581512) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 132506789159081) (lf 9224047651573859532808) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359031) (lf 9002920926362240368678) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 13356032135) (lf 3424585) (lf 129755660517446) (lf 13356032135)) (node (lf 57727649128457) (lf 9371864809538799108124) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638012041) (lf 9372081009808703979598) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091597) (lf 8560181037701221892104) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593105863934074890) (lf 3219847) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7583703085) (lf 9371873817837565493278) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 747686058225090572) (lf 5436448785) (lf 5436448785)) (node (lf 135805995245751) (lf 9076707888363561631756) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7895918115861830975622) (lf 7600959357463881646096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 9371909854331165917228) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 1062938033081122842) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513899808129212) (lf 9224470993237368012814) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52228882882575) (lf 7896134288639582126104) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 8043744286519220420662) (lf 516145) (lf 516145)) (node (lf 761945) (lf 17248878696) (lf 761945) (lf 761945)) (node (lf 3293463) (lf 127553684439066) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110512261177481) (lf 3293523) (lf 135253487173706) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 6715371534432717832222) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416455883) (lf 9372081014206750490710) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153054011597586640) (lf 137448081276936) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 927837191354310790) (lf 5756068777307456864272) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 20535787572) (lf 7895990182247599030312) (lf 20535787572) (lf 20535787572)) (node (lf 22683533396) (lf 738678859104550926) (lf 22683533396) (lf 22683533396)) (node (lf 113643749955258445145505848) (lf 7305586271203111387150) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972878685320454280) (lf 9372080975723843518480) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8254906427) (lf 9371864819434403758126) (lf 8254906427) (lf 8254906427)) (node (lf 121510733373595) (lf 1157552658589745188) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 8560036930209727168534) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843072142) (lf 6862900449926877265948) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105529) (lf 9371846811632964010042) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 17248977012) (lf 1777873) (lf 1777873)) (node (lf 3440927) (lf 8707610890496253411364) (lf 3440927) (lf 3440927)))) (node (node (node (lf 24740957888523) (lf 3260771) (lf 135256305746036) (lf 24740957888523)) (node (lf 90673421238059478307602444) (lf 6715425577628246376478) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629963) (lf 134151224172660) (lf 130306960629963) (lf 130306960629963)) (node (lf 1675407238955171892) (lf 9002686724887965515788) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7674638256168252833928) (lf 6346391609265000529936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134153036538020) (lf 9150422822457658785832) (lf 134153036538020) (lf 134153036538020)) (node (lf 6376054807) (lf 1157562552718147598) (lf 6376054807) (lf 6376054807)) (node (lf 68727731871803) (lf 6125057700878335901710) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 102814874558611) (lf 7526983234382605828120) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107757) (lf 7822239241346715402292) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 11141390374) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 127553416003606) (lf 3326211) (lf 3326211))) (node (node (lf 99517413531813) (lf 7895981168451274506268) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167279687) (lf 9372026955618059157562) (lf 179226167279687) (lf 179226167279687)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841)) (node (lf 3522857) (lf 9076843009546522525732) (lf 3522857) (lf 3522857)))) (node (node (node (lf 918828892453732493) (lf 3178869) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1433647) (lf 7527109338470707314718) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 1157552656710696968) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827109511223) (lf 9076536751577721241612) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252030385236410391) (lf 7895963147455695224848) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 135802102669463) (lf 9298239969427482083368) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270018969750) (lf 1157559254720086038) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1144052310303523002) (lf 9224263827654508593166) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 4093878285) (lf 7822230218754297856024) (lf 4093878285) (lf 4093878285)) (node (lf 4228309023) (lf 9298276004821570879540) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1157559257941311558) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 8707610884998695272474) (lf 3211535) (lf 3211535))) (node (node (lf 127005875364007) (lf 9150404801462079504412) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 9371909871923351961676) (lf 1646665) (lf 1646665)) (node (lf 1080992019110232232) (lf 84671522357256) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3506491) (lf 129753513033766) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1204359) (lf 3440961) (lf 9224480013630762303526) (lf 1204359)) (node (lf 1035927981128999046) (lf 7822257242551085383708) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027399367) (lf 9372081008709192351820) (lf 14027399367) (lf 14027399367)) (node (lf 8255266891) (lf 8560027915313891016712) (lf 8255266891) (lf 8255266891))) (node (node (lf 25839664226315) (lf 3252619) (lf 25839664226315) (lf 25839664226315)) (node (lf 12819226791) (lf 9150422816960100646942) (lf 12819226791) (lf 12819226791)) (node (lf 122609439694991) (lf 1157559253780561928) (lf 122609439694991) (lf 122609439694991)) (node (lf 1684415537855774774) (lf 9224119711366920847372) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 100615582834835) (lf 7895990169053459496976) (lf 100615582834835) (lf 100615582834835)) (node (lf 855785096552431766) (lf 7822230229749414133804) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901719) (lf 738678859909857306) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366077) (lf 9076707889463073259534) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282853224602) (lf 7600878297068635340824) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325111) (lf 8855337975369133785142) (lf 12819325111) (lf 12819325111)) (node (lf 17114587355) (lf 1157552661139882058) (lf 17114587355) (lf 17114587355)) (node (lf 3457297) (lf 8707755000186771390490) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 135253218738246) (lf 40134926082057)) (node (lf 92919941079177) (lf 8043744272225569259548) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979623499) (lf 9371927890719907987540) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554573168812) (lf 111059801817096) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702697) (lf 8855401012569777553438) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 1157554856002420748) (lf 14027448521) (lf 14027448521)) (node (lf 9372063017957968363734) (lf 9076861010750892507148) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1253401) (lf 8855364976076177129488) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 8043591159733843034158) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 1157559254988521498) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577273406) (lf 84672461881366) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 86441664369572614550765582) (lf 9150548914451132366872) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 9150566945342316298294) (lf 1564861) (lf 1564861)) (node (lf 1056849) (lf 1126027460996972648) (lf 1056849) (lf 1056849)) (node (lf 3473689) (lf 9003074042152501477402) (lf 3473689) (lf 3473689)))) (node (node (node (lf 900812294652502150) (lf 3318163) (lf 129757942218856) (lf 900812294652502150)) (node (lf 8560118009301034107016) (lf 6862963501421172195358) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 9372063002007264231514) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 6124958620587021942796) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 7600743184681767469072) (lf 26939175854089) (lf 26939175854089)) (node (lf 434213) (lf 7822230227550390878248) (lf 434213) (lf 434213)) (node (lf 7852499029) (lf 1157552657113350158) (lf 7852499029) (lf 7852499029)) (node (lf 136905775456473) (lf 9076473702282449567758) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50029725442059) (lf 6715317487938654404632) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819325083) (lf 9371873826633658515502) (lf 12819325083) (lf 12819325083)) (node (lf 999920078253801626) (lf 1157559255659610148) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105585) (lf 7453376400973216923670) (lf 2105585) (lf 2105585))) (node (node (lf 270353) (lf 8043492070646436053020) (lf 270353) (lf 270353)) (node (lf 14295867593) (lf 9371873833230728282170) (lf 14295867593) (lf 14295867593)) (node (lf 9445732885817342951584) (lf 1108019659557224564) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195173) (lf 7453376408669798318116) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9887652997286160605194) (lf 3342697) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11611185293) (lf 8043591150937750011934) (lf 11611185293) (lf 11611185293)) (node (lf 15906611405) (lf 1157503178686709768) (lf 15906611405) (lf 15906611405)) (node (lf 139104933028053) (lf 8707556834106585333772) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5704687641) (lf 7379409277394614468624) (lf 5704687641) (lf 5704687641)) (node (lf 31339772698647) (lf 9298059825442386935848) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1157516373765963798) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946306041455445885018) (lf 8560036925811680657422) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 120409073901723) (lf 9297870665461944008728) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 8043618184630142189620) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 1157560355305472038) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 135249997512726) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 7822203199355556839452) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 8855401035659521736776) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551554600) (lf 8559928836122088685576) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359023) (lf 8560181054193896308774) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 11208302727) (lf 3547567) (lf 9002920943954426413126) (lf 11208302727)) (node (lf 31338833174565) (lf 9150422815860589019164) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906183) (lf 9298122896727891165262) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478765) (lf 7305658325498614562824) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 43433863553039) (lf 3408249) (lf 43433863553039) (lf 43433863553039)) (node (lf 855780697969049742) (lf 7896107270340352737310) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 936862535504150670) (lf 725157614727577612) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140204444672231) (lf 108861046964236) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118207768879239) (lf 9371729694952907980816) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 9371846803936382615596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 891801247240732698) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672121417788) (lf 9003074035555431710734) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 17044242358287) (lf 9150404799263056248856) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 9371864823832450269238) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1157559258209747018) (lf 14967038111) (lf 14967038111)) (node (lf 3227925) (lf 9224263834251578359834) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188989886728962057) (lf 3457357) (lf 9224480031222948347974) (lf 1188989886728962057)) (node (lf 128104447402121) (lf 9298140883638609985564) (lf 128104447402121) (lf 128104447402121)) (node (lf 58829174300683) (lf 9150566962934502342742) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974385) (lf 127552476479496) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955783) (lf 3539325) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686289) (lf 8855419026968287068190) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 1157559254048997388) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957162926262) (lf 137448349712396) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 119307280507017) (lf 8855401004873196158992) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622837) (lf 7896026214343152943150) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 747687708901818404) (lf 6376087579) (lf 6376087579)) (node (lf 140204310257855) (lf 7305649325995941199894) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606218076303) (lf 9372062965723380514840) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105535) (lf 9372026953419035902006) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 1099008062255956076) (lf 1827025) (lf 1827025)) (node (lf 3277083) (lf 137449289236506) (lf 3277083) (lf 3277083)))) (node (node (node (lf 5033271307) (lf 3473761) (lf 135255500439656) (lf 5033271307)) (node (lf 1425580) (lf 6715398556030482104350) (lf 1425580) (lf 1425580)) (node (lf 12249124504285802504204) (lf 9372081028500401651824) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2007157) (lf 9002650696090946486284) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072136) (lf 5829873768000938803216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7852171301) (lf 7896026211044618059816) (lf 7852171301) (lf 7852171301)) (node (lf 16443482325) (lf 10805690382) (lf 16443482325) (lf 16443482325)) (node (lf 9445854496202495295672) (lf 7305604285601620901902) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50031738740763) (lf 8043483061248158040088) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 9150566940944269787182) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 1157562554194542628) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 9224263832052555104278) (lf 3219847) (lf 3219847))) (node (node (lf 1319057) (lf 9371657643955939688476) (lf 1319057) (lf 1319057)) (node (lf 1736904) (lf 9371909862027747311674) (lf 1736904) (lf 1736904)) (node (lf 16577798375) (lf 1157562559697469558) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 9076689887159191650340) (lf 3162407) (lf 3162407)))) (node (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218125) (lf 7896026205547059920926) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 738678858701897736) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863572) (lf 9224065668171392303116) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 151738242203672) (lf 8855148803294062952464) (lf 151738242203672) (lf 151738242203672)) (node (lf 7986405415) (lf 8855364989270316662824) (lf 7986405415) (lf 7986405415)) (node (lf 135804250415255) (lf 1157536164975558678) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067229371) (lf 9224119712466432475150) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 981886983952629915) (lf 6862945483724127797272) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12684992669) (lf 8855392017465150701620) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 1044943976006484038) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 7453223280784909303834) (lf 3211529) (lf 3211529))) (node (node (lf 161631833489447) (lf 7379508363183486566428) (lf 161631833489447) (lf 161631833489447)) (node (lf 118211393151111) (lf 9371927884122838220872) (lf 118211393151111) (lf 118211393151111)) (node (lf 128108608430249) (lf 8559964864919107715080) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277107) (lf 8560199068592405823526) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 13355835527) (lf 3293511) (lf 9003056051943247773766) (lf 13355835527)) (node (lf 57727112241161) (lf 8043681221830785957916) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399305) (lf 9371927887421373104206) (lf 14027399305) (lf 14027399305)) (node (lf 68726792233005) (lf 9076545756577952743432) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863667727) (lf 3506553) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 9371864810638310735902) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 1157509776025010188) (lf 7583965263) (lf 7583965263)) (node (lf 136905775440055) (lf 8707773006888699510796) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118209782145171) (lf 9150404794865009737744) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639543) (lf 9371873825534146887724) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 1044923634571608090) (lf 14564384969) (lf 14564384969)) (node (lf 139105067180221) (lf 135249460641806) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52228882915343) (lf 7896107267041817853976) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 9371873831031705026614) (lf 17114325167) (lf 17114325167)) (node (lf 778333) (lf 1157562556744679498) (lf 778333) (lf 778333)) (node (lf 3162391) (lf 9076707896060143026202) (lf 3162391) (lf 3162391)))) (node (node (node (lf 110512261111943) (lf 3195219) (lf 129755928952906) (lf 110512261111943)) (node (lf 128105521160357) (lf 9372062967922403770396) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175328513094859710474) (lf 9372026971011221946454) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 13577380161131920359472) (lf 9224434961141814099976) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 927828394321764486) (lf 3473791) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16174686353) (lf 9372026940224896368670) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 725162012908371982) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950943320) (lf 5682272792713718054926) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 972865490711134344) (lf 9371927853336512643088) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124059) (lf 7896107279136445759534) (lf 4094124059) (lf 4094124059)) (node (lf 67626072629275) (lf 1157536165915082788) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105473) (lf 9076536757075279380502) (lf 2105473) (lf 2105473))) (node (node (lf 122608365592719) (lf 6420178592157042720796) (lf 122608365592719) (lf 122608365592719)) (node (lf 2105533) (lf 8043681238323460374586) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 1126029660020228204) (lf 1810641) (lf 1810641)) (node (lf 3490077) (lf 7305658340891777351716) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155085) (lf 3162467) (lf 135255768875116) (lf 1155085)) (node (lf 59926403915789) (lf 8855220868584682405918) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738507) (lf 141303082745889) (lf 14832738507) (lf 14832738507)) (node (lf 68727329169461) (lf 7453160222693544607756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6493974569610265067656) (lf 8043483056850111528976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1098981675520925860) (lf 7379535391378320605224) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401623) (lf 1107974028549603342) (lf 5973401623) (lf 5973401623)) (node (lf 69827377979451) (lf 9002704740385986658318) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10404369013426366930954) (lf 6641539518842936737816) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094074909) (lf 9372026949020989390894) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 1044926383820439590) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 9076707893861119770646) (lf 3285391) (lf 3285391))) (node (node (lf 160531650773029) (lf 8043537106642709839900) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762757857351) (lf 9371927876426256826426) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16577781927) (lf 7305541231908302716936) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 9224281854147646013476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 94568470151309) (lf 3482023) (lf 94568470151309) (lf 94568470151309)) (node (lf 130304812884133) (lf 9297978755151535980574) (lf 130304812884133) (lf 130304812884133)) (node (lf 43435743043599) (lf 1157533965012746248) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982617780) (lf 8560027917512914272268) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47830836387863) (lf 6641584550441164013584) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 9371909852132142661672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568621101254) (lf 10805755926) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144052860663513274) (lf 108861181181966) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1946378253) (lf 7600842268271616311320) (lf 1946378253) (lf 1946378253)) (node (lf 4228341791) (lf 9150566944242804670516) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 13288874054) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 9076536759274302636058) (lf 3244301) (lf 3244301))) (node (node (lf 127005338443943) (lf 6863008536317934354460) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177416278150) (lf 9372081006510169096264) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835670185) (lf 7305604282303086018568) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522871) (lf 9076707902657212792870) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1122313) (lf 3457353) (lf 9003074066341757288518) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 8043708243428550230044) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769480) (lf 9150548947436481200212) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091565) (lf 108860778528776) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105864873598986) (lf 3244411) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288670225) (lf 7896161313535881281566) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 891801246301208588) (lf 7583965257) (lf 7583965257)) (node (lf 140204310323415) (lf 9224281840953506480140) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7896026205551489900690) (lf 7896107262643771342864) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8120639529) (lf 9298140892434703007788) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 1157554856941944858) (lf 16711885013) (lf 16711885013)) (node (lf 9445872510601273245884) (lf 9224480000436622770190) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52231030431767) (lf 8043708241229526974488) (lf 52231030431767) (lf 52231030431767)) (node (lf 499769) (lf 8855401025763917086774) (lf 499769) (lf 499769)) (node (lf 761937) (lf 1099005863232700520) (lf 761937) (lf 761937)) (node (lf 3326231) (lf 9003056027753991962650) (lf 3326231) (lf 3326231)))) (node (node (node (lf 110512261243017) (lf 3342675) (lf 137452510462026) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 6862945487022662680606) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119860593524939) (lf 9150666044325327929434) (lf 119860593524939) (lf 119860593524939)) (node (lf 1153054011597586608) (lf 9076897037348888281096) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1187857) (lf 5829855753602429288464) (lf 1187857) (lf 1187857)) (node (lf 20535787574) (lf 8855220874082240544808) (lf 20535787574) (lf 20535787574)) (node (lf 22683533398) (lf 747686058359308302) (lf 22683533398) (lf 22683533398)) (node (lf 113643749955257345633878072) (lf 8559964868217642598414) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 5829873772398985314328) (lf 1269787) (lf 1269787)) (node (lf 8254873627) (lf 7896134300734210031662) (lf 8254873627) (lf 8254873627)) (node (lf 138003676356811) (lf 1157554857613033508) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 8707610882799672016918) (lf 1056881) (lf 1056881))) (node (node (lf 1318945) (lf 7379409283991684235292) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 8043699252721969889338) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 16510099574) (lf 2105561) (lf 2105561)) (node (lf 3473695) (lf 91270471270436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 24740957921293) (lf 3309923) (lf 137455329034356) (lf 24740957921293)) (node (lf 11879686309) (lf 6862999530218191224862) (lf 11879686309) (lf 11879686309)) (node (lf 121509793849485) (lf 137449759055994) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905641320661) (lf 9076473701182937939980) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403111059) (lf 6420178585559972954128) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925860) (lf 9297996775047603634216) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7986667591) (lf 725164212468531222) (lf 7986667591) (lf 7986667591)) (node (lf 69827243630683) (lf 7305649321597894688782) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 120407060603027) (lf 7600770210677578252312) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107741) (lf 7896026217641687826484) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 17248337958) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 129752439291926) (lf 3350935) (lf 3350935))) (node (node (lf 98967590600869) (lf 8043555121041219354652) (lf 98967590600869) (lf 98967590600869)) (node (lf 179226167328839) (lf 9298276008120105762874) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642313) (lf 5534662808028219293704) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375405) (lf 129753378816036) (lf 3375405) (lf 3375405)))) (node (node (node (lf 112161730035853) (lf 3277173) (lf 112161730035853) (lf 112161730035853)) (node (lf 1360121175547961382) (lf 7822257243650597011486) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 114912858300559) (lf 1157554855733985288) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528440148023) (lf 7305658327697637818380) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252047977422454807) (lf 9371720687753653223440) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 105015642742935) (lf 9372026945722454507560) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1107974029086474262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 8560199055398266290190) (lf 2072701) (lf 2072701))) (node (node (lf 6241361933) (lf 7896017195049270280216) (lf 6241361933) (lf 6241361933)) (node (lf 8523341879) (lf 9372080995515052818484) (lf 8523341879) (lf 8523341879)) (node (lf 6375989279) (lf 1107994370789785670) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 91269800181786) (lf 3244303) (lf 3244303))) (node (node (lf 127005338427527) (lf 9371765730346996776988) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 8855419052257054507084) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129196200) (lf 9002704737087451774984) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3522875) (lf 134151559610406) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 1196166) (lf 3473729) (lf 8560199086184591867974) (lf 1196166)) (node (lf 1035927981531652230) (lf 7896044218846057807900) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270279) (lf 8043744299713359953998) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 90169080578056) (lf 1941613) (lf 1941613))) (node (node (lf 43431850270731) (lf 3277175) (lf 43431850270731) (lf 43431850270731)) (node (lf 11745419407) (lf 9297996769550045495326) (lf 11745419407) (lf 11745419407)) (node (lf 122609439662223) (lf 1157560353292206088) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672243) (lf 7453376395475658784780) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118207768879251) (lf 8855220860888101011472) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974287311014) (lf 7896026213243641315372) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401625) (lf 1157515274522755098) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419804) (lf 9224281842053018107918) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615939724) (lf 7896026202248525037592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 9150485880549023481910) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 13557309514) (lf 14967070879) (lf 14967070879)) (node (lf 3490065) (lf 108861986488346) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188972293469110281) (lf 3293515) (lf 137452242026566) (lf 1188972293469110281)) (node (lf 128104447402149) (lf 9371909845535072895004) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829040082955) (lf 9372026969911710318676) (lf 58829040082955) (lf 58829040082955)) (node (lf 131957301805228) (lf 9002920909869565952008) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 113810124972175) (lf 3441021) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 9150548917749667250206) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 10805673996) (lf 16174948559) (lf 16174948559)) (node (lf 9372063017957968363702) (lf 9224434963340837355532) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1677910025) (lf 9150512881256066826256) (lf 1677910025) (lf 1677910025)) (node (lf 16711622839) (lf 9297969756748374245422) (lf 16711622839) (lf 16711622839)) (node (lf 6241869899) (lf 1107974029354909722) (lf 6241869899) (lf 6241869899)) (node (lf 14093889002893308837950) (lf 9002704744784033169430) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 87421577519247) (lf 9371909843336049639448) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564857) (lf 9298140897932261146678) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 1157562558757945448) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490073) (lf 9076861018447473901594) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294652559497) (lf 3375457) (lf 9076861061328427384936) (lf 900812294652559497)) (node (lf 12550791341) (lf 8043555122140730982430) (lf 12550791341) (lf 12550791341)) (node (lf 59928551710733) (lf 9372081016405773746266) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 7305550241306580729868) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398537) (lf 7895891089861657165840) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852171301) (lf 9150395800859894513704) (lf 7852171301) (lf 7852171301)) (node (lf 761941) (lf 1062938032275816462) (lf 761941) (lf 761941)) (node (lf 136905641238745) (lf 9224047654872394416142) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738724379) (lf 6862891440528599253016) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845889723) (lf 8855401021365870575662) (lf 16845889723) (lf 16845889723)) (node (lf 1126021967399051418) (lf 1107975679092113444) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3162371) (lf 8560181045397803286550) (lf 3162371) (lf 3162371))) (node (node (lf 1319071) (lf 8855148809891132719132) (lf 1319071) (lf 1319071)) (node (lf 14228750536) (lf 8043735281518988918842) (lf 14228750536) (lf 14228750536)) (node (lf 2900074) (lf 1157560360539963508) (lf 2900074) (lf 2900074)) (node (lf 3260709) (lf 8560181053094384680996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9887797112474236461066) (lf 3178861) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 15906218149) (lf 6863008537417445982238) (lf 15906218149) (lf 15906218149)) (node (lf 14832738445) (lf 725162012505718792) (lf 14832738445) (lf 14832738445)) (node (lf 139104933028021) (lf 84671790792716) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5704687645) (lf 7600770206279531741200) (lf 5704687645) (lf 5704687645)) (node (lf 4228309031) (lf 9371846801737359360040) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038939215052822) (lf 891801246972297238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13946297033705294348346) (lf 8707610878401625505806) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 120409073868947) (lf 9371657641756916432920) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058221) (lf 7822338320538517733428) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1125991177113255974) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 137449020801046) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 8043564128240474112028) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 9150548940839411433544) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361843598065704) (lf 78074452492296) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457327) (lf 8707755006783841157158) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 13355786375) (lf 3162439) (lf 9076707920249398837318) (lf 13355786375)) (node (lf 22542605918217) (lf 9297996768450533867548) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125705) (lf 9371909873022863589454) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 7453232278088559411208) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25840603750411) (lf 3424633) (lf 25840603750411) (lf 25840603750411)) (node (lf 1450033) (lf 8043681222930297585694) (lf 1450033) (lf 1450033)) (node (lf 999913480378728590) (lf 725162012774154252) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140204444672215) (lf 9002902897670079692812) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782161559) (lf 7822230214356251344912) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220062870) (lf 8043699245025388494892) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 909815645750247450) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792886373586534460) (lf 9076861011850404134926) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696870935) (lf 9297978751853001097240) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 7896134305132256542774) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 1107996569813041226) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 8560199061995336056858) (lf 3277077) (lf 3277077)))) (node (node (node (lf 84122371432583) (lf 3490125) (lf 127556905664586) (lf 84122371432583)) (node (lf 97318121808009) (lf 9371927859933582409756) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829979607051) (lf 9298140915524447191126) (lf 58829979607051) (lf 58829979607051)) (node (lf 62129722499121) (lf 9076842994153359736840) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113811198697607) (lf 3359103) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686381) (lf 9150566932148176764958) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 1107974028415385612) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 9076897039547911536652) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007063) (lf 9371909838938003128336) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416524441) (lf 9150404811357684154414) (lf 12416524441) (lf 12416524441)) (node (lf 8255135819) (lf 1157516374705487908) (lf 8255135819) (lf 8255135819)) (node (lf 9445881521099733975230) (lf 7453223278585886048278) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122608365592731) (lf 9372080980121890029592) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548473) (lf 9298276005921082507318) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 1157559260491448428) (lf 2105567) (lf 2105567)) (node (lf 3375389) (lf 9076897047244492931098) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1812062219) (lf 3490145) (lf 137454523727976) (lf 1812062219)) (node (lf 1523884) (lf 7379481342685233922078) (lf 1523884) (lf 1523884)) (node (lf 14027432139) (lf 9372081032898448162936) (lf 14027432139) (lf 14027432139)) (node (lf 68727597867093) (lf 9076437672385918910476) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849055752) (lf 6641530507245635469328) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 8855256902879259574312) (lf 134702591025317) (lf 134702591025317)) (node (lf 134155184308437) (lf 17248141326) (lf 134155184308437) (lf 134155184308437)) (node (lf 2056315) (lf 8559982882616152113166) (lf 2056315) (lf 2056315))) (node (node (lf 50031738707979) (lf 9371648634557661675544) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124077) (lf 9298140893534214635566) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 891803996489564198) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 8560199059796312801302) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 6641584557038233780252) (lf 1351717) (lf 1351717)) (node (lf 1736908) (lf 8855419042361449857082) (lf 1736908) (lf 1736908)) (node (lf 15638257863) (lf 5239505895649074839560) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 8560199067492894195748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 112710479126669) (lf 3408241) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 8043600158137004769310) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139655) (lf 747686057956655112) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982863540) (lf 6125057699778824273932) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 151738242203676) (lf 9150296708473952649232) (lf 151738242203676) (lf 151738242203676)) (node (lf 7986405399) (lf 9150512894450206359592) (lf 7986405399) (lf 7986405399)) (node (lf 135804653068487) (lf 1044923634303172630) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067032763) (lf 7453376396575170412558) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 981886983818403986) (lf 7895963151853741735960) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980091053) (lf 9150539922645040398388) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 1157552660871446598) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 8560027925209495666714) (lf 3293449) (lf 3293449))) (node (node (lf 161631833538599) (lf 7822230220953321111580) (lf 161631833538599) (lf 161631833538599)) (node (lf 127007486173319) (lf 9298239987019668127816) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803273) (lf 8707538817509052563464) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309875) (lf 8707773021182350671910) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 11208417415) (lf 3342663) (lf 9076843028238220197958) (lf 11208417415)) (node (lf 26940786647049) (lf 9371846795140289593372) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638143177) (lf 9372026966613175435342) (lf 15638143177) (lf 15638143177)) (node (lf 110016824881924623630434348) (lf 9224119709167897591816) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9961448981879765196810) (lf 3539321) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3288703017) (lf 7896134291938117009438) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 738678858970333196) (lf 5436465169) (lf 5436465169)) (node (lf 136905775308983) (lf 111060070252556) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782210711) (lf 9371765723749927010320) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 9371900847131911159852) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 1044919784603189274) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131228) (lf 137448483930126) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52231030431771) (lf 8043681219631762702360) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 7896161326730020814902) (lf 17114325151) (lf 17114325151)) (node (lf 778329) (lf 1157554862176436328) (lf 778329) (lf 778329)) (node (lf 3211543) (lf 9224281848650087874586) (lf 3211543) (lf 3211543)))) (node (node (node (lf 92919001391241) (lf 3227987) (lf 9076861044835752968266) (lf 92919001391241)) (node (lf 128104447385737) (lf 9372080982320913285148) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328519691929477130) (lf 9298276023513268551766) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 111225898279994892218925104) (lf 134149546344456) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 927837190414786694) (lf 3506559) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3959873589) (lf 9372080983420424912926) (lf 3959873589) (lf 3959873589)) (node (lf 6107619413) (lf 1157507577135939598) (lf 6107619413) (lf 6107619413)) (node (lf 113643749955258445950943288) (lf 6051207674188580175886) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 972878685320454294) (lf 9372026932528314974224) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8254890043) (lf 8855337970971087274030) (lf 8254890043) (lf 8254890043)) (node (lf 104576584825608357357895706) (lf 1044925284308811812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056895) (lf 7305658333195195957270) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843104918) (lf 6641539521041959993372) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515697) (lf 8855337977568157040698) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 1157562559026380908) (lf 2105565) (lf 2105565)) (node (lf 3359007) (lf 7453232293481722200100) (lf 3359007) (lf 3359007)))) (node (node (node (lf 15944059559947) (lf 3195235) (lf 137454792163436) (lf 15944059559947)) (node (lf 11068316686594672459788) (lf 9150368773764572102686) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15906480331) (lf 2105377) (lf 15906480331) (lf 15906480331)) (node (lf 1675407239156768820) (lf 8707538819708075819020) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7674638256168252850316) (lf 9371648630159615164432) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134153036562613) (lf 8043618178033072422952) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376054855) (lf 1157560353694859278) (lf 6376054855) (lf 6376054855)) (node (lf 68727732002907) (lf 9076491716680959082510) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 10404369013426501148682) (lf 6862900447727854010392) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107765) (lf 9372062977818008420398) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 1157552658723962918) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 9224281846451064619030) (lf 3293443) (lf 3293443))) (node (node (lf 160532187643941) (lf 6715389547731715719196) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468220762757857351) (lf 9150666026733141884986) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15503777959) (lf 7453115184498247565320) (lf 15503777959) (lf 15503777959)) (node (lf 3424553) (lf 127554355527716) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112160656195725) (lf 3506545) (lf 112160656195725) (lf 112160656195725)) (node (lf 130303739076749) (lf 9371765731446508404766) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104534031) (lf 909815644542287880) (lf 52232104534031) (lf 52232104534031)) (node (lf 2023543) (lf 90169349013516) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 6715371526736136437776) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 9298140890235679752232) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917878962077846) (lf 17248206870) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1144052860663316666) (lf 9002902898769591320590) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 4093878299) (lf 7895990173451506008088) (lf 4093878299) (lf 4093878299)) (node (lf 8523341883) (lf 9150666023434607001652) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 17248600134) (lf 6376054863) (lf 6376054863)) (node (lf 3293453) (lf 9224110711864247484442) (lf 3293453) (lf 3293453))) (node (node (lf 127005875314855) (lf 7896026204447548293148) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575462789254) (lf 9371873843126332932172) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1117024664621465800) (lf 8559982879317617229832) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359035) (lf 127554489745446) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 22541666230281) (lf 3490121) (lf 9076861042636729712710) (lf 22541666230281)) (node (lf 89464347826477860678565896) (lf 8855364982673246896156) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 9371909876321398472788) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 9002902895471056437256) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87420906365063) (lf 3277179) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583703081) (lf 8043735266125826129950) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 909815644810723340) (lf 5436416017) (lf 5436416017)) (node (lf 140204310323383) (lf 127552744914956) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026202252887867526) (lf 8043681215233716191248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639513) (lf 9372026947921477763116) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 10805788698) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 6125012669280108625942) (lf 2089087) (lf 2089087))) (node (node (lf 86441664234464075638292494) (lf 7896161310237346398232) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499761) (lf 9150548930943806783542) (lf 499761) (lf 499761)) (node (lf 1056861) (lf 1157559260223012968) (lf 1056861) (lf 1056861)) (node (lf 3375385) (lf 9076843004048964386842) (lf 3375385) (lf 3375385)))) (node (node (node (lf 756688309946753158) (lf 3408215) (lf 9076897073632771997770) (lf 756688309946753158)) (node (lf 8560081976655523119240) (lf 7379454321087469649950) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13826097355) (lf 9298239996915272777818) (lf 13826097355) (lf 13826097355)) (node (lf 1153054011597390000) (lf 9224479997138087886856) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 9346855575561) (lf 6198790635077291409424) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 9150368779262130241576) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 891801246435426318) (lf 1744981) (lf 1744981)) (node (lf 136905775554793) (lf 8707538820807587446798) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 17044376608779) (lf 6198808653873847435288) (lf 17044376608779) (lf 17044376608779)) (node (lf 11585104751533025091610) (lf 8855364992568851546158) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122610245001371) (lf 11007172644) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105599) (lf 91269531746326) (lf 2105599) (lf 2105599))) (node (node (lf 270367) (lf 7526983236581629083676) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 9371864826031473524794) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 17248993398) (lf 1777825) (lf 1777825)) (node (lf 3490079) (lf 9002758795676143108132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42333143965709) (lf 3342691) (lf 137455463252086) (lf 42333143965709)) (node (lf 11879686285) (lf 7600869293167915466782) (lf 11879686285) (lf 11879686285)) (node (lf 130305886871693) (lf 725156514947497992) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664576213) (lf 6125012663782550487052) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10335994003) (lf 6641539514444890226704) (lf 10335994003) (lf 10335994003)) (node (lf 1499191) (lf 9371783751342576058408) (lf 1499191) (lf 1499191)) (node (lf 5839052823) (lf 738678859641421846) (lf 5839052823) (lf 5839052823)) (node (lf 69827243630651) (lf 8560027918612425900046) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 120409073885339) (lf 7895918115857467949080) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 9150404814656219037748) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 1098969579348983846) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 9076861016248450646038) (lf 3416479) (lf 3416479))) (node (node (lf 11544101029) (lf 9297933718055750565916) (lf 11544101029) (lf 11544101029)) (node (lf 118211393167559) (lf 9372062984415078187066) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 6124958618387998687240) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391789) (lf 134151425392676) (lf 3391789) (lf 3391789)))) (node (node (node (lf 918828892453732493) (lf 3309941) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1360121175547961358) (lf 7896044219945569435678) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 114912858267791) (lf 10805641224) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826975031351) (lf 7453232280287582666764) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047979033067543) (lf 6715398548333900709904) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 135802505322663) (lf 9298275998224501112872) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553853078) (lf 1157560354231730198) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732084845) (lf 8707773007988211138574) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280076) (lf 8043591147639215128600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 8043618185729653817398) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1157560357452955718) (lf 8523603999) (lf 8523603999)) (node (lf 3375377) (lf 9076545766473557393434) (lf 3375377) (lf 3375377))) (node (node (lf 819750800968704134) (lf 7379535384781250838556) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259986953) (lf 9298140910026889052236) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621220008) (lf 9076491713382424199176) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3350935) (lf 135251071254566) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 9597689991) (lf 3506497) (lf 8707773038774536716358) (lf 9597689991)) (node (lf 1384489) (lf 8043618171436002656284) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 8855401038958056620110) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930667) (lf 9002749773083725561864) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 25840603766799) (lf 3309943) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226767) (lf 9371783745845017919518) (lf 12819226767) (lf 12819226767)) (node (lf 999913480378728646) (lf 1125988426656464904) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136905775538391) (lf 8560181039900245147660) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985504407) (lf 9150368766067990708240) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974287310998) (lf 9371765739143089799212) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901717) (lf 747686059164614682) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658419772) (lf 127552879132686) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282853224588) (lf 8043600154838469885976) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325087) (lf 9371846809433940754486) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 17248632906) (lf 14967038159) (lf 14967038159)) (node (lf 3522833) (lf 9002902905366661087258) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188989885655154697) (lf 3342667) (lf 9076897071433748742214) (lf 1188989885655154697)) (node (lf 101716168335497) (lf 8855419025868775440412) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829979639883) (lf 9298276022413756923988) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399170220) (lf 9076707886164538376200) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 113811198713999) (lf 3473789) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686383) (lf 9298122870339612098590) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 17248124940) (lf 14027448465) (lf 14027448465)) (node (lf 9372063017957968232630) (lf 134149814779916) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 84628054252200188107210760) (lf 9371873810140984098832) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622761) (lf 9371756733043346669614) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 1157560354500165658) (lf 6241869851) (lf 6241869851)) (node (lf 140204578889951) (lf 9076491721079005593622) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 122606218076311) (lf 9371927857734559154200) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564849) (lf 9371927874227233570870) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 15839010924) (lf 1827037) (lf 1827037)) (node (lf 3522841) (lf 134150754304026) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006739467) (lf 3408225) (lf 9224435013918372233320) (lf 1006739467)) (node (lf 12483674284) (lf 9371720695450234617886) (lf 12483674284) (lf 12483674284)) (node (lf 12249052440094493458444) (lf 9298276037806919712880) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846348531) (lf 8559928838321111941132) (lf 16846348531) (lf 16846348531))) (node (node (lf 82208726765350394861289480) (lf 8043465042451602014224) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 958517) (lf 7379517376979811090472) (lf 958517) (lf 958517)) (node (lf 958549) (lf 1157554856136638478) (lf 958549) (lf 958549)) (node (lf 9445854497302812229816) (lf 6051225688587089690638) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 32437673615371) (lf 7600761203478323494936) (lf 32437673615371) (lf 32437673615371)) (node (lf 16845856923) (lf 9150548926545760272430) (lf 16845856923) (lf 16845856923)) (node (lf 1126020867820175514) (lf 1157560355171254308) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3187075) (lf 8707754997987748134934) (lf 3187075) (lf 3187075))) (node (node (lf 1319069) (lf 9150296715071022415900) (lf 1319069) (lf 1319069)) (node (lf 14228750536) (lf 8043744288718243676218) (lf 14228750536) (lf 14228750536)) (node (lf 1990887) (lf 1157562559563251828) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 108862657576996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9887797121270329483274) (lf 3244397) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12684992653) (lf 7379517371482252951582) (lf 12684992653) (lf 12684992653)) (node (lf 15906480269) (lf 1157507576733286408) (lf 15906480269) (lf 15906480269)) (node (lf 136905641074869) (lf 9002704739286475030540) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 151736094523416) (lf 7895918111459421437968) (lf 151736094523416) (lf 151736094523416)) (node (lf 7986470967) (lf 9371864816135868874792) (lf 7986470967) (lf 7986470967)) (node (lf 135804250415303) (lf 1157533965952270358) (lf 135804250415303) (lf 135804250415303)) (node (lf 13946306040904549089338) (lf 91268994875406) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 837756402579759250) (lf 6641584554839210524696) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685058205) (lf 9371864822732938641460) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 1157562554328760358) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 6125057707475405668378) (lf 3383707) (lf 3383707))) (node (node (lf 1324087980348211239) (lf 8855220867485170778140) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127007083520135) (lf 9371909869724328706120) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803303) (lf 6124994647185017716744) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 108862791794726) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 10134610055) (lf 3211591) (lf 9224281872839343685702) (lf 10134610055)) (node (lf 57727112241189) (lf 9371783744745506291740) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 9150566958536455831630) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 8707610875103090622472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43432789794827) (lf 3449251) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288719405) (lf 9371846796239801221150) (lf 3288719405) (lf 3288719405)) (node (lf 999913480378695822) (lf 1157507577001721868) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204444672183) (lf 9076689873965052117004) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100615985488019) (lf 7379517363785671557136) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 9371864818334892130348) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 1157536165243994138) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245805) (lf 9224434964440348983310) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 52228882915351) (lf 9371765728147973521432) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 8855364996966898057270) (lf 17114325175) (lf 17114325175)) (node (lf 14966972575) (lf 1157560357721391178) (lf 14966972575) (lf 14966972575)) (node (lf 3293461) (lf 8707773014585280905242) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92918464454791) (lf 3539279) (lf 9076843030437243453514) (lf 92918464454791)) (node (lf 128104984289445) (lf 9372026939125384740892) (lf 128104984289445) (lf 128104984289445)) (node (lf 12175328519692063703115) (lf 9371927891819419615318) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 13577380161132188991568) (lf 9224416946743304585224) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879653521) (lf 9298140884738121613342) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 1125988426924900364) (lf 16174948553) (lf 16174948553)) (node (lf 66528440393833) (lf 9224470992137856385036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 119309428007049) (lf 9150566924451595370512) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622825) (lf 8043618181331607306286) (lf 16711622825) (lf 16711622825)) (node (lf 6107521051) (lf 891802896977936420) (lf 6107521051) (lf 6107521051)) (node (lf 1153061709118423230) (lf 8560027923010472411158) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 105014031999119) (lf 6198817663272125448220) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548465) (lf 9372062982216054931510) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 1108015261510713452) (lf 1826977) (lf 1826977)) (node (lf 3391773) (lf 9224470999834437779482) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033287691) (lf 3514795) (lf 9224471042715391262824) (lf 5033287691)) (node (lf 1523886) (lf 7600842271570151194654) (lf 1523886) (lf 1523886)) (node (lf 130306155323595) (lf 88520082333708) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727597867061) (lf 5682272791614206427148) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79724190736521) (lf 6862891436130552741904) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 9150404808059149271080) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 1098966829294845966) (lf 1761367) (lf 1761367)) (node (lf 69827377979499) (lf 8707556835206096961550) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 10404224882845128286218) (lf 6198817661073102192664) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094124061) (lf 9371927869829187059758) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 1157533967026012198) (lf 8389369947) (lf 8389369947)) (node (lf 3252619) (lf 8707773012386257649686) (lf 3252619) (lf 3252619))) (node (node (lf 29140078370853) (lf 6862945485923151052828) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 9150566947541339553850) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 5534653800828964536328) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 111061680865316) (lf 3260711) (lf 3260711)))) (node (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 8855256897381701435422) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523139599) (lf 747672313591545864) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117027414004367540) (lf 7305649320498383061004) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1237015) (lf 9297870661063897497616) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 8855401018067335692328) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 1157552657650221078) (lf 122609976533143) (lf 122609976533143)) (node (lf 138005018534075) (lf 8560181040999756775438) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 981886983952621714) (lf 8043555118842196099096) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341815) (lf 9298113875234985246772) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 1062958374515998790) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 90170288537626) (lf 3326217) (lf 3326217))) (node (node (lf 100617059377319) (lf 8043591149838238384156) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865450695) (lf 9372026963314640552008) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136905372803241) (lf 82472499068936) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326259) (lf 111061815083046) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 13355901063) (lf 3375433) (lf 9224416980828165046342) (lf 13355901063)) (node (lf 57727112224777) (lf 8043699236229295472668) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270217) (lf 9372062995410194464846) (lf 14564270217) (lf 14564270217)) (node (lf 13429788191944845393964) (lf 7453376393276635529224) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 9961593097067841052682) (lf 3187075) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3288702993) (lf 8855364983772758523934) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 1157515273583230988) (lf 7583965261) (lf 7583965261)) (node (lf 140204310421719) (lf 9002920912068589207564) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6715326495144419672198) (lf 8043618164838932889616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120639541) (lf 9150548925446248644652) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 1157552657918656538) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 9076897040647423164430) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 34636696838159) (lf 9371864807339775852568) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 9371900852629469298742) (lf 516153) (lf 516153)) (node (lf 778321) (lf 15570575464) (lf 778321) (lf 778321)) (node (lf 3277079) (lf 8707908122574102265882) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110511187435657) (lf 3277139) (lf 134153975529546) (lf 110511187435657)) (node (lf 128105521160329) (lf 6641584558137745408030) (lf 128105521160329) (lf 128105521160329)) (node (lf 12175328519692063694858) (lf 9372062999808240975958) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132507057856721) (lf 135249057988616) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927837191354318991) (lf 3539327) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 20535754804) (lf 7379481348182792060968) (lf 20535754804) (lf 20535754804)) (node (lf 22683500628) (lf 725164211931660302) (lf 22683500628) (lf 22683500628)) (node (lf 113643749955258445950812216) (lf 6124994650483552600078) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7969822190145161576584) (lf 9372062961325334003728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341787) (lf 9150485876150976970798) (lf 4228341787) (lf 4228341787)) (node (lf 138003542139083) (lf 1044925282161328164) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056893) (lf 7453232285785140805654) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843104910) (lf 6715326497336932417564) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 9298059835337991585850) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 16375881844) (lf 1810593) (lf 1810593)) (node (lf 3408159) (lf 8560036937906308562980) (lf 3408159) (lf 3408159)))) (node (node (node (lf 24740152582155) (lf 3228003) (lf 9224480052113669275756) (lf 24740152582155)) (node (lf 11068532865974057410572) (lf 9297942726354516951070) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13758980237) (lf 141303619682337) (lf 13758980237) (lf 13758980237)) (node (lf 1675405039931916340) (lf 82472767504396) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674638256168252850312) (lf 6198817656675055681552) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134152768102564) (lf 8855274917277769089064) (lf 134152768102564) (lf 134152768102564)) (node (lf 7986733143) (lf 1125988427059118094) (lf 7986733143) (lf 7986733143)) (node (lf 68727732002875) (lf 9224065669270903930894) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 87421711769747) (lf 7379409281792660979736) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094009373) (lf 9372080992216517935150) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 1157554857747251238) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 8707908120375079010326) (lf 3318163) (lf 3318163))) (node (node (lf 160532187676709) (lf 6862963500321660567580) (lf 160532187676709) (lf 160532187676709)) (node (lf 179225630408775) (lf 9298239979323086733370) (lf 179225630408775) (lf 179225630408775)) (node (lf 1108013067185733798) (lf 8707493781512778776584) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3457321) (lf 9003056033251550101540) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112161729937549) (lf 3539313) (lf 112161729937549) (lf 112161729937549)) (node (lf 8707709976289488437388) (lf 7379535385880762466334) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322848423588720623630) (lf 1044923633363648520) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 69827109511255) (lf 9002749775282748817420) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447049751) (lf 6862945479326081286160) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 9371927866530652176424) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101206) (lf 1098966829831716886) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1135045111048782010) (lf 9076689875064563744782) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 6241361947) (lf 6715425574329711493144) (lf 6241361947) (lf 6241361947)) (node (lf 4228309039) (lf 9372026952319524274228) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 1098987171535028294) (lf 8523604055) (lf 8523604055)) (node (lf 3326221) (lf 7305658335394219212826) (lf 3326221) (lf 3326221))) (node (node (lf 100617059360903) (lf 8043600157037493141532) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575865442438) (lf 9371900864724097204300) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1117024664621465768) (lf 8707556831907562078216) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3473723) (lf 9224416963235979001894) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 40133852274697) (lf 3539273) (lf 9224434995226674561094) (lf 40133852274697)) (node (lf 97318121824421) (lf 8043735265026314502172) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033081294923) (lf 9150566961834990714964) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127393965) (lf 8560199052099731406856) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96216999387271) (lf 3375485) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583703057) (lf 9371900839435329765406) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 1044923633632083980) (lf 7583965201) (lf 7583965201)) (node (lf 140204310192311) (lf 129751768203276) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7896026205551489900678) (lf 9371864802941729341456) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 9372062976718496792620) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 17248239642) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893577470014) (lf 7305604289999667413014) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 86441664369572614550798358) (lf 8043744270026546003992) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466993) (lf 9298122883533751631926) (lf 466993) (lf 466993)) (node (lf 1056857) (lf 1108013062487457896) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 9224416956638909235226) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900803498022609030) (lf 3391835) (lf 9224471026222716846154) (lf 900803498022609030)) (node (lf 8560118005452542083208) (lf 7895963155152276619294) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14631403723) (lf 9372026973210245202010) (lf 14631403723) (lf 14631403723)) (node (lf 1153054011328954544) (lf 5534662810227242549260) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 26939175854093) (lf 6420151563962208682000) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094074917) (lf 6715425583125804515368) (lf 4094074917) (lf 4094074917)) (node (lf 7852466261) (lf 909815644944941070) (lf 7852466261) (lf 7852466261)) (node (lf 136905775554777) (lf 82472901722126) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 32437673631771) (lf 6346382606463792283672) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107355) (lf 9150512897748741242926) (lf 12685107355) (lf 12685107355)) (node (lf 138003407790235) (lf 17248321572) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105597) (lf 9076545764274534137878) (lf 2105597) (lf 2105597))) (node (node (lf 270365) (lf 7822131141761518780444) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 8043708259921224646714) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 16778535034) (lf 2105553) (lf 2105553)) (node (lf 3522847) (lf 9076545771971115532324) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42334217707533) (lf 3211625) (lf 42334217707533) (lf 42334217707533)) (node (lf 15906250925) (lf 7822230222052832739358) (lf 15906250925) (lf 15906250925)) (node (lf 15906513101) (lf 1157502079175065608) (lf 15906513101) (lf 15906513101)) (node (lf 139104664576181) (lf 7305604284502109274124) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3557007385) (lf 6715326490739862650896) (lf 3557007385) (lf 3557007385)) (node (lf 3825655847) (lf 7600959370658021179432) (lf 3825655847) (lf 3825655847)) (node (lf 7986667543) (lf 1157515274254319638) (lf 7986667543) (lf 7986667543)) (node (lf 69827243499579) (lf 90169483231246) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008776339) (lf 8043492068447412797464) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 9371765743541136310324) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1157559255793827878) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 9224434968838395494422) (lf 3449251) (lf 3449251))) (node (node (lf 12080971941) (lf 9371720694350722990108) (lf 12080971941) (lf 12080971941)) (node (lf 127007486189767) (lf 9372080998813587701818) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129453998121) (lf 7305550239107557474312) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457325) (lf 135250937036836) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1171471) (lf 3342709) (lf 1171471) (lf 1171471)) (node (lf 11879702695) (lf 8043618172535514284062) (lf 11879702695) (lf 11879702695)) (node (lf 122609439695047) (lf 17248092168) (lf 122609439695047) (lf 122609439695047)) (node (lf 1684415537923154006) (lf 91268860657676) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047979033116695) (lf 7379481334988652527632) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 135802505322647) (lf 9372062974519473537064) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 1125988427595989014) (lf 5973401685) (lf 5973401685)) (node (lf 68727731888189) (lf 111060204470286) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 121506572230797) (lf 6863008534118911098904) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341871) (lf 9297996782744185028662) (lf 8523341871) (lf 8523341871)) (node (lf 14967070935) (lf 1126008769299300422) (lf 14967070935) (lf 14967070935)) (node (lf 3408145) (lf 7453376403172240179226) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981531660455) (lf 7527109337371195686940) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99135754527527676485877768) (lf 9372026965513663807564) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255283307) (lf 9224065665972369047560) (lf 8255283307) (lf 8255283307)) (node (lf 3375425) (lf 137450094542886) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p37791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x466644b8852a3271cf41d985b5077e061c4fd83b92326465c4c780df05aa2d7a8cbc5bb077e0ee409a80090271464e0028cab0e7a46548c989faa32b16d41df83b3030d464e8c9873d0b760efc1dc83b301b60b5409a8b5f01be263a8c9c1731a4546461d983ab0ca20d228c7c04f0865463625d8751800220dc43487508ed3225c3b4510da19207b23e9c7d3221a0f628c5c2e9216d462616581d6a30f1d0c39f8620a30b1cf42c685c2a30717bc36551818552076411c49dda3020d441a689dca303275c1ac8a0ca2ff140c39c831306ee19ec1d086b922aa200a8bec5ad091d45ee1d585ad036d45e60ac8004a2ef071c0c151758b4a1c848a78844a2e70d9c8b8c1c702b6060a456c8ad115e227a8b7c08b011225428b6c6450b9145ae28c84cc9513128c2c091651512170c21c91698a320f328b3c5ad0b5e0f02320c7430c8145962ae855f079925ce4ad808712e5457640083a09513128c8ae85c2949b2a24045808914992a265448087166145468a883a0a2c70764121516185da26128afc6430d4945762028488a2b70f8400246a78d4e171c35551598c8e1a8a8abc76510a142ee0f783028f2b42ec3ca51558ebe22328a9c3a104aa2004426c8a30fb920b63b1884d0b491f862ab861304b2112c3f0884f105945463ff914f915e22b28a6c4390a85452e44c8794a29314bc7e951478482006420d51458a3e1b228a1c8830f5145062f986ca992f0aa41b281d9192b325c64a83c09a9335246a583c0a27f072489a85bb078144f632385c8a27707641b282d2a273173c2e44131839204c289bc1c50392253a89ac1c9026d43de87b87cca2671d5c41a513191061dea269c4d909a616923fac8af0fe944be2e68fd4883f107c22347258e6a1c92896c8a30f5d44ae1d0887110e62012894c8351106226a893c40707dd4496131807290cb225c4325123a19207a2890c8550b89447e3e7879790d21e5a88ec5b50b5a05842a2511b8e861cfc39e8b5716a6183459c4ad98b7e0efc1de806f01a91b8639f873d22361b5c36e86e118892b5e3a1874115b22b4c2ed8ad6a2371cfc39e911b17a61b545ef511b8db61b3c5e85107a20e0f5a88cc84310251d6e3e984bb0eb620ea88bc0070165445685087caa2271d343d450ff8e861d0487f51118eb61f4a887c7d307b644363ad8814a217203c1ed477991321de2411c473104542de85b81eca1670bac85990a6a2131d0c3a085f50bee0fe410383d703d2441e40988430fa144163f5875322071d4400051018e861d042ef85e1175143fe2ef85e1186143f626d90fb87b612ec87cc80f21ef226441948238c0242323abc8831045194639f873d0ca21bd437883310b8e191432387568e8b1d1400050f5899a2e5a3abc1e307560ee418287411b7236f417582bb0fd21fb43a58757110220e487b84cf09b6137c6ba8cf5002e0fdc1fa90f5080e41b46cc86af174543de6de87430e821cfc2dd85ad0d0212dc357864d1b322e7c2fa840709e543d62dd85ad077e0ee41d584cf09b6137c6ba8cf50902005c0db83f5023e102409c50f38ea642923e4c75b0f9143c63a1873f218943ae22b83cca0f7012483d50e187720ecc16a50bd8e861cfc85e507d800241f40eb4789912e1e22328c5230e7e1cf432885c70de60cc487090eaa1df01240b98152a1db0b540ef50eb8e821cfc6dc866b0cda43a625e82bd21b5438629190e0a1cf0bac871c4db2185438619890e1098e438a872c0090009438e25c88310e8e21e41638656a1c3437426384b910621d1c43c82c70cb1437e2ed8d98a1bb193c32690db8572436686084b8a1af210c41c50d3a1a6171286ac5c50972434e42c90d190d220da85ec2650c45194685e86450c8e1bbc32850cf8516093a866c4070be919466dc90c703c60eac1dc83050a4619443a987cf049e432e13c81ec8ca31d0439f87eb106e0adc32884b8a19317143e6889910a9431e1758dbca18b115431050bd8b6a16b42a185230e821cfc39e86f3066242f416e82eb0d4a36f2861c4bb0576430641c88430fd942f685e87410e7a0aec3f68757107212ec86084cf0d45430615d87ed0eae20e43f587530ea212ec2678d1f1b7a136c6ba801707ee1204666804d000142f60f187410e7a0ee41d583030d4a42f415d87ed0eae20e425d8cf5217f137c6de50bd85d642a285dc8990fd142e617590958b8a425415d46518ca2194c5d650b78f9a1d2c3f482baa16b05cc07650b383da42c683187e8a15f0adc856c7e921571d2c3e681eaa1530ba467e50a785d60aea852c8590b89428e3f390a1912e1f0284fc2d10cd942761358622a1370b1415c4771912e1dc2832d0651045426616390978b8a0ae484ac859212721a43f5474d91061d32848c03101ad423e067800701692d5633e8b54982f19ec60b508da0d610da412c8431049422e3a587cd03d1422600980048e9f10d4411874f210f1d34000506ba0d6208a410d06f104142160f69073a0e61f32841c5c510b61d563ab8755000142060078004a0ff000483ec7c1112e1d1283dc17300d141e60038004a0ef0f6c83ac80f20e71d2c3a4c749000141c642a906f9132203a836cd1f0a5e361a835c74f20d3215c2e250678c22184c61e50659106215a831c8990f992dd63a187410bc2177c5ba506189360a742ef8632a0bf0ef41dc81ef0475) (ReplayFast.packedGroup 6 0x10ca5d7c01d175d2fd63a0873d18021cfc60183b90766192c32782db16cd2ce659c808b17e932ae3b08870975f04e44cb4bab87720ecc5d3c64b05b52e4e00880d69717143c8da4b8782e20944307805b00fa328a5afc7430e8217dc01d85f4960f1aec40dc401112221cc40d49f181c603844f840a381462d5a568c1cd05b527ee3b287d88a0f141c5c989158b7616d4266486d846a0772283c73d0e862eac3a08baf0a0e2e1c2ed850b09361cfc5d887330b7616d41df83b90c9624542fa85c70cda2b4458382990c1e0d6431a886d10de1d743af88a1111a1c3435d855b0a9e0c744fd8ba7131e45cc8de4ad1922a1d0439f87430a0e17d42e3866d0bfa0ee41d9919e922b1cf43a18bab0e7e2ec487a8741175e141c5c385db1b2a18345c5860f160e192c28583b907662d7c029845700de01c48ce891513f619148db866d0636467c5684b5f8e7a1d0c5d58741175e141c5c385db0e7e2ec487a8d950c1e2c1c2dd85b5077e0ef41dc83b304ee32840c389fb02e6345c5af898f027204d45cbc0db21c92d7e0e6873d0e862eac3a08baf0a0e2e1c2ed850b0e660c7406f86bb16be22440ec876115a21f5c14e802304392e4e1e585078b7e141c00d85bb1726106c2ec873d0e862eac5cb8b8b092e1cfc5d8860d0aae1d045d7873307720ecc8c98053089620a4415875d0ec221b44538635073a0a6414e870d160e2b44325864f23512e4e87a873d0e862eac39f8bb1172e2e2c3068c53092e155c283801b0e822ebc39983bd0772101c6558d950bba2b4412182410baa08148c98053089646b4414875d108e16945c991af84c601da5c9c73d0b7e0efc1de80d7014e028c5c951938e7a2e5c5c58507003616fc1df83bd01b2464c48a4cab8e7a1d0c5d5873f17622e5c5c5860d0a0e006c87a85ad077e0ef41dc83b30756004c00b83e5037244fc6788ba114ea03cc4c74b9787861cf43a18bab19562b44283801b0e7e2ec42dd83bf07722e5c30791af160d35c600b8004972f1cfc39e8bb10e822ebc5cb864d0e862eac6558ad10bba43d46ca8d711b5932ae283801b21ea1cf42df85bb0b6a0efc1de83b9076632ac8dd85d9083609041e18019172e04e44c780e1024a27ec67891c38306470606d8004a37732ac87a91bb1b5a36541e18d71a1ea1cf43a0873f0b7616b433586431b62101c6b884f309b62e828ddc73d0e822ebc39f8bb10c9a0f0c5cb51ad8a0e006c39e8741175e16ec1df83b90a1e46b28dbc73f0e7a2ec41ad855b0e862eac24f829f03861d045d78733077e1aec445888d0eba1d7c3d78781109205f406485a50276064c03f917b14e932ae39e874317561cfc5d8860f160e141c00d85bb0b6a0efc1dc83b307862e5c09c898f01c246da283d0f50e7a1d045d7874317561cfc5d883bd0772141c2ec85dd15a232ac63d82430c1e18345838b8b03b20f0c5af86730c9e320a655c73d0e862eac3a08baf0a0e1774568873f17621ccc8e1803b0072263c48a81c1093e32ac5c5860d2326014c06687850ec621d431851938e7a1d0c5d5873f1762183487a8ca300ba4702655c73d0e862eac3a08baf0a0e17745688039122a00ec4c791c5238646ec1e18cab23262c1c02d91c1a32a27ea8c9c73d0e862eac3a08baf0bba2b4487a873f077a0ecc13b9193237f07643394cab8e7e1cf45d88741175e2e5c32690f50e862eac1de83b3194632ac3078673160e076413b51bb8e7a1d0c5d5849f0e822ebc28781c10e7e2ec402980cd0efe1e043c1875d0ebe1d843d787dd0f4220144258127237627ec0388b070c1e0d6412b51bb81de1cfc39e8bb10e6616b41df83ab0ab60d6c2d2817d0742066c09d81b514e9141e8dd91bf0a0d46f68e090e5026946ee39e8741175e16ec1df83b9063a47148d645078e7a1d045d78b970a0e1cfc5d8864d0e862eac8de860d1716183c58390f50e660ef41d986bb111a1d7c3c091c718f246ac6418915053e19cc33591bb0b8e09dc0ec85f6a38f1cf43a08baf172e141c39f8bb10c9a1ccc35d88910ec21f5c446875f0f021d0c5d591bd0c1a2e2c3078b0721ea0ef41d991c3237609dc20c81cd1b3a087433981d915a146ee029806f122a070c8dd51bda1ea46f28e2c31b063a2b4401d898ea3870a7414f8ad1007224528e0c5bb077e0ee409c51bfa1ea1cf43a18bab0e7e2ec41e18b8b0c1a46f663d84191b2946ee24f80cca1eb1cf43a08baf0e861cfc31090f50a0e142c5cb83c3170d46e614f849f0c6946861aa870ca1eb1d0c39f86210c461cf42da83bf076643d48d091b793f601c40c351a1a342181439e8741175e1d0c5d5873f17621ccc2dd83bf0772156c1ad870d236a22841cf831b063a1d74568898f10da04e431a803b09362e1a87ac73d0e822ebc39f8bb10b7616d4325864d21e946d61ad855b0d761c348d9c88b2363228c45051afa356245400e91ad8272263a8d5c5bf077e0ef403780d8a353469c5af4d438c9e0b0c6a151a18e7a1d0c5d58741175e176c5c3873f2342188423383c323271cfc39e8bb10e822ebc5cb864d2325469e0ec82daa34b01c48ca51a38e821cfc1de83b90b9219b42ea81d9047546863a1873f0c42188c39e8bab0e822ebc2ed8b870bba2b441dc83b3078619cc8cfc1d905a146766c18da50e7a16d42d685410a5a2e9a5c9cb930af629d28cdd12d1115)) (q (ReplayFast.packedGroup 6 0x1fce07787430e7a1cfc625874118921ccc08091bd020a040c06d8ab3145e30cc28386a70a0619ec18983791a4e050409f90dd17b21adc8c8889505e61d943f951bd8b6a0efc1d991bb01b6060a8ddc3bf077216ec09a51b789ba30ca8d7c84f0f492fd62ef8bf4a35b004400251a186f20e825ffc64f23412e1e6af83b9075633e41818b8695cb1d0c39e8ae50bb62ffa572c7430e7a2b945f75163877a0ee48b14a198bba28628d4c7430e7e188a422d173108946762d287a1111e21228c9c7610f0545fe3da81a0a2e722bc3da51478fd2446e44c8880a1e70cec84a50a98e821cfc39e86430d461a9433684cf05ba0af484fc4b721820ada84bccf107720eac1838db105da141a309c5bb0b5a13dc309874aa0e31d0439e85d10d49315e3a0873d07720eac18183050c86174427886a297270ef41d9807504ed184e3a187410e7a2e4a308c7430e7e1cf43098611189530066d883b90756315a5ffc5e115f52b962ee8ae497eb008463c4be1935619ec4d24b93967218346248b678cf630ca59cc7410e7e1cf4626867b187118463088b208c271d0c39e8612932f1d0c3a085fd0e7a31244d48afb17de17840118c788e9742a46b146138c1a184c58e425997ea2f843258b0f00a61d2c2ec82590e821cf4600874317fe1ccc2df85ad077a0ee45b39197132e070428786bb111a1d7c3c090711726247c14f849f019a032400d807f047200640f8848f167141c63a58be104b21d0c39f83b30e820ee48384b678e962f8412c87430e7e1d041dc83b316ce41c62fb8dad8b8e427a5fcc67b19f92d9e002874b17c2096439e873f07660ef43a08c010b7616b41dc82d116ce19b432186450792101c20c84f304722fe469d85070cf60b0c6a34d3b87720ecc1d5830703de036c629c349049d2fd612c873d0e8230041dc83b3062e0b445b34b938b7e0efc1de83b9005e2e4c11c4be18e7a1cfc60182590e8230041dc83b305a6350c5b34bbd87720ecc1684baf88320f225c3c2e90a0d2c3e39e91870e862ffc39f8c0307660ef412c8277161e183c69d83b9170d2b9e3b287869433007463c474b8e821cf4600874317fe1d2c57385dd04b234e41dc8bae8e9709643a0873d18021d0c5ff874b077a0ee4121823b001628645f085db1a722ebe1d98b8785a20b0c5b34a19a30e0ecc1de825904ee1cf4029801b17ea1d04600874317fe1ccc2da83bf07720eac01c803b123e01d44cb81c3053e127c066850f063a1e043af87a1111a049c35b80ef0cea060c8bc82d1060e2ef45b382b50a0d1d2e12c91870e7a1d04600873f18061d0c5ff83bd07722c3c3078d950bb617745f08ae7048600e448f8b87143201dc8ca425984b20774131874a87a70f4c549d0710b8909661e4873d04b200e45d7891e84b31cf43a08c010e7e300c1dc83b304b2192c32782d516cd1f6e00780d684b31d2c39e85bb077e0ee45d7891f04b2286403d81d91b5a2d9a12cc5bf077a0efc06b807f0e96014c0e691870e7a1cfc601874317fe1ccc2dd85b507720ecc0358b0f0532183c1ac8c5318f609643ed87df0ece1d843da88a70272060c3868997024a04ec2c98cf1033a06945494baf817646bc3a5c7410e7a30043a18bff0b7616d41df83b907661d2c2ed85dd17c22b9c5d781d916ce061c8c94dad8272037c4cb4bf78b7e16ec1de83b90066451a5d7c73d0e8230043a18bff0e96176c5f085dd15ce1f5c48f91870e7e300c2da83bf07662c3c3078ca300b62eba3ebc5bf077e0ef401c80d88e971cf42da83bf07661f5c3a58baf830e28623ebcbaf0e7a1d04600873f180616ec2da87d70c9a13345fb4d79868e19423ebd0970e861d0439e8c0115ce0c6c2fe81cd0fad2ebe84b873d039a1d0460087430b6a0efc1d9864b030e28643a58ae70bfa0c6c3ebc73d077e16ec1dc87d7123e35e400d8bae9af31d0c39e8bff093e0a74399821d0faa1d7c43786328faf1d0c39e8bff053a1d0460087330b7e0efc1de80d9003600dc10e89970fae143c3b088910d751d2e39e874b16ce425c8c3873f18061d0c5ff85bf077e0ef40ec8235161e03645c3891e9aaf1d0c3a085cf044a17da3a5d097230e1d0439e8c010e7e300c3a183b907560af4327874b1b5a19b42e386430bee36c41128c5798ae355a3a5c7410e7a1cfc60182bd212e1d0c5ff85bf077e0ef41dc83ab0c0e1d2c33685c70c8617dc11a822501b20c1448f850703860a7c2e282bd0e7e1d0433984bd0e7a1d0c5ff8c030c1e2c3c1aa8c0110b21d4c41b82b5177a091488d917f096d1d2e84b87410e7a300439f8c030c9e1d0c5ff86071af21d2c2e24d7987720eac2e785cb1abe371462bc30505d6141a3a5c8550e96203c3e687410e7a300439f8c030c9e315c1aa90970e862ffc2df83bf077a17dc2fa8207046a08941fc80d91abe247c0f481eb053e45fc1ec84071af1425e8c3873d0e862ffc39f8c031b2a181c3a08c0122e6367432786fd0c9a369484b86471b421fae87987eb106e0adc33d84b6a12f1cfc39e86f30662425a8b9d1870e7a1d0c5ff873f18063654303874122e619b433582bd097a46728cfc8530b89467639f873d0b8a21643a987eb106e0ae425c83310db21bcc6d251738e7a16ec2da83bf07720ecc8b98b67030e077c1e491939432037c4cb803b027145ce33083cca1eb012c832c5c520ca) (q (ReplayFast.packedGroup 6 0x1204ec73d0e8646f44d4821916ee165c054873d0e8602b4559809d237a26a40e085b5077e0ecc0c1813b22f20d540028bd9113e056c1b98767187e1ed42b9819e86ab1cfc39e874318961d04624821916ee193c1aa809d0e6645e40028bd902b630fc2a786d90e1102a639f873d0e861d0410c80ad156646f44d483b9075603bc07980f11866141c18386990cda02a23f8cd170d5e349a10cc21907720ecc168828f84c6077210cc73d0e8602b45598219013a46f44d485bf0b6a0efc1de83b907660b4416a81cd0446076458e828f0a0e03c43f8820516a627c408b80db030601cc14280d696a71d0439e915e93e31cf43a08743189216ec2d68cfd09ee2d9a3f8c73d0e8602b455991bd1352141c0788219013a1d0462485bb0b5a17542e984f31866047c5fc428f8e7e1cf43a18c4b06b202b455982190e8231248de89a9063a0704029873303de2d4c1be828f22a51e861d0812710061d8644787a0815b02741dc83ab015a1d84183810f00091d8604e80050e7a1d0c1d585ad077e02b410c8301036a04ec33a8741189246f44d4831d0a1e0704029873f18961ccc0ab8a2f0152156c1ad864b02fa466c35b40ad84321cf43a191bd13521d0405685d30d4a190c054c73d0e8616ec2da83b907660b5426680a8815b02b4283459781be28ba179c803074102b604e80ad0009086e0928c82815b1cf43a08743189216ec2d680ad0cf630cc08884f6815b1cf43a191bd135216ec2d6821b01b633f427b80ac843716b41df83ab043606d20abc5b5077e0ecc0ab8182843703bc10c81e30e7a1d043a18c49237a26a418e850f0e7e312c39985b5077e0ecc1d585970306192c51786b70ab60d6c444888b0ece1d743f888a105e61c241b786cd06922f6210cc09d0e861cf43a08c490436001406d82191566043c088850718661a9c33d8d271ac619448c88dcb0ebf0cec5ec42198e7e1cf43a18c4b0766086c04e800501b616d41df8183145e0d6c8de89a90b2e192c077874118920c7428781c10e660ef41dc83ab0ebe1d743cf88011116049c35d86b70036176433a8241060a2bec283821923411d7e39f873d0e86312c1d9821b013a001406d85b5077e060c517835b0ab646f44d485970c96070402987330b5a1ebc450817d0e1205043668545187d165e39e87430b7616d41df83b90766036c16a84cd030627c4612421b8e7a1d0c8de89a907720ecc67a821b05aa031e3a1873d0b7616b41dc83ab018e0c0c28380f5186613d483884f684371d0c3a0873f0e7a2ddc10d873f0e7a1d0c62587411892193c5c3421b8cda031e3a1873d0b7616b41dc83ab0c860c2c27b91c8815b03d461940a9984a038c5bb409d8e7a1d0c8de89a9015202b40078cf50e7a1d0c05491bd135202b404e8ab30022003c1dc83ab23a102b639e87410e8631242df85ad077e0ef41dc83ab01ae00240058031005e06e457285fd1566474467740a98e7a1d0c1de83ab126a086c054801b000e0024006800b00662fbc24e80ad0bb2031c1458b52818f1cf43a185ad07560efc0dc8ab30e8231248de89a9063a143c0e080530e660a4404380cd196a1e048e5875f0cea223435c40ad8e7a1d0c49a821b015200cc5f7849d0016006c1de83b90476073439e8743237a26a40e080530e7e312c1318b1d06b20a5c12a80cd0fba228c3bf40a98e7a1d0c49a91bd135202a45f7801f18fd02a610d873d0e8624d43a08c49237a26a418e850f03821cfc62587330b6a0efc1dc83b317ee17648be807f001e00440568c15092a165c5a980a9156615ec0638399052e2c748c08b770c9e037c35d8a2f1112060c3b3813b22fd031e39e87410e8631248de89a9063a143c0e080530e660ee41d580c90f021d843af8379018d165e39e87410e8631248de89a9063a143c0e080530e660ee41d5829101921e043b0875f06ee031e44685070d7219d418540ada2fa004403f821b17ee176439e8743237a26a449a874118920c7428781c100a61cfc6258733015602b45598b5306fa0a443b080c9018e165c24c812504b2068c1e187b5184a1d9c32688890d751d8639e87410e86312418e850f03821cfc625873307721e043c1875f0ec2223440286bb0742193c1ac8b7723022c728bec73d0e8646f44d4893504360fac2df917d04361cf43a18935182a473c5a991d3811633328e7c3bd0756471e0f8828a87d7000c3a1873d0e8216b41df83bd07720eac00b8013003206e41208ab30b9a0fac2fa8c3322b603cc60a80891969086e39e8743126a000c8de89a90382014c57d801d0536473c4cb821b0ebe1e0406680c7092a01fc60a915b238d086e14d801d0e7a1d043a18c49063a143c0e087330b7e16ec3d087d5111a049c07791d30836176410d86b903c619d48e551d380061d0c39e85ad077e0eac8ad8013182a318c0dc80891565473e39e8743126a2bec14d91bd135200743a08c49063a143c0e080530b5a0efc1dc83ab000e0024006800b03722acc8e780cd0f021d7c3d0812723a303c41818506a39f1cf43a185bf0b5a12542478c14a39b1e844478780a3971d0c39e85bb0b5a0ee41d584fb0616472661980f50a0d0fae3a1873d0b7e0efc1de83eb001a0f9460a80d717de24d400f808918c5471e39e87430b7e0ef41df80d7126a16b424a8499182a09648e2c457091146f68cb91bb000a) (ReplayFast.packedGroup 6 0x30e10c81bf0e7e1cf43a18c4b0ab60d6c061810b02fa09544d480df16ee02a4077809d0b7e0efc1de83b300ba018449a8b1d01aa001c1cc827703b2031c14282010b2e07f21ccc443230d086639e874304aa26a406f90e116ed042e39e874304aa26a406f8b7707720ecc085864b05a9042e3d9876311521ebc3ae888b0e7a1d0c085825513521cfc625855b06b61d04624850f063a037c39986b70e121c342ff87ea833b343c2228c92818702a407787430e7a16ec1df83b902760672056c0ad07321d0c39e8753187e02a406180ef0e861cf42dd85ad077e0ee41d58005000e00340dc84f5156630cc0798218818714fc07787430e7a16ec1df83b90756447409a8ab3018626a2056c3990e861cf43a98c3f0a7e02a407783bd07720ecc1d5913f135202b488e8ab3018703c4079850718660c1c2cb80c2815b02a405683eb000902b63a1873d015a30943af87430e7a0ef41d583b3077202a4077913f024a26a23afc73d0e8616fc1de83bf013a036449a8c5f00ba0f0c58743eb8e7a1d0c1de83ab07660ee4077913f135216fc1df809d01b224d42dd85ad17de265c00f83eb09ea46dc63947538a461d4c220437786260ddc1d04753815203bc3a1873d0b7616b41df83b9076604d44d480df01c22ddc61282d50cc217242cb850701ea30cc1f484f48b2f0ee41d583030ba60c1a1ccc0a901de1cf43a185bb077e0ee40ce4255815203bc8dd419d833a086609a89a8833b1cf43a183ab0b5a02a407783bf036a2acc2dd80f301e230cc28384f70d42030a084c35b0ab61c24080d1b30d6d030e34c85c881531cfc39e874318960d6c2ad874118921ccc1dc83b301521d744508101018618145ff870d174e2dda061c109013a1d0c39e819d191e086487280ad018630941e18bee84331cf43a1809d191e04041dc83b30fe626a416880df16ed06760ce873d0e8602741d983bd020209dc58e85bf077e016c129893519be035406c90e50496093406d8285232234b20cec73d0e860404054875d11421cfc625835b0ab61d04624873317fe1c345d58b768213040404e87430e7a0ef41d98259230e09dc58e861100c2328a080c10902021cf43a185bb077e0ee410c83c3184a03844d48135033a439210cc7430e7a1cfc625874118920ee41d982190c96193c16a8b76843302a43ae821911421ebc39f873d0e86312c1ad855b0e661c2412a86cd0e7e1cf43a18c4b06b6156c0df83b3075605f409d83490ebd095639f873d0e86312c12c835b01521d74450855b0e661c3438485ff021212f4080817300ba111449a8031000a171442c8753106e095421f83558a4612e212acd0f01b633aa10cc73d0e863094085c7430e7a038410c41098e7a1d0c085810916ee037c10cd1bd135106761df83b90b761fcc09a410b820202743a1873d0e82312457285fd19de328400481732382345a084c101039a02a43ae88a10fba1cfc39e874318960d6c2ad809d0e6616fc2dd85b5077e0ee41d983ab03b22c74084800721c2192c384870d0d9a18143088b0f08d20014125824d0692036c0b281350882029c01f41098e7e1cf43a18c4b06b602742df83bf077a035449a805b052e0952080c0a90eba1cfc39e874318961d04624810b0c9e2ddc3a1873d015a30942df83bd077e027406c893510521cfc625855b0b760ee4080813913520f0c12c805d09320424225410b8e861cf4054875d015a30942df83bd077e027406c893511421cfc625835b0ab61ccc2dd83b90e1a04e44d480df16ee04041e1825900ba04263088c5f03b2007457d41018e7a1d0c1df83b90b7604e44d480df16ee16fc1de809d01b224d45f789970186076402d8b1c815b1d0c39e85bb077e0ee407080ac81871cf43a185bf077a0efc04e80d9126a16ec1dc8c5f003e02b609c89a881531cfc39e874318960d6c0df809d0e8231242df83bf077a1e7c44580a916ee02b44d4850f063a049c00d80e101b2309449a801d003e2bec5f780c3039a076458e805b052e0f0c12c84990fc1030e39983bd07720ecc16d82430c96176435d40ad8b760efc1dc81351116027439e87410e86312439985bf077e0ef40618c330a0602b449a80d9043200d401b8afb0bfa0c6c65086b902e60672056c73d0e821d0c62480c3186602b418d810115f502b639e874301522ddc0618c331116465c1dc873d0e821d0c62485030e660ecc00280ad05aa192c35b4101877e0ee42dd8139232e1cf43a087431892140c423873f1896156c0df873300762fbc24e85a50af22acc0808004818704140858004815320043db873f0e7a1d0c625835b037e02743a08c490e6616fc1df83bd062e037c4d480a90b2a140c2858c3317de46ec084810d1566141c1bc83a1034601fc06a893501861d0c39e85bb07720e6414d80bf15f6068c01d8ab3021244d2061c73d0e861d0462480a90a162fbc2818c330b2a037c4d4831710021edc39f8c4b06b606fc04e8733191e04240868ab30a0e0de41d081a30536030c57d803b18bd086601a803715c9067642387b70e7e1cf43a18c4b0ab606fc04e874118921ccc2df83bf077a19ec2838107156615e42d2819d00fe030406a8934815b1cf43a08743015a3122054c73d0e821d0c62483170e7e312c327873311161adc06f89a90b760efc1dc8135015202b60828103186619ec28340a9a32e)))) (q (q (ReplayFast.packedGroup 6 0x5cc26b819e8d6b027439f873d0e8231342ed83bf0b7e16ec2da85ad077a0ee409c8c79135a008c00f8125160224e4677916301b201ec002845701b6360c2a18d170a5e3112295c73d0e7e1ecc5bd8a35037e192c3a08c4d013a1ccc1df85bf0b7616d42d683b909a604e420d89ad00c20c74287805309c2300c03d84970ab2458c58085dd18f21aec092888b111a33bc451888f000a20a442480db088e169468b841d0a56150c62244e18e7e1cf445044d38e7e1cf43a08c4d09a60c6c18e8b01007626b2269c4090036192c39f873d0e82313404e87330b7616b435a89ad0a1e134c2ee8b01007224e414f849f10b21adc33a84f31872138440048a18786038461444e1837e156402e80cd0f0e1e0c405887310a21e8c2d284e1024d216604e849f053e1cfc39e81bf111a223c3c080cd00ba20060708c03078630a2269c73f0e7a1d0462686b5135a143c204801b037e192c04e87330b7616b435d80e1111a224c614888f109e0f0c42487a51806049c24b855901de134c3f5c4f518711ad6204801b037e192c39f873d0e82313404e8733006e00ec49c8b01053e127c2ee8d6d0fd6368435a8643111a19ac44783c30f02300c02e80cc8fd71cfc39e85bb0b5a19d426d84f318711ece39f873d146a192c3a08c4d013a1ccc1df85bb07720af418b867301be26b409c801b0fc22fcc1e191870f651f8624d85db0a162c1a3d9c3bf077216ec09c873f0e8219cc39e8a35078600dc01d8c031272077c02e8b9300fa030a3aec3070eb91ebe6b68cef09ba30e23b1c7410e7e1cf42dd85ad09ea165c5d886a706b11d761ac8bb08c27190c2f5c5cb0b9108662f585c8830b2fd45f941018e7e1cf43a08c4d0b7616b41dc83ab09ee0c1c61c85070cf603dc67e4061830a470403040c38e861cfc10c825880c30ee41d580610a0e0c1c2cb87dc815b10241e4406185ba030c1df83b90b7604d41d985b5030e02b4325809d0e821cf42d684f702020d643ae860f00c228cc3098a248ebb1d0439e8b1f1632184e33d87ae80c30b7406185bb0b5a13dc32580ad076616d41df8187077204d40808359030a04ec3a0873d00c230dc07a91a919e10d6639f873d16721ebc61c40618a1e0c440e0809d0e7a1ccc2ad835b0c26038438685dd0bb62284454875d0ec6222c3d986b702fa19ec58c8c1d15e62f9c02d80610fae0f0c48f4101813a1d0439f873d0e6625c44a689ab135a26943f583590ab60c4c307850302021c323dfc84f0f65184e18e8b8a87d71d0c3a08800815b06143a187410b7616b41df83b9015a09941f58c570a0e030c600800501b6184c09a874b09ee2c3c3df81d90fd61fcc3f088018b9a17da3f9c40900851f8639e85bf077e0ef406c87f30fc224b23f9c7410e7a19ec07a8aff126e007463347eb8e821cf45f047e1813a1d0439e8c3714322bca3dfc7410e7e19cc33683c30b8e0fd2309c0db0c250fae0c280ad04ca17541f58259000a036c3df87dd8c8617223dfc09d0e7e1cf42dd85ad077e0ee41d584f7212e04d4183860d0a0e2ce461c89ad0f5f03d467e43eb8baa1d0439f85bb0b5a0ee41d580050b92036c32184f7060e0fd410183c3237d02b61d987410e7e16ec2d683b9015a1ebc2ea85c90c860b441f586728f5f1d0439f85bb0b5a0ee41d98c5705a2030c339866d0b8e0fae1e183f5000a036c27b418587660eac0c283490ca219142e485d51ab506761d983ab069106162da83b3077e061439f873d0f7e1ebc3f085c7049a093c12887dd018e34a41f58265033a28d451686d9141d031e0638a2d141e052c4e547dd8b5a0efc1d581b522f602bc1fb8747822200121f5c7430e8234a468283eb219a345a1f5c6e1013a1d0439f873d0b8a214c3a387c103a6081c2ee821b189a1b64621419d8f7e1ebc0ce873d0b7e16d41df84690eca45ec68f80c7818e2a1c0a08bd2833b16d41d983bf030a02743a1873f0e7a096421f86210fd60fac30687dd03391fae04e873f0e7a28d45168a0f0db218346da47e18f7e1ebc2da83b3077e061404e87410e7e1cf42df83bd07560934127866d0b9217442ea828b0eca2ef4132846918020964306819d146a1f76622814517bd1efe39f873d0c8a1bca3d7c5b50b5a15123b3cca102e6345a3b2c48108811d7e39f873d0de91d4e2da85ad0a85189e3b287be87d7346c0b98ca2873344ac31a42558812010210dc09d0e821cf45ee85dd15b9031e0a2813f1561030e3219070815b0ef41d980c6815335541758da0813b1d0c39e85b5077e0ecc04e80a9030e28ba054c09d0e7a1d0c2df83bf077a0ee41d983ab015203bc06180d9227e24d44d480ad04b201740928c5e8433189c3088ca282170ef41d981d9018f461c13b40ad8e7a1d043a18c49077a0eac1d983b9015203bc061913f135216fc1df809d01b224d439f8c4b015a031c326864f184a2ddc1e18bef132e007c62f805b234e2c72063c0ad0e7a1d0c1de83ab07660ee405480ef018644fc10d89a8815b16fc04e80ad0b6a11a4302873d0e821d0c62483bd07560ecc1dc80a901de030c89f89a9063a143c39f8c4b06b6156c39985bb0b5a192c06340c3815a02a4077873f0e7a1d0c625835b0ab602743a08c490e6616fc2dd85b50b5a09544d4850f063a086432580c3161e11a430280c78e1a22843ae888b0d6e19d427b84df1865) (ReplayFast.packedGroup 6 0x1774580803912720404111809e8203014c04e873d0e7e1d0462680310bb62fcc2ee8b01007626b4019873f0e7a0efc2da83b90766061c16d8a3501be2dea018c031083200c401a809d0e7e1cf439983bf0b7e16b41de81010c66127c24984971272306460191c501a9040601880331b3a00d400d873f0e7a1d0462683b9076621c443b887310161f6408089ad00762c0418d821d039a041e16d82cb16f504063d1889118a235b439f873d0e82313439985bb0b5a0c7428786b9024e19d427180ef020d00d604e873f0e7a0a7414f8b01007224e2018c01b0e7e1cf43a08c4d013a1ccc5f9849b0a1600c44d68401103a213c43a863320c20a7c58080351271027e2df85ad077a0eac0804031806203bc39f873d0e8231345f9850b013a126c00d81c1063a049c3d3880b103e1002018c73f0e7a2fcc00d83bf0b5a0eac0dc8ab5237626b4018813719dd00c639e873f237626b45f9801b0e861d042fe823500621cfc39e8741189a0c74019809d0e660ee41d982db16f60b2c3f040318e7a1cfc8dd89ad0b5a0eac1df81b9156a2fcc00d813719bd00b639f873d0e82313404e83bf0b7e16b41d5803117e6176c04f801b001a00240dc8ab50216330c6778137135a00b449c8089091e306209bc73f0e7a1d04626850b013a176c24d87330b7616b418e80f3187213ec33a881b0d71042e39f873d0b5a0eac04f800b001a16fc1de802f127204062478312813f1cfc39e803117e60efc2df85bb0b5a0ef41dc83ab01ae24e404f8019002e04dc0dc89ad156a007c631808705162d5a04fc09d0e7e1cf43a08c4d00622fcc2ed85bf0b5a04046618d6d013e360c24484731831040639e873f0b7e0ef41df80d7127200c43a187410b5a0eac2fe848f238e042a04fc73d0e7e16fc1de83bf01ae24e404e8741189a00c45f985db198631e405e83c908ae3282018c0310e7a1cfc04f8939077a0eac080801506270a2c085c73f0e7a30648e98b5682031cfc39e8c19013e24e41df85ad075606e455a80891999028e4278784813f0efc2df83bd212100ce39f873d0e82313404e87330c9600cc2ec80a3232e26b418e850f0d762234447886f013e00bc49c829f021500c62df85ad07c2123a017c7430e820efc2df83bd01ae00c401785fc813f0404029873f0e7a1d04626864b0146465c4d6831d00661764399850f0d762234447886f0f02070404e807f053224e404f80a116ae306414984930c650a6614f849f0191040604e873d0e7e028c0808939053e1ccc3a08c4d0c96465c4d6831d0066176428786bb111a223c437810b893e18ca080c3bf0b7e0ef406c800701a9028e01980a308320402083c4fb187104061d983b90066028c3a187410bfa08d439f8dad0be9028e39f873d0e8231341df83b90b7604e44d6850f063a192c01985d90e661aec449884f0f4a070408080ef024e028c446888f1092222c45188290b7e16d41de83b3020e0f0c6018299030e036451a893901be007402e8b7b1602042c0614299813a125c39f873d0e660efc2da85ad0766014c8e08183146a15642d28447083a150c2948c44820f1cfc39e83bf077216ec09c89ad020216d41d98c2901c2470c51a4101814600cc203873f0e7a0efc1dc85bb027226b42dd85ad09ea1d0439e87630202190c35141018e7e1cf41dc83ab0eb9028e39f873d0e82313432583bf077216ec09c89ad063a00cc2ec87330a1e1aec449884f0f4a223444788030e8616b41d58bf30bfa17d42e385cb0b9a173c3369181164246a41828c011762184460180a309f60d62051c73f0e7a2ec404e82990e8231344d6850f063a070439983bf0b7e16ec2d683bd01de049c00f893901b2035c0368a3506ae13cc1bb80a3023d00ce39f873d0e82313404e83bf0b7616d41dc83b3020e060c0198313027226b40808bf30bb631e409291c119dd040639f873d0e8231341df83b90b760c4c09c89ad0a1e0c7401983b30b6a041c0c380530306192c04e87330b7e106c002815702b6036c55a8c45020219d432185d10d6e19ac351888b07860f744518c03183220a424b854d083d0c4e01983b30b6a0efc08381830276192c39f873d0e82313404e87330b7616b41dc801b000a45e40ab815b01b62f7c55a8c45026a04041b981bd0ae626b433a831d0a1e1adc44488af0f6a1f840cf8bf301e610243f54033877e1cfc39e8741189a02742d683b90756465c4d683130016002400381b9156a00cc5f985db19de03c41818bb080670c4c004800d0e7e1cf43a08c4d013a16ec2d68033160213d42ee87ae86271cf439f9197135a1d04626809d077e16fc2dd83bd06262fcc5fb841b1602004c50c80d71271041e39f873d0e82313404e83bf0b7e0ef40839197135a134c18984d717e603645fb893914322c02269c73f0e7a1d046268107232e26b418e8a350c960274399801b09a61f845f944d78e7a1cfc0839197135a28d41df85bf0b760ef41898bf30836138400980d700e90c4e39e873f232e26b43a08c4d063a192c04e8733077e16fc1de85db0fc2007c09289390fb633ba083c73d0e7e1ecc5bd8a35037e192c3a08c4d013a1ccc1df85bb077214ac5f9849b0bb6142c35a801b0fc210041cb839f06260c6c18e8817103a20645d88b01135a22bc427888f006a04d43da88930f0224e4077810d020e1acc0668c39156a)) (q (ReplayFast.packedGroup 6 0xfc43eb87f2957716d42d6854095731d9455c47678ece1d8c55d4ab98ba22ae255dc73f0a0e1d9c3698ba495730eac1dc83051b82356c6de8d8705d6141c3a0873f0a5a2e945d186d30cee430a55ac7430e7e027461e86d3179926764ce8ab38e7a171c39f8a9b8de628d61a386511ab528ce1228622945f443c0f64a258e7e1cf46058c0d0da2301250cd10703d91e1639f873d0f0a1d8c5e586d11791283e26e8cf493e3225c3e081d2935b347c8778ca68f0b1cfc39e8785178d26766668935122a003c8e0899c935736a425d85ff21a526762e587410e7a16d42d683b307560d242a2824f04f2267416e86a7099e37046ad8d9913531d0c3a08d1f067614c425d8bcd179e20cc2ee908a933b0ecc1d58349049e09e42d685b50a8a3704370910d21e6342248ac7410e7a16ec2d68914903f1d0c3a0881e932f356c1748cf492730cec68b493785d2340249ac5bb0b5a35d448fc4f3123d206e007881a923f0eac1dc83050e7e37046ad8dbd05d6136c2838b9f0da621c636890c290bb21744388d7c90bb136c42e491984f242da48ac59709ea1a9a450cb8d0cf23022448c7430e8230c433c8b9a911b16ec2da84cd0e8236646ba8db909b6131c3578c1a911716ec2da84cd077e0ee409a85ad09e635f467e8dc5098e137454d8b9501e22672438c4df19cd21663a188588fb719e4861474b8fb6338c176874a90df1ebc3a187410ef61b4c56b8bd50bc22ed23bdc7430e821cfc3bd485d89ba33f242ccaef21fe2f8a3d7c7410e7a027457287af0bbe2fc2424c7411aea36646de87d909b6205c33c8af121fe2f923f5c7430e821faa422c5dd0bbe2cda40fcb511576178459a481b81b6069409048178e821cf404e8c370bba2bca401c4390c41200606d81a502dd1fae5a38ab90bba2d1236bc6d70dba00b23f0d0d309751f663a187410fb244045c185dd17091f6e175874a8153355405490b68fb31d0c3a08acd159e176c56347d3a19207aa3dacb9b159617745ce47b395d62bb42ed8ade8f5f1d0439e8ae515fd142e3a0873d0a151e9e3a18741167e2cf42ed8b308a17142c3d386790cee2caa3d3c73d0e82142c283867b16911e9600781a501711e1e2ed8af08f0b30b43698c2e8f0721742e246e78cfa1b9a3bdcc4715f217845f647678e7e141c5be86d116fd1d8e36f86d900591d763ae8c130da630423aec73f0e7a2efc5e186d117811d4e58486d316351d3665884451b6914ce68f85331b811ad65fe8bfb0c1e2c32359ca4d123118ce0c5809b00021d343bd46118cba1722295c2ab01a9145e2c187308a172cb45aa8b4689c306843da88af0efa1eb4064839d02f9135e254855f0b85134e39d8632893712c406a4497852618c2249c6690ace1c5a223c73f065619943634187838e061a20fc35b0e150ffe32385ea87d7169c2d5846886ef144c2c384a30b850d6600780b086af169442281a286270004889814e830b145c09a410b801e470201ac6470de500ce3e981ea805b00b41898419006900b6019873f0e7a1d04626809d0b7e16ec1dc83b3005a0d5c61481850bb617745f98b01083600ec4d680e302150d5e0198914805b00b4189c0330b7616d40c1c4cd0795041e142824e805b00b40098409020e001209bc7530ebd041e019873f0e7a0efc2dd85b507720ecc09b80db026a0b542668106826f00cc39f873d077e16ec2da83b9076604e40c18136830b00cc6ce873f0e7a0ee41d982d5058e2dea018c7430e821734866402d80620614203802c820f0c4c5bd402d830a00b4018873f0e7a1d04626809d077a0ee408385dd16020c6e2048242862726b40718c28830b00b439f873d0e82313404e8bf30bb60614083c0331b3a34e439f873d07720ecc08341858e8200c43a185cd0be9030e18d821c805b00c4019873f0e7a0efc2df83bd07720ecc016893901ae035420483c900de01f616a81e0805b00c403e84090e7e1cf41d985b5077e01f40618187146a027405d802d0e8231342dd83b917e600fc02085db026a08d48e087668187006c04e849f053e070c01883cf0e7e1cf43a08c4d00a603343c3880b103e030c5f985db0a160ffa061c409006101f603e873f0e7a014c061803517e5030e39e873f077e0ee42dd8139135a1d046268101013901f639e873f077e0ee42dd8139135a0734018809d0b6a0ecc0c38a3501c2037c6148b7b00fa016c02e8b21180607641e18b0107d6061203ec73f0e7a1d04626809d07720eac62f8101003a2fcc58083c3192e030a018c0330e7e1cf41df85bb0b6a0ee41d9803100fa04e40c38137935a28d406f810b85aa2dea04fc45700e901f639f873d013e014c2df83bd077e00c406b89390e82313404e85bb077204e44d6810117e6042c00e807d1601042e0188c7e8203143c24f829f0386176c00f80cd08021e1c405881e813f00b4002802d00661cfc39e83bf0b7616d42d683b3030647040ad84cd09ea311461484b5187100d6019873f0e7a0efc2dd85b507720ecc09c89ad22d60b5461480e316f500c639f873d0e82313404e83bf0b7616b41d5801b0062176c2ee8bf3160200d401d8039135a24e40e0831d0a1e127c04f80cd0f0621cc3d1812701de06e455a80f30fd501f6019873f0e7a0ee41d98a3501c2037c6148b7b07860b6c0ec807c813f1cf439f809d0e82313401885db17e6) (q (ReplayFast.packedGroup 6 0x7cc0f18d870a5a16d42d686cd0a8216fc24387eb0e861d0439f873d07660eac198834910261f5c66687a504f2091485b862305ba1aac4d5481383e61d0439f8c11181e172486e86431b711d7639f873d0eb902a62dd85ad09e6078c1de83b9075624d418280a9049e09e4145881b1aea078c3a581ed0fa2210c40983ab07720c142dd85ad09e61d0442e8b9d0e862e6c86f83d88153078c2dd85ad09e619446ba824f04f202a46e085ad0b6a19442a287430e821b843c284db1a4e0cec2988bcf179a1774891493583c646441a38934959b17fc6d448d7a0de1fa2355c4cf0d55203e26788d68fd707cc3a0873d0b7616b41dc83ab060613d435547cd8e821cf440787cd07b61fac0f6499d868e1bd2329cd631a9e1cfc39e85bb0b5a13cc4ce83db101e22643f48833097612dc291865305720cc43b186f51acd194e25e87410e7e0af43398d5f0d5e194c61a4abd83e6172255bc33b0a622f3c86e8bd0953707cc8844a99a0ea0f5a52acb5f0271074616281d0815302a46d24a3589c60f6a49cc1f30e861d042fb4937926e359a490ca6b01122442489c00d0009240e52a8089120d227654c8087124d18ce0268632910b1d0439e8885182e141a442c6770cfa2e42422c00b000902a649c80a8903f29c40448912902f1abc34047eb899e0b74353478790d222122cbc869113907ce2cb83b903e617342ea83bd04821fac3c384cf001a10241f8459783e6205c1f3859700fe17541d583bd0516093c3c385d11b7a356c26f8cf5238246423f5c59700fe07cc2ea83ab077a0a2c127824b0b9a0efc2df83b907be0fb440b823b0482098c00280d5007e1fac55b4817903e07ca3d9c3bf0b5a0eac0db80db03711e1e2cb807f03e617541d583bd051617442e683bf0b7e16ec2d683b90496093c3c387b304760904131800d01aa0014422881708d62a6a422c3bf0b5a0eac0af81b68f671ecc0f983e3103f17442ea85cd07720eac6de8d5b1b320c1417587d88f6707cc2ea83ab0ba217341dc8dbd1ab6366418282eb0f691e1e2cb807f03e617541d583bd0516093c12585d10b9a171c1df85bf0b7616b41dc8787047609048d190bd04c6003400280d50f66205e1f184f7020a00fa3f5c3bf0b760ee406d81348f671d0439f8dbd1ab636646dc8da90d5e30d437e87a79af237023c3c1f30b9a1e1c3f583e30b2e01fc2ea83ab077a0a2c2e885cd0772356c6cc87b30f4e079418287d88fd71d0c3a08ae9180e30242ee8d988f0f17341ef83e90f0d07ce2dd85ad103e174c279859700fe171c39f873d077e16d442286f30de20d1c2a1917b10e216b42df859700fe123c21e85d30b9e1d0c39f87eb03f207cc12286231b321ed440b845703ba1d046de8da9194e34fc33c8253162d21266de82ed19e91fae2cb807f04961fac56c8a35152a021c4904845903e174c438881f108a093c0fd81f303f209342dd85ad0ba613cc2e785b5157a15042a28acd01b6240c4244acd8b5a16fc2cb807f091e10f43c3859700fe2b641df85bf0b760ee420d813500792af62d685bf0b2e01fc24787410e7a11043c287d71b9622864508c0c908b207c2e9884510e321646de484587660eac1a485bb0b5a207c2e984f30b7e165c03f848f0e861cfc43881f903f6091431188450fae1104559c16500091e1e3c38d98908b1d0439e8c0d18122e3442286791b6121c61d983ab06920cc42dd85ad103e174c27985bf0b2e01fc24785cf049621c43eb843d08822b640b18a9b8fd628d6045809311cd21c63a0873f0e7a30346048c0b1b7a370433c8870922b19dc6de48d78d4e0b7485b481f8b2e01fc1d583bd0516093c51a8ab30b2e01fc1d583bd0516093c48a83b30692036c55985cb122a1cf43a0881f099e1a9c16e859700fe0eac1de828b049e0cc46ad8d9905761fa444c87cd03d6084c8728c7e903f165c03f83ab077a0a2c1278a350b2e01fc1d583bd15660a2c12789150b960ecc1a480db12062a6c46b8d990e82207a46bc59700fe0eac1de828b049e092c2e58d5b11ae3664350878691af16b42df859700fe123c2e58d990fb207943d987d70116024c21e844115b2058c46b47b38e861d043d94ab3956624d255bd1911ab51ed63a187410f6926764ce8d6295370ef41dc90e50481240e2df85bb21ca106a422c7430e7e301c605860f16211fae03f87430e820efc2df83bd16762d145a38a510112366448187eb0bb6035c01c8b328faf1f5c6ba481f903e211455e85db156d267626d8d4e8f0f1d043c3899c944b24440438a6a935b16b42df807f091e37046ba8d8710b2222e2398a2490b3136c6ba47878e82216487f87868faf11cc6c345978b2e33323d4cdbd21c635d22cbc7d7050a092c39e85c70e7e165c37885230de60d1c19885d30baa36f46ba84db097620e441a884311061fb43d482b9135a098c1618d3e8b2f1f5c66691ad00061f5c2e985d50b9e171c3a0873f0b7e16ec2d683b907660eac142824b049e0d240b280db02be13cc2cb80b9016207f4243843f2356088c168888a933b21645f285dd15c122360eb87c18b8a46643e0488b8cda223444547d78b8e1cfc39e8a9b133a1f5c8448ccc95731d0439e809d1886177457b47d7933a000c6668ab9223a2aec24080b3157610f42e883b900060efc2dd85b50b5a15140b280db026a093427b806f2356) (ReplayFast.packedGroup 6 0x49e0e081268e131cdc384470d8e6e1c32382c7370e091c2e39b870a8c631cec31847fb90161fea40ec84f10811ff6427881c8f7b213c3de40018ffa00023f7c7fd0fdd1e6e3fe879a8f231ff43c847778ffa1dda3b7c7fd0edd1e6642187988f1f210c3c7477590861dd23b6c8430ed920ae439882a8fcb21cc3f247df90e61f7a40cc88f103120fe451883e9053228c414485390d221ea3d5c8690f551e36434878c90a3220c433477391061dca425c89910bd1dae44c876a908f225c43c45c590b617122d2c8510b49201e42585a4900b211c2d243a1900e0e823acc805074100063ac8000833f06f40cf41a1837a0682065c1c30195068e0de81a28a2f1cf428b44938e7e124a41cc741228914ae0e5852a8937072c24d41858392061214cc1c3053120de39d91b890470c9c8c0480f864e44ea06cc1cb01b1034e0e580d281af072c06b40d5839603520dcc1c5037106d60e281b48c7f1d0c31f463d8e8618f231dc7430c7518e63a186388273072409c4133839204ca09ac1c902691c6e39f871a8d971d0436547318e7a1cc2364c7410d911b1e3a086c6836f07140db472f8e7a1cba396c73d0e591c6639f87188e2f1cfc38b47158e7e1c52404c1f316a51f5644787d490070e842d2915710111ffe2e289f110a51fae3ff83a08fc70e8440588088fb7069405946e7819e01da36bc5c5212a216c42b8843110620e444d86e70975124626d86d6891712442d5848a8faf013c41147a9a18e356a1dfc8af0fc500ce1df80330dc3191c55e4033806635d2054c45704ed00ce05483bf006616fc2d688710dc2123c66684410a4614fc25d88811a3d1b860f98855020e0b7419890c30576148c3f48441113211ac88546aba0de1f0a054c0330fb60efa019cd75077e0eac1dc83050b7616b427986cd015207cc3a18741077a356c4018347049e0a2c2fa85f710360fe4103885d0e9600ca1dfcd750b7e16d42d686e1077e1aac24787a9087a11042a28935015211546ab81f30e861d0439e85bb0b5a0ef41dc83b3075613d435385f72176115c13b824a8f5337040f980a90dc20efc3d483011aae2d4c2da85ad0a8216fc355848f07660ee41698d87199a36e469f852d08e60b145b447a98b6a16b42a083bf0d5637042dd85ad09ea16fc2478d87199a283c44546ab8152355c2df85ad077a0ecc1d582850022041c12583490d56121c878827708ae00140b2843e8d570044329815f00090efe6e086e10d5616fc2da85ad077a0eac1df848f0516110412785450662059405487eb1272184c1de83b91b72439411c90bd159a42621dfc6e10fd602a40f983bf0b760ee400787a901b6069455e8a55101d1ea637087eb0d561ea423580a90c261d0439f85b50b5a0ecc1d585450692093c13c8a9b1abe2adc68447a9801e16d42d6844123821512355cdc10dc202a43558d5b1b0e14b43d484cf0fc11ea60f987430e821cf435382dd0bee081c3e946e18dc21ea46e085ad0b7e123c21e84550882148c56688710fc11ea62da85ad0a8216ec2798dbd135a3332370c8370dc102a60548d748f0b0cc436dc2510499194e1428011017102a632981f30e821cfc39e80a90c8e00d437886a50d460cc429186d585ba133c86140a9815216b42df86db091e194c6e08ccd0daa133c3c287a90a4611023d4d0f113551e163eb8d870daf14b487d46d59b821d0439e86a705ba0c0436a8a0f0ec61b5c3f046db8ca607cc054828510aa093c16e830106621b566e08a0f2186425436d86d50059194e42c87850ca6110429187a91b8214fc4388d1f199a12ec440c04d0ea11ea63298acf015302a46ad465383e616b42df848f08d6194c42a82dd050a093c19888370e7e1cf46cc8dbd10e21ea429182bb0de21fa432288991b72220440b46538152194c6aa485981521e146ad8dc10fb736f439f873d10b21f6c66687d721f6148c4ce906c8fb716fc2d6848703e60a1442a87db049e0b7483683310f51221644287410e7a2282567c1f307720eac142801110aa02e48d6810f060d247e135824c8fb707cc1dc83ab10aa1f6c183483783e60a140088855040234ec00247db850a1e923c2c5bb0b5a13cc36680a91ab636f443887db123e1e14127824d0a460a144d584bb199a09ac41b8ca710d226a60239102923f0ee41d983ab0692247c1838935802a470248fc33103e616fc2d68855091e1104291816502c6430c424801502411f6e36687410e7a16d42d685411b0e1e14296833118561f6c6174855850a00441024813868e093a401c6511b811f362ef8ad68dc316ec2d6891e8d57180c6c340a9815207cc2e486471b8235d405481f30d56172432381e30fd616d42d683bd0756204c127828b0dc2110408585448dc3093c13c846b0f9a226442a85c50e861cfc37088031599204e0f180a903e61fac8c880db0d561724321873f0b7e16ec1de83b91b3236e4409846b0882148c8788da921ca26ac37e8241083631fc1e8821315c5204e05486ab03c61fac8c883310e821cf440984410a4643ec26786a705ba42548788acc9027036c2df85ad2102123a407c1170d3204623d3c6510ebb0d1c01a46ab8d5602a43ae8dc1006b1cfc39e80348ebb1e9c355c0a91b32078c6c3852d0b6a16b436685410b7e121c3f586ab0eba1f5c666824f04f220043a0873d1a3e26a419d880e8d57))))) (q (q (q (ReplayFast.packedGroup 6 0x14b4149830d077e0dfc23786d304f6430c61d8577093e22cc392446f86fe19d43a1873f174a30f434c849f185a125c2bb886b229e1c921dfc7410e7a00b4621864f0c9a436415b430d806604343238dc10a5a16d420e85ad0a821d0c39f86230c4207cc39e83bf12660c3428343bf80661cfc3a186210c46107408686471b8214b41df86030c8636e42da85ad0a82110c3a086d304f60aec49787ed15b22094622846b085d0efe2da85ad0c8e15040f9873f12622e94186cad923561a64009830c85271d0439f873d169e2d2c5a6827b8da64372086c41d18aa1d0c39f86230c4200cc30281f30e821cf439985bf0b5a36f4624848d199a2b6461b81e30032306c10083f307ee133c62b80ef021a04541df827b1202236c4848907117e2414485846f08ea0e0428782930c5e17643578db9078619cc2049162852721ac43a914f105a1c8c2a786d3218509ee302873f0e86188431185bf083a16b4624848d199a2b6461b81e3006607cc60d801907ee315c077810d022a0efc62a87410e7a1ccc13d846f08ea024c45d88eb11e223b4477837f063a143c37f427b8c0a1cfc3a186210c4616fc20e85ad189212346668ad9186e078c01981f3183600641fb8c5701de043408a83bf009e094422187410e7a248c47289251186249c149831d0a1e09ec3ce8127115e3134653427b870209ea37fc293092e21ac43a8877229e1bfa1dfc7430e7a2164481808b113a0dfc1488087152e127c318886b04f70efc13d490398aa1d0c3a0873f0e66293c23784751206022418e850f14a6295c14f863110ea46bc41681270ab602f44d98071194d293e3a187410e7e1cf43998b43167a2d0459f849f053e18c4435887510ee453c527831d0a1e15f41c086ff8fc620b437f872298af0ee41d58306989331146248c378e861cfc3118251006642f40188d991ab634fc61b8c5183a6312e85587c2989300cc00981f307720eac60d8c4918960fd483c8113060d31363a1873f2139312e2048032989307cc01980130402312c01983bd07722ccc624484ba242212c2f24c4b80661d0c0f98741077a0ee41ee85f5189342f41214c458066004c0f983f30e7e1d0c31085bf077a119c20480d9016930fe83981ea8edf1dbc40a48b3892e32ac4594c398c861332618c223186130de0f9820f042e081c6ad8c3118fd30ce22e843c9863002c1004c2f98fe36641098d5a985730ac63c820f18e130ae10682171aa930a619286c8984b02bc60c4c1d854e18f260dc019040930661c881b6807700ec1968138982f146428883ee982b02e40598c13854a0362608c4df0975303e1128be30406077c18f838b060d30366778ced0781302e3bb882698131c248d8915c980f0b741014c0585d607aa601c2dd2129207617881ea8ff320743fc4c01875e0ed416a4bff85da0aea5fec1b501712fee1b282a107812eae37c86f30ac22eaa5fcc2eb03cd2fde17582b697eb147409a4bf3855a18f25f8c2bd03bd2fbe1758b7b83d6081c5bd81de97c7173c5f14b5189be2d425f6c4db07b12f9e2b2846897cb12941f94be3844a08025f0d1510e452f7e193824097b311ac26783f097ab08cc5e9c2cd03bd0d5625e8354979712b42954bc9899e0fd25e1c44307992f0620c83ca977b41fc0e94bb58dee1bcc1c7851697631be437883630e352eae1b4871a974f0c94363430d88120fd2184c30d074a0c225d1c331214d2e5610981ea9717101c1e44b87865e1b1a5c2c6f70e360e8c398486590ca467a5c1d0a116752dfe2e7822905ea080a5bdc2bd056d2dde255863c96d3129431e4b6787f20f125afd13309711c7638e868296af131c25b49ad8a5e26b25aac2ed16412d4e00c8b3296a30bc407f4b4988120f2a5a3c40307e52d162e6840707e52cee10681d2966717345994b3985e207b259bd14b01fd21763de83a08f0f1e1c42e4821904210da443c88f110d2cd63de87f89667101c1fa4b3188862cb625e83cc9657148c25d4b21858a0ada58fc3f9097a0f2a2f0c6810bc207aa58ec3f915e32bc41e5467f8d0219fc39a837b163722443914b1787fa0f62588c52f161f131c25c4b0d8d5e195a583c88f0b892c06239843310420f6a57fc3c9079a0fe457dc4bd07b22be687c84b695ef049407e879722052bce3aa87ed056d2bc625e84b695df0c841834aed859a08840ef4aeb856e038c25b4ae5858e0ada571c4ad01ad2b7e37485c895bb211c3f34ad788e641da567c3cb07f20f6255bc2bd0cdd2a6e26d84df1e55295610b81d2941f133c23583f693e314bc1f983f508d6133c4d6c437226621ca4d5d0d70f8d26761b6871a92e70b0c4504939898e0b1c84f48af817a421c3b9806691470b14450c2b71137428c0eb4899858641f244bd12122361a02448c82d1169223e86b84b691170fe422183c8910741bc1ec4881856e1e5407e487b881221e6006803e90e714bc25d4871802e4702434c47307b5219e318885f9956201a42ec68309761c7429186f889c306fc27041098e6e042242dc737236921668b78972892f1cec24b48579122027220fc737083d213e39c8bfe90871d048c14841864242ea405c74122811aee39c86ba8d731ce435c417d837e05f2390c7350e411c8e39a87228e3f1cd438f46b78e721ada383c7370e0d03360e180cc8193070c064462f8e7618ba31ac73b0c69) (ReplayFast.packedGroup 6 0x1cf42978a2d134e0c74287810884b324c412c450b84a21d0c39f90670d6911be13c842f842607a21f0d0690eae429486883e1085d0f961f2846e892f07cc3a0873f0c86125a237cd870c0600cc0178d8703e6429483490d521a21d5c25e84bb099e0fdc2358bc3085d0f962968d8687c311ac18d83f6805f00cc01780191ab500be0f987430e82078c23785f70bea00cc00b801307c20f9401791cf150e36f41dc83ab03c62a1c18585ad037222142858cf5199a0bc43d38a2488df00cc0f18d870b7e16ec2d683bd07720eac00b800d002644d40dc80d7048211bc1fc83e107ca2a1c185877b0f6a32d46318cd504260bc43ecca39159603cc4b447b587720eac0f18a8706161f643da8915042632141788c66922b28fc574808911f11f661dc83ab03c60c2c2dd9135006a1f6448a8cf118ce33f430082130cf6212a48ac2f101ee03d46428213129d1f663a187410f4e2e3c56485dd17211e9e2838741122a207a3bdc3b90756078c543830b0b5a06e43a083bd0766330c6068da1110a0bc428389210cee207a237c013002e078c6c38ac5150e133c2378cc30f4e013c6d2852d231911be0f18017158a2a1c1de83b9001a09040f9846f0ef61f62237c1e3150e133c6c381f30e821cf416e86a50c8e24dc301846e958b0ef41dc81e3001a090400b8d8707560c2c562874b0fb12b160f18035077a0ee41d983ab1b2a30346d0860105e244848318c2f03d52ae617482b6956b0fe41eb4a97a0fe2cea543c7410e7a0ee41d583030d4d29be278830494af2f4409f8a2a94a71de404c46b58e861cfc35a4a4fa0d610ba519c019040527e685289b3a1260ada4cbd1710009262613c824a9267062413c80b892630274306802c925f0af425e8672924f1204329490b89be1f82484d0a103ad240e53e8a6501ea2552461c6d1150d22be22b843c90df1804832415782ae00121e9c67707a5219600c83f48fff0bb444b47cd8a461bd23d7c44301591dee1bf85c88ec719d4390475f8c8e13da3aec5bf0b5a0a1424646178016088c021431b899e12ea12ac1f30fba36e210dc0351b5104364328616806b1d0c39f810d21e20c6c1fc8763006a360c10d8d930c46091446187af0ef621bc36987cc843707cc2e490f1006a1d7c3ae8d8f217a34cc3b18d8306361d041dc83b30c8a362c16986af058a230c5ba8ac4826f003412a4035806a00cc0f9831b07f2043445783f50b7e240c87885ad091a11ac3b187430e7e16d485e88c3230e188c2218467048a04dc48487ff1a72150410d47ff806616fc48190f10b5a123408688af0e861cfc31182510ec60a1405388c304aa00d461587fe921343d46584137821a1d0c39f8623048a07cc2e490f10b7616b43238909026d00d601981f306360fe408688af07ea16fc48190f10b5a12343a1873f0b76180c3118dc1048a04dc01a8909821613da483c20f03d11dee1fc87410e7e1dec2ef85db15f9240e18d83f9021a07cc45783f291db088c0ee476386360fe40f987430e8217d218dc31b006200ca299c2cb03a90c6e6cc831b0ec6247c87885330eba1d7c85e85d90e861cfc31182511186086c6c98d4b19620b14025907c918742f401990f1021a07cc2df85ad077a0ee411d8243050a07c4204890286371d8c87885330eba1d7c01990bd0bb207cc1de83b90b92190c6e388c30636086a3b1c7430e7e28cc086475d8b6a16b42a0875d0a8514ce086873f0e7a14cc47685330bb243c408681f30b7e16b41de83b9006642f48c3875f08ce22bc3b18243047610241428903891a0fca3b1c10d006622bc3a1873f0c4609442da90f10b5a150c85e85bf0b760ef41dc8763050a240c08580d9026a1fca3b1c10d006622bc87881f30b7e16ec2d683bd0756123414583f7040613dc089876292070ee41d583050bb20ef411d83b305a616ec2d6800504aa036c0ad813909ee1d2c3da8903120b37144518d469207141c3a0867713f2262c06f8b5c9203083c0e988efa22a07a2431d11110c514ce2998dc091db19148d482450de523ae1a3891e91b7081c5f8421b91da086a299c10d006614cc3b1c8af0009086e10d8763157114ce08687430e7e28cc29947f180061d9e2da83b322f245da299d0f10d9a2aec00190bd00661764086891f232a23ac0b587f111da417c3b38dbd1b0e19e429988da91db1d0c3a0873f11da1d8c3688bd717b6177456d48ed8e7e2ad446d85dd15ea1b4c56a48db8e821cfc62086d3179d1fc603087f111b523ae001803303e60ee41d587b3050a02bc18283f70ece04443a547f18e7a05ac06387f11a45236e3a0873d18861d8c5ee48c3821a1d0c39f88db0c46091446148db8d9a43c408687430e7e16d42d68623048a150446d48c38ec61cfc39e88c291b71cfc39e8bb317d61b4c5f448c397721b445db48bf95f20f6a459cb2b088122be1de83ab00260064145475f821a1d0c39f8a330ebd2276026875490b300341fa410d821a2af20c2c26b0495041608281848dff043c0da46998072035a317d1b11009125e33584bd215111d629684ba88df361c6e083bf8a5a1f821bfc69918ad0c364c480f314dd0a4e5938b230da22c9213dc047115d043608690f11b0d043601981f3021a0b7460d8d5b05ba1d0439e90c7132e13c4353410d883a18143a187410b6a16b408686750c8e190c6e085411b72)) (q (ReplayFast.packedGroup 6 0x1ecc01980191b82093456c91a502d61b8403086d30da2329c50381731a3d1b8604f802c8ca3086c55e86430ca21b6e6e086fd1b711ad6129888c8ca32af43218db9157a190c1dc83b305aa18b62dd85b5099a1cfc31645f782822832285c0470ea90f8632c84b90333435c43e415783ae04464d584b88203115c5d74031840e077a017c7410e7e12dc49782b6805b0664080802d006a16fc2da846903e616ec36d402d806600bc6c381f30e7e1cf42df85b50b5a0ef41d9802d0062036c2a1865122ee172437a864506620f841f983f7022604440ab8653040a080c12283e58d3201ca1f0c5b501b616b42a18d87043618040ab8c030bed055e2dd85b5099a1cfc6af8d090a5e131c86e8c20806300c4019802f03e616ec2da83b907660eac0ab85c907ca204c323864507ee1d741838cf9099a0b543a584c7058e2d620abc031006600bc0f983b9075619441f28ce307ee055c18385f6805b00b40188d8704361804019802f03e61d0c3a0873f0e7a0ee41d585c90c8e142c1f2830707ee17dc3a58ce31752194430683470f9a0f82285c1f30b9219142dd85b50b5a0ee41d980db0a8645dc26682d50a160ee41d982d51b0e1d042978d23098e0b1c5b6450b8e82307c51480e516e500b60f987410e7e16ec2da83b907661724322802d01b645dc26682d51462309c0728b78805b07cc2e48647005a00c43a0873f07720eac1f28cfd060e30d433e8bac892f15f41c091748063066401884cf217e055e0f987410e7a4562018c02f01de06640ab8031006607cc3a085bb0b5a0ee41d586e109ee0c1c1fa8aa5173a1024078913513450f960f985bb0b5a0dfe3af85c882af16b41d5815703690c6e4e080f1129106764db80f3128501b616e806b899e24e2018c1f300da44f4036819d00d60dfc0778d87043618041f28abb006205ac19884972132371a018c3e51b0e34a4028852f00620c6c019802f03e60ecc1d583f7150e1d74629403180662aec6c3821b0c020f9441a88310eae428421a84430f5e01ec28580311912098c6d28a551a9501b607783b907560c1c019802f03e603bc2d685bb09ee0fdc235819d06fe01b46c3821b0c020f9439f86b51b96137c33c8b9f10ae18343078b89160a419403787328d6b00cc01781f301de16b42dd84f707ee17dc0ce806d0e7e0ee41d985c90e96191435a834705aa09341288263120a19dc5cf8d4316b5067601a81f30b7e16ec2da8469033a1b6e2e48645099a0f3235ac033005e07cc07785ad0b7613dc1fb846b1b0e086c30086511a12358c02886b48bef00bc0f9875d0409067603580350b7e16d4234837f07ca361c3a68cb11576012c2fb8d29033a14bc358ca17152204fc5dd45f780d62aec1bf83e50bee05ac19887550fda0ae415d8bff0c9e0b746e588091b8d05664d88a45028a290a035c06b005e1cfc39e81590ece1bd20acc02f0b6a0ecc4cb406b8b6a0ecc8bb810102b21b6c1f280ef06fe46541de83b907660eac358806b0e6622641318d488e670f940178d87009e336413180b11a960a1449b89728d6304040ac824c8bef01b41f2873f0b7616d41dc83b30bee125c6e382d5099a18b616384c716dd17de077873f0b7616b41dc83ab09ee372c18384df0cf22e7a1bfc0ef0b5a0eac0da802f0332055e0ab80048337033c01f419987ca37020cbc3470499055e39f873d02c2057c37a4101805e0012036c0ef0b5a0eac01691bb00da06e40da810106b6065a080c0350b7e16d410d825908d201fc029809d005a183c0178d870e7a1ccc0ab8071129a001444281c10a1e058424f8101053228b43d38ae70a5216920abc73d02ae277a0cbc0350b7e16d410d825908d204ec03f8053005a02741f281710ab605f43d887bf232622a414c87090c9619340cb806f0ef5065e39e85bb0b6a1334494406d806a16fc2da821b04b211a4029809d005a183c1f2873d0e6617dc036819b12ca25344b881bd06b6156c0be806f0f621efc89688c9232622a414f849f05321c240cb819907421ac4402419b80da17dc01a85bf0b6a086c12c846900a60274016860f07ca1cf439981c1063a143c0cd837f032e06643da888506b6156c0be87bf225a0e843168804910b277c03788d48f6b361c027821b1262180404490648f4f156c2a98a15078628821bfc053148e272c037835b0ab623c40be81010f7e2a3c45483c30e12193454f419b80da17dc01a85bf0b6a086c12c846900a60274016860f0e7a066c52389cb00de0d6c2ad88f102fa0a648c987b08337143c18e81c10b7e16d401a821b04b211a4029809d005a03bc39980f101e6141c3bd806f06fe0a7c24f82990f02464c8aa819b0d6e19d462b419b8e061c043ac819b100d0dfe39e892d06fe2af23bdc5bf0b6a00d410d825908d2014c04e802d0c1e0f9439e85bb13be0d6c2ad817d0f7e22a4384864b0c9a133458a406d8b7e16d401a821b04b211a4029809d005a183c0778033005e1d0439f873d00e201b4523897111f603c407981010a0e2c64585837f07ba0f0c3358b1301662c54044864d19a117de2da83b3027645dc09d802d0b6a16b42a1877b0bee19346c38051043609643008033005e07cc39e89f10a5e0f0c611477b9b0e014410d80ef0c0200cc01781f30b7616b433a84f707ee11ac35ac4df135917de2da813b0b5a150c01683e51b0e) (q (ReplayFast.packedGroup 6 0x71488b4a3d8396072401e49d18092326464d8c9f0b7a0edc0e281c70b820eec62e82410836084c1fe89d1027a28f25cfc1cb038a004c24080b293eb244402a89f4924324845c64b938586226e44d82b8971f0b0c15c4b898d7a19b25bcc3310396071c13c824500e632345bad18b19312dce3018a4e821b1bf40864b6f86b61c225b6d10505752b1e0e581c9040e00740228c5c921f072c0e48ac7130200744874b6b8646080a5aec327063e080a5acc55d0afe150a5a7c1a51002036c5a6c1670ac6061a5a5c40f001a0fca473c8e701e223125a1c29f093e134a27ec31d0a1e049c8e680ca89f313f42d484f89683021c1be81a2967f0c8415181ef04812cf618e86b6965714c425c4b2788ae0f22592c5190a220fd2139c5a70b661232138c27304de0b5a136c26d04e20b5a249c36909252c8e240843c96330f741bb83c90aca0f2a58ac4af17ca18fa153c2a70e8212bc39e4b138ba644f2585c76900510bee00a82fb04092c1626e84b695fb12c406b4af98b02123a57ac2230016173c5f181df11da2ba6101838b063e00b224dc00b09360ca40ef461784c6093224dc03d0936185a56dc3950b2206da56cc51f0d9107fe12d81fe959b09144a64ac5849a093c130825b15870a0c16b41ff84c2173c112824503fe0e0c0ef831f05ad0ef613183bc9333099431243bd849609341de8998925f15ac4974abd87260e24127451f8a3e146c1e547b187161ec255dc393124d2a9637a8a9f8df2191438d492f8a0e24bc38c4a87950e10f2547c57f05b22a26289851107950dde1bb85870796144416c4a87879a10fc1e485190b02157425182d8948f10f422083f307ee0ece2bf83b2948b12b406c4a4384ca18a2518c58b1831277e1de828a9333098c147899913be0782516c6fd0cb128963178708944314b425c49f1849a092c0ee81e113620d744f849df86ba277a50ac34702d927c61c289df85460b5a4e6c56d030d272e2b481869363078419381dc935b12e40cc8b0c934708c40ef499984c60a3c19381e08e7b006439e44af895e18fa4b8c22312e1265e2b282d892e307741b281de929b08940ee493780320fda498c261049924be1b1824c925b0d7412647df8fbe1fda494c4a1091902a622a80a8924f163439842278016089c0fe49158baa306a482c1250055232629688c88077148401d48fb8b9e45b2478c24f06be092a46ac33f02ce0dac12643b38a260eca464c437110b44cc25d4863868e1bd437c824d02d619141b6871b123e061a42bcc290d121722426c26910930d04126415d84d6247c03c836102ba45da405c453080a0b62404c5d500320804190824f07061f363e6824e822b0e3408a858b03711fc613c82468f9b092c3dfc2a906be0b5a3dac4b90f2220ea3d9c1fd0f630e0c12747af84b6092a3bdc0110ef51ea60e581c90016088c01e47a7839607143bdc28501610f562e883d48ecf137487d475f841a07a43aecb830f951d360e581c503922664462808912b91d2e311862506d21d0e2b587168e83129439fc2a70c7d1cf62ea83f28e6718a4370c6230db712ac31f46d781fe0f6c34cc79b1029058e1c3858502c606d2328c2e9187d18e606c862d854a092a2f2cba70d121a4c2e445c38a2213da2d0c5990b3e1684369837518110cbe197880a8b7f213412b45bb862e193c35b45b5849e092c1af82ab04ed16b622a843c8a0f0db430f871889af084c2f2886303d50f5600b84f107ed047e4b38ac301c2273208dc11b0006047a1e0c46707910ef6125838504990ee603d80750556035a016c02d17f50ece01684d686ef00b41bb43ab805a2a2216cc02d0b850b5e01683c084ab0b641d682d683e70d9c16a409d89b60f52030c63f0c720a9c01ac25f049500be016824b0402081412f8321078100b60f9802d0b9200bc3238dbc805f00b40f985c90c8a36e4263873f005a1cf401783310dea148c25c90d1006a36a485282c7097220ec3f78831108e0adc1f086570c0e19e404e402f805a00d46d481f30b9219143a1873f0b7616d41dc83b3058e0ae484990a5099a0b542638b6b0c0e2dba016cabd0ca219241dc802d07560c146e08035159a1d0439f8dbd0f52356c28390b90f06171436987ef21ae2eb433b802e80670cc4127402d805a2af4030824b04a2093c019801903e6081400283ab07660d240af892702ca10fc22185ad006a0ef413b8c310b7e080469d83b90c860b5436d862d04a916fe01a8cc7194609ec63d45ad80660064030802d049e00141d583b3069205941f2c457087d0186019801900c200120adc2c3111901862dd85b50b5a0ecc1d5865102b613dc06d83490a8a01820adc6511b8200d456683b30756056c198834901b6212484a415b806600640f983f507ee19441428dc1006a2b340168abd0e821cfc2da85ad07720eac126864900c2148c2a2843901b6056c183820307ca2e4c0ec867304b312f486a4061805a093403082850f66370439f843f234a05ac68f85310437295c55740618ca2086c01980191b8200b40f985bb0b6a16b403085230a8a036c27b83f70872096436986d687cb16fc1de869880c319441428033003207cc2df85bb0b5a0ef41dc83b307561b84198824506921fc406d84f7060e0fd410183e5157a19246e080610da21b5e01a8acd0dae36f2370cabd005a10fc3288649050a) (ReplayFast.packedGroup 6 0x1cd40dd86770a1e2f1c41686bb093a125437e8bb307a62efc1ee8d6e98a706ec3f18877039226440e589170b7a0edc24f8b431006176428786c9179d22460e28a7f0afa0e040e489910396245c39a85bd076e06ec18c8311063a0c5456a8b7d179e2d8c6268bcd093e314c3648c270cea1a545e28725178e13fc4484c538bb217cc2698bb310ea14344164c4d8b820eec2f7864090bb03c4188885d034531260e281c70dbe1b4c10d4c45838a071c36885f78bee2a12621c457115e10fc59183ab0791310626d8b56987b2c9416c4c3b87260a2c2e98730986f0a8413b45638ac645da61ac751097130be8a18150985b147409c4c2b850a0802614c0711399309e19586670d95308e15580d8984301340004c1f8992132c16c4c1b88aa10fa604c3f509460fda601d18905961714305865897f70d941684bf18c8e1be25f2c6450e1e1bda5ddc55f08d12ee6252863e976f440c3c6909301da051415c48598812216221bc827086d2cd6143828105ad2b861618ac783ae1e163c282b8956b10141e54aa98f1a1f12372c6030a5a12e489486e48dab16b42c0843e8a2f191438786f70de60e4c28b419d87460d1455e8aa482af0dcc19e8b35034101ae29181c9075216dc0e381c503960edc2d7806b0a8615040ab86d50ef60d1c409816704f2036c1818aa9009633a40ce8d50955307140e381c9191a067464c46d5838e07140e5807500e6110c2338251068e44940858167000602cc554846b0da9293e2e684070bf11b566d38601149d055e03585b70b5e150c2a0819702b6072c0e39125038a0d1c0b380db04a2148c554804f196632e40ab8973098e0ba41768ccf19761b546694aa999d234c416188a102ae0ba417684c71aa236346c486d58ba645b20adc15b008e013c64e415b997e012c645406b8a4601ac235843902b61b5425e84b9106641bc537cab50791284619890da8dab01ac21c83cc82b701ac21c83cd02b62f944d28bd7003202dc2ea85bd0b6e13342e480050c86036c36a8ca493a30edc1d883bb075232540238cb8934b072c0e2877a82af0b0c0ab419d85d207b43e887cf21ae424c25d84b9056e03940ce415b9ae601ac21c81cb038e0eec1d48b230516332c023804d194a01e40c2912504a2369c69e89a502b5246e1db81c50752072400b811714de046205bc0b7008e013464840b79916012465b406b8396071c04f80b7177616f45548b9f0b5e072c0e280b3001e13d41dd8ba500d60edc00882410b82106c4e88ac7142231b448d8ce0958f31a466d891b87fa137448d4a119552072c0e280b3016e003c00181c70a46059c1988bb919e502de55481cb038a02cc0078011000602dc13c8ba5173e01ac0e38d4d19ca2f944e88d0b176e059a48dc1cb038e072448d899314222b8402a8ac697772aa40e581c50166003c1db806b07620ea41dd8c0d0022354c5d28b9f1ad6000c0e385231776344c04f89d0977707140e3816706622ee2554caa919952e860f682bb173709e40194aa98396071c04f804719492a8e15e89f586620ae24d2c5ff1a3a14fc6df46d5808e27d2035c1cb038e01ac04f86d4934307140e48b9b154603c44d0495b838a07245d08aa901e22692490c1170236005c279475b838a07244ad80f515291b560e581c50a461d6c2de85af076e072c0e283a90a462eec6658047009a32b464886d509ee0c1c64684df05da248236ac1c5038e072406d8167066242cc64c8015022e1b5408c49f599a616f42d783b70396071c1d484f719660c1c26f82ed13e92fae00780b28eb71dec5cf8ba5016e02cc13c800f17d62fa41d483b7061616f42d784f30eb612ec419906f20c62fc46b08cad19f62ea40f64bf1839607241ec8bf118ca008401188c497e3072c59c8c9918da2ea4010891097d70ea41db830b0b7a16bc27981cb038e326c6bd8ce51a9a137c17889f48eb716f42d784f317d635ec6728d4d09be1d6c0f44beb87520edc18581cb17d212ec419906f2296418c0f48c9919c231b45d483d91222007c07e4be989b6137467d406b8c26172c03585c897cb072c0e3809e97b70b1c44d406b8a46072c0e385b70b5e191c2a2809f00d52de637e83e080d72de42e581c5038e2e7c1ea8be5195232345f4806b0006059c1988bdb218501ae03583f697d30ba45f48c9897cb011c6598be505d232ec5f4c01916892f960238ccf12722f6e267912696f316f42d781c516f2194c5eb8bdd09ea2f6c0238ccf1966137449c8ba9839607140e381c917512f6e5eb8c8b19522f6c6464bdd838a072400a80db0602045a5edc5bd0b5e072c0e281c901de137427a874d1272239c078808515292f5e64d804719792de60e581c5038e2de464d8d4d008e32f405b80b304f2000c007816719ca2ede198918a96f316f42d781cb038a071c0e48b791932011c65d80b30006003c0b384f519c20cc426e8ba921852de60e281c716f22edc198816701b62f5c0238ca9178632325ebcccf19662f0e26e82e912712ede5db8bbb91ca332a5dcc4dd05d2430a472c1cb038a0234048808311c92ede0e281c9176e42dc16e82e9023632340238cb2976f172c2678687097620cc837906307b207a45d6c3f9040e17ea5bcc5bd0b5e072c0e281c7039202dc05982790006003c0b384f516f233cc26e84bb1066418c0f68ba9863601544734ba58396)))) (q (q (ReplayFast.packedGroup 6 0xc741ad8497032b06540c983a10146224224bc35b0ab6127c14f850f063a200c2d2819115ce224214cc7d5018607244c881c7140e072c48b81c514fe0f4c2de83b703760ec42db8a2b05320c64188831515aa2df45b18c4d0d1e2f34063849f0afa155438d86c7065e295c33a8bb30ab6143424b4555839226440e38a07038a29fc0dd864b0cce19945e28a570aaa142451247d5818617041dd873b066718f45e6429981862ab45158299039226440e38a070396245c0e28a7f07a616f41db81bb076216dc1dd83a122ba0bcc051859f23621f545d988b715aa00740708bc506661c6c3658a570bb217b42ad841f043a2f340e6849f0c1e0334584805304ed22de0618aad14560a641e988b6955b071453f81c707020de4063868f16f928ae0e380c3140e071453f83b10b6e0d4c1ad8b63174e295a45bc1c91322071c50381cb122e071453f85bd03760e848ae91b10b3e2ecc1978333116b03845e2459f814628a2199c64b0cc6295c2ad87088533072c48b829b053e2b546268bcc81870f4c0e581c50376071c3678299027e0d3c47480c30b2a167c2cc85090a0a14342878a9d15422a3455683330c9e031c334868d0fc60a6c14f8a4114562aaa346c5bd038a0c6418a8a4114c6199c19746698b7a0edc0e288b711561c8433a86c70c96198c334464f8b5e0ea43468730866707140e3836f06ea29b434780c68187071414c813f039623a41a786cf076e06ec0e383b10666290400e829b0632193c0638bf315561cec24f880f06de29b43478aad0bba05cc06680df0f02298c8aa87d50d76030c3258ad0901f0c6414d801d0742028c458464f8d9e0c640e581c5027e23a414d801d069e06ec2e083bb0e6a0dd41d081730146033424f880e8667071414c813f039623a436783d30376071c1d885b70666193c1cb8311063a0c545368aad14c63134555849f0d1e031c5a186750d2a2a842bb8721116a20b43928ba78cca1c6a5a1c1c5027e072c474834f0b7a0edc22386c9174e1c9455785d90c961c244538cab16851a3e2d783a90d1e1cc2327c299027e07140e3864f06de0dd453680c718a7314c62ac5af07521932629c5af076216dc1d487190e361cc434e916c8c9b1cc4326872e8c9f0a6409f81cb038a23a42e083bb0c9e0a7c407c63d1555193e14c813f0666072c0e288e9069e1b3c1e985bd03761f8c1d088ab014628a4546880f14c6193c556832f0c96199439286698e122aba327c299027e07144078a630d9e072c47481bb06660d3c1d080a314522a345158aab0fc622ac1d885b70c9e1c6c3348a9f81c22a72407c29901be1b3a327c299069e04fc1e981c5038e1c94557841f0e12193c307864b14c6203c0ac4a2b8b820eec2f886409453007c24e88b182e60332199c1c50e761ce45558c4d15590a6636781c7076216dc14c8a2b0e360ccc3c8c6650cc61ae64f780e3143d0cce2db83b1038e0a64515871b038a270c1b986cf0b820eec51486b90c82289c3c88333038e072c469829f0a1e0c7439c864b0b5e06ec1d487e3112a31523c8c1c7053228ac2db83b10e3f2a7c38c47018c8a1be235cc5b707621c6438d86450df216ee2d783a90c261cc214cc1c5038e270c1b981cb11a61b3c2e083510e3e28a414c85d91162143c18e8737038e0edc0dd83b10fc6225435d864b0c9e0b544f742998df60c7428785bb0dea1cdc0e381cb11a616bc0dd85c107760ea43208a27053e1f8c1d0889501460a6462986b8853322ac37d86f507a60a6438386af1b5e193632386f68533071c1dd85c10c82289c45588950396234c24f850f0e6e07144e183d30376181c38087090b4a193432781930f060a643c890b48e03143c2d783a90e02315659e8c538cea1cc22ddc737038e072c46981c513860f4c2d781bb0b820eec1d48db30b761cb4063857d18a617643208a27053e2f82629c1c5038e270c2be87370396234c0dd8bf3144e0a7c24f87e31006225438086ba97e717041dd863c8b771cdc0e381cb11a606ec2e086750b76176435c88950fc622c614b829f13b62fcc51345bb8cea0f4c6d98737038e072c46981bb0b820eec3208da3144e0a7c2ee860f0fc6274c4ed88950d6e16ec325880f13dd1c7e1a887370df607140e389c306e6072c46986cf07a616f41db81bb0b820eec62986f5018e315432086c90d96289c33a864b053e1c7c45888b723621f8c38483150aa627bc62bc667143d31561e981c70396234c0e289c318aa321c00f801d142617cc4e94c5598aa10640e581c9007d3156003800919ae062c67f4c538df616f42d783b70752314c39686c70c8a1bda629c6fb038a071c4e186cf07a60724342868f0d1a27dc08d80f10dee33fa1e9c5af07521b3439783d2978f072c0e288e1053e2a025dfc1c5038e2a0c0a08a0a8bef07140e385f6928b07140e381c9128a05044aa489182e60a623a9ca29027e2ab2392c13f0ab62aba367c1c5038e07244af813f12950f4e2db83b10d9a1c640e581c5038e17040638c49188a245c1e98297053e1d4c5f98bcc87a7071c50385b707621b3438c8bd10ab60d6c0e28a7f0afa0e040e489910396245c39a81bb0b820eec44883a10fc622dc44a87250cea314c5e686410bb20f4c5e785ed17661274286880287a7071c50385b707621b3438c8bd10ab61b3c0e28a7f0afa07244c881cb122e) (ReplayFast.packedGroup 6 0x6542d781c70b820eec1d48a0d0702031c31f872f07fe1cc2506c1c9132222d43a9850f0bca217c0ba81cb122e030c0dd85c10776216e42d85d90c7d216e39c860510b61aec5e888950c361f8c14b8b08916b179442f81750396245c0e48991032a030c30285bd076e06ec55688b518b21b2c2ec8399179a210c2f68ad5008a007464048b5832a2ab42f2885f02ea072c48b81c91322071453f80c30c0a06ec0e38be50c1e031c39a8a25179a0a7c0bb87e30b3214244558bc50e1a198c5e845e58392264418e83150ea62d8c2f28667116917960e48991063a1d4c18888c30b7a179242fc3b10c9607244c883b701be0b545b1417582ea0652317c70d093218ba1ccc29f093e0e62414c1c70396234c503819501860a5c14f89db0c36289a35cc1c9038e252c32e865f0d71201630c8c448e5b127c42f88368893126402e8805105211222aac1c5032a134c38281410aaa2512382c19509a625140618be50c9618140e281c70e5a031c38286630cca280c07189e88e0b07140e389b9070215cc0e588cf128a16f41db81c90bee31142a78705113e229c8a78cab0e4219d436485d9106e28242f785ed141a273a269c0c317ca192c0ca86050b7a0edc0e581c5038e07240a2814b119624ec39680c70dbe15c41ba84d313920d44383889f114e453c65587210cea1b242ec8837138a17bc2f68a0d135d134e0e281c9038e24ec331866509a5289e0e281c7144e04fc555491d832a16f41db86c90d9e072c0e485ef0bda01145148c7d003a008c48e4a29838a071c4e9813f148128964f985bd076e1b240e58917039226442f785ed15aa28360228a05803a31f24f9c5c107761af431f472d8b5e0ea4396868b0fb91d4e0ca8753179d086e0ca81c5038e086a4b1c3750e41249e2de83b7076216dc07080df05aa13345b0424984ca09223a9c1c5038e1d4a461c195038a071c5be8a65028227ca458c8470cb1224626d8afe9113174c2e448858dee1bd432389268ff71fec4554867992202f463447f5853e127c43347d588ba10fa3d6c0f301e2244238fc0bd196d14d62a786d90a691ade01e8c688d2f0cf43fa87ac8c1f16bc1d4872e8b771af42fa45a1910a10d2086c5ff02190f4e0e281c912c629cc07a8aa685330a6436c86d315610a664618a7e832b07140e3816b1a39030e0e281c702d634740e281c7018606540a58145039224ec2d783a9053216ec398869b0d3a046c4e089b701ea33ca14cc3d3076216dc2d0871b053216dc1d8871b18a918360e381c5039224ec282850f1382193c4e345a18c1a071c06181950296072c0e2814511962fcc4e2849f053e1cec0e4893b07a606ec325860f1392153c1a88709115220b428485050a1e26fc4e089c70cce193c4da80c7062a1682307c3b10b6e45b438c460d818606540a581c7038a05142d783a90ade15c44e0860d018d134e4df80e3136906560e581c50b820eec0ca88e109a6127c31e8a8089a7134c2ddc3d3076216dc38f829889a7030c4a284d3177e143c18e85bb038a071c0ca89b9028615441e985af03760ec42e085b707760ea4307882d112622a431e8731150219d435b864b0e3617dc20f8607210518ae57388b08c1f030c0e281950ade29f42d783a90c1b1cc434d86970b91134e2dd81c5032a030c0e3862b09a618342b7857114fa193c06345bb838a06540e383b10b8216dc1dd873b0e6a1cdc54080c7150a19042dd871a89a707140ca81c71372030c4a285bd0a12143453d8a770faa134c61388b689a7183c5e381c5150218ac0e588e10bb217cc51d801d019a028c43a84d28fab07140e588e1038e26e402e83c314f1183e2e083bb0c1d18ae0e281cb11c217041dd849f093a2a0453b860f8bda1902306c0c3038a071c0ca89b90aa2072c4708945037617041dd882d0b4a22a4573860d1502190462685ed147629dc14d8a288c1b030c0e281c7032a26e42a881cb11c225141e985bd076e0ec42db862b053e1f54325871b0d961b1c2fb85cb083e18343078a7902b2222453d8891116f037c52d4891838a072c47083b70762224402980cd003a0b6c0ec8a3a91230ec41dd827703b20f0c2fc4889838a071c07089b88fab07140e389b9076216dc5b78a850e361556331833381c229ea0cac1950b6e0ec438f819507a60a6637a8dbe832b071c06181410b820eec0ca863d141106560618141038e06544f081cb119e15cc4a285af076216dc1d487310e5e0ccc33a8647177e143c2aa854f141a1c6c3258299167a1a6c34e8889140a27cc8b980f7168106560ca80c30ae605044a285af038e0ec42db83bb07521cc439786750c8e0ccc5df850f0aaa153c506871b0c960a6459e869b18761a744448a0500fe27cc8b980f70345155606189450a1e0c740e581c70282233c24f873b0ae606ec1d885b7105a224c35b864b0e361bda199c1c7028225140e281c90d1e193c4f9811b01e233ca14cc1c7076216dc2a7854b141a280c308871a832b071c0618141038a0e041bc80c718a627ca061c0c30b820eec19981c90186264414c8bcf0a1e0c743ea81c7140e072c48b81c514fe06ec1d885b7053e127c24b8a570e3606540ba8176832b07244c881cb122e071453f81c7070206440c6837d06f2031c27e8b2f16fa16ec00d801d167e2b520bbc195093e0a7c0bb8802832b0a7c0ca4497853e)) (q (ReplayFast.packedGroup 6 0x27020d1c1c5038e2efc0a589c6831f01e42de83b70e0a1b1a0bbc0790b7a0edc0e3817714161c14421417780f206542de83b7038a071c0a589c709a6210a03cc1950b7a0edc0e581c700f2281c469818f05360a7c4e98a2702ee1d4c42185ef13e61b220bbc079031e06540e38a070396234c14f8a2703460a6c4e9829113ca0e7c0e289c30392252c1d4850f02ee049c07780f1108227da0bbc079031e20a410d81c70396234c14b89db01860654503829f144e187450b8557073a18143cf91b102ee1c2a0c9c18b0326467409341a3838e072c469829b13a607244a585c10776007c1be8a12831f07140e38079138607244a581cb11a6281c0ca83b707620eec2a9818f00fe062c04389e509fa0c441cd834d0696276c4f784970ea6143c0d181270036007400f89d31426076412182db0d7208620d1c0c3038e01e42a9818f00fe07144e181cb11a6021c4f284fd140e0c441a589ef092e1d4c0ca834d13b6186c51380c70346064c1a783730c0a1e743d1914f1956164c31a85dd14510c460e281c7032a01e42a9818f00fe270c0e588d3010e279427e80c70e6a068c0c9818b140e0dcc0e4894b0b7a0edc0dd84470b2a1d4c18887eb05e6453c3b08721024e19d428486c70cc6287a2cac50f063a1e8227ec5af07760ea461d8adf0e5d111e0d181c700f207144e181cb11a6063c04389e5032a064c03f8553140e0dcc0e4894b0b5e06ec1dd801d003e274c50984470ea61ce418e87eb229e13f42c980c70dd230ec2e44593838e0eec1d487210cf227dc0f7828a8347071c03c81c51386065450381470345063e0e38079140e06540e289c3028e063c0d1c6cd0c1e031c36e9082831f071c03c8a07032a07144e181470392252c0e588d3031e006c00e89d30eaa1f1c0d1834d0696276c0e989ef104607640838cb8834707240e380791296154c0e588d3031e00744e9801f1426111c3a9831d0e72281c0e289c300360dcc2de83b7037617041dd83a10fd61ef48a784fd03461ba410c841b04820c562ea85c88347071c03c8a07038a270c1b981c9129606541db81bb0752031c5f8857d03462174077831489fb071c03c8a07038a270c1b981950c1e031c2be8722888f07240e38079129616f43c8832e831f154c1a781c700f2281c0e289c306e6072c46980c30b7a0edc0dd80cb0146063c27e87530d8e0c442238be513de316c1a583a089fb071c0e5807911a60d3c0e289c30392252c1db83a909fa03bc0788315860e27da0c7c1c7039601e4469834f01961df48a780a3140e07144e183730392252c0ca8675062a1d4c27e80f101e6063c4fb8a230e421a7c06343158aa6071c03c8a07038a270c1b981bb0622164c1d0834b13de125c34283148b27071c0ca81c50e6a316c06386e9062b1a2c2e443118392071c03c894b06220c544fb89ef0d1e125a2a9c34f038e01e45038195038a270c1b981cb11a6086c2ca85930aae154c3588a1f02ee315406385990b7e032c3be85a3229e1d8a2dfc1c9038e252c0e588d3003e0f0c50945a382ee071c03c8a0704360d4439b81c513860dcc0e4894b018618142de83b703761dfc05191b107421c1c18e864b0d8e1d4a2ccc1c5038e06542ca80790436155c35889c30396234c06185af0b8201fc0448a1b08aa12322cac21b0b2a05de36685af075207140e38195043601e40bb8a068b2b071c03c8a0706a21cdc1a781c513860dcc0e4894b032a030c30285bd076e06ec385889f115222ac8a787e306220c7418a89f70ea627bc34780c70afa1c8441686750a12315c363434f838e01e450381c513860dcc0e4894b0396234c0ca80c30c0a06ec1dd85a30b36126424f84950d62289c50d861d0c32086c4ee834f0e1622ac3f18319063a274c3a985ef17710d3e0ca85af038a071c1d486cd02ef1b4c0bac72f018d01e60ca8175027e0d3c03c8177038a071c1ba80c706de29b420fc5af07521cbc398869d227901e60e581c5032a05d409f88e90186071c39d8737144e2abc30c861b152201e402e8c4e869f072c0e2819502ea04fc47480c30b5e071c1d48297053e0564513861b0c9a072c0e2819502ea04fc474829f144e030c0e3829702b21874548805d0c36086c37a8299123e32ba0bbc1c5032a05d409f834f0d9e06ec0e383b10b6e05dc2ca85990a0a1424287850d15422a743a98a8d0c9e1a3406387e30cd21b3462486630e2d05de0e2819502ea04fc36780c30c0a071c0bb8311063a0c54536875314c61a3c063849704361c94624841f1152227c8a785bf0aee2a8434a891d1686289a2dfc1cb038a06540ba813f11d206ec416849f0e42289c33a891c892f16f41d885b7088e19945f8871682ef072c0e2819502ea04fc474834f0d9e06ec3ac915d074232ac2cf8177101e06540ba813f038a290454680c30c0a17041dd8631144e0df62f8863e82ef072c0e2819502ea04fc474834f018618140e38499093e1ac4513861d02b2016c2df4175832a030c0e581c50376071c2e083bb039229fc4c8891702ea217c2f288b50ea61ce4287837d17ca183c063838102ee216c5e6437d8392264445a87530a1e1ce42f281750396245c0e28a7f032a06ec0e383b10b6e28345e68497053e127c0bb8bd1070206440c6837d06f21c5c06384fd165e230c374801b003a007c56a8bb304322cfa506c1c514fe) (q (ReplayFast.packedGroup 6 0x28c0ca807900be05140e281c9038e052c49d831d0a1e072c4658739018618140dd83510e161f8c454829f052e20b44e28159093218744de40cb8146065403c805f028a07140e481c7029624ec18e850f0396232c39c80c30c0a06ec36f857106ea032c4e4854f06a21c2c45488ab105a1f8c24c849f052e26f44e2861d02b1032e02f837500f215c436f80a3032a05140e281c9038e052c49d831d0396232c39c80c30376032c2a689bd0c32187c4e28159053e0d345f040cb8186065403c805f028a052c06283750ae21b7c05181c50392071c49d850f0e7206ec58d40c5838e072c0e288cb0932127c4de86191389017e051873900f206540618605039607140dd81c7128a143c02f864b17ca03140a0855111c2183c06385710196007c24e818f02ee20b41ce829711521c340ac861b0bed032e03c81c5038e0654061805f17ca03140a0860f018e15c40e588e10aa2028c4a2850f0e7218140dd80cb0a5e1122065c079032a03140a080cb128905de0e281cb11c206ec5408bc7093e05da065c1c514f229dc1e18332818b065403c89450396071c46780cb003e27f4062854d0a9627fc1e18a02818b01e40ca81c5038e26e40e588cf128a032c0a48755003e0074061805f17ca183c06383810ae6192c051831d0a1e1ce430281bb018a06344498895105a1f8c24c849f13fe282430e861913b90636430831d0a1e1ce40dd86bb0fea178a062c1c70396233c0ca8079128a032c0e289b9018615cc051850f0e7218140dd829f052e031450489d7105a186c45485f7109e0632065c1c5038e0654061805f17ca183c0638079137215cc0e588cf0c96028c4a2831d0a1e1ce430281bb0322064c50480cb073a0a5c4eb861d0c3627fc31785f68197071c0dd89450396233c0e289b90ae6064c5048381019612640e7880513fd064e14f849f019506460e38195018601e42a7854d0bee27fc30f824c80bf01e40ca85270396071c03c819503220504467805f141215cc05189450a1e1ce4061860503761fd20c6c079032a05d60a480cd8eaa1fb415c405f838e01e40ca8191028215cc05189450a1e1ce406186050b5e07140dd83a9043206344e780cd100e20b441588a90436275c02f89ff0c32064c0ba85f6843708640e38605076e0ec430d85f7109e469c4f4405f8396071c467805f0895064e10c8605038e187430c89dd0e1617da066c079032a06440a081c7031a273c0e588cf093a27f42f880cc831b030c0ca8079028208640e581c7119e15cc0518945063a143c39c85af038a06ec1d48193093227fc30c85f7031a05d636686d102e906360a081c70396233c0dd89450ae608640c9849913fe18642fb861d13ba007414d8605039e1c2c0c688a50ec2049a10cc1c70a9e15342fb861913fd064e00e829b0197064c2d28ae70195073e0e581c7119e18140dd859b093227fc30e861913ba17dc3f188ab0e15068e2ee88368323065403c81c5038e26e44938944831f007c24e81778c561692066c5c1077618fa051c079032a030c30285bd076e072c0e281c902ee05040a288e112aa2a0c05180cd065e1b2c4218a770bb22a045e388370b3e21d2066c0a300f206540bb8141038a051454185c1077603345e385ef0c7d03363258177032a01e40a28141038a2a0c2aa85f706b6154406186050e1a229c655889f229e071c5f2860f018e31142b880a3039623842de83b7019a0e5c39086750d9217642f7818f0c6a2a02066c64b02ee065403c81450282071454185550bee0d6c2a880c30c0a1c3445588a9038e2f9430780c70e6a028c0dd87e3019a0dec46140cd838a07244aa81cb11c216f41db859f14ee17cc364869310ad028e03c819502ee05040e28145150607244aa8a3b0146038453d8667116d028e0ca807902ee05140e481c5028225540e588e1003a0a6c54180c30c0a16f41db81c70d8e1b2c2e5818f0146033402d805d02b229e430f85c90bee1a1434486870c8e0a64481811b19fd028e0e281cb11c20edc2de86cb031e17640e48955003a0a6c3c080a3103221d431a8a810bda086453b418f893e127454085ed14ed05de03c8195018618142de83b70396071c0d18705031e1b2c0bb81cf128a233c0c8821b093e127450485ed13f9086e0e581c7119e273c00e829b0436032a0c8c1cb038e233c4e7801d05360c640e289b9076e16f436585d90c0a06ec1d8807f0316021c044819113c228041888a090e7620dc1cc887713f608740e682c905b627a2188c5cb0b5e072c2e083bb075207242f680450516123c63284f110c9086e0e581c7119e273c00e829b076e16f436585d90f02028c40c88750c6a28242f689fd0433143420041cf876e16f403c87050d9617640c78675032a072c0e281c70392052c465893b043226bc00e81cf138a17b40228c7c839f07140e481c7032a01e40a5893b0396232c00e829b06320534061860503761cec24f883710d621d443b914f014627ec066821d2206421c3c68773039e183406386df12c5073e416854d0a9642d40e7806882ef065403c81a3076e16f438286cb0bb2030c3028177065e0c440e581c7128a233c504821b13f90c461db85bd00f21c1436585d9032a030c30281cb038a071c0e4814b119624ec4e289bb0437127c41b850d003e21d43fe8400843301e40ca81c5038e15c42b780c70c9e) (ReplayFast.packedGroup 6 0x1eac0aa49198496221e1988918902f137c1768887102d1a2e220868b087d272635784df0ffd271e2408b9f148d26f622089bd087927060a484ba937b10e439e83b3052d139e27383f493730a640b545a580a2169221bc05108e6308421b49b3841e2ef2410c473104221a2214c4dd085126461748755115110a62e2911921ae1b4425d842921052626129817c92f7109c25d480b90160aea4bbc4dd10e5258e162879e92ab06fc0e080e68ff71fec19e4937a0ea1ac2493c253123b0b0c0b981d700d21dd43e34917a22a075a474c6010eb1238688887ef17411aee35d80b490eb062c43a48d38586215a0dac58f036921ae3aa886a8fe71fcc10788cf8f9642840c648578eaa215a461c6b121f22c1245bd0b5057222d63c487e69167203c455c2e911531f443f68ba0914f013439a48a5a1460ae2450ce5901b6399a44fc4c716092256024875489fb13f485887f2912742c415b40978ef2025a43bc2e9092d21d627180fe892f125c3c1486b858a215a432c53f0881217e161885d85d2216e1068c4b03a9215e3e387ed158d213e174864f8586193a421c20f03aa1f0c3e290632126241c5cd82b89083083c3e387d1106f074c2868906905707b4414c2791025208e3f687c715c11fce10787f2901f137488c90d70a4e1b422a4c7e90a921fb2405cb370fd1202636880ff012607b2403c52321b5201623586d08ffb098c0cb47f5840e30123f9c2e903d51f8e29190c28f7b0bdc10247b398421e8a3d7c0010f47205441d85468f433db406d8f2e8f3f1f243f78ac68f3b0a140624791840e00f23c0cf3101b63dba3bfc201040a0c84121477d9fb617fc7f04763850a092a0a3c8332186452c0a380fe8b331f242cc4759a14a467c850909315c11c1616584c70e091d4e16380ea82c3000c21c816101651cd60008bb7107612e2396c177087e1c9629d848e8e47085c2abc7550aad1c1e4d585328e0b03ac55485328dd313742a8414381da050c25c419b819e000c0cd46dd8a5e014461a419b8336064e0c980408dab17fc80c46d189ba0f6a367c14301d91aee059839103691ae63a88b048d6313741ec4549a0de152234fc8af08ae05dc57c843e8d3b169c2d884f48adb01cc03b856d22ed1a6e16b91670d2b16f427a468f899e0a5a20fc41f05b211e421e468d888210f42bf855f0a891a2e23f841e8d1301cc571807a8d0b071c0e580728cf3211c8cf46698eda1f1a332c3651259198e35583d68c9f0adc45087e904a2418c865824a8c9b2fdc31cd0c1096d18d640a83d888a30e0c16b441f88a2107a318c383070a2452317c36122ed18ae37683630e2d186e43f8b0c8c33002c101460f96b6296407989768c1b17cc53080f112f517de77b86af1ddd04d619181348be703dc07a89528bdf0e440dc45ed854a035a2f2c1d513661f122edc3930e5d170e3e487ef0b3d16fe162859e8b772b7432c45a58a5e10d22d1c7c70fda167e0ea8207180e0ada2cdc831107642842ccc7ef15c1165611580428b271e0c3e4820d16761434891457389b62c1a2b8c537087d102e00b840b09d20fd22abc7c703a9155622e8c330faa160424785b3094e05722a9c55d0aca10fa2a8c54d107621ca2a6c0510001152e88c8549a1ae151e1ed852788d622ca287c20d167607a4286c2511311142687b84b6881f003420783f48a0f14bc028874e89fb0b1455c44d389e2127e00b83f4884b0d1c37c44238846109461a449b8936180c2ff8efc89373c143008f0e893314b430190d4892f444484a844b973607b2224c2671091111e19d85312185107e22d82d8873f151402f439d867614c486d439b876611021ccc83b1655070e0e187f4872f013c56b437d8446126a1bac40310150dce0278b0082ef12840bb436b88aa1b521a7c0470e910cce14187b2865f308c31c431d9012245218cc27f0f5d0c462e585ba847f0044615423d847e0ed411e42db84ca27c2164c57f0b850a7e00687f2818b0054062429986d630a214bc5d5126d08762e68b4a8437175443242198f522bd20e7c56b0a0d06ee00a8b7e8347080c1028221043e2b0a0cac005007e036c0c9c32d026906461b685670e31063e22a80ac831b0b0c0ea417789460f220acc5490b4e151a065c4c721a9031e27183d8818b174c18082048187158438b40a384ea077203cc44d0792128c21e405f8b5e07140e383a9032a032c063864d038a071c0ca80cb018e01e402f814b028a030c051856f1382031456f860e818b16bc1d4869b0e61030e366860e8147065403c805f028a052c0e281c70146032c063836f083e26da051c1c5038e0654051807900be05140e4814b12760c7428781cb11961ce40618605037605dc0c68159069a03142a7854d0a9627244de89bf0c3227141cc85db078626ea062c8ab0c0a07140dd81c70b4a1c2c06289c8831b071c0e581c5119606ec0c685a50932127c4de861d138906360e281c7031d05de051819500f2017c0a281c50392071c0a5893b063a072c4658739018606ec0c6815902ee063e2a7854d1392187c4de4177832a071c0e2807900be052c0dd80a30e7205140e588cb039224ec18e818d02b2032c063850f018618142d783b707760ea40bb89c9018a201c655861b138a0a7c39681a3100617644d7834b0e5e1cc44da86e903b217242e9823a831b0d3414b87e282ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31fe3c480ea8d331a641ec4c7b83be1efc0f048ad84060a8c10241358a3a04d2390c2af01b11c261b487168aef15dc3698721115a1c2263cc52f0a5a3e2a639c303060e174c1004c7184c6091a633c25b18c708b40ee49cf8a16273a3c5c7730f150aae15581dc86cf0d9c0c34451863e11423dac4c70f6a42d262fc70f17ca1bcc2c1855d0a85178688d906320de136c17585e117d90e76263839c98b70c0400a82028c1f17342e4460d8c1a183a477c20d11de075262ccc591eea14b47b54c598a62452261ecc3d091d315e2e985d509f130762528c1c82b3315c0ac4545a2ca151262bc5450abe10f20dac0b1036a02d2416c01103f90ee626284c11059028603a84a701420ee22b3c6250c420db42b3871698ab0ff454c4c538aba14442bf82d88dc714b430186e2989f21cc89985a4989b161c246499787960f2428889968a1b0a842864c4b8b1e123a212c42510c931262e887dc98773c240238e9e980717447ec4b6184a225ca199c00b06652086027882083871cec0e14a61801629822cac00b0b290df61da837c93c3174c5b0475d80262782205c5cd0815103e2e6840e89a71744269468b90fa300a286c16f07220a2a20fc41f0a7a1a2a0f3c20d0a1a0aec198824f049a09e4128875d03cd107e3458539083d2c060f08b0103b92bbe42a823f020e1e9c1c18aee984f191418a4bb984f2284a514c1071df11ef638786f08f4f174c00882850f4e1ef4613480b809a3bfa0a4c5990f45051e26e82e91452051c0a68149101528a617484dd220646345dc89fc8c330064514422b8b9e08ac30c4bc58022173c5e2450d841a1fa43f390632142079c2868b3a93830bb44e087d10fda30ec0f64c45967230ee5cd8bfe9863137c49c4c2b846a077a614c2c3056d309e11f828516c21f324e3c013138d2e263218b88977b0bac5de4ac38e1e18a20ddc00303762b0a607cfa901b63d8a603c70f0e6506ee52d82250b9e06ec1d881df22da0b525fcc2650e1e188a5f9c331020d2fc67dd8bef96263f7a5f1c0e903122f86091811a97a30ffc7ea48bf88d622fa5e7c811102a424c5e6d11117dd18e626d8638978f053425d47b389b61eca5e2c7a7050a041c11f824b068a08a43df49718df625c2484c25112112efe26d88e185d623843d1497184a218a2199c9710f52088c476825b0665109e26e8427085610b43b34427a0ee109c8c64bbd91c220525dcc797029603fa0a3c4dd028e12ea5dbcd7b1f96296c80a4681a28e1a0231cc639096e20cc41d90630fde00c45fb4bb39eaa036c7ca4ba79f16036c7a54ba18d5a17ea5bdc2e916f507060df81c080630af415a803083830704074463989b618e48534b7f9e86036c7bf4b7d9e922dbe06d8f8496c7077c0f0822104d92d8617e828904092d2e2558b4a86670ccc16b4b5f87f21ac25adc5fb16970ac431e4b4389b612da54ec4db05d62a725a0c52f2319296e2e78a5a967f190c35e866a9587173c56148898c86222259ec855047e1ec45774425884a204a4e0c9c10ea92cde3018faa965f09a419f824c96370abc06b4b0984960a04399464f85d6193a48cc91904992c0615e8207215d2bd610789d695d33d4c06d8f928897112c85349d793ae429c198824d049e094413c81d3222a2fe24ebc7e90fce418c85089d717f1270626f89c095cf0e5439849c18f32435c4e04ae3961a1e7c43f4ae189be0bb4881918d0f2e424c07f814b17fd2b7e135845d0c492b7617684df213d19c6387867095af3d3c06d8f8e95ab049407e46eb8dd618a2568cfa501b63d72563c33b165643048534ac38006303a3cac795056d01f616d826507620edc03e4ab9a066180c82a4ab78a5e2d7c2d24ab1808e3992557c3a90b6e0ec41cfc349073d00ee2e8800301b600ea22cc4590a7210fa1cec2c707392ab67b286031ea120de88887c9106d2aae2c4872e942f0bb450b4aa99e7a036c7bd49c193822d42553c5d51fdd1fe63fc833c95470b7408d4155809a062c0aa910295431fbc3e480030b3d142659c84df0a110ef66c683bd1d312a7625b90d711512a460f08aa304992a363568ab6950b3dcc06d8f3295073d3406d8f8c94c31ea45304a7d8c8629f2540cebf01b63b4253fc049009a392253ec6bd0cdd0e6e5cf848107362c8a0bfc17f077129ee7a880db1f2129e61fc890494ef17fc81d488f9156137c4474a7384c60782351c6bd0d45299689880988cdb1af40f081918cde06443364a6385ae2cd41a1824694c325c4618822311da080c0ef82a107162d7416b4a2d858e28b2018c03103d5296e5f1822503be2ba40ee4a5796ba00b2513d0c9144d29061c4873094770ef4131868494570b3c0f04a298f4e0a1418e4a2785d227e446d81ea944b0bac4544a0380a2420a01dc03b018a280c1ea858f1831286e2ff8faa942f3c9c1748f7c94270ba48424a0d8ba244f2505c2c71f9128263f388471619281e128819694070f5401d80af018900ee18084f10076134a500c331057500ee101803b023527fe1748af2910f0614443891e93fb0ba45b649fb858e27e2075c12501d527ce10b818c93d318047f746658cca2d7416849e5890a11f416c49e189da12141fb49dd8a7e1f520cac1950081276e29f843e906f083c41b49d78a1a074a212cabb0a7e10924e9c0491d29240612882791201273e3e881ea82ab) (ReplayFast.packedGroup 6 0x44c071811f003a0f3c036813e8307441484d406d858e01b209fc1bb0b6e172c2de85c10836060a02ec113023e16f41db83b10b6e017406d84cd05aa131c163813f1a3906ee89e8a6680bb0174089414ba31a1d5429187ed1402017a089c11f1b6d038e00e83cf01c6052c08941758a46017a0a5c3cf0b5e072c0e285c102831dec2474113803a0f3c071814b0b9e07240e285bd0b5e13cc08d811301b6299c0a081bb087a11042e486ef015209320a0c01d079e07240e285bd0b5e13cc08d81130b6e047c06d82dd0a86017c19882bb0fda435c0a081d1188234942978d8c829700741e780e3002a072c0e481c50b7a16bc279811b022616dc08f84cd01b60b742e0814b00be0cc415d84410fda1f9c86b90a10796106c3d4803d040e07bc125825102ea07466e18d211b12136c439417583a231046a2414b803a0f3c0e481c50b7a16bc279811b0226036c16e80e3023e16dc2918543087a052c198824f049a07bc65880a882970aec3f690d7028312ec25c84db098e370a08fc01d079e16f42d781c50392047c06d8175023e036c0e281c702ce0d1c0e281c7023e036c0a081690a46059c1988009001e2f7400e85af0b6e15041db83bb0c2609042de83cf0b82106c32183a90b92238c145843d049602a41e590e903bd050608f864301b607140e4811702321a842e4411f803a299c0fa81c9038a050408d84cf023e052c8b686910c8a072c102803f07b22bfc40883c32126434433784bb057a148c64a82b8840b45b42e583cf0b7a170420d8afb0795052e8b685cb039607241fc803f0409047e0e481c50282046c26781f5003a0f3c2de85af0b8200540078009023e123c20d83cb029612f425b883b18fa0ff46898c21198105060fa801d079e16f42d785c1060205040078009023e123c20d820502970eec1d4814a828307d418082dd076e072c0e383bb0392050401e803f083208ec8928d59194a347444a88a8828307d400e83cf0b7a072c0e285c1023e106c0a08beb06b209e4235830105ba0f3c2d785c1090e0f2421c805f06620aec3f48a4b1ab105060fa811f03ea0c041dd85bd003a0f3c2e0841b0b5e0ea4145848f02820074102cc7d07fa365a0faca670c8a00741e785bd0b5e072c0e281c909e6038c08d8015151623ec0fa81f9147a02c4651820518fa0f3c1fe8d9f1a26330426d87b3072e2602102c5c1079e16bc247814082eb044c490414b851605063598cca823f172c54540e38b7a16bc1db81c50752072427983050235007600e80e301b6299c6b9811f0ba245b208fcd7301c6036c00e83b7038a0ea40e4811f060a046c08f84cf00060edc0e581c507760ea40e4887b15160f8c1f485cd079602cc12084bd051612dc41d87ef028200ce01982b882830af416181df1a06308465c411f984e299a089c5bd0b5e0edc0e283a9039213cc18280150231038e6b9801d038a072400b891b022e046416e84cf0baa07140e38a8b02ce05a419887e2810f101c1e5401d803a021c16388711aed021e06d81c5038e07240368d77002e045c08c82dd099e0adc3f690d70976148c0b4406d81b607140e384c702ce05a4198880680bb07140e4811700da046200ec3b1076e0b542db85bd099a16bc0e581c9010e342c6908017058e131c486897900ba340c071854300be0cc415c87e721420754103801d0d6d038e0e581c703922e7c65b887b013e219a02ec1cb121a071c4f685c10b6e07248928c9100b601745818b6504ca21ec2348c69173e1c7a043c1cb038e047c16182c71a8235dc0438173224a32a2043c2c7058635042db85bd099a072c0e281c707760ea407188d1137e044c2978d89173e44946678ca9010e02f44f18c810f520a2a089c1c7143e12e4035875081c70ec41db82d50b6e16f426685af039607140e383bb0392038c45c893b079a0f2c0ef8c8f03c2044c4a5854308722e7c4a38089199d044e2ea81c9038e071449d80170296251425a8245129200140898204823f0ec41db82d50b6e16f426681cb038a071c1dd81c9027e131c6bb887b190205044a088cd136a007400f811f13d6323c1e6868f029605d2347c5af038e16dc4f7806b0a8610e4347918c828316bc0e581c5038e16dc0e480e102e6254c6548141013e150c4be413f838a071c4f68a5f028204fc86d4aaf840e14ca545d16d14cf16bc5574635800218d24c9cd89088a36aa4c0cc75198635a24abc1c50392299c4c0895701ee264a533ca8b170203cc5334a8b81ea03c45454b8d858e362254ac5af0b8212240e28aa30e9a2e340788a94998736042de85af0b820f3c1fe848908361aca65ac98b130a19dc4c74b2988e632ea551cd7308e63612525c1c5039241bc83183db03da133c551495181ea03dc4a848fd965223f40448a4a99630edc1d890ec94d3062c3adc1c50eb629a2651c5bd0b820c5465140758396071c03a4cab88e60f5a653c5af038a071c2db816902ce0d1c2a04ca38b9e106a054c3b1077602a25c9c33117252a5e1288a9697d7072c0e28bea993332ec13d8c98949b13748c648ff842e084c69548e38b5e17041f6848e8d67072c0e28a4d0d6623fc04988e28d67072c0e286b29943121c0594c978a463256198805e99270aa41204c8f8812101c12041338a3a04ca644c565099932162c384f6990722b4102839105ad0aae11682ab0089)) (q (ReplayFast.packedGroup 6 0x232626e90768c6705545cd8632829f062c0a78c97119123ce12280b091bb0eec1d48b9f051523260c58c2f210d22ae301852d086921ce296874e90df16bc2db854100bd135e30188c8861712e41eb84bd16cd0b4e58e8bec81c7094444d40a9876e0c2c1fc801d03960ec41dd83a903920b4c07180a9181a33dc67d88730d5e135c43d8c6481530f9c1bf82d305d202a400e83b707520c0c2de86cb0b5e07144378a6b14e222ac33b873114e922ae0e381cb224a32b4023899090df02a41f383b707620eec43783f7001a0904876486f839216f41db86cb003a0ea418182d305d2207c0c581cb038e02a4892846b11ba22ac35788f91a4232a41328867008e36ac4c9886f1b1122ae0e581c7224a344c4558c9e91bb072c0e39125195a3494455c04710f32ee4409481f931603cc5ce42d3803a0edc1d483030b7a1b2c18581cb038a07246708d531aba038c6b082ed0d5e207c4c58a71172203cc1ee8b9c81c70f9c89e40a9803a0edc1d48303061608e40e581c507620eec0e482d3015233846ae8d2b058a18341ee80e31a0e062c52e88dd01160a2c52440a9876e0eec11d83b105a600741d483030b7a1b2c1f3830b039607140548c0d19ee337410782c5146e23cc55f808910e62b041ee88aa815302a41f3837e81c708e41dd83a90516204a054c3b7077608ec1d882d3003a0ea418185bd0d960f9c0e281c90c1a22ac17480a904f207b43e88879068e038a43cc2e90b7a0edc3658879058a07146a28d031a6a1abc0c58a7090f307146cd8d411a42083c0c58a38815300741db83a90606204c127824b047216bc2e08879091a23d437780a9087d23d61f385c89157191c354487990f2347227ec01d197632cc6608ccf09fa32e21f3c3bb0752175411c828b10260c2c1f3801d01ba001243cc1cb038a0ba4534818b09e6022c46f430b8616177e2e6916d0b7a16dc266808686170c2c2ea821b06ff00742de85af06fd0c2e00e81cb03920c2c02285df10f231946368c770fe631aa43cc01d076e0ea42ef830b07620eec455887919c2303466e88410eaa01ac026805f068e336a43cc30b0bca00741db83a9060621e400e83b707520c0c2f288f505da28346b048fd8ba2172243cc1cb039221e247ac1cb038a0ba447e8a3911ea022456448ab8bca08e400e83b703960ea40e48cbb19660c0c1748879921e23d400f89688bbf072c0e3912503920c2c0228239003a07142e085b707760f240ee844304a20994320846910ce0f7c43c8c6518c231dc62e8c69031605cc4e289af0bbe26ea43cc1cb038e449400e81c910f232cc6608c8b196e084c0928173127921e60e581c7224a007413d8c8d193e32441098125031644da1efcc9918d90c2e1db81cb0776072443c82408473072c0e48239000e2e9418588ab07be00fa455c1cb038a08e400380b104f22e94235877b039228f4103803f07f235640f487d122320f5c6b9430b839608e40e4887b06151f8e00e8cf28617072c0e2877b227a356411c81cb000e07240e2877b007e0fe40588279174a11ac18588ff11560ba412290d71432017c3f18d7a91ff1ea418548f9803a35743d48cf690cf0d1c29f805e86170074672887310ce28ba11cc239002623e418540e381c6017a47cc01d0b7a16bc59983ff09ed0c2e0e581c50ef635640e581c50ef631f411c8013173e02c4059830b0bca0edc1dd824104f223e447ec01d076e072c0e283a903920ba41818969147223d4079801f15960f7448748f9803a0edc1d883bb0752303466e88cf919e241a471c75510811ea61748918861717041dd83b7048209e40e581c70b6e449418588d108d235643d483f90791234613281dc8f5309e46cb821303d21f443b68904861700741db83b107760ea46708ce9181a3234109804b0d4108e600e8cf30472191c2f58c7d0f520c2c0e581c50ef600742de85af076e0eec12088d109ea13740e581c911f2007c4b648d1803a16f42d78021004613d40e581c5039222ec00e83b70752231407b830311811a560248634861708e4323830b1172255c00e85af0d2922e60e581c50ef600741db83a906050c2e2de85c10bd6106a11cc7a9039607143bd801d0b7a16bc27d82390fa21fb418588b9119b0ba41768d609173072c0e2877b05760cc4127827903da3562185c1cb038a1dec00e8cfb19c2112c0e581c50ef621ca11cc1cb038a1dec63e9119061622e41ed83d908d602cc0018873076e072c0e281c707760724473831b003e00844ae896d04721d54892806b00aa04f408f8c90917321cc27182e91ac121ce00e8cfb05d63382185d119039607143bd83b7075200741858867039607244888985003e0f62433c01d17d1201e00e8cdb09c634923d4c1cb038a1dec3d4805f06620d1c685801d19ca35341748b6d0396071c02880491ad2027c64d47a998fa01ac83987a88fc7148c00e8c1119c91ea6035801d19ca072c0e2877b1a9a0ba45ca8d6b07fe35ec8828c448e3f16bc0e581c50b82328235bc60115711ace128907c8d4341cc0f446918a5a32ba347cd0b02e6326a2f2c5e511fe354a2f2c20d042634d2279c1cb038a23f21f1d0ef2286421a102cb291aa107d6247844083df220c3f441d18586179209fccb900da179208fc1c5038e05a2089c4550791038e035875480db0b0c65c405d841a155a00ec05d0012) (q (ReplayFast.packedGroup 6 0x5560358239038a00741db81cb075207244c383030ef6072c0e4806b118e07144af8081038e252c02a81550396071c04f8b9f191508e63f181c5039203dc07a895e81bf016c06f8d72829f072c0e3912500e634bc078c2511131037e0e481cb10f6133c3f1801d0b5e0edc0e285c1075203c407980f501be053c18188df04722ccc49e8108847300741db83a906060eec1208a050d91053e5cf87e301ea03cc1dd83a905162e7c054801d076e07141d48239049e0c0c5598a6c81bf175410d8297029e071c0e280df08720f0c54f89c281bf00741db81c5038e16dc1d485c9079a45ac4888661060e296406f89b6829f0a5c0e585af038a17043bd848c8213173489340f181e2072405487e30b5e07141d4815510ce08e4397814f02120cc4186895f01ee2db2186cab301510426267829700be10e4267821b0fc600741db81c5038e16dc1d481c9062a0f348b589110c961974330865b060e1834186894312fe262c65a898f131a140c18b86d302110c3626787e3038a071c0e480f7128e24ec4ac890307a619f41bd83530ab215da0a7c3bb0752053c86742398152071c0e5809f039221ec26787e3003a0edc0e285c107760ea4001801902d20c0c1b982410d92179446881dd0c82094418682390ba20fb433b843d05d2110c1ef4239803a0edc1d4801906060c340e481cb10f60eec1b982410d9217940ee825102ca000c05481c7013e1f8c1d88239121e110c16a83df0fba0ba433b43738b9a101c11cc3ef08720f220aac0a902aa000c6534165876e0eec12086c903be17920aac4cf0b5e17040aa83e7091a0fda0aac4cf0b5e1704437814f091a0a5a0a7c0a90fc600741db81c507520724181800502ca257c07b898681e307240e5887b099e0edc0e283bb173e004c0588b3304721dec45c886f0482091436481dd0bc9016e02d80f1231a2e7c0e381cb013e01ac02f8331029e430c25d82dd107624543f7824505720af416181e113a1053e5cf81c70396027c035843f0886017c19881c910f61f8c00e83b707522374181824b04a20f7c17489f7016e261a078c05b038e072c04f87e3003a0edc1d883bb07521a6c64d918d175201ac5eb89a506062e6202dc0a900b60d1c02f806b231903863aa87ed17fd031e01282071465016e054813b003a16f42d781cb038a071c2db83a90392150402f8331018e13d4070895f1296231c078807f002602cc05883dd048a1cbc4ca807312de269c24e83cb00b60e042be84e1097a3274657855b0dc903c607081c9039616bc2db8541076e071c078918d02b644943428bfb00da25f2078c1cb0392231c0e2895f0b5e1704044848d133503862d785b70a82017c19887e3038a071c05b89c301e2430a063c5af0b6e150402f8331038e07244cf8a23016f037c07090da815316bc1d885b707520e7c05b8155018e02a46858807038e072c04f89210f5d031e11c81550b7a00742d780a909f602dc0e381cb013e2484063837306fe1f8c0c581c503923084271814f1076257407084b686e7071c0e580b7013e24840aa84fc818f1f8c0e381cb016e027c4908155015232f466984e30f5d02de05b80750886119c11c8373018e32fc6628051040b180484140c786e602a40aa8c21104e031c6c68d7b1b5e11cc300918e818f1f8c0548373009a1d248a587550fda053c6108827102a16bc2e0848902aa16f400e84fb018e35a46b78601086a05145ff40c78fc6072c0e281c910ea138c0638a3505e2239c1cb874d07f2081400f8c75001600fa1b9c0a902aa1f8c6928d0b1a1a346465b84e30c020dca27eccad11fe334a05bc1550b7a00742d780a909f60edc1d48239060e02dc3ad84fc86ff02a4685868f029e32f2054c3b1075218cc02f83490bbe0ec41d4863300be0d2411c81c9039621ec198801d02aa0edc18381c7077602a489280b706fe090448a824503c20af406644fd82aa1f8c6698ae1196d0dfe1d4801d076e0c1c2e083bb03ba23441228641122a0f9c1bf830d0dde19da054c3a90762017c1a483e70392072c43d83b70776090c1d883a900be0d2411c801d02aa0c1c8b68a33015213f2377c8cd0fc51b2636487d88c6716bc2db854314ce0f9c53385c90dde16bc00e85bd02aa13dc5cf83a90776093c145829708d6332c29187e30c663472364c6c90fc517962f28c7718d6083c63647d98fc607140e487d88d931b2407b80f5226d1b263f181c5039225b40788a3e8cef16f41db86c90cee2e7456585dd1b2d19de2de83b70d920ea42d78731038a207c53a8a710cee36ea40fc5bd076e1b243f181c901e6207c65a89690bba367a186c7e3038a07244a2830d134123e63f181c50392250447c49478fc607140e4895b01ee03d44b249458fc607140e489a101ee03d44b049418fc607140e48950927b004c2464921847202da0ddca930da105564908a670c8e071c0e5809f075206ec2d785c10776172411c85d1091e0a2c220824f0a460cc405b87e3127a341c0aa8cba927b27f43f14921803a0edc1d481bb06061f8c2de85af14ce08e489e85d109ea1d6c65d8cb7028e32f20ddc5d303751d6e55185af0b8212343f181c90eb62a5407b80f31305246e2e884f6922316f42db8c38918712f4461490fa2b610f4653490d897a2c1247fc173029d23e652880f112e923d62ff85c4829f1f8c88187ab029d) (ReplayFast.packedGroup 6 0x1226253872088a306bc0d28439815e093c4788348883f0b147fd43f789da0fda1f7cff5042e3eea1f6c1a5022d0fa617682e91c250f9e79a84db1e7d0a7639d829d0fd50f7e10686a087bb175414b8c090b02047a1e9c00f034a04621ddc2e9076f07b488f80fe872b16441ca87a70e610ece3f4883315d50b4e26d87e90fda41bc86b82d2876343ac45784bd117d0eae16182c71c0d0ea6250841107910e7e296908c8703013c23984d686ff000c05a401d803a295a1bdc01d132d0dde00e8c5286eb00742284373803a31ea18ec01d18790c6e00e8c82862f007420f430d803a2d8a183c01d14b50b6e00e8a6285b300744de42d7803a2792156c01d183d068e00e81a285270074621426d803a09b2138c01d1589090600e82708473007416d422b803a2cd20ffc01d0765072e00e8b18839300740ff41c7803a1f320e2c01d0f7d05d600e8a8e82cb00741bb415b803a27c20aac01d06e9053e00e8a468297007418e4141803a2a1a017c01d005d00b600e802c827f00741d54135803a461208fc01d05b1040e00e82d681ef113421e40f5803a004c1f88c53088103ce22a80030b5a456c1e440df803a11541e28407080a100c1b58c1b05b215843108629018f0ab425740b7890216b2054c6030a5a168204fcb5112662ce2041c22b0b2a040c09a40738e3a1be202fc06f1845016e0ee81df07920f2c30e85f90bfa172c28d866706561b1a02cc1ab1829015e06a852b0c5900760e381cb00b201cc13187e300be015c174801d058634aa02bc0570eaa1fb43f1814b05761374198817500b5007605481c7039601640398057038a0b7415a801d00b6053c291891500eb09140b5405f838e072c02c807300ae1d543f683b704c62fec3f181c503922bcc15c85f300bd01b648d83f280b3015c3f1805909ba007402fc33100be148c8c6401d879e16bc00e85bd09ea1f8c26e80570eaa1fb40e281c703921ae40a582b901ca0c6a02cc0a9038a071c02d852302d60cc402c80570fc617042db806d08d21d543f680751ad214b45ff89fd1afe35ec5898d4c80eb015c05481c5038e148c3aa87ed02d60d1c05481c5038e148c0b480a9038a071c291816b0662015c3f18bff13fa0ae415d82dd00ea36342968dc880eb07240e5887b000616f41db85b7077617443ee84cd171a01f4043852d0486080c6b2406d815207140e3805b0a4605a40b580570eaa00043f6883b088201b419882bb05720b7415e8075099e0f7457840758392072c43d8003076e0eec59981650baa28cc48a8243048a0782036c1c5038e02a402d852302d60cc402b87e30b5e072c2e089fd02823532035c4dd0f5d0166035805900b501ae03580a9038a071c291816b087e0d1c3488c9c80d702a40e581c5038e01ac3bd88b900ea016c291816b023e01b400180b30162091406f407580d60f3c036852300b101b6054811f087e03ca035c0570fc601ac03680a9038a071c291816b087e0d1c65f852d19ad01ae05480570fc6072c0e281c7039201ac3aa87490fda1dac03a805b0a4605ac19883470a5a35fc5ff887b1b9227f415d8c870ba2359416e80bd024a031a03ac057000220542398a6e80db293402d406b8152015c3f181c5038e01ac02d852302d610fc19887550fda0ae44fe8bff171a35444448d8c80d7015c3f18001107624341e6405980ae29343f14057838a071c054806b02d2015c03a809f000610fc38f815a80af00742d780a9038a071c03581690b7a027c27a800302d61f8c0e5806d0162091445c808301ee016402b805513b203d44ea408380da07140e380a900d605a400181cb01620a140aa845704f205ac1988b750fc501b604f81c700d616bc0e585c100da01cc11c406d803a16bc05481c5038e01ac2de809f09ea05ac19887e303960724122806d08ae2f5c26e80b705762ea447388f90106322a05bc7e309ba1522036c1c5038e02a4035816b068e073c122809f02d2000c00e85af076e0ec42e083a9016e12240ad826305a201b416e830718e60c0c103813f0e5e013c4728889171a0a4a036c1c5076e0ec4168801d0b5e16f404f84f50fc60724306806d11ca23e4279423983ea056a02cc0f7003a16bc2de809f09ea1f8c0e587ad039607140e388cb00b2236207bc01d0b5e07142de809f09ea1f8c0e581c90472231446080f7117508e60e381c900ae015449f4155813e07140e380a900d605a4079c0030e3d027e05481c5038e01ac0b4800302d600742de85af039617042db809f016602c424080b70d9a0a1445c824500e6037c23480f31666021c2e684f70fba1332079c1c9039621ec00e85bd0b5e0edc1d885c10b6e0eec31f82410c46234438b82d102ca0fa43ee84f681bf07240e5887b076e0ec41dd8b8b04820774168816507ba0f2204fc06b013e01d421f815a813f03cc1e7805b013e07240e5887b015207140e3806b02d2000c0b5801d0b5e0edc1d885c107760ea406f848d02b6098c1228b4505a2090c63989150bca259c4a788bd010201b206fc0df08ae3292079c0df038e072c0398ca481bf011c66540b781520d1c6c8804f009602a40e581c5038e0d1c6578cd711e601ca04fc7e3024a07240e5887b038e02dc63a809f173e31740238c60816f148c02f80a90a5a0d1c643405b80b6037c03581c5038e017c19887e31ae6055407980b71385)))) (q (q (ReplayFast.packedGroup 6 0xa9c10041c1879a124c314402b87fa084c0158b16837b12bc1e441a1800604f62e683a881f70f242e587d906221af42d58b5a8103000c05c80b30102237c6094023a0de008c1ec40c9870e0d22010c83309ba452c0108189024a03ea040c0030fc63052010c0c9038220ec000883320de137458b80ef10621e248a5876b0006049407e80fb05ba0de444183f907960f2410a84bd01d203ac18783530042080c10380250176020402a80b31c8e0c1c47b4021827a06f48378b170ed6000c2e78c5707b6023c2bd81a122e6008401280bb00aa02cc72340218036081c010829d03fa0a34609873f12550a3625584ad125508561e58b27097a0494418878901d620cc8a584dd01fa20ec00080fb05ba41bc58b876b0006085401282070406173c2e983db205a412c2158572842b000c05d808101663c1c183821185863b7a0e0c83320de2012064c83320de1b4441d800109ba20cc8a5876b08d60fec025805108561084027846d08e2084409280fd01f60de40d087b70f7645cc896919303820fe44828027053603220e0c12510621e2400183cb079212f407480eb03820c3c1a9855b02fa16743f58215016624041618ed8842b0a3409288310f1220d442888330ed6006c05d84ad00be009406c8685052a085414e83c10c2a3ee2108c83320de0f641fc802307960b8c17784bd10621e24419906322961dac09280e901d6070407d835303421edc8b9912d02fa16743f5821103d20a440124023a0c6452c07e802303d50fee41d800109ba20cc8a5876b024a03f407d857b011e189c23b83fb092a009a313c37910621e24419906f105e189c0d0813d01d212f456749019476390a47fc253167521ce2ff8445009621ca152c2a513bd23e6239903291ef0b0c72048e7858e239a41fc71b072520f641f883c91e70ba472d48e785863f72472c2e903a1237e25683c887cf0f9c26f84dd1fd1237678e82eb1e4d1c7e1618a0a87270e4c1c286f28ce31624520425f84be040a2c1c6f70b061bca09ac4a10e3e04d43de4575870a00b229bc53b0881070e2ba81c286cb19c429b86450e1e19ac195836504be040c1a286f3049e0e4c01648d98abe15fc08f45378c8a14dc2e445e78abe16048a6453795861914387866b0c46179c255806088f3160429b8479023d16ee2dd82b891af105c433c3cb0a3a00fa0b2c141089a114c0ba816508810bf617e82f70205044e22a9169022512ce16384b2863b000c20783f48223219c4b88111231103ce4e380f301ee306c1b585ad01be157418e48cd808a0ca45fa45078886141a465c2ad0799231e28d857c895f234425789988e43017c39084b10791080600c85d50401231600a830680b708d420c805a9183173420385f50a36021a388c70f0e2211a237ac1550799188612686f50ad626721d4c4070751031e38783c91586031c31041b78236047406d81b687df22fc1f78e10917f08341078e2a8c7b30040ed401f95a625ac00f88f689670b0c73b42b389660acc31e48bd8b5616e427a48bb8096420a45cc04b0e9122d623e801308060fc235cc44d023d128e4578b2721d6128c35c46718c8a19c23dec6450f7903de23c80f691330dac156847b0b5921d635486a507122aaa437c6791619219e26382cb07c1212e229844d08fe05542e884e7023d118613a84611585207e076817102d9201e2e3866e87ef17441fb47e3894612c405947d987960c4425582ac8f9b11ec21e43a987ea0fcc1d4840e8f7f0fd464283f28bdf163c05785ee873f180c1cf47ad8aca047a3b7c60308e60e7a053c4a7014d1d6e2e3801d8406077c100801d03b91d4600889e08e9b0a2417d4741809e1d5204bc047017a025c3a4473d80920f8a397c82d03fa00540dc4395872a2b6a1bac35d06e91c7e2c084a1023d19ee12d8abd0205071e15183b5074e071a207c58706f508762078bc1015a087428885650b0e0ea408f46578cf6195a38ec41900851a8e2e586a28ddf0b0c2cf46e58ea212da369c4ef08fe0fc2364c2c714122fda35cc2ad078614ec21f469b856e1a4c3f484bd0ed629e41e54693856e22d4075408388322f0404188448d23119c5d7468b898e12e441890d721421a2a347c18515be1d04619468583c2077415e820701d62c7c48245ed946a235c5ff416982de05a41b089cc864b0c9434985e91071029e05385ec8cef1f54619858108ba044c0bb83cd0a32459408f45e58d5e212a0fcc5e503d107de0218bf5079500760fb81f9003919a62ea8a328cc70bac5ca4661833a150232ec3fd0cc62952325c669005119060cb89011025072e39e821b0942072a319c301018a3064090402b8ede00aa244c359091202e22fcc24d04960d0c19f85f88c5b005c1f9461d8a7e28522fcc27f020517c633c86568bcb022c01441a78a7a069c0b445df8092440a2e0c2a515f9156e2ad835b02f916f600b8407168a2ccc205858708f20ab408f8453078916de1a48385049516be10689d6838b0e0c0e245a186c6040a1afc35f0b2b0d1408144af856217c4257457d882a0f2a2bbc04f21190d5e0de8495011215ec1ab405f895a017a2acc58f125115261ae838502050e2e00c85d5040228cc0ef81dd003b0e2c00e413f8b5a306c09f81128a83219429f8347110913f618c8103068609c227dc43d09e704fc21f44e188ae050226bca9317d9) (ReplayFast.packedGroup 6 0x87420383c112b6255c6fc495b9bf6399c106804b20e630124acc2070255255e16285f492a712f424c495185862fda326c2c50c99252617589490f59253e17586011297083c3e946eb84d61bac48f4949a1262c824a3c20d128b0bac3e94943841a1f4a4a0c4bd06c924fe08b8a310239072e0e583c88d4b31fc41845db8ba61a9435482150bb60314048c8bd01220dea26bc4db09ad24f62338afe835f06bc1ac43ef8ba2102400683ee8257002409587e28057137401544ed8ba2000c1f7c3f507de13b41bd493b91de1f1413c9093006524ce20384d292570b0c84f4639979e18e4490cb1f17d9246e00b813c922b137c1788ad5223e207247fc7c111fd1fd61758af30eaa0af43e887f503bd07ae35681ea9223096c081438f8d7a0e3c1774575858a155a1ecc223001623b42ba81fc8057049401541eba0de418c1ec8bad03d5243e1328918871f1aa41c78bd506051eb630090a48827105c2094747941e463239cc1eb0fa21db43cc87388a33147428c803e894312843d646bb81661d1c35d4193832600fa486cf07205a11cc808490385d60ba47a949018b5204e247bc1a5016105be5a6816e91c3443c0f548df9daa11cc7c943db87fa441c217409f89be000c837914b20c60f6c235809e886b110c25e84352266288246ec2eb1127224c0f644f194763a12090c4f10241231e1d7828a914f12942d645ed86760ae2061d0c51836030c312436d88f617b2061c36d0185121e24380b0914b173403044878b1e121a44cc5a70b52133227dc4fb0791070613281c08fb7003c3ed488380260fc238cc7650b0a02048444369839e1c641b481e081570294055803e8d270b1c17486928087231c42d40098012010a43ac33b0d6d21465b48b7708791bc637b86710de120165d8867117090e6e07b80130eca1204591839b01ea15fc29f88af100a2d24428485b8b9a101c25741ff879a07fc1e544138826047a3cacad505861e5242ccc37049d214635d80d918260e9c5fe482f8b9a45b235cc4530d7111e621e8479087d208606f80f706ee306a405c45f08260f222afcb230abe1d92402c01709020b8c226880507e1135e5838b1f09ad2016274811e8ff709940f047eb89ba20823bbc77710751cee10985e2843f087c1108102861b087c110830d059e040a39cc905024a0fe45e480fc822711540898c1b079a459444c84cc8e6f1cec39b8739188d1f8e1e58c8907911cfe2d585a708d21c6429d86f88d631ac458f8b048e3b136c43446d78c023a52351c29d14ee2ae22a9c5530a32047a016c281050e00b435146ab809a390a210c01908411a5626f86e48b4307543558b168a93013c2398a9885ef0bdc43a4513899e206a287c473092113d626d87a28897180c82643e38f8e1f4428743b7870a16821d8c00f017101b62dc85ab00da22f2193c3270a910d5e0378bca81ff0db430f8c36812722bc23d871c8123144c27a408f874e1cfa046c08d076e03fc36b87970122440a046c08d102a0f6c049808f210902368888001011a07b219bc079066e2c9c22b88af0e3a13ca19bc3b10f761fac1fc87e3097a0f3422184c708961fec69b8e73009224dc0b984c1098a1a5454c91030e8a12d43d5877107c60544032833706ad1fee3dd83b10fd61f8c25e84c70896173c2e583f91fbe136c1698bed0f461a544088e6d21a200045e390a688973f14737844b1f92172c2f488071f960af42ef909317ed1f8e1d887bb0fc51fae1d887bb079612f43f1cfc70fc63f542e58fde8fc7136c73a80490dc91c768758b27115e154c28c85ed8906047a225cfc50b9e3eca1d8c7bb07623da47b685cb0b9e3dcc5df8f6688770bac22543b18f76036c21d8fc50f4213743d18aff07621e6c88884551ce600040238edd0bda3edc2e983f71fb117b600182e903d607b407e8ad5040e09e40918e030b6a00f221dc0db0f76000c2e585cf08763f2c7df8f3309ba0ba43d1879b222203f456a81eb02463824103871c88771eec7e385cf1f76036c3dd8a9b11c10fde0b1810708d60cc42f643f38006139c1f983f702aa047c8b2843a87670ecc07e47bb83423f523dbc4c7114d1d7636c81308e7f0abc0da470b8a5a131c5bc47078a6626ac5ab46ff8bfe4132273c40509cd1b661968b6a8da7014440546818d5e137c176868116a91b46024857a8bf70bac2fd46c989be0bb407f40f181e2065a35bc2c3114a0632351c549049919ee3e0818c8c671c1c587462b898e2c1a313c8370f05035e31785b301ad1856175820f0bf742b459045f585d6216a2cec6010f05164614181028af7094c83e455da2061e34075455b88862ada17ec2fd034512c62fd8b4b0be9058e220865302c6041a257cb5b0be912ae1da83ad04ee16dc1264495858a07521c6c38d0dfd122636c87fb0e1511de1278449045510862ae8b25061d103e00c85d507f7216420483ef081e0fca1f7c177168d075610b81d487bb003c24443d3802a18ca1d4cc5f06c90c4618888dc86f307341f7435384c219ea190c4c70d9103d624080f480b316ac02c431181de285a0e0c1c103c10c3e00c83dc85a30c7c16842ef8c861a8a171c0170da50a9e06d83d2853b107435b41c58642071214dc5610c550a462c88ae6851b17443ae427f8d7a190c335836914f9085635485890d4900d613f8034840712c401c8b1a8403)) (q (ReplayFast.packedGroup 6 0x4ba01fc101007e010c11d804d09221d543f6840d0ba245b445f90490aae060c15a8b20881b1e1c82540438b9a16e40798042847729fc471875507c6378a01fc101073604043c2803f025f1ae423c403f8202078c00685b9081a015c10e803f008204bc0e3823a87371d9429d855f09022c8c009839b02aa0fc2080c101012615c42ed410189e60402368c2c500b9040641b8101227a45b436848378ae204044468113106d22363ea845d123e09ac3768628906f20dc89e89528ae3223427984570ae122361ff890a8da320dc446894f058a1b443bf8e8e929f1dfc81345db9d16176c80849498b96408a080c1011292253c74590112032012412989b292af2cc4076495391c63bbc3c39014929f04044a48113106e238c80849498202172c485d0231d1601243bf48b988260f222b8c7cd087e15c41e4853b082a047a446d01d0f0e3bc241bc049009a3912279cb2708ae13cc45741018126040480884911de504062e5902305d604040f38e1a8f0f01343bf478588fe14da3bfc75514491d4615e88068bb701244714491809a238a188c5db1f5108de7d485d11f0900ee01c8f9100761d447b783110efe12447bd85d31f520b0c3cf883b1686310425e82368eff3dec2e984d71f510c463138491062212f426382368ea30ebc7b7823f841e08fc7c246e7809639a211fc5d1047d1b6623380c68bc3171c8688786811f4294047888c875f0ebc7c245db8ba63dea1d7c5d51ef508fe0e882eb1f5100ee01d8f9884170834602403b8072173c01d8f7a811f424c3c2403b8072172c7d4864f1edd00e610583af007600e43738836807300443a8823f005e21541428301011e06d43bf8039019e03441e48be7079500ee373820b129e00ec7c88b370bb617847c245db81ba46b201dc20b075e1b9c7c88301007621547b78577166e00543b785bf1da515de32185da875f1b9c1058f9112920ebc59e88b9167a242a1d7c9490dce15dc1058f91075e3ea459b86d892931b9c1058f9112b23dba41bcf91166e20da2bbc6e704163e444a98957129215dc4ac890a8aef3e447c48fb10c0614b42bb4959802a25624adc6030edd256659b82fa92af071410549538416253e00c813c917322e47c4490b966e253c4858f1e906f17147c887411da11b663b78ed7106e3aca121c6d904850ebe00c823f050a0fec3bf83a7075e0aa41a4824691733b547d888b91e4d253e59b85e19f563c8c2f08ed092933dd47b98f690a1e3b1a4a2c75511e91b9e1058b13128a082c7c88fa9038a3b443738f84928b082c5898944928f0bb44fc49459ede45b41058619094a3e444a2804f1f32251c162872307f637e24a3d16d1f4d251630c8ed0894b00642ba8b53168a129462646e789b60e5a2edc6bd0bb50f5623386e6824313741df403b818a0c0400a803b07aa04842c78c24927b0bb484a490b98f2242a495c4df08e9237e10b867a917313741c041c590aa0a1411f8107038a092a2bbcf911daa237c2bb48378a5a242a3f5c25104f5168e16287410b45167e16185a285f70b0c17d402f805e2bba17dd0a50f06424c3e4859e805f005414282fb11e200ba2dfc7830f92429484985be8edf1d042e243b985da2bca105cf7b07723e443b7820b1ede2cdc3138f9b1f3e180c29680ca841744f4105476f8fba082a30ac2ad0cd5178629687ea892b1f0424a44918c023e8221acbc1086a2eba1dcc20b1f2244f424886131f56180c29680cb0b260ee2248cf91041644f47ba8c590c06184c30a43b99f5e23046fd43a1802604f219cc41902550cd6027876e862320dc420883b0f061d5421684b8846f0d947d3403d846e00f2105cf7b1f220c441058fb11ee6180c19a86271f390cd67d88f910c0614b419a8dfd04b22f0219acfb1041a180c33d420b86223dbc7c8892b117217844eb852d041e082c1048d111a2a3e0417590e70586124426d83350672427c236847107720e822f0cf8b1f3e0bac26d85e1041e2384419897b224122e67c883fb0b5e37d445c8dfe925724f4495894709b625124a3c603077d25162d788c11be524ae7c582eb09b616bc6ff8bc1097a24aa49ec21d127a254c043493d8b5e37fa460c953178122e6301820f12891bae1038ba08c9b084c3e9461581963dc22baca4f219a23045c3453389b64632188cf911ede0c4430a8f9d041e45b47d685751f4a18043c187c90a6515d68b68fad041e172449e85748c2b0c447b78f9122da18547c88f6f062245b42e4864d0dd6251c10785fb1f0e399c2f088b8928f3e6c73082eb058a012c579464d8b923e447b7831122da0fec326820f0dd617ec4ad464d9bea255c7cd43fb801a0fea30ac64d0c2a25247cb464d9f36253c7d143119ede3e4432683111f4a18048b68fad128e3e243d6878321a21f244ac8dfd08322f0425e8b051e4e2abc09549598f061f241068532928f08746fe82c510ba246c7934311a2da17247d682c5127a01746fe841915e6155c4ac8310927b012c73486eb88ce1baa326cf6f1f2224f44ae916d128e2f0425e895f12923e0c26d864c92bf3e1c7d184db0c022c1a4aec21d128f45b44a38957129237da4a3cfa31bf618044a3493da2da257449e841917821a4425e82eb12be17ec1628207213e2b7409584db1e3d257e7c38e6709b6012c372493d9bf2257410685fb1f0e256c26d893c92bb) (q (ReplayFast.packedGroup 6 0x264105c0510dba15443aa84bd099e1f445e0827d10d60ffc105427d80262cca12ec03f00760824297805104ba000429986dd0b3a12f41b290530b9645b212ec03f0076082402886dd00021d5425e87d10fda0d9441783ff0876167480e4209807e00ec04c820904ba051c83c83ff04fa0bac48c8251114631441068e2484bb051c32285eb04ba09f68408f5284bb41e4175891904a24204628820d1bd1082604c803f2102422440489c11e85067e20c80fa81371d541f1403d8892003c067856d04ba026c094803c813711242ca8476813300fc211803b0132026c0cf80db0586082417482b70fce24240cb42098c823aea0cfc099013600fc211803b000604f40cf89510411026e01f84230076026404d827d009e25444af8641141a2a0c046896484fb00fc211803b0132026c06d88e3102609e45098f58813700fc211803b0132000c13e804f027a026c4a8880884fb00fc211803b0136226c35941eb89ba0e5a04cc03f084600ec04c81eb0c823c1a0f5c27d0132067e01f842300760afc42186cd033e0cf40f541838306427a0f5c4db05d642e489090a5112e0cc42f081ea867b10b421590fc857f0d1c409819707fe09e41288f0305d6136c0f688a30f9e3c042f0916c84fb09f401f84230076190404c8f0684fb00fc04c84230076254410485cd04fa0ba40cb913d22da09444518f1684fb17342038813227a45b476185750c5a127c2c38c1d0c6e1232104c3ff1ded067e17587550f0e1f443f682bf180a07b4853820906e20cf413e87e50fed02663e5803f084600ec046819f009e11cc2a48741072e14043e884d50e921de4409864104f202620cfc03f084600ec3e5819f011a204c0cb864104f209447a6875f172e387a0cfc03f084600ec3e5809b8bb21f7c046882b009e11cc2a48741072e1d243e884d109aa1de4414809987be07b404d809905ca067c24e840090570ffc7a9882b172e389a415c19704a2204c13c875e8fbf10343e8882a8f971f7c3e5489b809e00fc211803b0e821f444158949043a1734435889b227a45b471d4949809e21ac1ff9027129245b23e5c03f084600ec4b38965141a257c1758813032e190413c825103da244c3e58b831c3d259e01f8423007600fc4a88809043a173489e8e2722da001481e8017058a21747a9495190561f3c849895092cb1904802495f8c8240ba359c7550fa21acc16283ff10564034417903c90570bac41549578e82208a3efc03f0846248401d4257869a095c3ef833c92a7148c28649218e822482359c6b3032d24863e388bf8586281c0eb489b952e065a286c347102614340cb467197ca19c43de4517868e145c40943938c8a1c3c1c94859a0222834825484387fe3c4a40cc2d317ed20364358e1c90130ffc80647cd85862bca3dcc6f30ac21c6a211c03f08451ed650185c18c023c2221bc5c100ed108e36988d2878b1524297843707f210c42218423097a0f1221bc52f086d156e0568b49097a156a39dc3f90051082e813820b1c390ea632283a885970b2c3da461d817a0ff410985db96161d12038c53f13b621940388496815f011c2ed4071868e204c0cb80af00e205aa046c4dd05d2023225ac9db0c3a01c40cb403f89c200fa200c40110321ee215ac2e90f4622a43cd91112232202201fc497007e3dbc24b803f0e7612d415a87cd0c8e17ac16188431f311f3606e80ef177e303a15ac2b5177e248215ad079101a37e415a8fa10586094c4778b9b11350ad61068455056a306c3e6852300c218cc862870f1f35203683c83ff101a16bc7d4480d977e37f239dc03f096a0e6c39d8df320f22dbc06e473b858608344eb8f890c8e17ac7c0893b03a91bb61618842896b125c25a45419616203225ac4b5007e399225ac497007e234c0238ed0892f276c22a84530a7e276c4098197033a03fc2a0403f90b2024c01f411d87fa1cea032c2eb092d00fe4af8147007e3cc401f8065023a39d215ac455183616b43e6846b00c20f6c86282790dda093a08ec859001e257c01f82b50c8e01243aa88a905ba1f4400087a3023a381425a8b9b085d047616e84cf0092440c3c6895302390ad64af88bf007e3f7a08ec11d02e612d409182b501cd01964af803f1cea216402480010eaa1e8c45482dd0092440c3c68173096a019415a895692bf216401f839b1cde01244b2485989e6259c01f895f0eaa000441d8815028e078c18587a311520b7473a8f3110b20cc425a4859849e0934150828b0746216225ac173099e1d143c4873d062612d45f14967807e259c1498edb009a25924b3c03f12be25963bf8fc712c328347ef495f80920134720479198063f12032d0870ee6001c034806504a202ec125884904f208ac35081290f2125762e28547a1ae446426d854692b317344e34953866e17224a7c0cf0a3101be037812e8e5b3b043098ec2807f253c049894f007e0f3c22b872d115d1b3e3678b0e929f157c01f88bf1243242c16188431d39242e1ff8ea8917f1dfc27a84db05d628943f782bb21ae2f1a185c455183616b4291846b061522360c4811a906f306c2d6852308d643f23c3c2eb15e5176e161857a8ae309e405a455f8092234a248c04d11a511e6512840da232435c11dc9211685060e25e8bc08203083c4e7403f807e0a4c080412f854a092a01fc101073600fc08080438f0a) (ReplayFast.packedGroup 6 0x2094267852307e211ac2ac8929231e16344318eea875f0ebc01c458988d215fe2dc84ad0329156e50784748a8708ac12744938b362d5a1bdc2c506f504de263861a820b0b1c437410197b22c1a039c07307de40e42ad8073043a04ec080847d20f20fbc20483cb097a041401e8ac70dd504167e88fcd158e007c7e9410187de156c10e840900e604dc1e584bd0202041432086a30ff6124c27f410580e604ec204821d0ab604dc1fd83cb097a040405685650b8e00347e78a3b020a08e41f589290a8620141f84101807a1a8c1e0903905d62b1c080413780e610241e584bd026e15fa1b9c2bd0ff504de039855b08120f2c25e858906e5041610e80ad18ce1b6c51d8409079615940068bf908d205dc25683f1026e21ec118810500090dce20483cb097a0fec2e380ad001a1e0c58390d50fde133c29183f11252163437c8331068a42e415c8fd1057a268c1b94589807a15fe86a85312075156e039855a826b159426481350e1e0ab41f8857f0de1156e55383fa89df273c46d8af2820300f47828e9b020240c21bdc4c715c501ce297840900a204ec006867107de0fec1e5855b015a171c25e8601088612e441988351076446c3ab87ef086211ac1f884cf16b201cc405837b09de162411c86bb093a270455646bb807a1be45d18fde80e71a8c82982eb00e6429a338c40f0a5e08742048051027600341f783cb0ab602b425e81c30dce110c25c8ff51ffa202c41a8757086211ac1f8837b16b213bc3388f3d102e3fea23ec40907960f242b2800d047228ec23483eb08fa22d406886ba87ab0d941ea83a88ddf1fbc5e645e98bd20d92375caf520610c8e8cf90a52142424c2f681d4854f0a9c40d83230f620c120eacfc11fee075470a46e78c023fe2363c7550f8e2952359caf71e811ac602582048cdb084c89142f18f064444178881d0dd6225a327c0510dcd19062468fce8c6f070c7f7462d85863ed230ec2ed13f22a343ff45fb9ff217fc7ff45f5809639fa18dc2c3063517a6164867081d7004c07545b7849609341c288c70b6d178e02389448bc3011c841459f9eaa17fc7a745878dae3a4a2bcc21b052e11fc0aa4073866201ca2bad093214915ae026854f8e8a440c85090930ddd14ce19d8b8e874703541da82af17ea0a7a18dc2c71f7904560dc811507460c6a284c7d311b627e2283c2eb160114060ef8c9303c113fe13281bd11a2188c15886da89cf0bac48744d98ca2081c0ef82bd13fd1276301905c891b180c7f044898c063c52243c6010c063d7a23bc6010c06415a237c38b0396081c39d443b8ee21d12215c54f091110a6321866c8847011c30e40c388aa030a1f9c5d107e510862e6857486d315ac1b443df8baa10821d9c5d109cd0c9e15183268583174c62d403d839a00f2088c4c7022108f6027886a841717342ba885b16d20ed436341c38c063ffa0cdc2ed0f99050e3a0859e826718041cb40eb88fa2d1a04cc4bd111e3f4200fc01f007e00f47e7401f803e00f404c80510f010266000883b007a00fc79880db00761b745018b11097a18047ee83651fb5007e00f803d01de037415f80eb013221e402783ef1692204c77084bd04f2142204cc03d01323b6a075c2bf01de037400f803d01d621e402580ef07de2d2420484bd01fa223c73c40fd8006050a07cc81120de1e5c1d940eb807a3f1a04cc04f10f1007e00f803d1c0a00fc366821301d603e404c803a81f300f406d8eb50e821f44237881281d7084c17481250ca22e5402780510fa21f3c3cc909315aa03e415d82b709b20b040ab401f807a381410985d903c608f401e801f0f02026629780510dba154450187550e8a000425e84c509fe18044308769104e0f2c1e683f9088600a42f181c30861007e109807f0d9a03bc17481250ca203745ca80510fa21db43c78799120a026407e80f907f202ec2bc83cb097a04cc07582c102ae0d1c00f412b8d8219ba04cc125004900f61058099057e082c0cd803f07be00ec01e8099032e0944409827902562162206c177090d026604c803d007e0f7c01d80db0dda3d621efc18304150f5625e8a10872f4354598874e84fb435c358420984d60f5204cc20b03360634104820b013200f483c82bf210237aa104c2090336082a104c099007a41e4104418d841a0b0c49d818c841700fc01e86ed2059082684090891e8a217c70c419b807e238c3208051007504ae59c82c3122d00f610483ff007a00fc09581830076036c4098279058620647b182e91125060e02888d28257082401e8099007e0684095803b01b6065c12883de8287253c0cd412b84161b7425e8365079a0974283403d841200fc01e83ff025640f416281a11012050c174885d09ba060c7134143a07a0b145748823098e21ac3c790d7028504ae17581a102561034454412ba0160b142fd85f5040e385c5e08419097a04ac56e8f42807b082404c803f007a45b41ff903910322a7415e84bd100e17a41e5403d905e00f470b820d04f900f641783ff201a2f0425e82c317ee2b743f68f4316fe1e3c06d803d216a3a1219ec6011c6108261ff8209032e204c19e8251072d100617588f287bf25cc1748f48872f09e43af864f1c6d0dc616188ee867b41e404c42bf884e10a213ec9d7101109763009018841300fc01d820904ba14bc028827d0a660ffc435905884fb))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c21c4301860211ac3b3852318361df40dd430189ba11042d685230efa1f82121c467078209ac21b8184845314b45b98b3121a903168728301018a0b0400a83d3048624fc1148900894b0cbc3ed42438ba60c0406282c1002a22b4121893e892716b41b580c3114e123a050c0a100090f7602383dc890b190c35f861484cf12d424b40a188ae22bc13380a088fb042c34f446588f60cba219cf33177e3ca2173d1390b9e0b9c32443f1887a110429e86b8824f094409343dd817a294c3a443b98992132c156832386da14da179c17701261c92178c36d00b1066e19d819a85cf16e420a86c5095d0b862638a2c85af2c9c87583f91185067e2e58419175e067c25886c30fc50b26089813e83cf20ec11d41d588ba09ac314419b8a621cf20bfc5c521ae137429381ba814310fc2b180a0824f110c08640e188d602ec2b8406d805e0064036409988ca05fa036c5d105f500be017803d00da127403680e1005e00f404c804f027a004c0438f1b097a434c5104099800220ec4138b8b010e110c25e809880db00bc01e841d00da0bac093860303ce38e2093c02f05d6079c017876f01c2101c2e6841d00da04f400980171bb6041626f82f081c300bc01e80e1093a180c17581e7007a10740368e3881c30384017841d00da164c3138e2c81c300bc1758943005e0bac20e806d129638aa04cc4b70866133c070402f81323ff404c802f0032175430c849d020a168c7894105a2da4162017c019005e02642ea80190b7e1dbc30c85d522da3c5a04cc1270032004c00b8099010e12f41618add12ae3ada070c46b0211026609380170026006408280e105ae0b2404c40e1824e005c0098019020a03840cd88df1dc5066e161804f03361c8c79c40e1824e004c00c8ee70c02049c00b8019083a013c79e83b901c20c6c19882e0824f04f41738127020a107403683cf05860bcc0e182c3083a17143c183230cf627e486b87c9075e085c16e82ed03aa3b8c79c851308e90bce02782f285cf049c017c5d505f6050c301860120aa00bc78a4127824e0b9c1ee8b33099e124a1a6c04f06990f761bd8ff4869b1d0457986e510fa195a173c127020a04f4161841d0eb218047fa82e713e50bce3918ff485cf1f1484982b906623fec170cff90a2e0ea2093c2c30baa170c41d887f22da050c17084c716ae2c342678b33024d0b8630c8f10824f18647834105883a01b408280190026005c6ee8de7009e066a082c41d00da041409381958c0638e2093c105083a01b42e290a5233e1e3c86b90930b2e4284161867b12aa27e415c81d7040e0b7417682e105ce0a541a6866918de38548ae82f30a5a126423a85ed236244b40658761098a130433e81270dc6039c4c4870c820b0f7420e806d1c220b0c20e806d0baa04142e18195026e38aa1eec41d079e467c850908300a222fc1d742d79dd6013c7a082ed09be1aca164d0d70e823bac774892b1d6d08fe0278747211908de0258e48835701443aa41958c0638d46138e38826b012c3bf41058b9a2f14589882f0949034600c85d50a9d02a60d283dc814b0cfc12340998c061712039c073001a01b47c8806f08120f2c1e4856501a101d6263810480df01cc0368f91014a01bc204800d172e001479683cb09da0262037c0a5007a078c10e840900e601b47c8800d172e00141e483cb09da15fc2b280ab120601bc02b8469165e272c03a874316c22c22037c0fd00dd0296204807300da3e440068b97000a0f2c276840f097a3fcc3168add1e6d01b6052806d026a029420483cb079215940548073001a03441fd83cf046e3b4451d82eb009e13bc7324135821611f2036c0a508120f2c1e48565001a034423e840907960f242b2800d147608e41f58469125201b41f840d1847228ec2c440a58152087403980a5172e0f3c7b78039047e3e62052c0a9043a1024039800d032a12b400283c9079613b407e83fb088615942bf84bd015611a406880a5155a12342cd849c80eb00340028409079612f41e4857f0aca03f427684c900ea0ab416b81ab07e2133c16484b702d620ec19887ef214e0ae41618a8481a3171c27683cb07920f3c01e801f026a1e443d08fd705d630c2052c1e3061212f43c180d1160e1fbc02584cf07e2121416b80a5055a147412a84b317ee183472d44ad80763dbc59b86271f31065625681950812003430183ef07f60f2c25e84cd155a3c5482e804f0d29133601e912f003e00120cac1e3081200342e290d7079602b425e84b7099e0fc449485a9113206540378192895b00ec59b876f1da101d6006840909920ab416b81ab07e202e41648b2f0f52272c03a43a380ae02ae28c8194815302a420483c908860f2c25e81cb001a02ac02580d1020308e437340d182024192055c409039628ec73f40a987de0f3c03983af172e0f3c03983af0ab2103c02580530812003418483a307920f2c2b280a904aa0c6c2668a890a3a0fc4055860d1e7902a6204800d07460f2c25e83c90aca110c264819505ae03441f88469099e17a405490031e82166c7e043a3843a10241e580ad097a064c7fa8ffb1ffa205c79e4193881200342648193095a0e8a2acc3cf00e60ebc204800d081e00141e580db07de12f42ac8e6d1ca23a042cdc2c315b9156620483cb097a0f242b280db001a0f0407e86e7088612642e28b0721aa) (ReplayFast.packedGroup 6 0x52c0a78283042e11fc841804d1cca086c3ae81b91cae19940aa82c31046074429190d70be612ea1bdc5ff1d550d361498dd8869700642ea83da863b17fc71c4267a1420d2a09bc0bd0bb504ce22a89da806b099c01a8fc71dbe2c4c1a685d501ee0b6423f831d0aa61bd201ac267006a04dc7798137077e020c1cf8b1306f6013c1fb90210db2145c09943f79626020c1cf837b2046404416286810f3e2df441d8b1086f74034802837b20421b6428b8e8500760f7e16183a8806b099c1df81371de60e7c1ef8047006a173c8b683f687bf0e7c1218e8a806b00d41ef80c7180e110c128827b1c350efe09b84fb0886115c24b8ef305920efc744840b808e234a1dfce8b008e094c48e8f84826f2c4c01781a10baa45b41df840b1e063bec78082c5154204da205cb13005e06842ea916d077e103c00182fb081600ec06d819704a20d2c3e387c50eaa424c023843304860eec81b8b5514f510ce7548e971d221a04729440b800615aa1dfc00301ee053c02184050639099e1df8fc71dbe099c589834d8baa45b44738fcf1fbe17548b68fdd098e0d32133c5d522da099c7b78fdd11ce1eda1dfc3bf07a700640024143803217540a143bf88163bcc161884504ce0efc7c2804d07a613cc47d886b1d190f4e1e984a31ba61c8c74343bf883a0efc469440b908a10cc2058eed1c8a090c4748ef08817102c2e7916d16261c7c21b900b201a131c0028add002a3d0a21bd16d009e0fda205c2c3108a102c02790088867211477982c3008e0f7c32291390817386c391901087ef21ac81043dfa042011c43543d3901a1c8c435901282673a2c01d82c3010604cc80283d320160f7c1d4c365075212f419888b687a70b0c26390b50f1e21f458683d2826700ec16183f7204214bc1ea813320310fde01d82cb8a5e0b2a1efc25d0d6a401a1edc0470a9d0efe0238049077e3bb21e9cb1320190efe1338eca877740e43009052873f1d6412ec25d20110cf619e8e2287331a0c88d9120864b19141b2870f0b060ab217fc4dd0b8a2c1c88c82fe856f0b741928751056d0dfe5da81fc86970b0c0eb433789b61682071c61905a60a1416181070662038c125430185ba30a217fc4bd16be0f2a173c4db09ba396a02cc58100b10b4e00f8fc685771a6456a42b58b9e0b9c158c5b90d860abe20a84ae854b16ac2418c14853f16ac2dc84f7116909de61083988103120407a82930101080600c85d504020ac458a425f898e1d4a12cc5d508120c7442240e5809a0cec2988c210eaa440c41d87ed0f560394595415389021d94591868d02b2220c1e190eb0e3103960a980e50bd902ae07a80aa82d3115c21f85390a7a22e20aac47f01ee10fc0b481550639086e2ea8019029e11fc07b8259087e14e408f840509d2086a12cc57909d21ae211fc27908d60f72105c52d047d03d62048b4901ee03d2055c00d01ee2e5c204829307960f24055819301aa1f8c157851d053d055e07b8b3302ae2d120c5c82118360f7c06f41578b7a24cc205882104150486135891f0c5e01ea062c6530ef602d6253832e813f2aec05940718faa09ac22e8185054a057201bc84d068e23ac5a7402385ba0be417f825f1231007e01b8fcf003e3cc401181eb1dbd008e00f8f31006e008c0388fbb013e3f7c0628fcf0c8204847f0409f85d2137404f883301f208ea038c01f1e62137401b8fcf00e22c4c32083bf1fc101c67988fdf05da0b4c5f982ba803f00dc7e7802301de1e0429780711dbe11cc05a90fd091a3f7c1ff8b131faa007c7dd407181de00dc7e7802300e23f7c3ce8fbb016a1234062c01f17a102d60778a030f0101c67e7878100a2136c5a04037806e3cc44598fbb016a3b7c27d84571cea011c0388fdf16260c02038c00109e900de01180ef0f0200dc76f84fb08ae39d40cd8c211fc213d401f8bf0806f008c3c080931cea00dc3d38fbb007e066c7f0403780460b247ef8bbf006e01c47dd40a189b6011c3d7402381423f3c0628f3109ba008c76f83811fc2055c7ef8b131f760ba407c886882af137417680f90e39008e79884dd00fe41e470291ad1f760ba401187e910660aec15b897708ea12ec1a58f6f1fc214a40ab881304f20eea062c0a121023f3c76f847321ca38140c58f6f0a5e43f47ef80c51f76096432385eb1faa108c3eb8e7504863f6a062cedf08e63dbc29790fd1fbe031458984cf07023f820c5d0e51c0a3f3c23983051f76062c7ef82591026191c13c85eb07b63f5212ccfcf009e11cc1cf8fe083172ef438e4135826a39d2050c2591dbe028479884dd03160ad47dd418b9dbe0c041338f6f03162fbc27a879b0d91028612c8edf21ca09dc7b783051f7600fc2db8fe101420cec298873d1ce90c1600a800484ef0f3c133847d1fc239d40238755220600048688815061623d47ed4259a1023cc405a8fbb007e0c0205acf3107ee1e9c7ef40b38e021882038c09300e2000c1428107049616d447880b1016a0d1413b8483038e0e34397403785920f3c049837f0866036c255803708f611442418545087e24bc35c80b30bae172432482ad0796105c41c832f0ce600b41ac40b38bb215f420a83370a3612c201bc09305920dfc21980db09561df400184410d1a0564291858501020ec40598287060a046c01b825907950dfe0018285020e16d4058837f02be)) (q (ReplayFast.packedGroup 6 0x25600f8fc702aa025401f8fce82ab025401f8035009e3f742638a0d1fbe1b9426f80010dba1e0441d803b12a62c3a091c52d086902567f0895b0129025e07b80968187110c3f540959f9e0b4c07b80950efa025e07988a5018502562e282930a1639d2013c47307b9009626782dd0e8a1da48439131017a00941e88029004e0794091888d0129009616e80470e8a1da405e83dd012e07940c48be1004901ee233891f04d60f3403d86290ad20d8438b414f890e167a0a4c1bb008e027209fc585037102be2ff8f6480a7138c0f78bfe806b00d4029801e813b0dec74f408f89123bfa042c5c11dfd020e000808480a700d402980af011e020c04e82bf172e3afa04ec41d02aa1ed420e81550a5e01441cb8cc91e0e180c2448b131e26136c25d8833106a41bc88d8757013a11c4236813f1e2208441ea413f858a1abc4d684c3097e19fa04ec09d111610c2047c03500a602bc027841d011e0554041813f1016075c09f880b001615241fc83a3079504fe0278001057e16745cb8f5a815f04fc0578053006a3bfc0058169000a04ec24b8a81029e05fa09fc0af027e13cc77f413f815e3bfc09f8ed114fe13ec2218e49124e3c22057c053006a02bc0a4800b010605a40ab81e79016075e233826b00c218920abc8232232435c11d81570ba60eec3ac4157a0720bec89e86a2829300d405784f3041502be057813f01a2234a057c15700a600d40a480d1172e02ba0a4c03500a6234c0238b9703ae2224173814883af125c01a88d3008e075c12c8ea683af0ad4750415791a603c60268ab0815f03c484180af0dad021640a81e680db15f435c4053806a01b40428053057e055a0ddcf150bfe3c220a7cf151dfe17fc09f8f0880a700d4029808511123bfc0eb8f1282870ff481640f191f223247a74085810a00d403680531242013c3a4906f0e3a420c444849c810b00d4029806d01e2050c0a78e2309ae40e4841808503761e0c3f783cf03d506ee1e7890d037624d47a641eb860215da0a7c8d3008e1a8c1218e94810b171488c876d0109050e3ac803500a6234c02381430c26053a0a1c03500da014c4698047079e050c0f586ff2086155474e41eb808e07ac12885f9049a075c10b85d30c861b0417b42179d52417434785ff20a5075e2a38822829f0f3c34f837b1d3e20dc7544143863a050a078c03500a601b40788758810b085c1fe8029010a0f5a078c14f01e2011c322819704a2075c0f59139205907ae32e8a55042e0ff4042864a83af0cf44758dd4829f1914444842480a701b4029814f02af04ec75f8a810609053e0298035029e0afc77f40538436014c0f582c500da04ec0ab804f0e8241f42ab8af30ede1fb414a86030c02426c1b7825682af086c03681eb058a053c01a81d7048640cc01a82430d4601b449a8e23092a0f3c7a8823d121a40ec2e78156847b06ec01a41d7926a065c12881d70f8e435c44f8f50843707ac0a7823d01a221aa0f5c06d126a00d40a7903703d63d82101c20313ba125a101c49713b6116c432853f08920d1c0ce871b1109053e1018035079e01b410d84931e1200d403683cf0436124c101814f12c621fc1708f14829f086c785814f1e31080e01a83cf00da086c249823f04060ad616283cf0d3e30ec42b4203847e00d41e7806d0d3e0b14101821b04b3258c1bd8782847f00d41e7806d0436124c11f869f08163a8211fc3cf043602bc34f814f1d5d086e4ed8457092d080e023857a80db01b401a82030436055400a8ebf0dd23bfa10dc2031da20b0c27d845714fe215a101c0350406082e248815484071244469804709f6115c732415583c600ec01c8f9106223b442878faa811f11cc6108827078901b6036803511a6023c768806d006a0f3c29987ef0da61e0c2ff8f090aaa29fa047c2c3079e013c023804d1f22023c2ff8e650aaa3e82036c06d11a63c540268faa80db01b476882c300da00d40aa85d30b9e234c02882031bc23c0c19b8efa84070124411854709c239320aac06d0a9e01440248155040645b4780420380da45b42798e4a82ab0b0c263882300df1e3c86b86ce80db00d4248803b00da174c161882310ae151c02384e11cd101b62a78823008e151c89e84f31cd100d60368fc700da00d400c85d500de05547e7406f8526103c01a806d0baa00640378155891a3f841058ede80df01b47e78edf1c0a055473a406d80da01bc779418b840601da037c06f00da255c80441578586131c17086fd10fa21fc2dd83e10f1e2a841988523103d01be036869f00dd053e2ff875880df01b42058e8a80db00d4037814f1e2a01b477f414f8032175478a80f301ee053c2038b5302ae44e442d82b50d0e1efa0a7c5d501e63c2400c82931c92094c2ff80f7029e09646f28f070f82295209bc047026d05562ea8019047d050e718868f1bb103460238e9480df05540c5806e80db180c036406f828601bc06880471d2a090c819418b82aa062a0e8c04704a61b1a0c5c6050032175401a86a305f5055600c85d501ee05542038b53168a055c0c584af08fe145427b86870b91055601a85d502aa0fec2ea820103a20a4c1a5821a847f052c11f814e869700642ea8e9f1876052c0a780bd210e09e42358a64843717541008e3103a3115406f90c50c22159a0aac5d5006a0fec00c82930baa0d2c1a6837b1d3a) (q (ReplayFast.packedGroup 6 0x8bc5bb814d0466011c0008c35102a0962119c22f0282056c2298b77029a0a641a68ebd0b9601f20d3c02500de2efc5e181410886056c12881ed083a0fdc1ad8483034e3eac1ff8fa8834f056c0a08453133a0d2c1f98148829b056c130814105ee086c35c82330a3e10542fe406f898e00940a0815b0532114c1638bc3177e01bc72a8ea307fe172c752839d086a01f606d81a7055d01be0128bbf00de242c01283f7098e1074735837b029a01f2037c02502b60504229899d083a04ec1a5837b06b50026004806f20410bee0f68f8680df002403780250282056c221825103da3e9c0a0844302b609444598f6102162e5c11dc23b1e21002601282c900de002416384c7004a05040ad844304a204747c2802502b60504229899d06960dbc80f86d50b8a0bec285810b1de10dbe1fb9024860b0fdc7c5411da0f61e2c85a40559df2011c242400980de047426382c707a23e8426382c707a200940a0815b04221b3412d826108a62efc5e1841d06b6120c7d48f991e460c141b786b9020604b400480551bf1084616384c7086d047603784c7058e0f445e1811d0422011c1ee42598a460f5c220411d804a0504229815b133a0d2c03784c7058e0f4420e83f706b6120c12c810b0291015610983fd023a1db43c7802900aa03b2037cea7004a0b240128e8b177e3aa4012814108a6056c4ce844304a2053c1a5825b04c21074182836f0d72040c74f814f0d9a3a745e182c7098e399472b812d0012376403e814d00de0476430887d08760472037c4c700dd053626390d5029a4262004c2310826002221dc6070cb110ce275836c869714fc33041ed809210ec83d417d858e27ec0a48af2829f3aac0868e9e804b28ec01240cb9d0a01cc6ea407d858e1cd4241402582fa40dc03e802502fa0b1c21984c70196401c0398e210d260f447a78ad71ae1032e26382c703c60fdc2428049008e3e4406581ed029e065c409826104b609e446e8f510216036c1a58f0283db0ba43498ae50fd2418c0f682791026403c0398e288197131c16390a50f06032c3158a27213217c442986ef0ade140c23f8658890b136426382c707a2440c06687f5186a1e3486888530ea62d5c32c85050ade11fe29a883d09c910ce163802502fa3a1426383a108663a441908a0d1d3100960be8239058e3a5423f84c717860f447a78f9115ae042c8728efd1c42011c27789a9004a43445ab447f858e131c5e183f707a23e4424180471ea2042c77f414f8936042c0a7435b87ee131c16390a5019618ac4fd90990f1a214c26a82e501da19641ad847e8907131c163800115e6033461a883b10fe0b945ab865909aa1c0c23fc7f90a6905f60be823908fe3a843008a270b8a280c72c874111424204725421195e600040668c3505ca21fc108417d84720b1c0be804b019a2bcc841800105ca180443f84c70dba30d4108c2110cb105f626386dd1d3e131c24c82c70c02032c3d689fb213214943c6885305ca03b432c835b0d2e05f223fc6b120a1085e10b84070fc5062e051827508ce062c1e0447d97be0ed4600850088ef3a8c1e88fa488e3095c0fb42af8556047c28f82ae83ef07dc1ab44519f22012c73243d788d6123c1eb85a908a10aae2dc84110fc5035600680f7081203d45a487e311ae147415580d488db14c47c841a9835202c21d0c5cd0742101c0438b8b0fc622644948c1688b7131c352889e88a30fe43f1444f91320fac1e64449939627341e6443980961572219ce9308663a6a21bcfab08663e8221ace6b1cc610ce37e85ff1162467a1e8c3d10bbd10c6081824118c510ae2fb85f0882f23d481542e385c60ab2207c3cd0796105c35c4357846a21b46158419175e2f041ab88cc83631dd483d4081a112020408581b10a8a1d921fdce8d0c723ab21fbc5ff0cf20b821f9c10b1ec90a4637c829102d50f861ff8f9887bb3d6c0858f08854b399472b810b1c9109f60d882a4847f0da41e1866a81f30ba426e80f904fa08fa1edc53f10010f5621e844f09490f463c690b4878b1b5481243bf863a38c2057c0af1eb50ece59b8f908763013c0258e4c846f013c11b43a38dbe12ea146c47705190d663a5863f0db616cc3848a42843708ac10d40b5876202d41ac421b8436092a1cfc31d1c650e5e027804b1c8d09b613681dc86fb0d7c2a1436f8c8e0d14394836e822f0694007811686df1ee437c436185d6011c27743238b520c8a1a8c60109ad0d3631c8f0c8697204c323850d0516459441f433986be0d4c29d80b2866f18e478943118c723ea2182c6470b4e14ec3938bb0860318e478142fb90ee3d1a117c25b045e18f217bc5a909060fc215ac6ff208d00b6016824a856302f42a08caa851b41042ff903481d70a3400985d1076603ac08f429582163e4212ccf6505d222a4407902483ef08d420c800703ed095e11a83388487147c365423f8fa21fb45bd423d9d1a09ec70e423b9c6a09ec753421b849e096c1a1810283cf1a440f342178b960ac2108c3510855082e01d8faa813316cc04c41ef8b5212120f5c0f707e500be0e6802e83cb0df401a41d7839a00d20b4c0e30069055e2418718812b3b7c01a8fbb003e3f1c04a8157007e3f3c027882f1faa01cc702875504261f44602896082af02547f08157052639d4023877f18923f7a0abc6411f9e013c0aac52d072d) (ReplayFast.packedGroup 6 0xc602c8029028211340ad81e3001200ac321829904c2096c12884430bd600c41b4806903de040c35c80a301aa07b47d040d583da3eac2f18ed080b3078c00480290056190c0a0815b053211342f58e8b01aa02a40278e9d1c9201646ec87550e92084c1fe8c550fa21dac0fc404f82b6098412d8141089a01a41a9835f0de61cfc02740d58052050400486430bd6056c22681e300560a64130825b013a00c41b4806903de040c35c80a32106016653f8e648057056c130825b0282114c22686430bd600ac018836900d207bc08180590d71032e02182ad156902b607b80ad1692102407a82e30325021e30780870cb6216a036c44d055a01b205fc15b04c2050422682f704360ab435c82cd0a3e19ca054c34710ca14fc625816a8057190c0a0844d077200ac166812a814714f40d6834302d50166003836d036608ac05c4031828211341b481ef02b6098412d81650062106c16683cb06a6040c33387b10d4d013e156840e8053028c2738029001202a4051804f04c6141a027c0590052005c05182eb009e0f3c3fa800501b63e4402480cb1d22161c32640598052002406a8645014601cc02786750a0e1fd41308449017e161c02480471f2202141a38013053e0a4402c8bbb119502fe05f80a281ab028c17586a30a11028e11c80a2815328ec05440a3947600a402780090146191447e90388147013c0518e99051a1714072850b1e0502fe1758508809f08e451d80290012013c054c087080e246c5c584c907d61f6427b84a10211013e11c8a3b005201cc06a80bf009e014402580e101520e5c0858e608153012c00b808d1d3e1804326866d05d609e41d8864f0f4a23dc05484a718460772070cdcd0216374205fc0bf01aa00a400480e718920382073c7550fa200a400b80ef001208143318c4901ce0eec50140e795a2001206ac02900e6028c06a804b0802039c74e821301f2180432640f99caa245475140e79bae373c3008a2681ab028c06a80e18eaa1714300877f2089035605180bf0426081461f865105d63d7205fc02900e60cf484140a38052023662480088063190c0f080310a01022e38780a304ea1184311822d0c7d022600380cf081a423a014ca3b005101be1208a2b0861015646a822a80631b040c8402d97aa00aa014c239005a00a4819402d847200b40149018805b08e401480090c7203e474f804b0eaa421c88187d10fda450c3c690531eb602fc82187dd005a3e8429781730aa21b7439e8151099e12f4018818907960adc5f080e6805b3d6c5cb83dd084638c2014c0552012181402a8e950c7200a401680bf07761784180402d801200a45ea80551d2a03e431c8605017e3d4c0858f9103364104015c02b005900a602a8029205900ae12d81c703b900a602a8e950c0a0024014848b1dfe011c2858423011a420c3f6833d1ea2319c0348b970c763e440b9806f04a2098401581ed0892182450e406f83ba078410382bd0d4227d43f8402b82e6011c843877304a209840f680630892040c304808b0112279c1c889c480531814004811d0d4600ac7c88895028e01243e88f51001e00a406a833c80531d243b583fd0426315421780e1005100ae004810b00de3d44034802b1c4504768418a2700923e440858f5081cb0a348208a2703360a547a940d598ce01a4016c02d018309841be40558d620152016c02d03c102fe0048bd50c8603ec2e583ff0d7a1044214823f059e0f3457f82ad099e085417782dd0e562444580406f832e098410d406984622f4a02ac60114060814027860110ee0a92022c26500e60e843fd847d03b9009611a8c2b083211c419583290bfa0acc0224009947600940f1800900aa0994125824d00de0a043b2895905361cca02ac055001200940a0815b01aa110c02f825100ce08ea02ac00900d20094117885100a901f61638251049a0cc484c860b0b7501be125824d070a0a2c151863c80d30024012814102b6114c06a844304a2017c4ce806700d2131c163811d00de01f41a58a0d1f2e0c847d2407d898e0b1c08e821102fa21c41748ded04f63af2037c06f069628347d483211f3101be1fb821110e23d94174817c80d3053c5068e9d06423aa2033c76509020e6c844815702c2056202ac2170841002601282c900ce00940a0815b08a6110c128899d00aa3a34004834b05f5002603380551d1a40a4004819b1f0d002603380551d1a406c012815b04a205042218009045e21440a68ef5008e142c11e87f5033e105a02ac02502b60504229899d04a2110c0338009098e01a4163811d00aa0d2c7c24055898e00940ad82510282110c163811d00aa0c147c14055804a08bc428814d083a01541fb86d50bc23bc2034ce8b00cf0094004814102b6114c221825100de03940f68bbf1166019c7928fad04ae172c6fd827b04b23b4a033c0250282110c0ad825111662efc229899d055608bc5bb814d00fa011c000874509de20543d1877105ca0b7c1eb84d509a201a403383f1037e05ec0bc80c1017e147c39b880280fb08bc0a08b77029a1cb478b85cb00f90396012814108a622cc1fd8e5907fe172c12b8eaf00fa399c07282591c9501f60a0815b0532114c03e406f804a056c12881410886114c00484c700de07b41638bc3177e069c11984771e42172c12b8df704f63b3c12cc00f04fa0aba119c1410556)))) (q (q (ReplayFast.packedGroup 6 0x3343bf88e3075638dc3098e2a80c705cc024874506261dc40c48063017602c2082c02b1f5617fc1648fa081d700ac0ca8e22805700ac0b480eb0592041427080ea820b00ac0758105002a002c053815b028209442218dd903da37e2082c02b018203aa07cc3190205030618c815b028211342298005015a0cbc06080cb06be09c2065c005162605941d2822115da1d6c0ef8425063e0ca406e811b036e0e5406540c18632030419182850ef60884409838d03f902b611180f90666077c142831f044d00ae07580f3015a384401583471ef603d627080bf1cfd00ae07986171cfe093412881410056110c291853b0a7e103c7bd84bd20f61ddc25c40ad815a03aa079c009007d03ae07580f301d60c6407a810381fe09c207ac0eb044203d407c88d1067903fe1a0859481f30ccc51d81e481eb03ac07a8319050a041c125826501820cf41138375134503d607580f3801208e407240eb81d6038e07180e70129038e07180ed81ce3eea075c03d05a601cc70240e7807a0032072c9e91ff103861ba83d881ab2bb412081dd03c20b3c10f40a3807a002400f40878ba2021a02ec05d001200f43008fdb00df002401e82d3141a3f7c1758887026901760378603204a0a7400486031fc20b0c0518e3911de017413c804b030a3aaa051c6031fc2109c7b2841d172e060c105406f8c060352009c0130eb201ba009c01301aa028c037820f01be40c40c782b48027028c07080e500de004c4e38097056a210447190d70292115c21f8355078d004e072806f01c2035405190310d460f0474d88e3008e3c1400983f5099e1c1c81f8c4913ae4102072c0e10146035481d89c700de101407981bb056a238c0a4804d062e3eaa070c06f0ba2035405180e1012e275c027905681c301bc8188af52081035603780d5005d037e107820d1c5d035662480d50812028c376904f1c5e0834368842d0c65035606a84d300de1074051844b0fe62ab206ac02f00dd028e03780d50c2600bc06f80a301aa101c10e85cd01c238a471985bd063a04146f840e181be16bc03740df81460354309840700de087482b8e3d01be4104593804f11fe3ac206fc06f01aa184c01740a381aa184c037821d014600bc71485af2081028e07b80a281ab416c06f840700de08342e680d5093e133c38340df843a38e206ac06f041a1c140928f64819f09140ee832703c1032e2d3853b176102fe0ad814104a202ce22181ec815b00fc054c00d1f7500ae12782a10882115c2298455033a02cc4428abb133a03fc14580eb0055029e4ed853f10ca0d1c40981970bde26e2050c86f163e1792046c43f15f210f2006c00d00fa1e9c0eb407d801a01842e8807d189203cc7f78a0d1ffe18dc03d8e7f0096055203ec00d00c217447fc807d1fde01cc046913d1ffd0236161808d0c261c2c7fd408d9c2217447fa837913e61adc3e187c706761dac86b87411ef611d4773810b099e004c79e8a7907e901c68008e831e82131c21c4061811a01847f780711fcd02360308fef00fb07347fc808d0586208c3ba878f01423fec10184c70d163dec03e80ed028a2f6a050c1cd094639fc24b82531ef641ec59890b4811b17ec3ac407180d2208a030c00d00c2191c7f380710bd63fd415f8f3d011a065c4758b9704a239fc708804b0d8d023600686470bd610747bd80a1083e3fec028808d03ce0b2c73f40a19ef61b641ef8e7e811b0de42ab40719fce003403086470dce3fe42f58ff50b3a17143e48071057e3cf2038c1ab1ef6065c5cb825114aa3842030c1c30eb1003600681cd02d21d644f4863700c201cc0178e0d1fe63fb40388f3705da137c3ca4071802e00bc7f981cd058601c47f884c70b3220ec43f84b7161a133c5998fea80e30f3c28b882f075e1b641d48e7c80c300340e681691fde00340e681690eb218dc3738ffd1fce166441d8b43188225047fd400d801a1d6202bcee9008e3a02021c18503aa11743ea8c330ac2057403880cf014d003600681cd02d2010c33b85fb115e0bcc1f24043839a05a402185fb1cfe125c2af8f7a808707340b4800d1cfe044c7738fe701423ff2006c293039a05a404680a9084a183c1cd80f70086015c030800d015a3fd470880bf1cfd0036202800d10cd02fe05f8ee509223de205fc1d11dcd02b660d80df08aa148c25e8625097209441338830815307340b485fb012f03dc04b80a386d60ab406f408d839a05a42e389c7039a03cc2fd916d0406234c0468ec9008e3972046c0490d55021e0048fde80df00247f04069a232435c18540678a5a11b2032c03d00b30b4c004ca3b04720022018c7bd07122f92014c06900dd00260148031001202340328029006200240a080ad01ee0cbc0338059010e056c128844301460bac512877f0a163c1c0a4864d1bc9028e71b827b1e250196014803100120194046c78501ee032a032c09d00b201947544059811a00c2027c5ff20b900c6014800903c600c402c804f001200a40a0836902b6094422180a301523e1405f902306c23bca054d07b0ee2409480c85ff233d028e004802902820da40ad8251088607b418880bf08f2417419b85e320a501660ad825b028245b42eb8bd5067201b2027c0311d1611e47544031805200240f186430282056c221844d04a20a640158059006202a402781ed1f0a0f846fc84231da1) (q (ReplayFast.packedGroup 6 0xf5424082d2806f003c01f8007006e08341288b3b00871f0c83181e904f202ea01bc023004e025401b8640807f009c0b48637004e038a007c19704960934198834300c60ed413c802702d20a2c0138169000e003c02f8640801f0694007802702d2036c01180070036116402183d506da02a42358481025a0b4c08c803f041a133c27582dd11c242cc81140638046009c597824b04f208ac04a800706e2003202fc3710c6d0176164802280ab065c31b4053818e117c192404d86520cb40ef403f81b6045a013c2390047009c01f802302d203e4110804d014e204c1a3853f10ca276c160809e809b014c0118169007e009c07c8055009a0054065405580a6008c0b4803f01f20eb418c80070036098c30b868901ae15b2026c02700f200fc013802302d203e40298221000e015416c843d0882110c291815b03be2bb412882bd009a017413d8ecb1da6116c759405d9cbe399c22d8e4e809b008c01f8169162603e4576822103be0af40ad825100a6001c02e805f009a001c88190d10036463458782e70479017e7228e4b08b638fa02ec02302d202fc0134055804605a402a801902b6008c0b4803f004e03e45768053075a001c00d808d091e114c2f385a90b1a2a943f181c908350156013802302d200fc07c80cb00a7008c0b4803f004e03e411083a5000e006c14280111476204c41682f502c611940da4023807e009c0298023014e0d1c1ed4023804e014c011803f07363f9c7bd8055001a007a02ac027004603d2029c023004e001c006809509c2056c0a08e7f04a2110c13d8ee6807f008c2fd8169007e02c40138007003605040ad8a3b0886017c128809d04f606ec3bd810702be46b201fc13b0046009c003801b0bf605a40a0815b1476110c128826100be027413d81bb020e03243bd402380aa001c013805307c6002401f801b004602c43aa804d0376054c1e240238012009c01f8055000e014c106801b00ba0f142408959002603dc27085ff094a2394011405d8012009c01f800700a60f8c0dd805d0a16027202ec009004e00fc0038053041a115c4578177011a21c447280ae80ab001c013805307c6002401f83cf00ba1d542a584cf09ba02bc058807701b6078c0138007003613840d2881b054e02d417c805480bb001c013805307c6002401f8755113a01240dd80930139014e0048027007e1df2027caed061a09b2013c02700ba013c35180e500a602140088285020e28ec409824b0662161c7c8825100c5014e03f806b017a014c12e8027009e039431a893709b63d4416083ba817b009c02e86a3009a011c7c887fd0b0d01fe035802700ba001c1fc828f07920774061858680d7014c12e805d009e039418c80270d46001c1038221044a03fc30b8587028604da029c04f01ca009c02e80070c32021451d8587017a0d3c3b5846e804f1a8c02e806b0632180400380270b9e17542e98a3b0c76410c12e83bb1d3e0ff403f8085050a041c12588f106620d141af821f00a620b417a8f5a80ff001c1fe801b00fe11cc05e82b10916034c49182070bba24940ef832b15b1009e351805d00d6009c125824d10920e1410f81dc804f01740358601000e098c74f80eb020e09c412785c1044209e41c5802704b903ae02e806b0c02098c74f804b000e072412281c52086052c2e0825d11f23152035c04f01c90176027816901c9013e3518009007a00ae02e8fce800f01ac003802b009e18da035c00702d201ac13288ed01d501ae01586a3000f001c0358113947605a2035c02b009e17ec021800780d608e4003406b80d6013c01585fa80d700ac0b4810900d6042e111833303be079418f82851059042618c82650496093456680cd076e08840ed82cd06b10336132808f8dc2290a035c02b077d013e004800680471bb47ab40078046001c015810900d6013c2ff808f0046001c04a804d04ee238c25e82c91c622f04821404f811e00ac02780132049013e01580cd20aa01ac0038f15009a023c71c8023012a1ecc471804f033e4132066c2c9004501ae003809502d201f4011800700d60334164802b015e05244c840cd89c2008a035c06b0bfe008c0b4802b019a010c7188b97016103360158007012a008c0668109859206ea066c40b1bb22e5c732406b80d6023e0b4800700fa0252035c06b0046001c0158013059201de34f814880d7008c164806b00560e7a035c02b00263eac8128b9700d63d92011c007012a234c0b4802b0c6e0174003808f0d46011c74a826b025e119c03b400782d200ac01186370c82033400388230056017435180eb109e082483c8e9b112a2eca003c05d205a208c0158007020b213c5564007805603ac02e80070d460414126824b12320a0414382dd05d640e40848b2f01b60b6c09483ec82130ecc1a4839d06ba0d8c5c49036820b0944134826b1d2a1d540248f9117262d3a066c169004600ac31b8641041e033413c88ce819b00ac01186410496094405dcb93049d02c650d8fa0804700ac01182c90ef9008e0b48023015200ac427882309c202ec082907901b602c205dc02b0592225404e40b1859202ba011c02b063a38c401180b71c35008e0b4802b063a38c40218e11016237e40118bbf1c6d008e015831d1c62116459788b31bde008c1ea8433103502c60158e0502d20c7471880431bb2384471c833b0092) (ReplayFast.packedGroup 6 0x5a406d806102b605041288443006e09c40838aed021a3c4201bc16900f2056c13080ad09c2050418c8a4502ca036c1a48387074a1ec401b811b120202da02fc01909c20b240b4815b0282094422181ed1d3d013e0038017003213840b480db02b6050412884431f5601740d88eaa8033005c00c804f004640ea027c169015a05a40018307003214c41e7806f097a0f341e584a9083616c40b48239022611a200cc00701b63e4400380db002e3eac032833500ce1e747684017800e05a400180db009e005c0b48b13009e006402f803f0779005e00b8f90810707840ef82a90442040a027cb13009e019e00380db00463ea2027c00709b60194027808480cb107406d808311220d4422884671f41013e5988066803305a40018017859213840604007817a3d4400380231e45001e05e8f51002e001c7ac80190012028c00f8f65031a23046f740198006003479e8307003d001e00b804322221f2400c83cf017a000c75f80071cae013c40980891eca37bc04989f308d6007c05c815f18e1013e13c82851e7a0024483801e802f3d2403280091e7a02f41c580dd002e18c419f821e802f01cc1c580dd0116005c11085d50006013c2d3809904e60a5c08a816b03021122027c017071608840e58403080a047c052816b009e09841318448809f078412381f306ce0a0c02740a58b1e162c14b40178396100c2029165002d022e110831900060a14045821f05b602d413187208117098405240659e62030c79e80bd00063d24039813d011601943768f4c811700f406f808a80cb000c7a4802f0ba2019404990d10ab5030e0f1800d1e61011e02385ec808b011406e40bd81ba02f4061816900060c1c7b18f5900ea3d84064caed018f056c13084fc817b02f40048f3c81870b2406180c716263cf2063c0c3018e032400180cd01a6035c79d40d38186031c064800301a6035e18c815b01ab098417e40d39e821f740a0815b024e3fea066c0c30ba63cf2064c1691e51031e00680c3801202f602a8f308177008c7f7400b84ca1d8c00540b78a8a07d2030ca3b01e2003a018c015002205bc01881b90b4e061a022c133047205a403080b7008a3fbc05d802f1fcd02ee022823902d23eea022c23902660112030ca0d047205a4169803d00c102de11c80e7003d02d614481a88163001c7f740af857a028602382b8813f05c414c8b2d01d1001e00388ba80eb001c03a409d800e048a04dc007128d025e00383988127001c114408f800e1872046c0071279022e003867a810b001c627407f800e169203dc007139101de00389f880df001c86a406b800e1ffa034c007160d019600390a480c7001c834405b800e05fa029c00712b9012600382fe808f001c2ba4043800e1e0a012c05b00490106023800e807f0124007403589f24582018c16d027e059a013c01f1f650066003876e802f0c3c1bb81fe8017006400b8f11184e002a00bc017079e002c00cc1090069005e01880190baa00d418c8265049a092c01380cd002e0eda018c0310ba600d489e8108806300d40138ef7006a001c85288531dde1abc16386550df613fa015cddf1d723bdc092802989be00aa00bc22116ba076a005cb1300c600d40c5803114c2202c0058223002e23b401481e50b8e14ac13784bd01c201041e684630c3e160c2094031806a0dcc031800700ca27e40038eef006a3bdc16e82ed1d7200fc103822101423c4406a8365018e014c0188c2d0992117c46c8387023500fe4688034805300d4021801700520af401f8f1080c72c4c0314029806a191489c870f011600a40058223002e07941d3839301c20dfa033c0070ae50196013803480c73c4c02fc00709ad017600385c480ab001c3ac4043843200d201fc007085500ee27182ed057500ae1768880804f09944a64023800e280a00bc22303bd003e84180078046009c0078027002e03b400380170201009e003801700be070a007c16904ca003c11081dc801f0c6407f802a800f005c011802700ba00fc7da8a3b04ca39f4003804900aa3e42003c02700ba00fc00b8fb50046099400b8007001e3cdc3a287890e921dac342402b863209244988590804f003400bc009002e025401182d3016e00240158017909e005c01e8007001e008c1f1809700d23d2200bc03d020a003e013801701c6003a00bc00f002e0192007c03b00ba003c1d9403b80860024011803b08ce005c02e806705a5010e01f805d0c6d00fe0138168802f008c02e8017007e010c31b8169060e0c5410084ff04ca1fec32f874a808701740078023007600fc1d9846700c600240218640807f008c02e803f0012011601e806f1f9d00fe011800d007e072c11c8fba807f0034011803b07860d94022816907161fec0ec803e808b3eec02e8045004500ee01d83cc80cf010c031c05113a500ee02e80230076018c31b81c102d1018e01d80e3037a008a01dc4bd00ba003c0048063007600f436e8fce80c7002425e805d001e19041d986dd00c6132c021805d001e0ecc011804902423a52031c0430012008c03d804900a2017400780231d3639c474b80670221017e011810902d1010e04d8006807f008c4d881e1118a300416a8713011d00de14481ae801f017c01f800f04a200dc02181d280bf00dc003820d007f009c0b480a8806f00dc003801b004e003c011809504d6))) (q (ReplayFast.packedGroup 6 0x312400b4019803a0064009800709be0bb403d8ffb00d60084012807700d21ab41988645057a12f4339824d039e0f32001c00303d6212c0a040198032007600e81688033004c00c8ff4803b00bc00bc013007a00640038003003e3f8c0b481cd002e405c0118bb709be0bb400e8447202603247c04023807a006400f801300723f8a00ec01d000d005e00c8013007a007c7f18169039a001c00180292026005c5db801d89be0bb449c4017807a007c00c80292026004c7f181690c8e174c00e8a61040e088470c8243002e0b7401140298032004c01e801f1fc605a457680f8804b001c26f8069097a023a00fc01f000e00a403d82ed09be00f4035806900ee1ab425e82bd004a408200fc01f007a4092014c013007a3f9c01c9022804b1914337401f804a05a401e8007003e017486b902309be0bb404b83a30041009601e80131fcd008604680068027001c00987f300420162009c03d0032008400480131f8900860148067004a008400c8e2a8053009400487ba804b008400380090fe600941098e04804b002400387f300420ba40018e05122a021c39c4021800e03bc02380dc80370d1c51d86450e221bda00cc025000604f4032804f000e03bc00c8ffb00360f9c01082c71272116c1f4401b87fe006a00cc01b00320ffc010c00700ca013c0128003027a382c09280ef06120f9c7f484f905da00a44c28051009a04c200cc007004a01940278021160a12f41e583f91c22006401d8ffc8033013c03280251c22001c0108b05097a006413f8a7d006e0b42010c007004a019402780211c2100960038049004a2f0425e84190036000c09e8065009e001c7d9802d1ff60b1456e83ff1fd100b600d8003027a0194027800701de011407d8fe90586026a012c01b000e03bc012802d06ad006e001813d00ca013c037801b006a012c7d980251c15012e027806500363fec039806f000e13740258fef0592015c5d784191782009422987e31f720c6c12a87150a221bf45b8405780ca013c0258fef059200d400d8ffb00e6001c707889f03320b82025c00709ba00d4027806500363fec039838108ea3b9c418884700ae012c1708e0e8097006c039806f00ca013c00380ef08322f04012809d01fa012a02bc01b00e601bc032804f00ae009404e86910097012c7364057806a01bc032804f0472380201ac04f00ca006c7fd8007006a13740108b56806b013c032801b1ff601cc001813d000e0494263825f0f1e1e2443e883105c228847f282c91fdd006e001813d00ca013c00380ef00ea006c0318bd500be015c092803706120f9c01a8fe8806f001c09280ef17aa0374001813d009e00dc00c84cf01221a7445e81750b160b741818ad507061e4c0b587690f12027c3424057800e03bc03a806301ba006c039800300ca013c26e8021160a11d425e8fef05ae0f2c1e6857d0592114c03683f906d22cfc00782f10076015a031c06f00c501d60378003027a0194027802700ca013c00380ef17aa07dc7084073809e01947ff406f80ca013c03e406785862174003406580260024031c003027a0b4a028c2c305a5013e001830702d1011e0558072807b01240034039803e05a200ec003003900de321800701de172c1c74017800e03bc00b401f80060c6400f81e1125a0c642e982fc805f001c07780dd071608840634023800e0b1c34d401f8ba6035200cc5cb0342001c07786430d7a005e10a80910d51004e161800705d201da003c0071476004c00f4007800e005c55480170032001c05d401f800e005c7dd4019800e005c0098fbb003209440ad4019806e001c00b8e7f01660502009c00d000f002400c8007003e03cc04080950026246c06d80430fde008c2998009012a1bb476640238032007c079805d008600240038081012a0a4c48d80db1842142c3768e60803f002400c800701b6003c00f8051004600e42e8802e803f00640398009000e246c06d8f911f9e00f40238e1f003e40c2023c0090dda3f3a011c00901b6008c7b7401f841a21d200cc047001a0064027801e80bf30b409c85210795013e0238037002e00fe51d803f1cfd011e00c800900aa007a01bc0370012001c06d80551edd00de00b8aa88033005c00380db00323ddc00480551ed1006600b8019006e00240ad8263017e39ea01bc05505a5006600b801900463f0c7f7803d0586011c8074019802e00247f782391fca06ac3f68a91001209441318e7b088a41ec605807e802f001c0b48019002e17541c5804f00be044c0b480db00c23c540cd8e48802f001c02f801902d208e400b8037203e28ec0cd8e88806f005c003805f003205a401b80650a62018c0119143067643bc278403780be008c021900f184200dc514405f82d208e40018b131476020c07c80c1074a088457682f5089e1cc43ad81fd019e2eaa00cc017000e05a4001830701b6006402f8f8100ce3e1c03a83f71f122c4c5d34067800e036c0b4805f002e00645768a3b01f2397c5d3887300ca3e4202fc00702d2036c2ea838b009e3b4406d806102d1013e0b480ad050a21543a6810f043e0314539835d18e100660038169015a08e400b80db1f0637dc2ea81cb07160fe41038a3b1cc604dc76780c5021e215200bc00702d2036c1e7801700320b24027805f00c200dc03281071d9d017e0278007002e0f3c00c805f00cb) (q (ReplayFast.packedGroup 4 0x3fba006c017079e00340138013007e3dea009c013003100460058fef186a148c2968fff032e0d1c1308010803339fc7fd84c7001a002c7f78fbb04c6065c24c8ffe802f02a400b8fe6802311240084015808615347bd4013801602c2001c0032359001600180048023000c0b6400b8026000c0b4811302b60984002800b00c2031c1d282210062077c19880ae8017000c0b48005002a46b4005810902b609440a08443003a3bcc00888891e22016c762810d1d79004600191ad003a3bcc00280150021002e0b481130216007407c8b130442002c0e28019014e01840ef82bd00560046029805b1d85002e0b480f904422c4c089810b0632171c21280610016004402187ef03be032c15e81fb006500461d28011050a007c4164019875a005400c401f85ea058c0da847b01b1007600183d280330bd40d14017800642247738a3b008239fa009c003002e004c054815b147609447f39089122639fc773827b1c21005e2218140802702a402d80030026420479e40138006056c1288141088628ec7738e7f1e7a09ec8728e10800f4224001c01d002e004c00f8ffb00320fbc506802100063fbc51d82c7000d000e00c8003002d001e00e80131ff6131c24c801d0026001c07780711c29008600e80130151007e00f8019803200740098ffc803f) (ReplayFast.packedGroup 2 0xaa00040048095000e015402c8001801e00040b4800100060a3c53982bd000a07c463883310141000e00080030ec6002a001c0010006098c005c00b046e034477f4001815228ec0058fef0bea0034009823900163fbc0008011104e12f41e683cb088612a44558bbb00363ffa009c00b002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37791 : (runProg 6 (evenMask 217) (s37791,get4 s37791 0) p37791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h41 h50 h51 h55 h57 h66 h69 h74 h85 h89 h98 h105 h114 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37791 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3615,Z7631,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R Z985 u81 81),Z5140,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1844 u34 34),Z5815,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u49 Z2687 49),Z6793,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z302,Z3852,Z302,Z302⟩,⟨(R u85 Z1177 85),Z5264,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2016,Z6018,Z2016,Z2016⟩,⟨(R (R Z3023 u51 51) u57 57),Z6969,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z539,Z4818,Z539,Z539⟩,⟨Z1406,Z5417,Z1406,Z1406⟩,⟨(R u48 Z2247 48),Z6292,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3175,Z7149,Z3175,Z3175⟩⟩,⟨⟨Z707,Z4992,Z707,Z707⟩,⟨(R u32 Z1582 32),Z5666,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2429 112),Z6606,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3394,Z7455,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z160,Z3663,(R (R Z7791 u55 55) u119 119),Z160⟩,⟨Z1017,Z5177,Z1017,Z1017⟩,⟨Z1875,Z5845,Z1875,Z1875⟩,⟨(R (R Z2781 u114 114) u117 117),Z6858,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z333,Z3874,Z333,Z333⟩,⟨(R u96 Z1229 96),Z5298,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z6080,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3045,Z7028,Z3045,Z3045⟩⟩,⟨⟨Z564,Z4877,Z564,Z564⟩,⟨(R u96 Z1444 96),Z5508,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z6338,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3234,Z7302,Z3234,Z3234⟩⟩,⟨⟨Z748,Z5043,Z748,Z748⟩,⟨(R u32 Z1642 32),Z5697,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2467 48),Z6668,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3434,(R (R Z7479 u55 55) u119 119),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3739,Z7817,(R Z190 u66 66)⟩,⟨Z1040,Z5203,Z1040,Z1040⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5866,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2892,Z6887,Z2892,Z2892⟩⟩,⟨⟨Z357,Z4739,Z357,Z357⟩,⟨(R u25 (R u10 Z1313 10) 25),Z5344,(R u25 (R u10 Z1313 10) 25),(R u25 (R u10 Z1313 10) 25)⟩,⟨(R u41 (R u10 Z2140 10) 41),Z6146,(R u41 (R u10 Z2140 10) 41),(R u41 (R u10 Z2140 10) 41)⟩,⟨Z3082,Z7065,Z3082,Z3082⟩⟩,⟨⟨Z622,Z4908,Z622,Z622⟩,⟨(R u85 Z1501 85),Z5564,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2342 u105 105),Z6390,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7331,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5067,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),Z5730,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),(R (R Z6700 u55 55) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3488,Z7500,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z267,Z3799,Z267,Z267⟩,⟨(R u85 Z1126 85),Z5241,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1966,Z5958,Z1966,Z1966⟩,⟨Z2982,Z6940,Z2982,Z2982⟩⟩,⟨⟨(R u10 Z472 10),Z4773,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u25 Z1364 25),Z5376,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨Z2208,Z6242,Z2208,Z2208⟩,⟨Z3125,Z7093,Z3125,Z3125⟩⟩,⟨⟨Z657,Z4933,Z657,Z657⟩,⟨(R u96 Z1548 96),Z5601,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),Z6442,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,(R (R Z7392 u55 55) u119 119),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5104,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1798,Z5760,Z1798,Z1798⟩,⟨Z2648,Z6740,Z2648,Z2648⟩,⟨Z3533,(R (R Z7563 u55 55) u119 119),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3619,(R (R Z7772 u55 55) u119 119),(R u65 Z116 65)⟩,⟨Z990,Z5144,Z990,Z990⟩,⟨(R u98 Z1848 98),Z5825,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2737,Z6804,Z2737,Z2737⟩⟩,⟨⟨Z309,Z3858,Z309,Z309⟩,⟨Z1191,Z5269,Z1191,Z1191⟩,⟨Z2025,Z6028,Z2025,Z2025⟩,⟨Z3029,Z7004,Z3029,Z3029⟩⟩,⟨⟨Z545,Z4824,Z545,Z545⟩,⟨(R Z1410 u89 89),Z5459,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2255 48),Z6300,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,(R (R Z7163 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z724,Z4998,Z724,Z724⟩,⟨(R u96 Z1602 96),Z5674,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2433 112),Z6618,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3412,Z7459,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3672,Z7795,(R (R Z164 u2 2) u3 3)⟩,⟨Z1024,Z5184,Z1024,Z1024⟩,⟨Z1886,Z5852,Z1886,Z1886⟩,⟨(R (R Z2785 u114 114) u117 117),Z6862,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z343,Z3878,Z343,Z343⟩,⟨(R u96 Z1238 96),Z5302,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z6090,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3049,(R (R Z7032 u55 55) u119 119),Z3049,Z3049⟩⟩,⟨⟨Z599,Z4888,Z599,Z599⟩,⟨(R u96 Z1451 96),Z5524,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u41 Z2306 41),Z6348,(R u41 Z2306 41),(R u41 Z2306 41)⟩,⟨Z3250,Z7307,Z3250,Z3250⟩⟩,⟨⟨Z764,Z5053,Z764,Z764⟩,⟨(R u96 Z1646 96),Z5702,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),(R (R Z6676 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3445,(R (R Z7484 u55 55) u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3760,(R (R Z7837 u55 55) u119 119),(R u1 Z199 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5222,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1948,Z5870,Z1948,Z1948⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z6897 u55 55) u119 119),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨Z377,Z4750,Z377,Z377⟩,⟨(R u10 Z1324 10),Z5355,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u98 Z2176 98),(R (R Z6153 u55 55) u119 119),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3103,Z7069,Z3103,Z3103⟩⟩,⟨⟨Z633,Z4915,Z633,Z633⟩,⟨(R Z1515 u89 89),Z5576,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2347 u105 105),Z6398,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3319,(R (R Z7366 u55 55) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5071,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5741,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6710,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3496,Z7536,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3823,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u85 Z1130 85),Z5250,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1974,Z5970,Z1974,Z1974⟩,⟨Z2991,Z6944,Z2991,Z2991⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4779,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u25 Z1374 25),Z5391,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2224,Z6262,Z2224,Z2224⟩,⟨Z3132,Z7105,Z3132,Z3132⟩⟩,⟨⟨(R Z666 u69 69),Z4940,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1558 96),Z5627,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),Z6570,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3351,Z7402,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5116,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1808,Z5781,Z1808,Z1808⟩,⟨Z2662,Z6771,Z2662,Z2662⟩,⟨Z3555,Z7603,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3647,(R (R Z7783 u55 55) u119 119),(R u65 Z126 65)⟩,⟨Z995,Z5151,Z995,Z995⟩,⟨(R u98 Z1856 98),Z5830,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2750,(R (R Z6814 u55 55) u119 119),Z2750,Z2750⟩⟩,⟨⟨Z316,Z3862,Z316,Z316⟩,⟨(R u32 Z1209 32),Z5280,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2029 u119 119),Z6042,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3033,Z7010,Z3033,Z3033⟩⟩,⟨⟨Z551,Z4843,Z551,Z551⟩,⟨(R u32 Z1419 32),Z5482,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z6325,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3190,(R (R Z7167 u55 55) u119 119),Z3190,Z3190⟩⟩,⟨⟨Z738,Z5007,Z738,Z738⟩,⟨(R u96 Z1606 96),Z5684,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2437 112),Z6626,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3420,(R (R Z7464 u55 55) u119 119),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z174,Z3697,Z7807,Z174⟩,⟨Z1029,Z5190,Z1029,Z1029⟩,⟨(R Z1893 u33 33),Z5857,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R Z2864 u55 55),(R (R Z6874 u55 55) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z347 u69 69),Z3882,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1245 96),Z5306,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z6100,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3068,Z7036,Z3068,Z3068⟩⟩,⟨⟨(R Z612 u74 74),Z4896,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1466,Z5543,Z1466,Z1466⟩,⟨(R u41 Z2314 41),Z6370,(R u41 Z2314 41),(R u41 Z2314 41)⟩,⟨(R Z3262 u119 119),(R (R Z7316 u55 55) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z768,Z5058,Z768,Z768⟩,⟨(R u96 Z1650 96),Z5707,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),Z6684,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3455,Z7488,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3764,(R (R Z7843 u55 55) u119 119),(R u1 Z212 1)⟩,⟨Z1095,Z5229,Z1095,Z1095⟩,⟨Z1954,Z5930,Z1954,Z1954⟩,⟨Z2962,Z6919,Z2962,Z2962⟩⟩,⟨⟨Z386,Z4761,Z386,Z386⟩,⟨(R (R Z1354 u74 74) u89 89),Z5362,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u41 Z2191 41),Z6160,(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3108,(R (R Z7078 u55 55) u119 119),Z3108,Z3108⟩⟩,⟨⟨(R Z640 u9 9),Z4923,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1523 32),Z5581,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),Z6418,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3323,(R (R Z7373 u55 55) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5078,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1770,Z5745,Z1770,Z1770⟩,⟨(R u113 Z2615 113),Z6716,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3505,Z7544,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z293,Z3829,Z293,Z293⟩,⟨Z1138,Z5255,Z1138,Z1138⟩,⟨Z1988,Z5980,Z1988,Z1988⟩,⟨(R Z2997 u114 114),Z6951,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z518,Z4783,Z518,Z518⟩,⟨Z1380,Z5405,Z1380,Z1380⟩,⟨Z2235,Z6276,Z2235,Z2235⟩,⟨(R Z3152 u117 117),Z7140,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z671,Z4965,Z671,Z671⟩,⟨(R u32 Z1574 32),Z5641,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2404 48),Z6584,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,Z7408,Z3372,Z3372⟩⟩,⟨⟨Z968,Z5126,Z968,Z968⟩,⟨(R Z1813 u97 97),Z5787,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2673,Z6778,Z2673,Z2673⟩,⟨Z3572,Z7609,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3654,(R (R Z7787 u55 55) u119 119),(R u65 Z130 65)⟩,⟨Z1008,Z5164,Z1008,Z1008⟩,⟨(R u98 Z1860 98),Z5837,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2774,Z6850,Z2774,Z2774⟩⟩,⟨⟨(R Z323 u3 3),Z3868,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1216 32),Z5291,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z6050,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3041,Z7014,Z3041,Z3041⟩⟩,⟨⟨Z560,Z4860,Z560,Z560⟩,⟨(R u32 Z1430 32),Z5498,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),Z6330,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3208,Z7171,Z3208,Z3208⟩⟩,⟨⟨Z742,Z5030,Z742,Z742⟩,⟨(R u32 Z1629 32),Z5693,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),(R (R Z6660 u55 55) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3428,(R (R Z7475 u55 55) u119 119),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z186,Z3704,(R (R Z7813 u55 55) u119 119),Z186⟩,⟨Z1036,Z5196,Z1036,Z1036⟩,⟨Z1899,Z5862,Z1899,Z1899⟩,⟨(R Z2887 u119 119),(R (R Z6880 u55 55) u119 119),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R Z352 u69 69),Z4733,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5334,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z6114,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3077,Z7059,Z3077,Z3077⟩⟩,⟨⟨(R Z617 u74 74),Z4903,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u25 Z1479 25),Z5558,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨Z2330,Z6380,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7326,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z775,Z5062,Z775,Z775⟩,⟨(R u96 Z1654 96),Z5716,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),(R (R Z6692 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3463,Z7496,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z255,Z3771,(R (R Z7849 u55 55) u119 119),Z255⟩,⟨Z1121,Z5235,Z1121,Z1121⟩,⟨Z1958,Z5943,Z1958,Z1958⟩,⟨(R (R Z2971 u50 50) u57 57),Z6929,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z405,Z4769,Z405,Z405⟩,⟨(R (R Z1358 u74 74) u89 89),Z5370,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u41 Z2202 41),Z6168,(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3115,Z7082,Z3115,Z3115⟩⟩,⟨⟨Z650,Z4928,Z650,Z650⟩,⟨(R u32 Z1534 32),Z5591,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R (R Z6434 u55 55) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3327,(R (R Z7384 u55 55) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z920,Z5096,Z920,Z920⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5749,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2628,(R (R Z6727 u55 55) u119 119),Z2628,Z2628⟩,⟨Z3515,Z7555,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3842,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1148,Z5259,Z1148,Z1148⟩,⟨Z2004,Z6008,Z2004,Z2004⟩,⟨Z3006,Z6957,Z3006,Z3006⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4793,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1396,Z5413,Z1396,Z1396⟩,⟨(R Z2239 u105 105),Z6284,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3157 u117 117),Z7144,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u10 Z688 10),Z4984,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u32 Z1578 32),Z5650,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),Z6592,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3384,Z7418,Z3384,Z3384⟩⟩,⟨⟨Z980,Z5135,Z980,Z980⟩,⟨Z1818,Z5806,Z1818,Z1818⟩,⟨(R Z2677 u114 114),(R (R Z6789 u55 55) u119 119),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3595,(R (R Z7623 u55 55) u119 119),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3616,Z7632,(R u65 Z25 65)⟩,⟨(R Z986 u81 81),Z5141,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u98 Z1845 98),Z5816,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2698 49),Z6800,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z303,Z3854,Z303,Z303⟩,⟨(R u85 Z1185 85),Z5265,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2018,Z6020,Z2018,Z2018⟩,⟨(R (R Z3025 u51 51) u57 57),Z6970,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z541,Z4820,Z541,Z541⟩,⟨(R Z1407 u89 89),Z5436,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2248 48),Z6294,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3176,Z7150,Z3176,Z3176⟩⟩,⟨⟨(R Z720 u74 74),Z4994,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1599 96),Z5668,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2430 112),Z6608,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3395,Z7456,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3665,(R (R Z7792 u55 55) u119 119),Z161⟩,⟨Z1018,Z5178,Z1018,Z1018⟩,⟨Z1879,Z5846,Z1879,Z1879⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6859 u55 55) u119 119),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨(R u96 Z1232 96),Z5299,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z6084,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3046,Z7029,Z3046,Z3046⟩⟩,⟨⟨Z565,Z4879,Z565,Z565⟩,⟨(R u96 Z1445 96),Z5516,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2295,Z6340,Z2295,Z2295⟩,⟨(R Z3235 u55 55),(R (R Z7303 u55 55) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z749,Z5044,Z749,Z749⟩,⟨(R u96 Z1643 96),Z5699,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2468 48),Z6670,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3436,Z7480,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3756,(R (R Z7833 u55 55) u119 119),(R Z191 u66 66)⟩,⟨Z1041,Z5211,Z1041,Z1041⟩,⟨Z1924,Z5867,Z1924,Z1924⟩,⟨(R u113 Z2921 113),Z6888,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,Z4743,Z359,Z359⟩,⟨(R u25 (R u10 Z1315 10) 25),Z5345,(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,⟨(R u41 Z2142 41),Z6148,(R u41 Z2142 41),(R u41 Z2142 41)⟩,⟨Z3086,Z7066,Z3086,Z3086⟩⟩,⟨⟨Z627,Z4909,Z627,Z627⟩,⟨(R u85 Z1506 85),Z5565,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2343 u105 105),Z6392,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7362,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5068,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1749 98),Z5731,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2487 112),Z6702,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3489,Z7531,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3800,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u85 Z1127 85),Z5242,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u98 Z1967 98),Z5960,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2984,Z6941,Z2984,Z2984⟩⟩,⟨⟨(R u10 Z475 10),Z4774,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1368,Z5380,Z1368,Z1368⟩,⟨Z2209,Z6244,Z2209,Z2209⟩,⟨(R Z3126 u57 57),Z7101,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z660,Z4935,Z660,Z660⟩,⟨(R u96 Z1549 96),Z5603,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),Z6444,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,(R (R Z7393 u55 55) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z936,Z5108,Z936,Z936⟩,⟨Z1799,Z5775,Z1799,Z1799⟩,⟨(R (R Z2651 u50 50) u51 51),Z6742,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3536,Z7599,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3620,Z7773,(R u65 Z117 65)⟩,⟨Z991,Z5145,Z991,Z991⟩,⟨Z1852,Z5826,Z1852,Z1852⟩,⟨Z2743,Z6809,Z2743,Z2743⟩⟩,⟨⟨Z310,Z3859,Z310,Z310⟩,⟨(R Z1199 u119 119),Z5271,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2026 u119 119),Z6030,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3030,(R (R Z7005 u55 55) u119 119),Z3030,Z3030⟩⟩,⟨⟨Z547,Z4825,Z547,Z547⟩,⟨Z1411,Z5472,Z1411,Z1411⟩,⟨(R u48 Z2259 48),Z6314,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3182,Z7164,Z3182,Z3182⟩⟩,⟨⟨Z735,Z4999,Z735,Z735⟩,⟨(R u96 Z1603 96),Z5679,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),Z6620,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3415,Z7460,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3675,Z7796,(R (R Z165 u2 2) u3 3)⟩,⟨Z1025,Z5185,Z1025,Z1025⟩,⟨Z1887,Z5854,Z1887,Z1887⟩,⟨Z2840,(R (R Z6870 u55 55) u119 119),Z2840,Z2840⟩⟩,⟨⟨Z344,Z3879,Z344,Z344⟩,⟨(R u96 Z1241 96),Z5303,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z6092,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3050,(R (R Z7033 u55 55) u119 119),Z3050,Z3050⟩⟩,⟨⟨Z600,Z4890,Z600,Z600⟩,⟨(R u96 Z1452 96),Z5526,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u41 Z2308 41),Z6350,(R u41 Z2308 41),(R u41 Z2308 41)⟩,⟨Z3256,Z7311,Z3256,Z3256⟩⟩,⟨⟨Z765,Z5055,Z765,Z765⟩,⟨(R u96 Z1647 96),Z5704,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),Z6678,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3446,(R (R Z7485 u55 55) u119 119),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3761,(R (R Z7838 u55 55) u119 119),(R u1 Z201 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5223,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1950 u34 34),Z5871,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2946,Z6898,Z2946,Z2946⟩⟩,⟨⟨Z378,Z4751,Z378,Z378⟩,⟨(R u10 Z1327 10),Z5357,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u98 Z2179 98),(R (R Z6154 u55 55) u119 119),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3104,Z7073,Z3104,Z3104⟩⟩,⟨⟨Z634,Z4916,Z634,Z634⟩,⟨(R u32 Z1520 32),Z5578,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),Z6400,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,Z7369,Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5072,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5742,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2603 113),Z6712,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,Z7537,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z287,Z3826,Z287,Z287⟩,⟨(R u85 Z1131 85),Z5252,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1977,Z5974,Z1977,Z1977⟩,⟨(R Z2993 u114 114),Z6945,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4780,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u25 Z1375 25),Z5393,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2225,Z6264,Z2225,Z2225⟩,⟨Z3138,Z7106,Z3138,Z3138⟩⟩,⟨⟨(R Z668 u69 69),Z4941,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1559 96),Z5634,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),Z6578,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,Z7403,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5117,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1809,Z5782,Z1809,Z1809⟩,⟨Z2664,Z6773,Z2664,Z2664⟩,⟨Z3559,Z7606,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3649,Z7784,(R u65 Z127 65)⟩,⟨Z999,Z5152,Z999,Z999⟩,⟨(R u98 Z1857 98),Z5831,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2754,Z6816,Z2754,Z2754⟩⟩,⟨⟨Z320,Z3863,Z320,Z320⟩,⟨(R u32 Z1210 32),Z5284,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z6044,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3034,Z7011,Z3034,Z3034⟩⟩,⟨⟨Z554,Z4846,Z554,Z554⟩,⟨(R u32 Z1420 32),Z5487,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),Z6326,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3193,(R (R Z7168 u55 55) u119 119),Z3193,Z3193⟩⟩,⟨⟨Z739,Z5015,Z739,Z739⟩,⟨(R u96 Z1607 96),Z5686,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2456 48),Z6628,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3422,Z7466,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z177,Z3699,(R (R Z7808 u55 55) u119 119),Z177⟩,⟨Z1030,Z5191,Z1030,Z1030⟩,⟨(R Z1894 u33 33),Z5859,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R Z2865 u55 55),Z6877,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z348 u69 69),Z3884,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1247 96),Z5309,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z6106,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3073,Z7053,Z3073,Z3073⟩⟩,⟨⟨(R Z613 u74 74),Z4897,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u25 Z1472 25),Z5545,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2315,Z6372,Z2315,Z2315⟩,⟨Z3264,Z7318,Z3264,Z3264⟩⟩,⟨⟨Z770,Z5059,Z770,Z770⟩,⟨(R u96 Z1651 96),Z5712,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),Z6686,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3456,Z7492,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z247,Z3765,(R (R Z7844 u55 55) u119 119),Z247⟩,⟨Z1114,Z5231,Z1114,Z1114⟩,⟨(R u98 Z1955 98),Z5934,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2965,Z6924,Z2965,Z2965⟩⟩,⟨⟨Z400,Z4763,Z400,Z400⟩,⟨(R Z1355 u89 89),Z5363,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u41 Z2193 41),Z6162,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3109,Z7079,Z3109,Z3109⟩⟩,⟨⟨(R Z643 u9 9),Z4924,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1531 32),Z5583,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),Z6426,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3324,Z7375,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5083,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5746,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2616 113),Z6722,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,Z7545,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3830,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1139,Z5256,Z1139,Z1139⟩,⟨Z1990,Z5996,Z1990,Z1990⟩,⟨(R Z2998 u114 114),Z6953,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z519,Z4786,Z519,Z519⟩,⟨Z1385,Z5407,Z1385,Z1385⟩,⟨(R Z2236 u105 105),(R (R Z6278 u55 55) u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3153 u117 117),(R (R Z7141 u55 55) u119 119),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u10 Z676 10),Z4971,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1575 32),Z5644,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),(R (R Z6586 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,Z7409,Z3375,Z3375⟩⟩,⟨⟨Z969,Z5127,Z969,Z969⟩,⟨(R Z1814 u97 97),Z5788,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2674,Z6784,Z2674,Z2674⟩,⟨Z3579,Z7610,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3656,Z7788,Z141⟩,⟨Z1014,Z5167,Z1014,Z1014⟩,⟨Z1869,Z5840,Z1869,Z1869⟩,⟨Z2775,(R (R Z6852 u55 55) u119 119),Z2775,Z2775⟩⟩,⟨⟨(R Z326 u3 3),Z3869,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1218 32),Z5292,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z6066,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3042,Z7015,Z3042,Z3042⟩⟩,⟨⟨Z561,Z4862,Z561,Z561⟩,⟨(R u32 Z1431 32),Z5501,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),Z6332,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3210,Z7172,Z3210,Z3210⟩⟩,⟨⟨Z743,Z5031,Z743,Z743⟩,⟨(R u32 Z1632 32),Z5694,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2462 48),Z6662,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3430,Z7476,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z187,Z3706,(R (R Z7814 u55 55) u119 119),Z187⟩,⟨Z1037,Z5197,Z1037,Z1037⟩,⟨(R (R Z1919 u69 69) u97 97),Z5863,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2888 u119 119),Z6881,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z353,Z4734,Z353,Z353⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5336,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z6118,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3078,Z7062,Z3078,Z3078⟩⟩,⟨⟨Z618,Z4904,Z618,Z618⟩,⟨(R u25 Z1485 25),Z5560,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2335,Z6384,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7327,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z777,Z5063,Z777,Z777⟩,⟨(R u96 Z1655 96),Z5720,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),(R (R Z6694 u55 55) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3464,(R (R Z7497 u55 55) u119 119),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z261,Z3773,(R (R Z7850 u55 55) u119 119),Z261⟩,⟨(R u85 Z1122 85),Z5236,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1959,Z5951,Z1959,Z1959⟩,⟨Z2975,Z6930,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z443 65),Z4770,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1359 u74 74),Z5371,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u41 Z2203 41),Z6234,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3119,Z7086,Z3119,Z3119⟩⟩,⟨⟨Z651,Z4929,Z651,Z651⟩,⟨(R u32 Z1535 32),Z5592,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R (R Z6436 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,(R (R Z7388 u55 55) u119 119),Z3328,Z3328⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5097,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5750,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2645,Z6732,Z2645,Z2645⟩,⟨Z3527,(R (R Z7557 u55 55) u119 119),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3847,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5261,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2007,Z6012,Z2007,Z2007⟩,⟨Z3009,Z6962,Z3009,Z3009⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4812,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1403,Z5414,Z1403,Z1403⟩,⟨Z2240,Z6286,Z2240,Z2240⟩,⟨Z3158,Z7146,Z3158,Z3158⟩⟩,⟨⟨(R u10 Z689 10),Z4985,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u32 Z1579 32),Z5652,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2410 48),Z6594,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,(R (R Z7419 u55 55) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z981,Z5137,Z981,Z981⟩,⟨Z1825,Z5807,Z1825,Z1825⟩,⟨(R Z2678 u114 114),Z6790,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3596,(R (R Z7627 u55 55) u119 119),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3617,Z7770,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R Z988 u81 81),Z5142,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 Z1846 98),Z5823,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2734,(R (R Z6802 u55 55) u119 119),Z2734,Z2734⟩⟩,⟨⟨Z304,Z3855,Z304,Z304⟩,⟨(R u85 Z1186 85),Z5266,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2021,Z6024,Z2021,Z2021⟩,⟨Z3026,Z7001,Z3026,Z3026⟩⟩,⟨⟨Z542,Z4822,Z542,Z542⟩,⟨(R Z1408 u89 89),Z5448,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2249 48),Z6296,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3179,Z7151,Z3179,Z3179⟩⟩,⟨⟨Z721,Z4996,Z721,Z721⟩,⟨(R u96 Z1600 96),Z5669,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),(R (R Z6614 u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3397,(R (R Z7457 u55 55) u119 119),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3668,(R (R Z7793 u55 55) u119 119),(R (R Z162 u2 2) u3 3)⟩,⟨Z1019,Z5182,Z1019,Z1019⟩,⟨Z1881,Z5849,Z1881,Z1881⟩,⟨(R (R Z2783 u114 114) u117 117),Z6860,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z335,Z3876,Z335,Z335⟩,⟨(R u96 Z1235 96),Z5300,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),(R (R Z6086 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3047,Z7030,Z3047,Z3047⟩⟩,⟨⟨(R u10 Z567 10),Z4880,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1446 96),Z5519,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u41 Z2300 41),Z6342,(R u41 Z2300 41),(R u41 Z2300 41)⟩,⟨(R Z3236 u55 55),Z7304,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z761,Z5046,Z761,Z761⟩,⟨(R u96 Z1644 96),Z5700,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z6672,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3437,Z7481,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3758,Z7835,(R Z193 u66 66)⟩,⟨(R u85 Z1070 85),Z5217,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1934,Z5868,Z1934,Z1934⟩,⟨(R u113 Z2924 113),Z6892,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z372,Z4745,Z372,Z372⟩,⟨(R u25 Z1316 25),Z5349,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u41 (R u10 Z2143 10) 41),Z6150,(R u41 (R u10 Z2143 10) 41),(R u41 (R u10 Z2143 10) 41)⟩,⟨Z3092,Z7067,Z3092,Z3092⟩⟩,⟨⟨Z628,Z4910,Z628,Z628⟩,⟨(R u85 Z1507 85),Z5573,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2344 u105 105),Z6394,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3317,Z7364,Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5069,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5733,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6704,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3493,Z7533,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3810,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u85 Z1128 85),Z5247,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u98 Z1968 98),Z5966,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2985,(R (R Z6942 u55 55) u119 119),Z2985,Z2985⟩⟩,⟨⟨(R u10 Z478 10),Z4776,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u25 Z1371 25),Z5381,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2214,Z6258,Z2214,Z2214⟩,⟨(R Z3130 u57 57),Z7102,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z663,Z4936,Z663,Z663⟩,⟨(R u96 Z1556 96),Z5618,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),Z6446,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,(R (R Z7394 u55 55) u119 119),Z3339,Z3339⟩⟩,⟨⟨Z941,Z5110,Z941,Z941⟩,⟨Z1800,Z5776,Z1800,Z1800⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6744 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3540,Z7600,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3642,Z7774,(R u65 Z118 65)⟩,⟨Z992,Z5146,Z992,Z992⟩,⟨Z1853,Z5827,Z1853,Z1853⟩,⟨Z2748,Z6810,Z2748,Z2748⟩⟩,⟨⟨Z314,Z3860,Z314,Z314⟩,⟨Z1201,Z5272,Z1201,Z1201⟩,⟨(R Z2027 u119 119),Z6038,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3031,Z7006,Z3031,Z3031⟩⟩,⟨⟨Z548,Z4831,Z548,Z548⟩,⟨(R Z1412 u89 89),Z5476,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2260 48),Z6318,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3184,Z7165,Z3184,Z3184⟩⟩,⟨⟨Z736,Z5000,Z736,Z736⟩,⟨(R u96 Z1604 96),Z5681,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2435 112),Z6622,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3417,Z7462,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z172,Z3677,(R (R Z7804 u55 55) u119 119),Z172⟩,⟨Z1027,Z5186,Z1027,Z1027⟩,⟨Z1891,Z5855,Z1891,Z1891⟩,⟨Z2856,Z6872,Z2856,Z2856⟩⟩,⟨⟨Z345,Z3880,Z345,Z345⟩,⟨(R u96 Z1242 96),Z5304,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z6094,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,Z7034,Z3052,Z3052⟩⟩,⟨⟨Z601,Z4893,Z601,Z601⟩,⟨(R u96 Z1456 96),Z5529,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u41 Z2312 41),Z6352,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3260,Z7312,Z3260,Z3260⟩⟩,⟨⟨Z766,Z5056,Z766,Z766⟩,⟨(R u96 Z1648 96),Z5705,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),Z6680,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3451,Z7486,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3762,(R (R Z7839 u55 55) u119 119),(R u1 Z205 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5225,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1951 98),Z5872,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2958,Z6899,Z2958,Z2958⟩⟩,⟨⟨Z379,Z4755,Z379,Z379⟩,⟨Z1348,Z5359,Z1348,Z1348⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z6156 u55 55) u119 119),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3105,Z7076,Z3105,Z3105⟩⟩,⟨⟨Z638,Z4920,Z638,Z638⟩,⟨(R u32 Z1521 32),Z5579,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),Z6414,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3321,Z7371,Z3321,Z3321⟩⟩,⟨⟨Z883,Z5075,Z883,Z883⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5743,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2604 113),Z6713,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,Z7540,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z288,Z3827,Z288,Z288⟩,⟨Z1133,Z5253,Z1133,Z1133⟩,⟨Z1978,Z5978,Z1978,Z1978⟩,⟨(R Z2994 u114 114),Z6946,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4781,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u25 Z1376 25),Z5394,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2232,Z6270,Z2232,Z2232⟩,⟨Z3141,Z7137,Z3141,Z3141⟩⟩,⟨⟨(R Z669 u69 69),Z4946,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1560 96),Z5635,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),Z6580,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3357,Z7405,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5120,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1810,Z5784,Z1810,Z1810⟩,⟨Z2671,Z6774,Z2671,Z2671⟩,⟨Z3560,Z7607,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3651,Z7785,(R u65 Z128 65)⟩,⟨Z1001,Z5156,Z1001,Z1001⟩,⟨(R u98 Z1858 98),Z5834,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2758,Z6817,Z2758,Z2758⟩⟩,⟨⟨(R Z321 u3 3),Z3864,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1212 32),Z5286,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),Z6046,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3035,(R (R Z7012 u55 55) u119 119),Z3035,Z3035⟩⟩,⟨⟨Z557,Z4848,Z557,Z557⟩,⟨(R u32 Z1425 32),Z5493,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),Z6327,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3205,(R (R Z7169 u55 55) u119 119),Z3205,Z3205⟩⟩,⟨⟨Z740,Z5016,Z740,Z740⟩,⟨(R u96 Z1608 96),Z5687,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2457 48),Z6656,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3424,Z7467,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z184,Z3701,Z7810,Z184⟩,⟨Z1031,Z5192,Z1031,Z1031⟩,⟨(R Z1896 u33 33),Z5860,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2866,(R (R Z6878 u55 55) u119 119),Z2866,Z2866⟩⟩,⟨⟨(R Z349 u69 69),Z3885,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u25 Z1255 25),Z5312,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u41 Z2084 41),Z6108,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3074,Z7054,Z3074,Z3074⟩⟩,⟨⟨(R Z614 u74 74),Z4900,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u25 Z1473 25),Z5547,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2319,Z6378,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7323,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z773,Z5060,Z773,Z773⟩,⟨(R u96 Z1652 96),Z5713,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),Z6688,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3460,Z7493,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z249,Z3767,(R (R Z7845 u55 55) u119 119),Z249⟩,⟨(R Z1116 u21 21),Z5232,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u98 Z1956 98),(R (R Z5938 u55 55) u119 119),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6927,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z4767,Z403,Z403⟩,⟨(R (R Z1356 u74 74) u89 89),Z5368,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u41 Z2200 41),Z6164,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3113,Z7080,Z3113,Z3113⟩⟩,⟨⟨(R Z644 u9 9),Z4926,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1532 32),Z5585,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),Z6428,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,Z7376,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5090,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5747,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2617 113),Z6723,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3510,(R (R Z7553 u55 55) u119 119),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3831,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1140,Z5257,Z1140,Z1140⟩,⟨Z1992,Z5998,Z1992,Z1992⟩,⟨Z2999,(R (R Z6955 u55 55) u119 119),Z2999,Z2999⟩⟩,⟨⟨Z522,Z4787,Z522,Z522⟩,⟨Z1394,Z5410,Z1394,Z1394⟩,⟨(R Z2237 u105 105),(R (R Z6280 u55 55) u119 119),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R Z3155 u117 117),Z7142,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u10 Z677 10),Z4973,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1576 32),Z5647,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2406 48),(R (R Z6588 u55 55) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3378,Z7410,Z3378,Z3378⟩⟩,⟨⟨Z971,Z5132,Z971,Z971⟩,⟨(R Z1815 u97 97),Z5795,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2675 u114 114),Z6787,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3589,(R (R Z7619 u55 55) u119 119),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3658,Z7789,Z158⟩,⟨Z1015,Z5168,Z1015,Z1015⟩,⟨Z1871,Z5842,Z1871,Z1871⟩,⟨Z2776,Z6853,Z2776,Z2776⟩⟩,⟨⟨Z331,Z3870,Z331,Z331⟩,⟨(R u32 Z1219 32),Z5293,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z6070,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3043,(R (R Z7023 u55 55) u119 119),Z3043,Z3043⟩⟩,⟨⟨Z562,Z4863,Z562,Z562⟩,⟨(R u32 Z1432 32),Z5505,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),(R (R Z6334 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,Z7294,Z3211,Z3211⟩⟩,⟨⟨Z746,Z5036,Z746,Z746⟩,⟨(R u32 Z1633 32),Z5695,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2463 48),Z6664,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3432,Z7477,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3718,Z7815,(R Z188 u66 66)⟩,⟨Z1038,Z5198,Z1038,Z1038⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5864,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R Z2890 u119 119),Z6883,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z354,Z4735,Z354,Z354⟩,⟨Z1307,Z5337,Z1307,Z1307⟩,⟨Z2136,Z6134,Z2136,Z2136⟩,⟨Z3080,Z7063,Z3080,Z3080⟩⟩,⟨⟨Z620,Z4905,Z620,Z620⟩,⟨(R Z1490 u21 21),Z5562,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2336,(R (R Z6386 u55 55) u119 119),Z2336,Z2336⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7328 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5064,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z5724,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),(R (R Z6696 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3465,Z7498,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z262,Z3774,(R (R Z7851 u55 55) u119 119),Z262⟩,⟨(R u85 Z1124 85),Z5239,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1960,Z5954,Z1960,Z1960⟩,⟨Z2978,Z6933,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4771,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1360,Z5372,Z1360,Z1360⟩,⟨(R u41 Z2204 41),Z6238,(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3120,Z7089,Z3120,Z3120⟩⟩,⟨⟨Z654,Z4931,Z654,Z654⟩,⟨(R u96 Z1546 96),Z5595,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),Z6438,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,Z7390,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5100,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1796,Z5751,Z1796,Z1796⟩,⟨Z2646,Z6735,Z2646,Z2646⟩,⟨Z3528,(R (R Z7561 u55 55) u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3848,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5262,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2010,(R (R Z6014 u55 55) u119 119),Z2010,Z2010⟩,⟨Z3018,Z6963,Z3018,Z3018⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4814,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1404,Z5415,Z1404,Z1404⟩,⟨(R Z2241 u105 105),Z6288,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3163,Z7147,Z3163,Z3163⟩⟩,⟨⟨Z695,Z4986,Z695,Z695⟩,⟨(R u32 Z1580 32),Z5658,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2411 48),Z6596,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3392,Z7421,Z3392,Z3392⟩⟩,⟨⟨(R Z983 u81 81),Z5138,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1828,Z5809,Z1828,Z1828⟩,⟨(R Z2680 u114 114),Z6791,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3613,(R (R Z7628 u55 55) u119 119),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3618,Z7771,(R u65 Z115 65)⟩,⟨Z989,Z5143,Z989,Z989⟩,⟨(R u98 Z1847 98),Z5824,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2736,Z6803,Z2736,Z2736⟩⟩,⟨⟨Z308,Z3856,Z308,Z308⟩,⟨(R u85 Z1188 85),Z5267,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2024 u119 119),Z6026,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3028,Z7003,Z3028,Z3028⟩⟩,⟨⟨Z544,Z4823,Z544,Z544⟩,⟨(R Z1409 u89 89),Z5453,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2254 48),Z6298,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3180,(R (R Z7159 u55 55) u119 119),Z3180,Z3180⟩⟩,⟨⟨(R Z723 u74 74),Z4997,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1601 96),Z5671,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),(R (R Z6616 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3399,Z7458,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3670,Z7794,(R (R Z163 u2 2) u3 3)⟩,⟨Z1023,Z5183,Z1023,Z1023⟩,⟨Z1885,Z5850,Z1885,Z1885⟩,⟨(R Z2784 u117 117),Z6861,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z336,Z3877,Z336,Z336⟩,⟨(R u96 Z1236 96),Z5301,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),(R (R Z6088 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3048,(R (R Z7031 u55 55) u119 119),Z3048,Z3048⟩⟩,⟨⟨Z590,Z4882,Z590,Z590⟩,⟨(R u96 Z1450 96),Z5520,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u41 Z2302 41),Z6344,(R u41 Z2302 41),(R u41 Z2302 41)⟩,⟨Z3249,Z7305,Z3249,Z3249⟩⟩,⟨⟨Z763,Z5050,Z763,Z763⟩,⟨(R u96 Z1645 96),Z5701,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),(R (R Z6674 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3439,(R (R Z7483 u55 55) u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3759,Z7836,(R u1 Z195 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5221,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1946 u34 34),Z5869,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2930 113),Z6895,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z374,Z4746,Z374,Z374⟩,⟨(R u25 (R u10 Z1317 10) 25),Z5353,(R u25 (R u10 Z1317 10) 25),(R u25 (R u10 Z1317 10) 25)⟩,⟨(R u41 (R u10 Z2146 10) 41),Z6152,(R u41 (R u10 Z2146 10) 41),(R u41 (R u10 Z2146 10) 41)⟩,⟨Z3101,Z7068,Z3101,Z3101⟩⟩,⟨⟨Z632,Z4913,Z632,Z632⟩,⟨(R u85 Z1512 85),Z5574,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2346 u105 105),Z6396,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3318,Z7365,Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5070,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5738,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2512 113),Z6708,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,(R (R Z7535 u55 55) u119 119),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3813,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u85 Z1129 85),Z5248,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u98 Z1969 98),Z5968,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2988,Z6943,Z2988,Z2988⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4778,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u25 Z1373 25),Z5389,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2223,Z6260,Z2223,Z2223⟩,⟨(R Z3131 u57 57),(R (R Z7103 u55 55) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4939,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1557 96),Z5624,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),Z6448,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,Z7398,Z3341,Z3341⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5111,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1801,Z5778,Z1801,Z1801⟩,⟨Z2659,Z6766,Z2659,Z2659⟩,⟨Z3553,(R (R Z7601 u55 55) u119 119),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3644,Z7775,(R u65 Z125 65)⟩,⟨Z993,Z5147,Z993,Z993⟩,⟨Z1854,Z5829,Z1854,Z1854⟩,⟨Z2749,Z6813,Z2749,Z2749⟩⟩,⟨⟨Z315,Z3861,Z315,Z315⟩,⟨(R u32 Z1203 32),Z5276,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2028 u119 119),Z6040,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3032,Z7007,Z3032,Z3032⟩⟩,⟨⟨Z550,Z4839,Z550,Z550⟩,⟨(R u32 Z1414 32),Z5480,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2261 48),Z6320,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3189,Z7166,Z3189,Z3189⟩⟩,⟨⟨Z737,Z5001,Z737,Z737⟩,⟨(R u96 Z1605 96),Z5683,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2436 112),Z6624,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3418,Z7463,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z173,Z3688,Z7806,Z173⟩,⟨Z1028,Z5189,Z1028,Z1028⟩,⟨(R Z1892 u33 33),Z5856,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2861 u55 55),Z6873,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z346,Z3881,Z346,Z346⟩,⟨(R u96 Z1244 96),Z5305,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z6098,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3054,Z7035,Z3054,Z3054⟩⟩,⟨⟨Z611,Z4895,Z611,Z611⟩,⟨(R u96 Z1457 96),Z5537,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u41 Z2313 41),Z6366,(R u41 Z2313 41),(R u41 Z2313 41)⟩,⟨(R Z3261 u119 119),Z7314,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z767,Z5057,Z767,Z767⟩,⟨(R u96 Z1649 96),Z5706,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),Z6682,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3452,Z7487,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3763,Z7841,(R u1 Z207 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5227,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1953,Z5879,Z1953,Z1953⟩,⟨Z2959,Z6917,Z2959,Z2959⟩⟩,⟨⟨Z380,Z4757,Z380,Z380⟩,⟨Z1351,Z5360,Z1351,Z1351⟩,⟨Z2189,Z6158,Z2189,Z2189⟩,⟨Z3107,Z7077,Z3107,Z3107⟩⟩,⟨⟨(R Z639 u9 9),Z4921,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1522 32),Z5580,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z6416,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3322,Z7372,Z3322,Z3322⟩⟩,⟨⟨Z894,Z5077,Z894,Z894⟩,⟨Z1765,Z5744,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z6715,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3503,(R (R Z7542 u55 55) u119 119),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z289,Z3828,Z289,Z289⟩,⟨Z1134,Z5254,Z1134,Z1134⟩,⟨Z1981,Z5979,Z1981,Z1981⟩,⟨(R Z2996 u114 114),Z6950,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z512,Z4782,Z512,Z512⟩,⟨Z1377,Z5404,Z1377,Z1377⟩,⟨Z2233,Z6272,Z2233,Z2233⟩,⟨Z3150,Z7139,Z3150,Z3150⟩⟩,⟨⟨(R Z670 u69 69),Z4961,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1573 32),Z5636,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),Z6582,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3359,(R (R Z7407 u55 55) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z967,Z5122,Z967,Z967⟩,⟨(R Z1812 u97 97),Z5785,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2672,(R (R Z6775 u55 55) u119 119),Z2672,Z2672⟩,⟨Z3561,(R (R Z7608 u55 55) u119 119),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3652,Z7786,(R u65 Z129 65)⟩,⟨Z1005,Z5160,Z1005,Z1005⟩,⟨(R u98 Z1859 98),Z5836,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2759 u50 50),Z6848,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z322 u3 3),Z3866,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1215 32),Z5288,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z6048,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3037,Z7013,Z3037,Z3037⟩⟩,⟨⟨Z559,Z4854,Z559,Z559⟩,⟨(R u32 Z1426 32),Z5496,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),Z6328,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,Z7170,Z3207,Z3207⟩⟩,⟨⟨Z741,Z5028,Z741,Z741⟩,⟨(R u32 Z1628 32),Z5692,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2458 48),(R (R Z6658 u55 55) u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3427,Z7474,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z185,Z3703,(R (R Z7812 u55 55) u119 119),Z185⟩,⟨Z1035,Z5195,Z1035,Z1035⟩,⟨(R Z1897 u33 33),Z5861,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2878,(R (R Z6879 u55 55) u119 119),Z2878,Z2878⟩⟩,⟨⟨(R Z350 u69 69),Z3886,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5330,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z6110,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3075,Z7055,Z3075,Z3075⟩⟩,⟨⟨Z616,Z4902,Z616,Z616⟩,⟨(R u25 Z1478 25),Z5548,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨Z2329,Z6379,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7324,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z774,Z5061,Z774,Z774⟩,⟨(R u96 Z1653 96),Z5715,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),(R (R Z6690 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3462,Z7495,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z250,Z3769,Z7848,Z250⟩,⟨(R Z1119 u21 21),Z5233,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u98 Z1957 98),Z5942,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6928 u55 55) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z404,Z4768,Z404,Z404⟩,⟨(R (R Z1357 u74 74) u89 89),Z5369,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u41 Z2201 41),Z6166,(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3114,Z7081,Z3114,Z3114⟩⟩,⟨⟨Z645,Z4927,Z645,Z645⟩,⟨(R u32 Z1533 32),Z5586,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),Z6432,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,Z7383,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5091,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5748,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2626 u119 119),Z6726,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3512,Z7554,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3832,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1147,Z5258,Z1147,Z1147⟩,⟨(R Z2001 u55 55),Z6006,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3005,Z6956,Z3005,Z3005⟩⟩,⟨⟨Z531,Z4788,Z531,Z531⟩,⟨Z1395,Z5411,Z1395,Z1395⟩,⟨(R Z2238 u105 105),Z6282,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R Z3156 u117 117),Z7143,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u10 Z678 10),Z4979,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1577 32),Z5649,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),Z6590,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3380,Z7414,Z3380,Z3380⟩⟩,⟨⟨Z979,Z5133,Z979,Z979⟩,⟨(R Z1817 u97 97),Z5801,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2676 u114 114),Z6788,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3594,Z7622,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3660,Z7790,Z159⟩,⟨Z1016,Z5173,Z1016,Z1016⟩,⟨Z1873,Z5844,Z1873,Z1873⟩,⟨Z2780,Z6857,Z2780,Z2780⟩⟩,⟨⟨Z332,Z3873,Z332,Z332⟩,⟨(R u32 Z1221 32),Z5297,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z6078,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3044,(R (R Z7027 u55 55) u119 119),Z3044,Z3044⟩⟩,⟨⟨Z563,Z4875,Z563,Z563⟩,⟨(R u96 Z1440 96),Z5507,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),(R (R Z6336 u55 55) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3233 u55 55),Z7298,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z747,Z5042,Z747,Z747⟩,⟨(R u32 Z1636 32),Z5696,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2466 48),Z6666,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,Z7478,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3735,Z7816,(R Z189 u66 66)⟩,⟨Z1039,Z5202,Z1039,Z1039⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5865,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2891 u119 119),Z6885,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z356,Z4737,Z356,Z356⟩,⟨(R u25 Z1312 25),Z5340,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u41 Z2139 41),Z6138,(R u41 Z2139 41),(R u41 Z2139 41)⟩,⟨Z3081,(R (R Z7064 u55 55) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z621,Z4906,Z621,Z621⟩,⟨(R u85 Z1500 85),Z5563,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2341,(R (R Z6388 u55 55) u119 119),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7330,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5066,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),Z5727,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),(R (R Z6698 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3467,Z7499,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z263,Z3794,Z263,Z263⟩,⟨(R u85 Z1125 85),Z5240,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 Z1962 98),Z5956,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2979,Z6937,Z2979,Z2979⟩⟩,⟨⟨(R u10 Z471 10),Z4772,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u25 Z1362 25),Z5374,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u41 Z2205 41),Z6240,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3121,(R (R Z7091 u55 55) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z656,Z4932,Z656,Z656⟩,⟨(R u96 Z1547 96),Z5597,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),Z6440,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,Z7391,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5101,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1797,Z5752,Z1797,Z1797⟩,⟨Z2647,Z6739,Z2647,Z2647⟩,⟨Z3531,(R (R Z7562 u55 55) u119 119),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z300,Z3849,Z300,Z300⟩,⟨(R u85 Z1175 85),Z5263,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2014,(R (R Z6016 u55 55) u119 119),Z2014,Z2014⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6967 u55 55) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4816,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1405,Z5416,Z1405,Z1405⟩,⟨(R u48 Z2243 48),Z6290,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3168,(R (R Z7148 u55 55) u119 119),Z3168,Z3168⟩⟩,⟨⟨Z706,Z4991,Z706,Z706⟩,⟨(R u32 Z1581 32),Z5661,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2428 112),Z6598,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3393,Z7453,Z3393,Z3393⟩⟩,⟨⟨(R Z984 u81 81),Z5139,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1843,Z5813,Z1843,Z1843⟩,⟨(R u49 Z2686 49),Z6792,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3614,(R (R Z7629 u55 55) u119 119),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37791 ok37791)
