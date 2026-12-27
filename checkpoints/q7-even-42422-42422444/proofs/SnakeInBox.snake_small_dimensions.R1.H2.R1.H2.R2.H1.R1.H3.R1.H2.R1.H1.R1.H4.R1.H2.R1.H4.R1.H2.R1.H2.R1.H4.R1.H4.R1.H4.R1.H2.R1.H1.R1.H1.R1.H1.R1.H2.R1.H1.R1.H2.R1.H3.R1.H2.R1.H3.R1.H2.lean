import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s43263 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3359067) (lf 286731) (lf 286731)) (node (lf 1035927981531660455) (lf 9150539909450900865052) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1687756) (lf 945844441561317384) (lf 1687756) (lf 1687756)) (node (lf 1153054011328954544) (lf 1125976880844013580) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670225) (lf 7379517376979811090472) (lf 3288670225) (lf 3288670225)) (node (lf 1098999269854716114) (lf 141300532297748) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775554777) (lf 7305649321597894688782) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1243039680132513813) (lf 1144046255204073507) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416622761) (lf 9372080992216517935150) (lf 12416622761) (lf 12416622761)) (node (lf 6241755165) (lf 141300532297778) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 945864778902454292) (lf 3162371) (lf 3162371))) (node (node (lf 85835946946058649289785356) (lf 7822320290746845429784) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 466993) (lf 9150512912042392404040) (lf 466993) (lf 466993)) (node (lf 15638257863) (lf 945830694041583624) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 9224263839749136498724) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289447) (lf 7379481342685233922078) (lf 128104984289447) (lf 128104984289447)) (node (lf 14966972615) (lf 1157515273583230988) (lf 14966972615) (lf 14966972615)) (node (lf 139104664576213) (lf 9224110704167666089996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43432789811215) (lf 900803493189935128) (lf 43432789811215) (lf 43432789811215)) (node (lf 1378133375436873762) (lf 8855364989270316662824) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14564384967) (lf 747686059164614682) (lf 14564384967) (lf 14564384967)) (node (lf 69827243630651) (lf 1098956382189010958) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 963870386017157254) (lf 8855193839290336739344) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 16845889723) (lf 9150666023434607001652) (lf 16845889723) (lf 16845889723)) (node (lf 6376054815) (lf 1107994370789785670) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 738675004639838234) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613844549646) (lf 7895918118056491204636) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105521) (lf 9372081008709192351820) (lf 2105521) (lf 2105521)) (node (lf 136904835915945) (lf 8560027915313891016712) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195187) (lf 1125991174495420454) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110511187370117) (lf 3539313) (lf 110511187370117) (lf 110511187370117)) (node (lf 1523884) (lf 7896044219945569435678) (lf 1523884) (lf 1523884)) (node (lf 14027432137) (lf 1125976881314611212) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 9076689873965052117004) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 927828394321764486) (lf 1144001175226703902) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134153036538020) (lf 7822230229749414133804) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384969) (lf 747687708901818404) (lf 14564384969) (lf 14564384969)) (node (lf 1135045111048782010) (lf 9224470993237368012814) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 50029859676187) (lf 7527172381168909221904) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 9371909859828724056118) (lf 12685107357) (lf 12685107357)) (node (lf 729169) (lf 1108019659557224564) (lf 729169) (lf 729169)) (node (lf 3375377) (lf 1098962979258777626) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 7600842270470639566876) (lf 303139) (lf 303139)) (node (lf 127007486189767) (lf 9371927891819419615318) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980517069) (lf 7748524298456525225992) (lf 16980517069) (lf 16980517069)) (node (lf 3440961) (lf 1098987168514752562) (lf 3440961) (lf 3440961)))) (node (node (node (lf 15944059559947) (lf 3187075) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611185293) (lf 8855419026968287068190) (lf 11611185293) (lf 11611185293)) (node (lf 120410953375891) (lf 1044923633766301710) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204310323383) (lf 891790796242714638) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 79724190736521) (lf 927843783054671907) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577454263) (lf 7600959373956556062766) (lf 16577454263) (lf 16577454263)) (node (lf 14832853147) (lf 1125990077601628196) (lf 14832853147) (lf 14832853147)) (node (lf 8523833407) (lf 1098968476816801812) (lf 8523833407) (lf 8523833407))) (node (node (lf 120409073885339) (lf 6862900447727854010392) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 9298113878533520130106) (lf 8523341855) (lf 8523341855)) (node (lf 2105553) (lf 639585915219591176) (lf 2105553) (lf 2105553)) (node (lf 3162395) (lf 7305658340891777351716) (lf 3162395) (lf 3162395))) (node (node (lf 1026915284316102788) (lf 7527109337371195686940) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047159881) (lf 137449759055994) (lf 7047159881) (lf 7047159881)) (node (lf 8523751471) (lf 639588116256112652) (lf 8523751471) (lf 8523751471)) (node (lf 3342663) (lf 9003056051943247773766) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 9298140883638609985564) (lf 1384489) (lf 1384489)) (node (lf 1495245659191222284) (lf 1098966828892192776) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16846348531) (lf 7305604284502109274124) (lf 16846348531) (lf 16846348531))) (node (node (lf 112711552835717) (lf 756683904920084496) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702697) (lf 7379535391378320605224) (lf 11879702697) (lf 11879702697)) (node (lf 134155184283858) (lf 141302814277652) (lf 134155184283858) (lf 134155184283858)) (node (lf 9445854497302812360920) (lf 9076536752677232869390) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12282224793) (lf 5829873768000938803216) (lf 12282224793) (lf 12282224793)) (node (lf 16711622825) (lf 8043618184630142189620) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 141302814277682) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 1126008766681628692) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413228684) (lf 9372026936926361485336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564857) (lf 9150539933640156676168) (lf 1564857) (lf 1564857)) (node (lf 15503777959) (lf 1125974681820758024) (lf 15503777959) (lf 15503777959)) (node (lf 3260711) (lf 9224317882944665042980) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 8855220868584682405918) (lf 97318121808009) (lf 97318121808009)) (node (lf 999913480378695822) (lf 141296639819788) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905641074869) (lf 8560036924712169029644) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43433863667727) (lf 774704900767768604) (lf 43433863667727) (lf 43433863667727)) (node (lf 29140480991253) (lf 8855392010868080934952) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134471) (lf 891801247240732698) (lf 14430134471) (lf 14430134471)) (node (lf 13946306041455445884986) (lf 8560181040999756775438) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 10330428900450345582600) (lf 7600842263873569800208) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094124085) (lf 9372080995515052818484) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 1044950573076250706) (lf 14967070927) (lf 14967070927)) (node (lf 3260681) (lf 9002749782979330211866) (lf 3260681) (lf 3260681))) (node (node (lf 12819095695) (lf 9297870667660967264284) (lf 12819095695) (lf 12819095695)) (node (lf 178126521466952) (lf 9298122896727891165262) (lf 178126521466952) (lf 178126521466952)) (node (lf 136905372803241) (lf 747672308289945608) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424565) (lf 9076689888258703278118) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110512261177481) (lf 3342709) (lf 110512261177481) (lf 110512261177481)) (node (lf 1351112876781576204) (lf 9297996769550045495326) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027399313) (lf 141296773791758) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537855774774) (lf 9076743917160580661260) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1187857) (lf 954855485616750627) (lf 1187857) (lf 1187857)) (node (lf 65424767508531) (lf 9372080991117006307372) (lf 65424767508531) (lf 65424767508531)) (node (lf 16711885013) (lf 90168610930724) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227619388) (lf 84665750994964) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 32437673615371) (lf 9150485859658302554128) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091061) (lf 9298276005921082507318) (lf 16980091061) (lf 16980091061)) (node (lf 1827037) (lf 1126035157578367094) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 9002902905366661087258) (lf 3490065) (lf 3490065))) (node (node (lf 29140078370853) (lf 6862999529118679597084) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 9372062999808240975958) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980418733) (lf 9002956938666584981512) (lf 16980418733) (lf 16980418733)) (node (lf 3547567) (lf 1098993765584617522) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217674763) (lf 3277179) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879702695) (lf 9372026940224896368670) (lf 11879702695) (lf 11879702695)) (node (lf 1089990970819895442) (lf 1107974028549603342) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9372063017957968363702) (lf 1107963581577723918) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7674638256168252850312) (lf 1117002666804314147) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655861) (lf 8855364992568851546158) (lf 3825655861) (lf 3825655861)) (node (lf 16846119123) (lf 91268122558502) (lf 16846119123) (lf 16846119123)) (node (lf 9445881521099733975230) (lf 891803990382395412) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120409073868947) (lf 7822176175558769311768) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 9371909862027747311674) (lf 17114325179) (lf 17114325179)) (node (lf 23757406242) (lf 639585917232857096) (lf 23757406242) (lf 23757406242)) (node (lf 3375389) (lf 9076545771971115532324) (lf 3375389) (lf 3375389))) (node (node (lf 10846928735012546469922) (lf 8855274910680699322396) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 128107132035271) (lf 1157503178686709768) (lf 128107132035271) (lf 128107132035271)) (node (lf 7181295663) (lf 9002650696090946486284) (lf 7181295663) (lf 7181295663)) (node (lf 3457357) (lf 9003056058540317540434) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 9372080982320913285148) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738445) (lf 1125988426656464904) (lf 14832738445) (lf 14832738445)) (node (lf 2007157) (lf 9224065668171392303116) (lf 2007157) (lf 2007157))) (node (node (lf 918828891648401540) (lf 927820693310300176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 9150422822457658785832) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470535) (lf 141303619682324) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056315) (lf 7748380186566983991310) (lf 2056315) (lf 2056315))) (node (node (lf 12282224787) (lf 7822122127965194256400) (lf 12282224787) (lf 12282224787)) (node (lf 67624193450011) (lf 7822347327737772490804) (lf 67624193450011) (lf 67624193450011)) (node (lf 16980353229) (lf 137449758998578) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1126015363751493652) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 6420178592157042720796) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 8855419050058031251528) (lf 1548473) (lf 1548473)) (node (lf 66528037642281) (lf 7748326140072920563720) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506473) (lf 9076897052742051069988) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926082057) (lf 3309935) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 7822230222052832739358) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436448785) (lf 1044923633632083980) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040563618382004) (lf 891789696731332620) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 113809185431687) (lf 918820090991108124) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 9150548923247225389096) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901719) (lf 1044923634571608090) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229371) (lf 8560235084195285319694) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 12416393353) (lf 7379508356586416799760) (lf 12416393353) (lf 12416393353)) (node (lf 4094074925) (lf 9150485880549023481910) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 1108000967859552338) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 7305658335394219212826) (lf 3244301) (lf 3244301))) (node (node (lf 270367) (lf 7379454319987958022172) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 9372026966613175435342) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 9076545756577952743432) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522871) (lf 9076743931454231822374) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7379454313395251101828) (lf 3342711) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992677) (lf 8043699237328807100446) (lf 12684992677) (lf 12684992677)) (node (lf 1522266157846528083) (lf 747686058359308302) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672231) (lf 9224416948942327840780) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 26939175854089) (lf 927837185984806947) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633258023) (lf 8043591159733843034158) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711884953) (lf 945846092506480676) (lf 16711884953) (lf 16711884953)) (node (lf 16980599029) (lf 1098962979258581012) (lf 16980599029) (lf 16980599029))) (node (node (lf 10404224882845128286218) (lf 9371873810140984098832) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341815) (lf 8855337977568157040698) (lf 4228341815) (lf 4228341815)) (node (lf 1826977) (lf 6051162634893771505672) (lf 1826977) (lf 1826977)) (node (lf 3293461) (lf 9076743924857162055706) (lf 3293461) (lf 3293461))) (node (node (lf 1315079681447600162) (lf 8855247889082935050268) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1035945575462789254) (lf 9372081016405773746266) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 138554573095084) (lf 9076842994153359736840) (lf 138554573095084) (lf 138554573095084)) (node (lf 3260741) (lf 1108013059601662002) (lf 3260741) (lf 3260741)))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226767) (lf 7600842277067709333544) (lf 12819226767) (lf 12819226767)) (node (lf 6241820755) (lf 88521021014036) (lf 6241820755) (lf 6241820755)) (node (lf 9372058511608756486326) (lf 693632411296284686) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14161240211) (lf 963883575726948387) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 9150539919346505515054) (lf 8120639541) (lf 8120639541)) (node (lf 6241869909) (lf 945847192018108454) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 1107976775717404692) (lf 1056895) (lf 1056895))) (node (node (lf 981886983818403986) (lf 7379508360984463310872) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819226783) (lf 9371927876426256826426) (lf 12819226783) (lf 12819226783)) (node (lf 16242229476) (lf 9002650693891923230728) (lf 16242229476) (lf 16242229476)) (node (lf 3490077) (lf 1044925280483164196) (lf 3490077) (lf 3490077))) (node (node (lf 100617059377319) (lf 7527172387765978988572) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906121) (lf 738678858701897736) (lf 128107668906121) (lf 128107668906121)) (node (lf 1648379043382935598) (lf 738667307118788620) (lf 1648379043382935598) (lf 1648379043382935598)) (node (lf 3195219) (lf 9224471030620763357266) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 11208302727) (lf 3260771) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 6862963501421172195358) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302181903) (lf 88520081440780) (lf 5302181903) (lf 5302181903)) (node (lf 68727329169461) (lf 7748371178268217606156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 17043571204107) (lf 1143993478645309456) (lf 17043571204107) (lf 17043571204107)) (node (lf 32439284441139) (lf 8043681228427855724584) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748167) (lf 141303753916436) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732002907) (lf 9224119712466432475150) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 14429905031) (lf 7600770206279531741200) (lf 14429905031) (lf 14429905031)) (node (lf 11585104751533025091610) (lf 8855392017465150701620) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8523604059) (lf 1044943976006484038) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 1108019656671526932) (lf 3416479) (lf 3416479))) (node (node (lf 10551816850933027127310) (lf 7379409283991684235292) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1515697) (lf 9372081006510169096264) (lf 1515697) (lf 1515697)) (node (lf 1621357445551554600) (lf 6125057697579801018376) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457325) (lf 945847186716246054) (lf 3457325) (lf 3457325)))) (node (node (node (lf 84122371432581) (lf 3441009) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118009301034107016) (lf 7379535385880762466334) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027448525) (lf 1107974028415385612) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 1107962482066341900) (lf 2023543) (lf 2023543))) (node (node (lf 113810124955783) (lf 1134992876326117404) (lf 113810124955783) (lf 113810124955783)) (node (lf 103366442524836) (lf 9298239969427482083368) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901705) (lf 1107974029354909722) (lf 8120901705) (lf 8120901705)) (node (lf 138005018534075) (lf 9003056021156922195982) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 972878685320454280) (lf 9371765723749927010320) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 9150512902146787754038) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 1099005863232700520) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 9224119719063502241818) (lf 3211535) (lf 3211535))) (node (node (lf 1319071) (lf 8043555121041219354652) (lf 1319071) (lf 1319071)) (node (lf 179225630408775) (lf 9298239993616737894484) (lf 179225630408775) (lf 179225630408775)) (node (lf 9150666052578913616040) (lf 1044909887320375304) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506491) (lf 9076897053841562697766) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 1548461) (lf 9150512888952648220702) (lf 1548461) (lf 1548461)) (node (lf 120410953392339) (lf 891801246435426318) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 693632409685622798) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 44533509398537) (lf 927841584031383587) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 7896026214343152943150) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694811) (lf 1098968479837356068) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345000124) (lf 90163309215764) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10404369013426501148682) (lf 5829873772398985314328) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228309023) (lf 9150512904345811009594) (lf 4228309023) (lf 4228309023)) (node (lf 1810593) (lf 7748263089678137262088) (lf 1810593) (lf 1810593)) (node (lf 3424537) (lf 9076897047244492931098) (lf 3424537) (lf 3424537))) (node (node (lf 99517145063557) (lf 8043600157037493141532) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047028807) (lf 9372081032898448162936) (lf 7047028807) (lf 7047028807)) (node (lf 8523751531) (lf 639588114242846732) (lf 8523751531) (lf 8523751531)) (node (lf 3211591) (lf 1126035154961088562) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9887797121271134789642) (lf 3506557) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7583703087) (lf 9150368779262130241576) (lf 7583703087) (lf 7583703087)) (node (lf 7852433429) (lf 141298384551956) (lf 7852433429) (lf 7852433429)) (node (lf 113643749955258445950812216) (lf 9002704740385986658318) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801187861) (lf 1144027563506122787) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 9371909855430677545006) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 1157559255793827878) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 127550328553492) (lf 2105599) (lf 2105599))) (node (node (lf 33537051025429) (lf 7379535382582227583000) (lf 33537051025429) (lf 33537051025429)) (node (lf 516153) (lf 9372062984415078187066) (lf 516153) (lf 516153)) (node (lf 2007269) (lf 738665108095533064) (lf 2007269) (lf 2007269)) (node (lf 3178789) (lf 7748524313849688014884) (lf 3178789) (lf 3178789))) (node (node (lf 100617059360903) (lf 8043699236229295472668) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874296258696) (lf 88519813251080) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584161841) (lf 945832893064839180) (lf 7584161841) (lf 7584161841)) (node (lf 3342675) (lf 9224480056511715786868) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 17314365450) (lf 3318163) (lf 17314365450) (lf 17314365450)) (node (lf 1035923583082487942) (lf 9150548916650155622428) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1786060) (lf 1157540562082611208) (lf 1786060) (lf 1786060)) (node (lf 16577896691) (lf 6051225687487578062860) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 8855256902879259574312) (lf 7583703081) (lf 7583703081)) (node (lf 120960776315090) (lf 115459526115348) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905775554745) (lf 7748371179367729233934) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10671562899) (lf 1144050653250650147) (lf 10671562899) (lf 10671562899)) (node (lf 12416622745) (lf 7822239241346715402292) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 115459526115378) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 1044943972181000212) (lf 3187075) (lf 3187075))) (node (node (lf 85837127537679366701088780) (lf 8043681219631762702360) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1056825) (lf 9298086864632337252424) (lf 1056825) (lf 1056825)) (node (lf 15638257831) (lf 1044909887320129544) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 8560235096289913225252) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3309929) (lf 1368199) (lf 1368199)) (node (lf 101716168335497) (lf 7600842271570151194654) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893165199) (lf 747686058225090572) (lf 13893165199) (lf 13893165199)) (node (lf 139104664576181) (lf 747674507313201164) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43433863553039) (lf 954846689523687448) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 9150512894450206359592) (lf 1482805) (lf 1482805)) (node (lf 16577667287) (lf 1157516374034399258) (lf 16577667287) (lf 16577667287)) (node (lf 69827243499579) (lf 1107963581577969678) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386419859590) (lf 7822194185559232315408) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 16845856923) (lf 9298239976024551850036) (lf 16845856923) (lf 16845856923)) (node (lf 8523604047) (lf 1157560357452955718) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 7305649328194964455450) (lf 3383707) (lf 3383707))) (node (node (lf 10671579279) (lf 8043492070646436053020) (lf 10671579279) (lf 10671579279)) (node (lf 2105505) (lf 9150539936938691559502) (lf 2105505) (lf 2105505)) (node (lf 128108608430249) (lf 9002749773083725561864) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277107) (lf 7748524314949199642662) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261111941) (lf 3178869) (lf 110512261111941) (lf 110512261111941)) (node (lf 1523886) (lf 8043618172535514284062) (lf 1523886) (lf 1523886)) (node (lf 16174948557) (lf 1157562552583929868) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537923154006) (lf 9224263826554996965388) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 927837190414786694) (lf 774711497837576227) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1098981675520925860) (lf 8043618180232095678508) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885015) (lf 1157516374705487908) (lf 16711885015) (lf 16711885015)) (node (lf 1144052310303523002) (lf 9224480000436622770190) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 32437539397643) (lf 7600959357463881646096) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091067) (lf 9298140897932261146678) (lf 16980091067) (lf 16980091067)) (node (lf 1056857) (lf 1157560360539963508) (lf 1056857) (lf 1056857)) (node (lf 3408145) (lf 1107970178647736346) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 7822203199355556839452) (lf 319523) (lf 319523)) (node (lf 113812943986823) (lf 9150666042126304673878) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980517037) (lf 9002902895471056437256) (lf 16980517037) (lf 16980517037)) (node (lf 3473729) (lf 1107994367903711282) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42332338626571) (lf 3195259) (lf 42332338626571) (lf 42332338626571)) (node (lf 1433647) (lf 9150566932148176764958) (lf 1433647) (lf 1433647)) (node (lf 1089990970954121427) (lf 1157552657113350158) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310192311) (lf 945833992576466958) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 114908697059465) (lf 963872580610506787) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577388711) (lf 8855337970971087274030) (lf 16577388711) (lf 16577388711)) (node (lf 14967070931) (lf 1157562554194542628) (lf 14967070931) (lf 14967070931)) (node (lf 8523800671) (lf 1107975676205760532) (lf 8523800671) (lf 8523800671))) (node (node (lf 102815008776339) (lf 7379409281792660979736) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325111) (lf 9371900854828492554298) (lf 12819325111) (lf 12819325111)) (node (lf 1712289) (lf 5682236760618164142088) (lf 1712289) (lf 1712289)) (node (lf 3244315) (lf 7748380198661611896868) (lf 3244315) (lf 3244315))) (node (node (lf 1026919682362613892) (lf 7600896313666168111132) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973286921) (lf 725156514947497992) (lf 5973286921) (lf 5973286921)) (node (lf 7583948847) (lf 7305550241306580729868) (lf 7583948847) (lf 7583948847)) (node (lf 3490121) (lf 9076897071433748742214) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 9798992004) (lf 3473761) (lf 9798992004) (lf 9798992004)) (node (lf 22542605918217) (lf 9371927859933582409756) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712333) (lf 1157559253780561928) (lf 1712333) (lf 1712333)) (node (lf 16577880275) (lf 7748326142271943819276) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552966797) (lf 810727101253836816) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 7600896320263237877800) (lf 11879702673) (lf 11879702673)) (node (lf 134155184308437) (lf 134148203487252) (lf 134155184308437) (lf 134155184308437)) (node (lf 9445854497302812229816) (lf 9224110705267177717774) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429708441) (lf 6346382602065745772560) (lf 14429708441) (lf 14429708441)) (node (lf 16711622809) (lf 7822320306140008218676) (lf 16711622809) (lf 16711622809)) (node (lf 14832853149) (lf 134151224066098) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 1044950569250865172) (lf 3252619) (lf 3252619))) (node (node (lf 990895282853224602) (lf 9372080980121890029592) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564849) (lf 8855401035659521736776) (lf 1564849) (lf 1564849)) (node (lf 1108013067185733798) (lf 6125012661583527231496) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3309863) (lf 9003056033251550101540) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3244399) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289445) (lf 9371729702649489375262) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465169) (lf 891801246301208588) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 9002758782482003574796) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9961593105863934074890) (lf 810733698323603484) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 64324987412517) (lf 9150539916047970631720) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650899) (lf 1157533966220705818) (lf 16577650899) (lf 16577650899)) (node (lf 13946297033705294348346) (lf 9002902898769591320590) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10330573028833030774804) (lf 7822203192758487072784) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094124077) (lf 8043618185729653817398) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 1157552661676752978) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 9076536759274302636058) (lf 3293449) (lf 3293449))) (node (node (lf 14966579343) (lf 9371657643955939688476) (lf 14966579343) (lf 14966579343)) (node (lf 21743894600) (lf 9371909873022863589454) (lf 21743894600) (lf 21743894600)) (node (lf 132506789159081) (lf 7748380183268449107976) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506485) (lf 9224263840848648126502) (lf 3506485) (lf 3506485)))) (node (node (node (lf 110512261243017) (lf 3211639) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686309) (lf 9371783745845017919518) (lf 11879686309) (lf 11879686309)) (node (lf 16174948497) (lf 725164211931660302) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672243) (lf 9224317869750525509644) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 9346855575561) (lf 927836086473162787) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 7379508373079091216430) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368537) (lf 141298250432548) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 891797393312530452) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50029859659787) (lf 9298059812248247402512) (lf 50029859659787) (lf 50029859659787)) (node (lf 12684992669) (lf 9372062982216054931510) (lf 12684992669) (lf 12684992669)) (node (lf 1827033) (lf 1157562559697469558) (lf 1827033) (lf 1827033)) (node (lf 3522833) (lf 9224263834251578359834) (lf 3522833) (lf 3522833))) (node (node (lf 10773132750418941878306) (lf 7379508363183486566428) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 127007486173319) (lf 9150666044325327929434) (lf 127007486173319) (lf 127007486173319)) (node (lf 15369609389) (lf 9076743914961557405704) (lf 15369609389) (lf 15369609389)) (node (lf 3178821) (lf 1108000964973576242) (lf 3178821) (lf 3178821)))) (node (node (node (lf 24740957921293) (lf 3309947) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702671) (lf 9372062969021915398174) (lf 11879702671) (lf 11879702671)) (node (lf 1089990970954113170) (lf 1157560353694859278) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9372063017957968232630) (lf 1125977980355641358) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7674638256168252833928) (lf 1144024264971190307) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 9150512897748741242926) (lf 3825655833) (lf 3825655833)) (node (lf 14698569883) (lf 141298384650278) (lf 14698569883) (lf 14698569883)) (node (lf 1153061709118423230) (lf 945847186716147732) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 837756402579759250) (lf 7379472332187444281368) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292335) (lf 8855419042361449857082) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 7305550239107557474312) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 9224119724561060380708) (lf 3391773) (lf 3391773))) (node (node (lf 1324083581899038754) (lf 9150422815860589019164) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128107668906183) (lf 88519813005320) (lf 128107668906183) (lf 128107668906183)) (node (lf 8523472943) (lf 9076437672385918910476) (lf 8523472943) (lf 8523472943)) (node (lf 3490125) (lf 9076843034835289964626) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 90169349832837) (lf 3162467) (lf 90169349832837) (lf 90169349832837)) (node (lf 57727649128457) (lf 6862945487022662680606) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679501) (lf 1157562552315494408) (lf 1679501) (lf 1679501)) (node (lf 68727597867093) (lf 6125057699778824273932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918828892453732493) (lf 954842291477176336) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686381) (lf 7600959370658021179432) (lf 16174686381) (lf 16174686381)) (node (lf 65427317907539) (lf 135247849332756) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979499) (lf 8560036925811680657422) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 14429708435) (lf 8043483056850111528976) (lf 14429708435) (lf 14429708435)) (node (lf 67623924949019) (lf 8855364995867386429492) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832738461) (lf 141304022384690) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 1099005860212703252) (lf 3318163) (lf 3318163))) (node (node (lf 34636696870927) (lf 6641539521041959993372) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 9298239987019668127816) (lf 1548465) (lf 1548465)) (node (lf 62129453998121) (lf 8559982879317617229832) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522857) (lf 9224471005331995918372) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1188989886728896521) (lf 3342703) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 6789194545579406164104) (lf 8043591150937750011934) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7583965257) (lf 1157552656979132428) (lf 7583965257) (lf 7583965257)) (node (lf 9150688575524852891828) (lf 945832893065084940) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 96217938927759) (lf 927827290380066844) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593222676) (lf 9371909852132142661672) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401625) (lf 1157552657918656538) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 9002956941965119864846) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14563877001) (lf 7822230214356251344912) (lf 14563877001) (lf 14563877001)) (node (lf 4094074909) (lf 9371846809433940754486) (lf 4094074909) (lf 4094074909)) (node (lf 17114587343) (lf 1157560358258262098) (lf 17114587343) (lf 17114587343)) (node (lf 3293453) (lf 7748380193164053757978) (lf 3293453) (lf 3293453))) (node (node (lf 270365) (lf 7822176177757792567324) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 9372062995410194464846) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855486620552901755048) (lf 9224119709167897591816) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 9224317884044176670758) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7379454317793297612932) (lf 3375481) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611185293) (lf 7896134291938117009438) (lf 11611185293) (lf 11611185293)) (node (lf 185823237144659) (lf 1157516373229092878) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672215) (lf 9076897039547911536652) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 44533509398543) (lf 900818886352863267) (lf 44533509398543) (lf 44533509398543)) (node (lf 11437260579666835947558) (lf 9297969756748374245422) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 9150562459341049888920) (lf 1157540563961659428) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980549853) (lf 1107970178647539732) (lf 16980549853) (lf 16980549853))) (node (node (lf 10404368998033204142090) (lf 9371900831738748370960) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341807) (lf 9150485882748046737466) (lf 4228341807) (lf 4228341807)) (node (lf 1810649) (lf 6124949611188743929864) (lf 1810649) (lf 1810649)) (node (lf 3326229) (lf 9224317877447106904090) (lf 3326229) (lf 3326229))) (node (node (lf 99517413531813) (lf 9371756723147742019612) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865442438) (lf 9298276037806919712880) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131956697825452) (lf 9224416946743304585224) (lf 131956697825452) (lf 131956697825452)) (node (lf 3293509) (lf 1126027458379579442) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9887652997286160605194) (lf 3416479) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 855780697969049742) (lf 7822203205952626606120) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7852433491) (lf 90170758299668) (lf 7852433491) (lf 7852433491)) (node (lf 2039929) (lf 7305604285601620901902) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 981897974504865827) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825541145) (lf 9298113871936450363438) (lf 3825541145) (lf 3825541145)) (node (lf 6241869901) (lf 1157540564095877158) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 1125991174495322132) (lf 1056893) (lf 1056893))) (node (node (lf 981886983952621714) (lf 7822230218754297856024) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325167) (lf 9150666026733141884986) (lf 17114325167) (lf 17114325167)) (node (lf 1908965) (lf 9076437670186895654920) (lf 1908965) (lf 1908965)) (node (lf 3359007) (lf 1098968476816916516) (lf 3359007) (lf 3359007))) (node (node (lf 96218610196615) (lf 7822320292945868685340) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044953874766045382) (lf 1157515273314795528) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1648386739964330030) (lf 747674506507747340) (lf 1648386739964330030) (lf 1648386739964330030)) (node (lf 3227987) (lf 9224480037820018114642) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 8043555122140730982430) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989263) (lf 141296639574028) (lf 6375989263) (lf 6375989263)) (node (lf 1675407239156768820) (lf 8560027917512914272268) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 25839664226315) (lf 756688302966595608) (lf 25839664226315) (lf 25839664226315)) (node (lf 11289668611578937106466) (lf 8855337967672552390696) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 135804250415315) (lf 137449758998548) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732002875) (lf 891790796242960398) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 819742003801768070) (lf 7895918111459421437968) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 12685107355) (lf 9150539922645040398388) (lf 12685107355) (lf 12685107355)) (node (lf 6376087583) (lf 1157552660871446598) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 1126034055449444372) (lf 3449251) (lf 3449251))) (node (node (lf 10551960966121102983182) (lf 7526983236581629083676) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1515681) (lf 9371900864724097204300) (lf 1515681) (lf 1515681)) (node (lf 1621361843598065704) (lf 738665109035188232) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506477) (lf 1044926379994791974) (lf 3506477) (lf 3506477)))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550791341) (lf 7527109338470707314718) (lf 12550791341) (lf 12550791341)) (node (lf 14027448521) (lf 1157560353560641548) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 1125976880844259340) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 113811198697607) (lf 1144000075715076124) (lf 113811198697607) (lf 113811198697607)) (node (lf 1098981675520925860) (lf 9372026945722454507560) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973286937) (lf 1157560354500165658) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513306) (lf 9076842997451894620174) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1269787) (lf 8043618164838932889616) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 9371873831031705026614) (lf 8389107741) (lf 8389107741)) (node (lf 778329) (lf 1157559260223012968) (lf 778329) (lf 778329)) (node (lf 3244303) (lf 891797393312727066) (lf 3244303) (lf 3244303))) (node (node (lf 1319069) (lf 9297933718055750565916) (lf 1319069) (lf 1319069)) (node (lf 179226167279687) (lf 9372026969911710318676) (lf 179226167279687) (lf 179226167279687)) (node (lf 1007723) (lf 1098953083654127624) (lf 1007723) (lf 1007723)) (node (lf 3350935) (lf 9224471006431507546150) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812045835) (lf 3473785) (lf 1812045835) (lf 1812045835)) (node (lf 1417357) (lf 9371873817837565493278) (lf 1417357) (lf 1417357)) (node (lf 118211795902611) (lf 1157533965415399438) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204310421719) (lf 738668406630416398) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 82209907429036952849072140) (lf 963870381587218467) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577405111) (lf 9150404811357684154414) (lf 16577405111) (lf 16577405111)) (node (lf 12765696389844770185298) (lf 1157559255659610148) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2089087) (lf 891802890870751252) (lf 2089087) (lf 2089087))) (node (node (lf 87421711769747) (lf 6862891440528599253016) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341879) (lf 9371873833230728282170) (lf 8523341879) (lf 8523341879)) (node (lf 1777873) (lf 9002641686692668473352) (lf 1777873) (lf 1777873)) (node (lf 3473689) (lf 9224470999834437779482) (lf 3473689) (lf 3473689))) (node (node (lf 125906229502117) (lf 8855256896282189807644) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528713) (lf 88519813898248) (lf 4899528713) (lf 4899528713)) (node (lf 7584178255) (lf 5682236762817187397644) (lf 7584178255) (lf 7584178255)) (node (lf 3227975) (lf 8560235114981610897478) (lf 3227975) (lf 3227975)))) (node (node (node (lf 86321394720901) (lf 3539325) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288703017) (lf 9371729708147047514152) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632852) (lf 10804936724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445145505848) (lf 9224065669270903930894) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243022086335823893) (lf 1117010363385823267) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416639145) (lf 9150666020136072118318) (lf 12416639145) (lf 12416639145)) (node (lf 8389369941) (lf 1157560355305472038) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 134148203626516) (lf 2105597) (lf 2105597))) (node (node (lf 51129237069845) (lf 8043618169236979400728) (lf 51129237069845) (lf 51129237069845)) (node (lf 516145) (lf 9372080998813587701818) (lf 516145) (lf 516145)) (node (lf 1876133) (lf 747672307484491784) (lf 1876133) (lf 1876133)) (node (lf 3195173) (lf 8560181053094384680996) (lf 3195173) (lf 3195173))) (node (node (lf 127005875364007) (lf 8043708243428550230044) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443769480) (lf 141296371384328) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577380161131920359472) (lf 1044912086343385100) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3391829))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 1035927981128999046) (lf 8855419025868775440412) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1786062) (lf 1044923633363648520) (lf 1786062) (lf 1786062)) (node (lf 16846332147) (lf 6125012663782550487052) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049477) (lf 684626310546522128) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703057) (lf 9150404808059149271080) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269854716114) (lf 141301337702420) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775456473) (lf 8560027918612425900046) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282175635) (lf 7379382255796850196496) (lf 12282175635) (lf 12282175635)) (node (lf 16711622837) (lf 9371765743541136310324) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 141301337702450) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 1098987168514752532) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280076) (lf 9371846792941266337816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 9371873840927309676616) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577781959) (lf 1098953083653881864) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 9002956954059747770404) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3342697) (lf 1630343) (lf 1630343)) (node (lf 128105521160359) (lf 7822203200455068467230) (lf 128105521160359) (lf 128105521160359)) (node (lf 14966972559) (lf 1157516373094875148) (lf 14966972559) (lf 14966972559)) (node (lf 139104933028053) (lf 7305658327697637818380) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 25840603750411) (lf 1116976278524944408) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579237) (lf 9298086847040151207976) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068499) (lf 88521021210650) (lf 135804653068499) (lf 135804653068499)) (node (lf 67627146502203) (lf 1125977980355887118) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 963870386419810438) (lf 6715398548333900709904) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 1126004373065261210) (lf 9372026952319524274228) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523603999) (lf 1126008769299300422) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 7748371185964799000602) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 8855148809891132719132) (lf 12819095707) (lf 12819095707)) (node (lf 9445588753034933305504) (lf 8855401038958056620110) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 128108474212521) (lf 9076536749378697986056) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309875) (lf 8560181054193896308774) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92919001391241) (lf 3277173) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 8855274911780210950174) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 78067540328462) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537923153974) (lf 8560235083095773691916) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 927837191354318991) (lf 837761893560287267) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1499191) (lf 7822320301741961707564) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 90163309215777) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 738675003700232212) (lf 2072701) (lf 2072701))) (node (node (lf 50029725442059) (lf 7822320286348798918672) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685058221) (lf 9150666024534118629430) (lf 12685058221) (lf 12685058221)) (node (lf 1056849) (lf 1126034058066739316) (lf 1056849) (lf 1056849)) (node (lf 3440913) (lf 1125984577425653786) (lf 3440913) (lf 3440913))) (node (node (lf 417827) (lf 8043564128240474112028) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 9372026971011221946454) (lf 127008023060679) (lf 127008023060679)) (node (lf 16174915757) (lf 9224263824355973709832) (lf 16174915757) (lf 16174915757)) (node (lf 3506497) (lf 1126008766681628722) (lf 3506497) (lf 3506497)))) (node (node (node (lf 24740957888523) (lf 3219847) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288719399) (lf 9298140884738121613342) (lf 3288719399) (lf 3288719399)) (node (lf 981902380739747986) (lf 1098966829294845966) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 135805189939383) (lf 1044913185855012878) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6493974569610265067656) (lf 1144016568389681187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1107989974287311014) (lf 9150485876150976970798) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16846151899) (lf 91262820859937) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634616894) (lf 1125990074983677972) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120407194820755) (lf 8043492068447412797464) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 8043744288718243676218) (lf 12819325103) (lf 12819325103)) (node (lf 9445732885817342951584) (lf 6051171642093026263048) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277083) (lf 8560036937906308562980) (lf 3277083) (lf 3277083))) (node (node (lf 1026919682631049348) (lf 7822257242551085383708) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047028745) (lf 1157502079175065608) (lf 7047028745) (lf 7047028745)) (node (lf 8523702351) (lf 7748272099076415275020) (lf 8523702351) (lf 8523702351)) (node (lf 3539273) (lf 9224471024023693590598) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 9372026939125384740892) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432077) (lf 1107974028146950152) (lf 14027432077) (lf 14027432077)) (node (lf 16846315731) (lf 8559982881516640485388) (lf 16846315731) (lf 16846315731))) (node (node (lf 774704907479523460) (lf 900799095143424016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174686383) (lf 8043618178033072422952) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 134151224066068) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 747675606824828942) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14429659271) (lf 6862891436130552741904) (lf 14429659271) (lf 14429659271)) (node (lf 1531963) (lf 7822338320538517733428) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 141303619682354) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 1098993765584617492) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939724) (lf 6198817663272125448220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564833) (lf 9150548940839411433544) (lf 1564833) (lf 1564833)) (node (lf 1908841) (lf 693629112761401352) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 9076843009546522525732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3260783) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 6862999530218191224862) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448841) (lf 945844441829752844) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618513108) (lf 9076545758776975998988) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9961593105864873598986) (lf 819740897712562204) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 64324987412501) (lf 9298113868637915480104) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650887) (lf 945844442769276954) (lf 16577650887) (lf 16577650887)) (node (lf 13946306040904549089338) (lf 9076689875064563744782) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10330573028833030774792) (lf 8855220860888101011472) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124061) (lf 9297996782744185028662) (lf 4094124061) (lf 4094124061)) (node (lf 14967070879) (lf 1098993768604794962) (lf 14967070879) (lf 14967070879)) (node (lf 3326217) (lf 9224110711864247484442) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843104910) (lf 6641584557038233780252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 21743960136) (lf 9150666037728258162766) (lf 21743960136) (lf 21743960136)) (node (lf 136904835670185) (lf 8560036922513145774088) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359031) (lf 8560235097389424853030) (lf 3359031) (lf 3359031)))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686285) (lf 7600959365160463040542) (lf 11879686285) (lf 11879686285)) (node (lf 1728595) (lf 738678859104550926) (lf 1728595) (lf 1728595)) (node (lf 136905775538391) (lf 9003056020057410568204) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 26939175854093) (lf 1135001672419213347) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638307680295) (lf 7600869301964008489006) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 891802896977936420) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227422780) (lf 945840589646282772) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50031738740763) (lf 7896134284241535614992) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 9372080996614564446262) (lf 16980091053) (lf 16980091053)) (node (lf 1827025) (lf 630578715964833800) (lf 1827025) (lf 1827025)) (node (lf 3178773) (lf 8560235090792355086362) (lf 3178773) (lf 3178773))) (node (node (lf 1315075283132653602) (lf 7822230220953321111580) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 963883583378350214) (lf 9298239996915272777818) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16980222125) (lf 9224317867551502254088) (lf 16980222125) (lf 16980222125)) (node (lf 3195205) (lf 1126015363751493682) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42333143965709) (lf 3342715) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226791) (lf 9372080983420424912926) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1125988427059118094) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 6051225688587089690638) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269907) (lf 927853678659469347) (lf 1269907) (lf 1269907)) (node (lf 8120639543) (lf 9298086850338686091310) (lf 8120639543) (lf 8120639543)) (node (lf 16846119067) (lf 891803996489564198) (lf 16846119067) (lf 16846119067)) (node (lf 1153061708849987774) (lf 1044926379994693652) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 981871590655615122) (lf 7379481339386699038744) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292319) (lf 9150566947541339553850) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 7748272096877392019464) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 891802890870865956) (lf 3440925) (lf 3440925))) (node (node (lf 1324087979945549858) (lf 9297996768450533867548) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 119310502125705) (lf 141296371138568) (lf 119310502125705) (lf 119310502125705)) (node (lf 1648386740367212622) (lf 9224011624975863758860) (lf 1648386740367212622) (lf 1648386740367212622)) (node (lf 3539277) (lf 9224416987425234813010) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678582280) (lf 7379454321087469649950) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027432077) (lf 725157614727577612) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867061) (lf 738667308058443788) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918828892453707908) (lf 1116971880478433296) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686377) (lf 7822320299542938452008) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003847) (lf 135250735710228) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979483) (lf 9002758783581515202574) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14429905043) (lf 6862900443329807499280) (lf 14429905043) (lf 14429905043)) (node (lf 11584834534455804051482) (lf 9150512901047276126260) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16980353181) (lf 945864784204152902) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 1108013059601661972) (lf 3326211) (lf 3326211))) (node (node (lf 52228882915343) (lf 6715326497336932417564) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 9372026963314640552008) (lf 1548449) (lf 1548449)) (node (lf 66527500509225) (lf 9002704737087451774984) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391789) (lf 9224480012531250675748) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1188989886728962057) (lf 3375473) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8560118009301034123428) (lf 6863008537417445982238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416017) (lf 1098966829160628236) (lf 5436416017) (lf 5436416017)) (node (lf 9298262528114529304756) (lf 1044912086343630860) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113810124972175) (lf 963856087935901724) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025317) (lf 8855419032465845207080) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901717) (lf 1098966830100152346) (lf 8120901717) (lf 8120901717)) (node (lf 140204578857179) (lf 9076743918260092289038) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 14564139161) (lf 9371756716550672252944) (lf 14564139161) (lf 14564139161)) (node (lf 8389107765) (lf 7896134305132256542774) (lf 8389107765) (lf 8389107765)) (node (lf 14966972575) (lf 1126015366369067090) (lf 14966972575) (lf 14966972575)) (node (lf 3326221) (lf 9002758790178584969242) (lf 3326221) (lf 3326221))) (node (node (lf 270361) (lf 8043537106642709839900) (lf 270361) (lf 270361)) (node (lf 1468220762757857351) (lf 9372081009808703979598) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9150634525732254580904) (lf 891787497708077064) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391803) (lf 9003056034351061729318) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7379454317793767399558) (lf 3408249) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417381) (lf 8043708244528061857822) (lf 1417381) (lf 1417381)) (node (lf 185823505580115) (lf 88520215904270) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672183) (lf 9224470992137856385036) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 26939175837705) (lf 927840484519739427) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512784544570728486) (lf 9371756733043346669614) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1794139) (lf 1044925284308811812) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 1125984577425457172) (lf 16980549821) (lf 16980549821))) (node (node (lf 10404369013426501156891) (lf 9372026932528314974224) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 8043699252721969889338) (lf 4228341791) (lf 4228341791)) (node (lf 1810641) (lf 630578717978099720) (lf 1810641) (lf 1810641)) (node (lf 3375385) (lf 9003056027753991962650) (lf 3375385) (lf 3375385))) (node (node (lf 95119098552453) (lf 6863008536317934354460) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 9372063014101892137072) (lf 1646665) (lf 1646665)) (node (lf 138554572898476) (lf 9224470989938833129480) (lf 138554572898476) (lf 138554572898476)) (node (lf 3342661) (lf 1108019656671526962) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9887797112474236461066) (lf 3441021) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1450033) (lf 7895990182247599030312) (lf 1450033) (lf 1450033)) (node (lf 5704933397) (lf 141298250317844) (lf 5704933397) (lf 5704933397)) (node (lf 66528440393833) (lf 7748326143371455447054) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 1080977167783411747) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639529) (lf 8855401021365870575662) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 1157552658723962918) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 108856349179924) (lf 1056889) (lf 1056889))) (node (node (lf 1286173) (lf 7379517368183718068248) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 9298239979323086733370) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 9224011622776840503304) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 1107975676205875236) (lf 3408159) (lf 3408159))) (node (node (lf 127005338443943) (lf 8043681221830785957916) (lf 127005338443943) (lf 127005338443943)) (node (lf 972891882211819656) (lf 747686057956655112) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1974385) (lf 76969169551372) (lf 1974385) (lf 1974385)) (node (lf 3277139) (lf 9076897090125446414440) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1171591) (lf 3342691) (lf 1171591) (lf 1171591)) (node (lf 128104447402149) (lf 6715398556030482104350) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448519) (lf 725164211797442572) (lf 14027448519) (lf 14027448519)) (node (lf 1675405039931916340) (lf 9002749775282748817420) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 43431850270731) (lf 774702701744513048) (lf 43431850270731) (lf 43431850270731)) (node (lf 1378131176279400482) (lf 9371846801737359360040) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14564384979) (lf 141304022384660) (lf 14564384979) (lf 14564384979)) (node (lf 68727731871803) (lf 945833992576712718) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963857191877623942) (lf 8043492064049366286352) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 16845873339) (lf 9371900851529957670964) (lf 16845873339) (lf 16845873339)) (node (lf 6376054863) (lf 1098987171535028294) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 1126035154961088532) (lf 3482023) (lf 3482023))) (node (node (lf 10551960982613844549658) (lf 7600770212876601507868) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105529) (lf 9372026965513663807564) (lf 2105529) (lf 2105529)) (node (lf 136905372803303) (lf 7305649318299359805448) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522861) (lf 1098969576328544294) (lf 3522861) (lf 3522861)))) (node (node (node (lf 110510650499205) (lf 3482023) (lf 110510650499205) (lf 110510650499205)) (node (lf 12483674284) (lf 7600896314765679738910) (lf 12483674284) (lf 12483674284)) (node (lf 16174948559) (lf 1125976880844120076) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 7748524300655548481548) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 113811198828687) (lf 927828389891694622) (lf 113811198828687) (lf 113811198828687)) (node (lf 134153036562613) (lf 9372062974519473537064) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 1125988427864424474) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663513274) (lf 9224416950041839468558) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 17044376608779) (lf 9297996761853464100880) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107381) (lf 9371900852629469298742) (lf 12685107381) (lf 12685107381)) (node (lf 761945) (lf 1157560359734657128) (lf 761945) (lf 761945)) (node (lf 3260687) (lf 945840589646479386) (lf 3260687) (lf 3260687))) (node (node (lf 1319065) (lf 6862972507520915324956) (lf 1319065) (lf 1319065)) (node (lf 179226167328839) (lf 9372081013107238862932) (lf 179226167328839) (lf 179226167328839)) (node (lf 16980517093) (lf 1107960283043086344) (lf 16980517093) (lf 16980517093)) (node (lf 3375425) (lf 945864778902454322) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1812062219) (lf 3506553) (lf 1812062219) (lf 1812062219)) (node (lf 11879686309) (lf 8043735266125826129950) (lf 11879686309) (lf 11879686309)) (node (lf 133605361361107) (lf 945844441963970574) (lf 133605361361107) (lf 133605361361107)) (node (lf 135805995245751) (lf 747675606019375118) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 82209907429036952849072136) (lf 1080963973643681827) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819292327) (lf 9371765740242601426990) (lf 12819292327) (lf 12819292327)) (node (lf 14832853203) (lf 1107975679092113444) (lf 14832853203) (lf 14832853203)) (node (lf 8523833463) (lf 945846087204503572) (lf 8523833463) (lf 8523833463))) (node (node (lf 102814874558611) (lf 7379400274593406222360) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243487) (lf 8043735281518988918842) (lf 4228243487) (lf 4228243487)) (node (lf 2105561) (lf 9076428662987640897544) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 9224480007033692536858) (lf 3490073) (lf 3490073))) (node (node (lf 810742502202318980) (lf 9371765730346996776988) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259986953) (lf 88520082333708) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584178223) (lf 6051171644292049518604) (lf 7584178223) (lf 7584178223)) (node (lf 3260743) (lf 9002956972751445442630) (lf 3260743) (lf 3260743)))) (node (node (node (lf 95117487743109) (lf 3359103) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 7379508369780556333096) (lf 3288702993) (lf 3288702993)) (node (lf 134704738771155) (lf 17247387668) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955257345633878072) (lf 6125057700878335901710) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1243039678521868309) (lf 1144031961552699427) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416639129) (lf 9298276001523035996206) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 1157562554328760358) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 135247849472020) (lf 2105593) (lf 2105593))) (node (node (lf 33537051025421) (lf 7527172385566955733016) (lf 33537051025421) (lf 33537051025421)) (node (lf 499769) (lf 9371864833728054919240) (lf 499769) (lf 499769)) (node (lf 16443547813) (lf 74770146295816) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 9002902910864219226148) (lf 3260709) (lf 3260709))) (node (node (lf 127005338427527) (lf 9371873816738053865500) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044953874766045320) (lf 891801246032773128) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16175145169) (lf 1098955282677137420) (lf 16175145169) (lf 16175145169)) (lf 3539285))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 9150566931048665137180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 1157552656710696968) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 693631311784656908) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479093893) (lf 702640709056036880) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 9371765736944066543656) (lf 11879702701) (lf 11879702701)) (node (lf 134154915848402) (lf 127554154201108) (lf 134154915848402) (lf 134154915848402)) (node (lf 136905641238745) (lf 9002749776382260445198) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429659283) (lf 7822104113566684741648) (lf 14429659283) (lf 14429659283)) (node (lf 12416524441) (lf 7822257255745224917044) (lf 12416524441) (lf 12416524441)) (node (lf 14832853197) (lf 127554154201138) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 1107994367903711252) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736230924) (lf 9371873814539030609944) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564861) (lf 8855392028460266979400) (lf 1564861) (lf 1564861)) (node (lf 16577781927) (lf 1107960283042840584) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 9076743930354720194596) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 8043564129339985739806) (lf 128104447402121) (lf 128104447402121)) (node (lf 122609439662223) (lf 88520081686540) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028021) (lf 7748380185467472363532) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43433863536651) (lf 1143997876691820568) (lf 43433863536651) (lf 43433863536651)) (node (lf 33538661834789) (lf 9371873823335123632168) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 141297579343898) (lf 135804116164807) (lf 135804116164807)) (node (lf 13946306041455445885018) (lf 7748524301755060109326) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1253401) (lf 7379481334988652527632) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 9372062981116543303732) (lf 1548349) (lf 1548349)) (node (lf 14967070935) (lf 1157562556476244038) (lf 14967070935) (lf 14967070935)) (node (lf 3211529) (lf 8560027925209495666714) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 9150296715071022415900) (lf 14966579355) (lf 14966579355)) (node (lf 178126521466952) (lf 9150548944137946316878) (lf 178126521466952) (lf 178126521466952)) (node (lf 136905372803273) (lf 9224110701968642834440) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326259) (lf 9002902911963730853926) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110511187435657) (lf 3309941) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351112876781576228) (lf 9150422816960100646942) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 16174948553) (lf 88520215658510) (lf 16174948553) (lf 16174948553)) (node (lf 1684412239320891446) (lf 9002956940865608237068) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 927837191354310790) (lf 927833887449874467) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 31339772796967) (lf 9372026947921477763116) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 90170758414372) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619420) (lf 747682203089190932) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 50031738724379) (lf 8043681215233716191248) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 9372026953419035902006) (lf 12685058205) (lf 12685058205)) (node (lf 106390194915959185433296928) (lf 1157562559563251828) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457297) (lf 7748524308352129875994) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 9371729701549977747484) (lf 1351717) (lf 1351717)) (node (lf 127007083520135) (lf 9298276023513268551766) (lf 127007083520135) (lf 127007083520135)) (node (lf 16980418765) (lf 8560235080896750436360) (lf 16980418765) (lf 16980418765)) (node (lf 3522881) (lf 1044950569250865202) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42333143932939) (lf 3244411) (lf 42333143932939) (lf 42333143932939)) (node (lf 3154436111) (lf 9371927861033094037534) (lf 3154436111) (lf 3154436111)) (node (lf 1089988771796639890) (lf 1157559254183215118) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9372063017957968363734) (lf 1098956382188765198) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7674638256168252850316) (lf 954873077803057187) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515577) (lf 7896134300734210031662) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 91270270042150) (lf 14967070875) (lf 14967070875)) (node (lf 1153061709118619838) (lf 91262820859924) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 120409073901723) (lf 6641584554839210524696) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 9298122885732774887482) (lf 12819325087) (lf 12819325087)) (node (lf 876579) (lf 6124958618387998687240) (lf 876579) (lf 876579)) (node (lf 3293467) (lf 9002758795676143108132) (lf 3293467) (lf 3293467))) (node (node (lf 1368103) (lf 8043618171436002656284) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 725157614459142152) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523702319) (lf 8559928838321111941132) (lf 8523702319) (lf 8523702319)) (node (lf 3391821) (lf 9224480031222948347974) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 9372062967922403770396) (lf 57727112241161) (lf 57727112241161)) (node (lf 1810637) (lf 1157560353292206088) (lf 1810637) (lf 1810637)) (node (lf 1126035163149394130) (lf 9002704739286475030540) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 918820095555379332) (lf 918813493921341456) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686313) (lf 8855274917277769089064) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587207) (lf 134149076582420) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854496202495295672) (lf 7305658328797149446158) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14429905049) (lf 7379400270195359711248) (lf 14429905049) (lf 14429905049)) (node (lf 33539064487963) (lf 9371864822732938641460) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832803997) (lf 141303753916466) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 1108000964973576212) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853224588) (lf 6346391615862070296604) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105535) (lf 9371909869724328706120) (lf 2105535) (lf 2105535)) (node (lf 66528037642313) (lf 7305604282303086018568) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424553) (lf 9224416962136467374116) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 7379508364282998194206) (lf 128105521160357) (lf 128105521160357)) (node (lf 7583965261) (lf 1157540562351046668) (lf 7583965261) (lf 7583965261)) (node (lf 9298276040563618513076) (lf 9224119711366920847372) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 96216999387271) (lf 900805692213190684) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538661720085) (lf 8855401018067335692328) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 1157540563290570778) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140467) (lf 9224263827654508593166) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 84628054252200188107194376) (lf 9371729694952907980816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 8855337975369133785142) (lf 8389107771) (lf 8389107771)) (node (lf 14967038159) (lf 1157559258746617938) (lf 14967038159) (lf 14967038159)) (node (lf 3178765) (lf 747682203894595610) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 6862945485923151052828) (lf 1318945) (lf 1318945)) (node (lf 21743960140) (lf 9298239990318203011150) (lf 21743960140) (lf 21743960140)) (node (lf 9150666052579048063176) (lf 9002758780282980319240) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424567) (lf 9002956955159259398182) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7379382255801213173892) (lf 3277175) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450157) (lf 8043681222930297585694) (lf 1450157) (lf 1450157)) (node (lf 50033618231379) (lf 1157515273717448718) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538359) (lf 9076842996352382992396) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 44531361898509) (lf 1144008871808172067) (lf 44531361898509) (lf 44531361898509)) (node (lf 65425170161715) (lf 7822230230848925761582) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564270233) (lf 1157533966891794468) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498824769596) (lf 1044919782924828692) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 50031738707979) (lf 9150512881256066826256) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091037) (lf 8043681238323460374586) (lf 16980091037) (lf 16980091037)) (node (lf 2105567) (lf 5682227753418909384712) (lf 2105567) (lf 2105567)) (node (lf 3277077) (lf 9002956948562189631514) (lf 3277077) (lf 3277077))) (node (node (lf 1315079681179164706) (lf 8043591149838238384156) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1035941177416278150) (lf 9372026973210245202010) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 138554573095116) (lf 9003056017858387312648) (lf 138554573095116) (lf 138554573095116)) (node (lf 3227973) (lf 1099005860212703282) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42334217707533) (lf 3375485) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745419407) (lf 7379481348182792060968) (lf 11745419407) (lf 11745419407)) (node (lf 5973385299) (lf 1157562552718147598) (lf 5973385299) (lf 5973385299)) (node (lf 9372063017957162926262) (lf 6125012664882062114830) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1728659) (lf 1144026463994478627) (lf 1728659) (lf 1728659)) (node (lf 3825639449) (lf 9371873826633658515502) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 1157533967026012198) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 1098969576328445972) (lf 2105473) (lf 2105473))) (node (node (lf 981886983952629915) (lf 7822203197156533583896) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325175) (lf 9298140900131284402234) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 8559928836122088685576) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 945846087204618276) (lf 3473693) (lf 3473693))) (node (node (lf 1324087980348203042) (lf 9371783744745506291740) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 128106595147913) (lf 725164211529007112) (lf 128106595147913) (lf 128106595147913)) (node (lf 1648386740367212590) (lf 693631310173995020) (lf 1648386740367212590) (lf 1648386740367212590)) (node (lf 3162451) (lf 9076897078030818508882) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1122439) (lf 3228003) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 8043537107742221467678) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695823) (lf 76968028700684) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 7305649320498383061004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171471) (lf 1134986279256350736) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 7896107275837910876200) (lf 16174686353) (lf 16174686353)) (node (lf 12618104422856315822162) (lf 135248588226580) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827377979451) (lf 9076545759876487626766) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14429905055) (lf 7379409277394614468624) (lf 14429905055) (lf 14429905055)) (node (lf 11585104751533025091634) (lf 8043735278220454035508) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376087639) (lf 1157540566243360838) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 1126027458379579412) (lf 3350935) (lf 3350935))) (node (node (lf 52231030431771) (lf 6862900449926877265948) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 9372062992111659581512) (lf 2105533) (lf 2105533)) (node (lf 1621361844068098088) (lf 9224065665972369047560) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440941) (lf 891803990382493734) (lf 3440941) (lf 3440941)))) (node (node (node (lf 110512261111943) (lf 3408241) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034123400) (lf 8043600158137004769310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7583965201) (lf 1157559254048997388) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040562678857908) (lf 1098955282677383180) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 113811198713999) (lf 1116978477548199964) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859460773) (lf 9150666016837537234984) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385241) (lf 1157559254988521498) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 9224317870850037137422) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119309428007049) (lf 7379517363785671557136) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 8855364996966898057270) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 1157562557281550418) (lf 17114587295) (lf 17114587295)) (node (lf 3162383) (lf 9076545766473557393434) (lf 3162383) (lf 3162383))) (node (node (lf 270353) (lf 6862963500321660567580) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 9150666041026793046100) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9150666052579047833768) (lf 945830694041829384) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440955) (lf 9224416963235979001894) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7379454317793767399556) (lf 3424633) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12684992653) (lf 8855364983772758523934) (lf 12684992653) (lf 12684992653)) (node (lf 185823505596499) (lf 141296774037518) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775440055) (lf 9224479999337111142412) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 44531361882121) (lf 900819985864507427) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639143) (lf 7600878309163263246382) (lf 12416639143) (lf 12416639143)) (node (lf 67626341195803) (lf 1157552658589745188) (lf 67626341195803) (lf 67626341195803)) (node (lf 16980353213) (lf 747687700647411732) (lf 16980353213) (lf 16980353213))) (node (node (lf 10404369013426366930954) (lf 9372080975723843518480) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341883) (lf 7896134307331279798330) (lf 8523341883) (lf 8523341883)) (node (lf 2105565) (lf 7305541231908302716936) (lf 2105565) (lf 2105565)) (node (lf 3408153) (lf 9224416956638909235226) (lf 3408153) (lf 3408153))) (node (node (lf 125905692598437) (lf 7896026204447548293148) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 9372081028500401651824) (lf 5973286983) (lf 5973286983)) (node (lf 138553767592108) (lf 9224479997138087886856) (lf 138553767592108) (lf 138553767592108)) (node (lf 3162439) (lf 1126034055449444402) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9887797121270329483274) (lf 3473789) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288719377) (lf 8855220874082240544808) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158293) (lf 91270269943828) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393817) (lf 8559982882616152113166) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 46732801155093) (lf 1117005965339246627) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 9150548926545760272430) (lf 8120639513) (lf 8120639513)) (node (lf 6241869853) (lf 1098969579348983846) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 115454224252948) (lf 1056881) (lf 1056881))) (node (node (lf 15944730714125) (lf 9371765728147973521432) (lf 15944730714125) (lf 15944730714125)) (node (lf 516157) (lf 9372026955618059157562) (lf 516157) (lf 516157)) (node (lf 15638241445) (lf 693629111150739464) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 1125990074983792676) (lf 3490079) (lf 3490079))) (node (node (lf 127005875314855) (lf 9371846795140289593372) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044949476249747592) (lf 1157516372826439688) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7584161873) (lf 891789696731086860) (lf 7584161873) (lf 7584161873)) (node (lf 3293523) (lf 9224480049914646020200) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824393) (lf 6862972508620426952734) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448463) (lf 738678858970333196) (lf 14027448463) (lf 14027448463)) (node (lf 1675407238955171892) (lf 9076536751577721241612) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 25840603766799) (lf 837753097467224088) (lf 25840603766799) (lf 25840603766799)) (node (lf 1378133375302656034) (lf 7896134297435675148328) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 135804250415303) (lf 738678859909857306) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243630683) (lf 1044913185855258638) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 963870386419859602) (lf 7822176171160722800656) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 12819325083) (lf 9298122882434240004148) (lf 12819325083) (lf 12819325083)) (node (lf 8523604055) (lf 1157559257941311558) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 6125057707475405668378) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798350) (lf 7822131141761518780444) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 9372062994310682837068) (lf 1450145) (lf 1450145)) (node (lf 132506789404841) (lf 7748371176069194350600) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162419) (lf 1107976775717503014) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92919001325701) (lf 3506545) (lf 92919001325701) (lf 92919001325701)) (node (lf 1425580) (lf 7822257243650597011486) (lf 1425580) (lf 1425580)) (node (lf 14027448465) (lf 1125988426924900364) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 9002902897670079692812) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 783713206245908614) (lf 963857187447529502) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134152768102564) (lf 9372080988917983051816) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384981) (lf 1157562553523453978) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 9076897040647423164430) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 32437673631771) (lf 9371783738148436525072) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 8855401025763917086774) (lf 12685107373) (lf 12685107373)) (node (lf 761937) (lf 1157562558757945448) (lf 761937) (lf 761937)) (node (lf 3293455) (lf 1044919782925025306) (lf 3293455) (lf 3293455))) (node (node (lf 1319057) (lf 7379481341585722294300) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 9298140915524447191126) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175112397) (lf 1125974681821003784) (lf 16175112397) (lf 16175112397)) (node (lf 3408193) (lf 1044943972181000242) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 12684992677) (lf 8043744273325080887326) (lf 12684992677) (lf 12684992677)) (node (lf 133605361377491) (lf 1157540562485264398) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310323415) (lf 78068681179150) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 82209907429036952849055752) (lf 1116992771199516707) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802505322663) (lf 8043618181331607306286) (lf 135802505322663) (lf 135802505322663)) (node (lf 16846135515) (lf 1157560355171254308) (lf 16846135515) (lf 16846135515)) (node (lf 8523833439) (lf 1044925280483049492) (lf 8523833439) (lf 8523833439))) (node (node (lf 120407060603027) (lf 8043483061248158040088) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341871) (lf 9150539925943575281722) (lf 8523341871) (lf 8523341871)) (node (lf 1777825) (lf 9224002615577585745928) (lf 1777825) (lf 1777825)) (node (lf 3522841) (lf 747687701452734500) (lf 3522841) (lf 3522841))) (node (node (lf 1026919682631073957) (lf 7379535384781250838556) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7047094345) (lf 134151224172660) (lf 7047094345) (lf 7047094345)) (node (lf 8523751503) (lf 6124958620587021942796) (lf 8523751503) (lf 8523751503)) (node (lf 3293511) (lf 9076743949046417866822) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703085) (lf 7822230227550390878248) (lf 7583703085) (lf 7583703085)) (node (lf 134705007206611) (lf 108862456250388) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554793) (lf 738668407570071566) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243039680132481045) (lf 1117024657037197347) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622839) (lf 9372062977818008420398) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 108862456250418) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 137447141163028) (lf 2105585) (lf 2105585))) (node (node (lf 51129237069837) (lf 7600959361861928157208) (lf 51129237069837) (lf 51129237069837)) (node (lf 499761) (lf 8855365006862502707272) (lf 499761) (lf 499761)) (node (lf 16577798375) (lf 891787497707831304) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 9076689887159191650340) (lf 3309861) (lf 3309861))) (node (node (lf 819750800968704134) (lf 8043735265026314502172) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14698537165) (lf 1157533965012746248) (lf 14698537165) (lf 14698537165)) (node (lf 16175145137) (lf 1107962482066096140) (lf 16175145137) (lf 16175145137)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p43263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac2b786fb0dfa18b42ae855709051d3602d817702ae04043b0871390c21d3214dc4e909aa1bf437d86f9169215ac2b786bd061a2bf459d8d2f0c5e0a6c16282d11a6616142bf866b1a2e34ac2468c0316c21e2c38987df20fd424e02d817702ad300e1ce839704c608fc12a82b896c3070c0f58209041a083c6698c03001e2cde12a81e0853715ac2b786fb0dfa18bc151862d195e079c0e186ff0aba153c1ce838f05361e7c3d087030e0e1d343e587850fb2212c84b82e51a66424c5b0848d095e34ac324864707920f1459b81e90b2216545974b378bd6178459b50978ad615bc37d86fd0c5e0a8c316846d038615fc69581ef03da098c106823f19a6094c61790571909424e8358c5f08da079c1ce838f05ca2d842c58021084610041e69079880e0f541d34b3b8ade15ac0e186fd0df60e741cb909308ae1154246846d0c5a425415087a10f461c1c3878785103241ac6338b3b0afe34ec0f682092062083c605800f057a078a59dc1e703861bfc37c839d071e0b946a184951a3e108c83c863b168e2cec2ed8568a0d7070c83550958dfa1be416282d10cd6350a849c56f0ad6070c37e86fb0df21fc43fb87070e261f643d282a1053e0b1416882a30c5e350c2c2857f0cd6347c69d9091891a41fa847c48d08ad4236168908b892a41ba844c0170015405630a8613053e2dd683684549647200c3fb4afd861a2dd42b584d50dfe1bf437d86f915fa1e8c3d2870f0e2620643fb8455202a2c8c8448bd50bb641f45d950899646184437d86f9073a0e5c30b861317730af45944b238c221bfc37d839d072e17642f28bb90c2e184c15e8b2297731bfc37e86fb20fa2eb257ec30d09aa070c37f86fd0df61be414f8bb92112422c5e98bd90bc241a457e508b8c2e421a842d0850ad1422630c90878ad21154842c819210720bc3fa4bb98dfe1bf437d86f91772420c2ee908520d22bfa842c6110df61be42ae85570c2e18542428bbca1071bfc37e86fb0df22f5430a8bd69773184437f86fb0aba155c2ec85e72106185c30a84851771420e37f86fd0df62bec834c23b0ba12dd62b7856b03861bfc37e86fb0df22dd42c2857f1a2e34ac83482c50cd6123483f87d90e0e1e848208cd3210309542e8507f87b20eea834c1c30dfe1bec15087a10e0e1e142e8825503da08346694b7583ce070c37f86fd073a0e3c1728d3305a20a843d087a30e0e1c3c3c287d9109620645b08d2b0cea19145ba8b4496c315ac0e186ff0dfa1be42c08d1703da07bc10485b907aa0ee42f185eb168d2d2627481e703861bfc37e86fb0df20e741c790690ada181430486b905ca2d246998d2f05a22d8468b907f20f219d469585af0b620f5410481ed0f0a1e2c38387130f421f7c14e83bb0c2a18ec5a6507f8dfe1bec83ec3ff0b9d2d860f3838f07422d84211907b84e6090a5b0cd3305a2079c1c7839d05ca070c37f86fd16c20f5483c86751a5616c410481ed0f061e1443087070f961e841d68617053941e637f86fd0df22d2c5a285df16712d8601283ce9693079c1c7839d05ca15b426a86ff0df62d845a485cf080e0ffc83c8d430dfe1be42ae854f095e347c24a8b3f1682177c59a507983ce0e841c7907908ae1fbc38182430f9609cc1d5802107aa0f3a83cc48d20ef00941e94b4996c2079c1c7839d05ca2d2283ac473075d2d260e184d516921c3c3c4824304c607ba5a4c6fd0df61e8c3fa829d16921152839c5690f0a219440a4b6189aa070c1688d4316c20a6412090730e1e1fd42398454a0e709143be825503a2337a5b0c2d11a8613540e186ff0dfa1be423984550fea1fdc387871310321e9414f8b6116f22dcc5bac5d90ad12d8637f86fb0df218542b48b7b0bb22dd25afc6fd0df62d7c30a8b60a0e31fdc22a506989d213540e186fd0df61be435e830d0ae241a416282d10cd234cc83384550af215ec3fb8d4319be1c4c3d29040a0df115c150906d8fee200c3d2506983861bf437c82a10f3e1e9438187130ef21fdc836845720d21234333506d838615e42bd85731a5e334c69582ab041a073a834c1c305421e9438987f708aa115c0f3838f073a0b948349066a0d7099c0f7506983ce1bf437c83a1073a15e42bd8573046a11cc8188a850c762a1a833c57908e6350a832c8650f41418e0e182d1207715a481d82a0a0c31bf437c905f8956199a5a4c6170c322d2282ec7850e0e1e84150505b81ee324282cc55d0aae122a82bc177020141560e1829b20a707bc828d0010f41413e6a1904d85a20a82825c8190ad141263cf904790c21de2822d041207615a2821c6fd0df60e741cb82b90c5d4106155829ea07f2184397503d855a15a414f903b903240e641787a28e13213438450378c822bfa81ac63f176540ce010800aa063336c1068d3a956f1bfc37e86f9157a2adc2f08a78a05f1c24001502d90c21f2a815c6fd0df2129c33350298242002c813c041027140960f7900fa01e1e12811c5691036408638987110005407e00e800aa03b000c80dc77910c21c0280cc17700f1405e00a800aa02b070c2b45013877a40463ec900f8e0e40363828002a01715a41de9009902a401e43287d88e171c2c802c8170ad12b3637e86fb159a2bac30a8aeca007213440b500190ca1e12590c6ff0dfa16542c98b209fff070c0f74ffd838a0a6a7fdc1c50539) (q (ReplayFast.packedGroup 6 0x4e42fd804b08662cca42bc6f90dfa2d2c37d8b4d0aba155c3088613155520e619d85030cfa1b3c42a845b90e621c201bc6ff0df6173c2e891110df21bf45a58b47169a1bbc2ab83a3072e00dc54382f505062c1422d867d10aa215c38c871b10e220e42fd853f086e1b3c49c833b0106446a22dc6f90dfa2d2c2ae83a3073a12c425a84b9097a2d0459e8b3312ee116c09c91170082002a582c6fb0df21bf45a58b4d073a0e5c3088615160a2d8416151158ac20e8c1d0808301d532de30984b509f619f423d87fb10a92b7656e83ae874f0e9c56ec7d50f02074201bc6ff0df6174437e839d072e00dc30391290c5d1f4e3bf826590061f4a01bc6f9006e1bfc37d85d1073a0e5c13291311609099637c86fd16962ccc25c86ff168e10cc37d85cf0ba244445a686ef07420e3c30a833505e234ec33e85af0b06215442b8cf90e321c6c43888390d9e17ec2818265050a277456e8939011609cc0578cb6806f1bfc37d85d10df21bf45a58b4d073a44ac8648b050c2a1bfc37d85d107420e745b0825b196e30dc01b9115003e08ca895c5610aba181c2b885a32259444637c86fd16961bfc5a386fb0ac215742c685910b1e2a1c599912b222215e430385d1225b44b41f951118df21bf45a586fb169a1bfc5a38591150e0e7489b85d121922c1430a8d0d16c21be437e8b4b0df62d345828615222144de37c86fd16961bec5a6839d072e15ec15d8b05226b1854899cd0d2223444466d513183a60b0a895d12b0df21bf45a586fb169a15742ab8481167a184c897d12f1a5d1d7e390875ea25f11d4648512b8dfe1bec2bc912b0ba144b637e86fb07420e742b8862f0b12074c11a512b8aba155c24186f90dfa2d2c37f8b470b222a1c37d839d072e18dc894c1d30571449e021800aa24b326433a8c88a2470eac890c5690f96447e4308812a23315ec2e851178aba0e8c1ce8017027132de37c855707460e741cb8cb7001632440c789dd222e336c1619118996f30dc37c911d196e277288ec55707460e5c0c7511b831e277265bc0ed196e05dc6485119960a0aa468651178df215741d1839d20b2003c59e813901ea25da88acc670df215841d183a1181603a40658938a2270e5c1c7829b064944461548c90a21f1834881470d88ae000c3fa882f0e1944360d1816ca21715842ae800d07f9442601991078f061c964308724a20b41cc0f7407b800e155c1d1839702da01ec0c751038df61be4854c4e90d751e363c690a90775440625483d2a1ff03c400550fd8562074287dc1c10ef21f2c0e88619075d43e637f86fb0b9d43de37c85330ac943d62d4868ea1e70a3c0e98232937743cc197832b137543ce4db833913d943c622083f4a1df153c21450ed871e153c0d650eb82ba002a874c1bb0315439e0dd834106c60e92872c6050ae1438e2638484a1c331d463983a4a1bf1efc1c250dda1ba028c0508a20a1bb293404f8ae0a1b708cc11c8583040d19ae335856f0cdd43663908810a1af1c6c42b50d58f7e1e564398794901b06ec289808b03191fee43987fa8e3f1c7c40685468fd7203c3f550d38f3220f443b487d90fe21f2868c4cd0d19433e3f98763909a1d8a866c5ad0d1d307e6108c1f074933866708ce307491ea60c382b30eda21643d450cb8c1215c2864c1d3068a0aea863c5830ae143162b98570a1870d1414783a4a18311041fe50bf98ee31e41d250bd8fb61cee426873a8f6721fc3d950bb870a20ec41e87c2a1731fcc85bc84d10cd42d6129808ca0c315f42b84a91a0e607aa383c707151f20542b44a898dfe1bec37c8bb50bc22eba352c56107460e8404180e68d271bec37c86930d361a843528bd08d3f1bfc37e8a911512163c54746998c164182349c6fb0df21a4c5b8869916f51a4e34f869316dd429685283b8a167200c3ef47178f1a115c38b87f8a163005406050afa08e1e0a5c4c6fd0aba155c308848b08f22e22384c7090ec52f0e37f86fd178542b638b878ca1571e341de90a98e2e1f8239cc8650e7141760e1905d03dd414e0e182d120a62bf2853c1c30dfe1bf42d785b107aa08241dc81eb214b1f7c401878a8e1f1e8c38790a38e1a000a850c1910249427e37f86fd0b2616545a24bc38b2616545e1509d81de002a84dc49521330ef422b8aad8fb221943f8429b83861bfc37d86f905361afc35d856d0ade1814304860d155a34346828ca708e6173c2e8840704b630a402d904f875e41363e587030e031c040014aad861a413c18681c30dfe1bf437d85cf0ba22d842038245209a2ab466d879f0e061de40e682090b6240c2826c1c321324104824904ca133337c83a8afd0f9621843cf504d8386413284bc5e72075413e0e18d2f1a662bf43cf87030ef21bfc37d85d116c20914669904d8556074257ec1c320992ab60e1904f1a192aae2428b3c853713a414d8aab15f91e0638b8780955715e468281e70dfa1bec2ae855707420e741cb84811a1a11cc2bd857319960aec6848235041a29fc556861515552bf657e829b09d2135437f86fb0ae218146828d0d08e611543f787030f96173c840c407075d406e81687ee95fb0a6c27484d515fa34146538d0d0ad61bfc37d8c7d08ee11543f787030e5e173c2e88413080e0914614805b2031300e1ce839705792d8637f86fb21012bf62748afc9693000c80d81d095fb) (ReplayFast.packedGroup 6 0x3cc8af4ac7a24a3242109c2130ed60e741cb8c03057215f412981e090a706d48ac421384260e741cb82b916fa086c0e986f90dfe2b1c3b58213015e15842ae83fd172a18dc2c483cf07a2214c08a800a90a71bec37c86ff17ae0ce438d8a69042602bc37e8bd50e42262417b84bd036a1bbc01b820706b2214c4aa827d005a1f061c2812d0f821d6642c875890a715841d183a1016e03a23b5c6f90dfe1c844c483a1073a0e5c008800d10a61dac11c857517630ae488d48538df61be437f8bd70dfa2f542ae8557073a0e5c5f4476b801a1c8437f86fd0ac2157489f910b07ea16042ba85b08e3702bc39086ff0df21bec5eb86fd17aa0e841ce83970e3604440058011001a0ae459286152266446c2ba910b047244fa38dc2130df21bfc39089890dfa1c6c2c386690c06182c37d86f90dfe2f5c37e8bd50aba155c1ce8397057a12145d8471b806e02bc37c86fd0dfe2f54390898905ee12f40da805f0df62f5c2ab83a3073a0e5c3b5800b00220ae4592871b03161eb6506850301e6457c888812a8e371bec37c86ff17ae0e5c057876b00160e7400882b9164a0cd43d6800d0dfa2f54390898905ee12f40da86ef0ac20e8c1d081a301d22554429812b18fa31245f68759059e034438d8b478f820e12429c6ff0df202bc3b5800b072e0e7400882b9164a1c844c486fb01e6283404280870ba91dae37c86fd0dfe2f543b5863f02262f123b5c0ed0ed5056e2ab83a3072e056c0c547ad9a1e1bfc37c839d072e004415c8cdf19320aa4592476b8426079c37c86fd0dfe2f54390898905ee12f437d8bd70dde155c1d18397071e2d1c0c58611141a19e4281833b10a6215439187190f5a21c416a86cb06a21a441928b76842702bc37f86f90dfa2f545ff800b01da084c5348111022600dc5e2866b0c7e32ec67d8d0f0536444c6a5831316ed084e37d86f90dfe2f5c1cb8bff015e002c07685570746062c506833b0e4226245a386110dfa2f5417b84bd036a1bbc1d0839d071e1dac38c87570f7e2154096867d0cf200a42c68639046e0b9455d8037042645823b5c6fb0df21bfc5eb839717fe02bc00580ed0aae0e8c0c58a0d0676140c3908989168e184407781b500be1bbc2a7876b10e2061436581410d2213bc5e74b478df61be437f8bd70dfa2f542ae855707460e741cb80ef01da0af4242818b164a2eec5a3861519212ffe37c86ff0e42262437d8bd70dfa2f542b0855d0aae0e841ce839700220034119913f22160fd42c085b10aea2fa624582c317632eec82d8b24816343541c240af97622fa405780b1047e020c2004be98ac20e8c1d0801701d12ec600b86f90dfe25543908989004a45b45ca802d003a2fa45ff86ff0df215842a7842908322ec28b6c0250aba15841fa41f383e609ca8b3c1b5025e037c3d8c75910b21d12390d11722da1bfc37c89010df62f5c37e8bd50dde040c8b38107020a03bc0768a69141a2f1401b866b096218fc1768359197634cc6878141027e40545bb86792226217c16a87210f6145b68b4800aa2d721fc3d651698aba0e8c1ce800d0271459e2ab83a3072e03b40c5516590ba1d76407875ca287164c8a15163803e002a8b0c3590709457e19d81869273185449c514985e219f24fbc3db13ed451637f86f9228a163c8a451458dfe1be48a28b94a2bb151c404c75910b2202238ec71d0e8d456e43f8772a2b304bc8888186a2af1e848aac8651095454e189903aa2a307040e28ccaa29f086c8a351418dfa1be48a0514d8dfa1be42c28668a29715f43175141895a199a31bc63707ca45028a4c5951575451e2be81e2a28b164454e5143805e301a8a0c3db1a3544fe37f86fd0b6e1be45ea898915762e542ca8031180d44f61cb838f03e244ee07683250485416e30a905aa2730ebc3e981cea26f1bfc37e8583225b089c2d8512b8e421d2a894d0090ad1446e37e86fb0aba155c31786310c0e120a3d4c1b30f512a1e0088a86a1f315841d183a1009203aa5cfc6fb0df20b446a58b9d8d7a2e6e191829a96fb15dc37f86fd0b0608742d84b0f873a0e3c2c1857f19f2350c1728add85a200da381c70311df204c2b443a7a2362c3c15186fb0dfe175412286f911de1bf45cf8ba1173a15842ae85572252184c5cd912b21f215ac2b6857309022b7433a858f16fa0fcc81583a719bd2b7656e8cd6a2571bec37f82550ba944a658786fb0dfe175437c88ef0dfa2e7c5ce912903b6173a587c6fb0dfe175437c88ef0dfa2e7c5d08b9d161e446c30a825522531bec37f85d5048a336c87c85731a76163c2c883ab0fa6073288dc6ff0df615e42e751118ed621cc3ab4b4d8e3a20ea5a5c6ff0dfa16c402585ae8b731bfc37e8d3b19b608c42dbc5b90ad616da31bcbff07b2301a318c6370ada18c25a3c0f701ea274a5a0c01100152cf61d0839d046a08dc599c00f202d2c163908792955708c40f04a8784a602424eec0ed0015215e3038570896b40b43eb40378df21bf45a586fb169a15742ab9111006e15cc2bc8d3b0c26122c59e40378df21bf45a5855d0aae00dc42b84b509062cf24bbc285086e17ea49cc3350d9d215e01b86ff0df6173c2e886f90aae0e8c1cb885712722774045818e9273444437c86fd16961bfc5a386fb169a1bbc2ae83a3073a140c19d86cf107221c41c082f505ee1c645438977106e))) (q (ReplayFast.packedGroup 6 0x4e44c584b10aae0e5c0c78541078718dc508404789621bec37c83a30ac215742ab83a1073a0e5c02380e912ae0f0c09c818f131628442a080f31771150660d8bed019631221e1c6fb0df20f0c508856107420e8c02380e912ae1be437d83a3073a157409c898b096215842ab83f509162e645de802d01ea2fb21e1c1f30df61be41e1800b010e02142a08ac8878707cc00383a30aae0e5c4ee818a850712c437d86f9074615742ab839d072e04e40c5898b001603c487182bd177a03dc59440478df61be437e8bd9015e00a4023858f0b222e6455f8283009601244c58957036a0bdc25e84370e8e1be437d80af0dfa2f640238591157e1e4c10d83c28f27017c05786f90df61bf45ec80470b1e2e642c88abf0096262c3c9885b89621bec37c839d072e32441618c7516520aac63e479389621bec37c83a30aae0e741cb818f058628440798b28808f1bec37c86fd17b22f145ca8bc505062c0402386f90df600a45f288410f921e4c41d883d10b61bf45ec86ef17422afc0258231131612f45da867c97cb02bc37785fa974308540f383c290a70bd410a45418df61bfc12285d4810303d427e8852808f00a425886fb0df21bf45ec80af074615842ae85570742150429f8437085e255c5d080e70092011c041808100be2afc4c58ac914220bd419b88530c6f03d431b4bd799120b0c1588b28850702bc37d86f905060a1455f804912ad2f165e28b0198c6346c37d86f90ac2153c20c8b0097ab12c437d86f90aba155c23c8636978b1bf437f85b7044e0f0e2b0854f07420e3c1e14bb589621bec37c86fd17b215742ab839d072e0b0c2458b290c2e2ef2580c429176918de2458bbc83e7153c1c781f30032006c2b083a1078710a41398b0083e7009431b856107420f0c37f86fd0a9e0e3c2db842903e62c0637d86f9176a2f1405746378df21bec1e1863717310f0e1e186f90df62c045da4749901e1d22580c6fb0df202bc1d0838f0bc62c040118272878715842a783c308512f3e142843701b52f162f18b00825b06d40964bbb874615841d080eb002a039a086c6f90df6262c1d1855d0aae0e5c4ee818b142203d40868bbc976300340054b9585ea0bdc55f804b13151d1e06f8747107a1d6c0964b778c0e410a592c6030aea2aee2bf857094d3168c2b84a0b8a06457c50586ce90ab12a408e44b190aa12c21d3c06d074d2836236862c941721e43b8c80f0ee126ae2b0855d13130f4c1e6858107f9255637f86fd12a9215612a885492ab16042d848718c0615c242ac5790f591efe0d182728f5b0e741cb8bb08ed71624391c5790ae1066e0cd8a0b13de05344d5419b8336292c0a08b708e431bec37c86050d791c6e6198cb302ee322238cc58904e519ee21184048a431bec37c86be89631bfc37d82f18af21742109d0bb0bf5066e0a3813f14cd041667a8d3d05a23422057c6ff0df2155c1d18397015e04140c78a0c83331164241410da13a120a082c1050e32066430886ff0df2043482c8bba83331bfc37c81050e3221c437d8bd70676140c37786ce821b1be437f88710df62f5c19d85030dfa2f5437786130d9d041637c86ff036602bc37e8bd50dde15842ae855707460e843ab8855020a262425e82f7025a04ac01480f501d62eec4aa802d172a0ff424586110b1a19f2082c855015e1be437e86ff17aa1bbc2b083a3074204345e284b1020a25540758723008a011c55d85b705ea30cc644867b02ee066a082c6f90dfa1bfc5ea810d178a041417a81991575041637c86ff04262c940868bc50df21bfc37788550dfa2f54258855d07460e741cb8139020a003c39082c30c2219f2082d117073a1be437e86ff17aa12c437783970016041415e86110cf106661d1839d0aba04e488b86f90dfa1bfc5ea84b1100e1bec5eb850303661bbc025803f172a10d42a3852114d2040c005410d8df21bfc3df86fb17ae0cec0d986fd17aa1bbc0858107021e0434534803705da0d641c286f90dfe1dd40d980af0dfa2f542b0855d07460e841ce813905e21c6c4aa804501ce1c8c2db8097191230cc0bb81988e371bfc37c8281157600fc00542f18dfe1be4023804b12aa0a0455d42138f7e1dd43ab86fb0df21bfc5eb833b036602bc37e8bd50dde15841d183a105e2084c4c4871b0a7612c45e2810b021e29a401b8359070a068404b80e712aa1dac37f86f906f603340d0810b14d11dae37c86ff0dfa2f5438d84b9172a12c45e2853b0eae084c4c482f10f7e1dd437d8bd7067606cc05786ef0216043c534803706b20e140d0828101a22aec0258be48e47011402391448337201c3ba86fb0df21bfc5eb8503036602bc37e8bd50dde15841d183a10c7e00dc0848a690a42151c0cd8097019e039c4aa41058df21bf437f810517a91c6e37c86fd0dfe2f5417886fb17ae185437788550cf219f43ab8213131215741d1839d02721c8438d8105820e04145e2863f006d1c86020803f22891c6e88b800a84270bc40d984bd01e604aa057c6fb0df21bfc5eb86fd17aa017c3908989036a12f417b8213164a1eb43b586f90dfe1c6c53480af0e4226240da855707460e5c0c5813b21d62fa40058b7710de057c1aa8723179e1dcc28d819c97d31bec37c86ff17ae1bf45ea8213164a185419a876b015e1bbc875800b16ee057c5e784f50d3a1b2a5bec1b50a06) (q (ReplayFast.packedGroup 6 0x15ac37e86fb0df21c0c67e8ceb19461b74189804716f2101422c862d16c6184c587470383860b4468985bb0dba011c2028397071e0c9412082450ade15ac37e86fb08b2100431684071a1a0434665870321f51c46077801d001612341c7839d05ca33ec65d81c30e22105c05e90130236016c8b48c3a8e23352c2dd8cbb0802022461d805b204502161c7839d05ca1bfc01b8c1b0dba33f465f81c303de2ef43c588030fbe1c441de80030bbe016c0a18c43010a276a60dcd4b19f6343c65d831320b9303e1c7839d05ca0e5c121832501e22e825f2c6fd0df215842a783a1072e0e3c6378c5318ae070c5cb82730852090c2dd830d064a2f9462f8c031816123457bcaf70cd5302e0e18b30980713542024be581e22f945ffc66517d12fee2f08bac95b31bfc37c8ad915cd2f9637e86f9179312ac3354b9797ca31ba5c7c26320b92dce37e86f9015e2f242c78b8e966b2cd431e8ba694eb2af453a85e1155f1bfc5574b519a12346c69e8105211634aa55ccabd0dfe1bf455c86970d3e2dcc2ca8b5095731bfc37e86fb15712abe5578bc317152af637e86f9015e451455e8593172d2bee35690b908ad29d637f86fd14e92b8e2c8859315c929de57d8a770b2a2b8a03dc4eb00f52fb634a909897d315bc275846a9743068c00e8ba109712f961c7839d05ca314c6358c5715bb1b7456e4bd981da068c0924ab38dfa1be40578bc90b222aca59dd01516752f5e07681a302e52bde162903a94eb2bdc53a859115e92f5624690128e0b1f64432870497a71a6c35080469663421422b4b2f807203aa541c6ff0dfa2a0c84f8b2f0b222cc25e8c803178b1fdc22b47179a96344c69b82d1092a1c5c0f74bbf977e0b44665800f17f52efe66f800f181d2ef66a590531a252ee667a8105150b41746844a838dfe1bf45418a850b1e2a025dad07303d92a865508ae09743002c5cac3a30aba0e7408d803902712a865ca85e115422eb42ca8b7e95472a84551858f15252af637e86f9228a2af25ccc6dd0be51f9637e86f90fc92b8637f86fd15d62ba42c78ae0972b1bf437c914517652b665d585e117491f963f28b950c7a18ec56c4b958df21bf43f280370c7e2be25c9c01d0346031a414c86510512dee1ce838f05ca041401b4ab18b1e2ac25b0c2d11a092cb65df869717812ca640e8568960319043564adb801e002a55ccbd3157216545c94ac98ac215741f94ac78df600dc5958695165928a6351869d008d24b62ef892d014228a2548c5eb0bc602ba52bc1c31521288e37f86f914b6295c2f08a22957f15a480483b894db0f644a1cae1170a17845bf4057a1ba250a02ac057000a0152508c1b301ea0bcc097498b805a09f4035916690b70a4407348098a561bb23f2cadb206e2bda1fcc44b052e03a21fbc3f70ab60fe23c9c4410a0e15923b9c44901cd1d2e37d83050c4e1a2a0c7c1bb031d1d1e19d86cc8e3315cc29b83750dda1bac384c609157516e61cc83890e3112e600e80be886706cc19b806b030d057e15582b11de90546001870902a1056e17b84bd0a8e202409540478df21bec2dc8433008e025c37d86f9015e0e8c2ab83970e8e00a400a80e10016255c25c81b7050a10dc06e8a110e82062c875815b02be21fc09d8b7b14da2f443b983550a36067a3a3c4b1073a0e5c37c86fb0aba155c2458bbd0dfa2f643a386f90df60e8c1ce855d0272262c258855709162ef42198047072e324407a8a11031618de00e89dc8867003400884328b73447425c8a108a83182435e44b989621bec37c855d0aae0e741cb848b177a12e407c8bb889731bec37c84b10aba155c2458bbd0dfa2f641ce83970e8e32421e1c78d03d90a0e137824280a316141e1404780a2011c14184b907de10ce25886fb0df20e8c2ae8557073a0e5c1618139176a122c594898b0866324225cc28300a212c437d86f90dfa2f64057855d0aae0e841ce8397058612e45948591157e08e4025885b0916262c219c0f717790a0e1418432897312c469d8cd70df61be41ce839717ad10ce05786fb0df22e6421986fd17b212e402383b10b1e0f9c3f1880f10ba014425886ef073a0e5c1618bb522922ca2141c6fb0df22e641d18561074200a4074863712ad04362bd8b6080a3071c02384b10df61be437e8bd9015e0e8c2b083a100a2255c074810d1732163c3c985b883e70af40f2410d89621bec37c86fd17b202bc1f780490f262afc2c88d3a80a3011c25886fb0df21bf45ec80af074615742ab83970506003c086818f142201441f7848b0f262ef469d8c91186e03e42c8806b16522afc0e98ac880a31bec37c83970aae0e8c141800f021a063c50880af019207cc37e8bd9173201442c7823113ba1c6a086c029015e10dc14281b7008e0ec437d86f90dfa2f6402f80df0e961f243f2810d1732163c25c83e6821b011c0f984b10df61be437e8bd9015e15742ab83ef09162ef42a087931a76164455f804b02191e4e37d86f90dfa2f64258855d0aae122c5de839d072e1d1a2a0cc91158e11cc2c283c319090a0e25886fb0df21bf45ec855d0aae0e741cb854100220a0c648848b177a1d1e30b8bb88787182c81542838df61be431b8b9907460e742ae8139131607cc258855705060f0a31bc6f90df60e8c1ce855d0272262c258802d18162f545f645418df21bec1d1839d0aba) (ReplayFast.packedGroup 6 0x18ec55b8ae507b22c8468f815f199d2b9637e8b6915222b92609cd011a12341424a8a7497ff153c02385870b121574257801f0206002c137823f0b062e0e1d0839d03fe075411c803f0241040e03d86f90ade1bec35d84e90df215bc37d807b0d761af45c18102971b2e345f2c1c505412e363d288030fee2e3422a8d16971b1e8443287d90771040e023826f003e07fc081810d00f61be42b786fb0d7a011c2c38d0f038a0824137823f048a0c3466f8c9905520734824829e8207011c137801f03fe16242c3854f0aba12bc3f28a91021a082402385890b0e15bc37d826f0a9e15742578007003e160c2b586fd0ac20e841ce839704722e3408182b90c5e0fcc02780b508022b645b48407174212541ec8d2a9743454468b8c811a3e333c5ff8d00971b1be42b786fb00f61aec5d086bc80f7011c1cb838f17ca09bc00f8b8d0486002c1928c13034601ec05f4c13872e0e3c0238be504de090c1928b8d003e002c2c385890aba153c25781a3181f047459780be97ff0aa423b913897cb15bc2b586ff0dfa1bec6378c570b7607142e8810d048a313c5e482a3055618bc6334b8d808e0e5c1c7826f22752a5e5578b8d0b222a5a5e4c1d1178315a488f8778972b070489c40478ade1bec37c80470d7a1aec191829b0e2213a45a1c4d5178233ca388cceb038a0c342b7856b0dfa1bec5e44047808e16142b78b43172e00840058b950952119c38889ab88460f32388c56b0aba155c1e0871113552e56010800b0b0a0e3c1ce82e50aae153c211840509de068c5ca80c0979b0a8c3174b43808e16145cb867b01de155c2a780ed09dd2b1e5638a290df600dc563869716852f2e37f86fb015e2f3434b8b6a808f15bc2b586fd0df61be402386bd0d760c3419184d5053633ac0e284e919e62f045e4c29f054618bc67c82ad18f12f062b7856b0dfa1bec3d288030fee1154236862d08e633e25c1c11117412a96552859317052eee1de85f116ca1f6a5d0c56b0dfe1bec2e785d104b60ffc11d80c7177603125c8c5e10bbe2dde8558ffe96d31bfc37c894296cf42947ff43a78df61be41d38a2916d21a545b34b65909a20aa54cc20d15312cc680087cc965b1b74356472f997e32748498c428e170324060469f8b2a2eb21d3c6fb0df22cb45b2418d8d5a1c2c43340478dfa1be45f28047074e00740c68d2719de34042dd81c30d3e19ac162872f01da068c005811d053a05ac55ac30d20751cbe6808d2722a632aa34fcd27038616ec00e856b0dfe1bec24686650e5e03b40d18ba10d3e002a397cd171a4e32ac26c8b30831b007437e86f9031a03b40d1800b156a1cbc335811d058a0a74597816b09720c341318b7719d616ec5b8c1c52075207640e8b3d8b7615a2597d169074615841d08b2e956b00740c680ed001615fc5648b3d03461bf437c8cfd1a2634fc0e18abd0e5e19ac08e82c5053a05ac186909720b91cbe00e80ed0016068c2b586ff0df619945d0869f82360a74834816a853b45a488e418d874e15fc37f86fd0df2155c2a78397071e0c94277818d058a19ac246829d0d3e33d46758cf319461364189845716d62db45b887f10b1e177c43287d907691a7e3498b0f0386402a14ec48d072e0e3c1928241048a153c2ab84ef003a15842ae8cfd1a7e34dc65f8ab5000e041c64e8b91053a1cbc029869f041e304a5c8c3a116770e7456e429d9a7e15842ae829d0e5f0f541fd83bb009a1f5c06480e110c2310c397805b02ee01ca55acd3f19fa0e841ce8397071e2cf4564800b053a1a7c106820f19c2003c609429d957a070c14e8ab5029e404c587c41708092ad637f86fd17222f2c2ca8ab4853b070c2ec85df1816053c809418d872e0e3c192824304c6153c2ab84ef031a1a4c5b18ceb053a328a0c6c397071e0c9412182630ade15ac37e86fb07420e740c643a78dfa1be41d38b0f179129de37f86fd14ed2c3e0788bfe874f15fc2b786fd0df20e5c1c783250482090c13184ab0cd60b140778467074e2cec5bb8cf519d62c3c6514b778b762d8e0e1910496a70c4c6594b3b99fa32fc62181c300b640921d3c56b0aba155c12983a6961f0c4c37e8b3d15921a7c55c85930b222d4a56ec10d046927be2dd829d838a454a023cbe50aba153c1ce838f05ca011c257829d13b700745ec47df8d2a2cea14ec55d0a9e12bc04286f90aae13bc14e87df13de0b4467e8cf313b6328a4f7c54f0aae13bc37c8d13194e34144edc6dd092a13645e047df8a9e155c2778397071e0c9437e86fb1a9633ec6878d331976070c26c831316de2cec5b6429d872e0e3c192824304c60e74172829d1835011e2c5838f073a0b9402380f1074615741ce801d0346002c08d87df007e04e23efc6ff0dfa0e8c2ae839d204e16da023c085071e0e74172856f0ad60e8c2ae8557008e007407781210016119c09c8711801e0e9e5bb848a853b15bc2b586fd0df60e841ce8397071e00dc36e818d99fa344c0e181ef0f0a21943d0829d054618bc6a382ab021a3382042c38f073a0b946938d2319de2b74680404781de0074005848d072e0e3c1928241181e098c2c5839d05ca1be41d18557010a1c440238417017a02dc08d9169031a1f7c67e8ceb1946309436e8313033627bc49f83ff074d1f7e16883bd1a261c0e3ed85bb0dba213441585f2808f0e5c1c783250ade)))) (q (q (ReplayFast.packedGroup 6 0x18e402380970ac2153c1ce838f156e10a455882e514552ade12180a3008e025c2b0854f222610a453cc4eb080928ae56b86fd0df22bbc31e8aea878b090c02386ff0dfa0f142c085b707aa2ae46778ab1129b33ac1dc81c50fb2219440a83c706462cf467e43c7872e0e3c5578324878b18e412180a3008e025c1d1839d071e2adc1728ab919ea2a445158a79129a0c8c1e383c521da294e077812494570f045298a2a9573099c0234ab78c72162a557c0a30ade440a550c4e906492a0e1de86470fba213e417884e83a307040e84869905e21a253dc641150529c61d18561074201f407347118dfe1bf45388aeb0b222ba234fc6fd0df22bbc31d8aea820b02bc57f859114f5028e0518589074216041ce8add008e025c0518589071e0e8413982430ade1bec37c81050d760c8c8898710820b028c2c2838f0b120e74172869f078e011c04b83a104e6090c082848d074615741cb832501da40a253cc6fd0df22a441338cf519f633f436e80af17661644553471196861c4234fc047012e028c2c4838f074209cc082848d0b0a16041ce8a5304ce29dc34f8d3c94a70e741c78cf519f62af432082e51505246e276829a820b011c04b80a30b120e3c1d082730b020e8c2b0839d047e090c5298105046a08dc12981d50036039c0058a79155e105c48d4a798746153c1c78163035904165298417008e025c0518589071e0e841398243061a16142c08a79078a2a4453b8cf51a5610140e184d51a1204148374a7994a6011c04b80a30b120e3c1d082730dfe1be45488a7894a7028c5508a52955f0f14083804e95430e842c485811675294e0238097014616241c783a104e6090c2c285810df228ac56c83c5129a33d469e826715de1b745cd8d3e929b2da437f86fd129a2af2515c047012e16241c783a104e616142c0839d07820f2403d8cf51a7a099c34fc2e50fc9028e2b7856b0dfe1bec37c869f0d7a41a405147df873a0e5c15c86ff0dfa1bec5d68baf226a2c4a051c54f0df215bc37d869f0d7a0c8c1d18047012e43b42b0842908021bfc11f86a501462a44496892f014228aa051c54f0ac2011c04b87df08521be42b786fb0d3e1af41918401072e161c2ae84af074643b405180230b062b8c203856b0dfa0e74529820903ee048c09c821b00960ae45b483d90c5e2e82529c54f0ac2011c04b84290b061bfc37e8ac9154125365518ab715c1028e2a78561008e025c21484010ad61bfc37d9069008e025c11f8aaf0d4a028c529809f12991a7e2a78561008e025c3ef84290b0e160c34f824303ea2cd4571810315922a2e55c8abd0bbe2a2a59ac7df0d3e090c0fa855d0a9e161c2578561008e025c2148583166a2b2403d8b578832346a59ac6ff0dfa1bec37c8b57174a2eac5d38ba9153e164434b8d3e95cf10a42024a85966a2eaa34fc55d0a9e1f7c2c384af0ac2011c04b84290b0615ac37f86fb072e0e3c1928a8515c603b456490690046002c2c186ff0dfa08fc57381f7157a29dc54885e116d21a7c5514ae780462e0a542c56b0dfe1bec8348397071e0c942ae854f0fbe161c2578561008e025c214823f15b2100420286a502ce246e55780a3814602a448d47df808e025c1c783a10fbe09cc2b786fd0df61be4121830d173e123433582c5150a1aec191911319d607145a182a0950b1be437e87df173e123433582c5008e025c1c783a104e6090c186857f072e0c940768ac915ce2d6453b8a8519e92d663ef857f15ce2b245ac8046973f011c04b838f074209cc121856f0df61be45cf86bb064613548898cef19e62ac484c4b9f808e025c1c783a10fbe09cc121854f0ac210a42bf86fb0df20e5c19280ed15922b9c5cf8a771a3634fc695841915de2fb45764a778dfa29da5cfc0470afe2d661338b21812e0e3c1d082730a9e158421486ff0dfa33d45588b69157a2a8c55bc5e10d3d2a8e37f86fd15451f7e0238097071e0e84139854f0ac210a41ce82e50aba12bc37e86fb0df2090c1868ab7010a2a9454b81030832070c13387e515de2bac5768d0f0fbe34ca55bc047012e0e3c1d0827304860c8c55b911315612a9604b838f074209cc2a7856108521574257808508322b62545cab90dfa1bec5528697151616445ac41039a4e040c6a54a97952e33ea57ccb9f1a252b9e1d0839d046a08dc572c00f21112b8e68d8d3d092a34aa55bc56f0df61be435d832309aa444c677871b19f52ac620c8cee955f1bfc37c8ae714f32bd42ef8af894ef29dc5718a790b1e29ba54bccef092a33ca03dc6fd00f62a5a38dd09b19e5040e24a8d3680f71bf45578bc31561011e2b786fb0df201ec35d84e900f61be42b786fb0d7a040c62b80470b0e31ac0e2858918b61aec26a830d0ad61bf462f849508ae1fdc40187a5053e0a8c3178c49055a319a081c6f90ade1bec03d86bb09d204342b786fb0aae011c2c485831592161c2b586fd0aba0e741cb82b9020618bc69e8d231a1e34cc64c8cdf1a861214154847707b22c2a081c71b008e007c081800b04de29d611f825b00251c6e03d86f90ade1bec35e8323008e160c2c4826f02062b242c3855d0a9e12bc5ff81f7061a1aec26a82c522a2304c1ce801f0016303c08481910ad61bf41cb800d00aa0ae405a862f05421e94401876714ea32cc38d815494eb0e741cb82b90aba153c2578abd14ea) (q (ReplayFast.packedGroup 6 0x90a337c0a30ada070c02386fd0df219bc51585bb0cd2199c162848d1a021a6468b87cb8ad2206c81d880314522f12349c273047d19be051856d008e1bf437c866f0d2507be0e181ee8d27079c1d0838f0f96090c13182730d2616ec57f8d3d0dba2dea349c9d70d251f2e8898b4301e213ac3e541ef8fb21e141de8a9103dd19be3348667091a0b140e185bb165e19bc1de4b2f8b76070c894418d8b761b740c647cb814615b4202840308d211ac20b840708da12341de87d710c21f2c1d74a2b9a36079c2b0855d07420e7469187118dba043411a83f3157919be54891048147011c2ab854f01461a642b886090cde34fc515840509de03b45a981e70146011c34c854f0aae15c4304866f1a7e28ac20284ef01da349c2b0855d07420e3c1398c6f04ce1064570871116760fea515c0470ae2182469386031a8e344c2b0854f07420e741cb838f082e10a45978241048609141318a2b10ca1dec0868b3919c12cbe00e86091a26180c6a381c3222603b40d1800b16962cbc05f8263166a4194515466f8146011c2b88603038619bc68d8d1f0b7615a4409881910c220bc3bc87a31a021c1c1208245021a333c59cc20d14d51c1e68081c3061a2ce2337c0a3008e15c430481e70d32155c2a783a1071e19bc12182730e0e101427780ed16a7068c5ac47078486098c0e184170e0d19be05180470ae21a640e186fd0df20c3488980ed0b762d4c20284d502ce2d64496841918be315c81d866f181524b60e186fd0df215a440a88650fb228ac1de8267091a24b25a9c0a3008e444c2b8841716a52d6600e800b01822d5e5978b4a96a703b40e185610a9e10a400e81a300162d2c59780bf04c61c1e51585bb0e0d2d2e08d865d02392d1614d83230a811efe1d0838f01da05cc3df82428a831bec37c8540925b2bdc62b40a38e2e24b407881e70ac2153c1ce838f05ca29e42758429003a068c00580a302d924b688981e705360e3c1ce82e50e2e011c37f86fd074215c4303824304c609cc4968aff0b76344c6a58d4705a219d401b85d916892bfe0e1856914ae2054106820f10ca1e147ff80ef003a2efc00549d783ce0e3c1ce82e50aba153c25783a116951c5e2ae854f095e079c1d0839d071e2d0c17286931696090a349c1e7071e0e74172855d0a9e12bc0e18557072e0a6c27780850486098c49682410d26344c65f8d4b177a040c38b840305a2051c40689d68d27153c2ab829b09de079c1c7839d05ca1bfc37e8693074e2b1c57f8cbb1a66343c18984d916da2dac2c88a5696a3068c00e816b023a0a740054b438aba153c25781e707420e741c782e522262d0c5a5c9db04e52d0e0f39113064615742a784af010a0e3c1ce82e5061a070c5a1840509aa059c0b48b51169610644ed8b969697079c2ae854f095e2d0c1c7839d05ca0e845c98125172e005c13382370e212d0e0f3838f073a0b942ae854f095e15844ed90ee967b032c0554b3b802e449a535c1c514d52ce614f82ad19012cd6186829f055a3272337c2c5091a19ba515c6fd0df21f643c283bd14563ffa30cccfb038a33bc37d86f90aba153c2578cf3152e0ef43ec88650f421fc422b845309aa186414f830d14521afc67e461988da1bf437d82a30c6233e433a8619178d2c860238573214d2c7e1ec83b896271bec37c832312361afa57fc49516c12bae08681cd199d185e30b8613163d2ae602390c4956f1bf437d85570a9e070c14d911309de296c6938d011956347c68b8ab186261364557cb6d202a2dba52dc047214e15b452d4aa7a0220ee2551cb4b027129ee023869919d633cc6518cf50dfa15842ae85570a9e0e5c1c7832519fa13bc18984d917962db42c783f3169d29ae15581ca94b7011c37e86f90cd2199c162848d16ed283e88986fd0df20b44320863f194e283c5bc813f14d524b669f892d1a111cfe401873e878f07045e44105808e1bfc37e85730b6101ee03d8abc808f011c1ce8589020a0e842c08adc81470a7408d40478a9e1584023809714b610a408281f50146090c53c83c694e303c45f44a5b808e025c2a785610852028c53c838f008e025c1d08273078e090a52cca5b013e25424a7ca59013e253a0fec6fd0df207f481a803683fb18ec3208b3882130e8c2b083a101d2003407341058146011c04b85610a9e04142c18589085229ec68d8b571a122a8c08481fb03fa29e40e28047012e0e8c8768cb300ba404c4a6c48d0249042608285830b12153c2b08047012e10a453d85871a7a2d5c551894d0df208fc1218b69078e0c8c69f86dd015e2a9c5778023001607fc5388951013e450c511810900a92a8e07780a294f704142c4854f0ac2011c04b84290b0e29ec6918419129a0f1253dc1050b12153c2b08047012e10a453d8abd078a2abc20c86dd1a4d29ee082894d8b12160c5644105808e025c1d0838f04e60412496cb531771164e33a8646878b1bfc55183c50b2a16445bf43c58dfe1bf45d68593170101ee53d807a820b028c02380970dfe1bf437c83a3047e0f144a685810b0a33ec69e826714ee0f04388840114f21a94876892d020925361e28047012e15842a7894d156e33ec2bf842915621c4467a4a2b891a0b14335494d878a090c0238ab919de33ec2bf8ab116420f544a643c5878a28ac5758639073a0e3c1724aeb814612a43f24a2b878a) (ReplayFast.packedGroup 6 0x16ec2b4881b10061fdc150854f0ac210a420284d505da1152150c07b007633bc023826f003e080c10480a3058a34040e28283047e0c3412282a10f4620bc3be8aea85db11d4640404984de007c063403b809200ec023869885ab04346614049807601ec02386fd0df61be402486090a821aec3348667061a1354162848d05c633ac679829d838a41ba024c049053a12342a7856108520bb469b8c6f08320b52176c54f0ac210a42dd840509aa0bb40e28569102a206c43288030fb21fdc1de841908ae317a176cd0515ba315a14ec29d00761bf437c82e30cd50a762a78561009210a401d807b07420e3c67e8ceb19e609cc62985bb0832090c186829d091a0b566019098853b071437e86f915ed012601d804700920b8c05141d5880a059c0634049807601ec53d8cfd19d633cc2dd81a301da071400e800b009212340ea8b4b053a15a40b6881b09aa2f420eac1c5008e1bf437c8669058a1f2a024c1c501da1bf437c866b16a20b1455a403b8df61be401d80490213183485440498076042403d85610aba153c1cb838f1a9634fc67e8d130e0a071465f8325048609bc2148c6f083201741f98bd5150900ee024840509aa00ec0ea8d3d1a56318c0ebc41921350756024840509aa00ec2ae854f095e075420c8c5718be31ac0e2849503ad075603d8049080a135401d81090c2e1c44276854f071e0e8c0d6855d095e01f469990990922075430286b90486090416a81f115920f1216acd43004634cc68780470aba155c1ce82052192326424282ad08ee2c420eac0231a1e07142ae854f095e011c37e86fb0df21bbc1d1839d072e1af42b8830d15922a2c1e28af9058a0d6c09186e5110204e464c885904361ebc66f82b905aa0aa41768b1480fb15842ae83f3150900ee02484050aba153c257810900f6011c0ea861700fa00ec35c85708c2f012420284d50aba153c257807b19ea33ac54b8cf30c3207140ebc4570fea20bc40c8ac90ad217945b941d5945633f2024c55d0a9e12bc02386fb0ac20e7420b84290c3209bc00f80a30406090c11f82c5061a28ac0eb8605219201246848d3d15c634ac69d81c505421e843d288651006212c3fb86470c2e114a024c55d0a9e12bc2b08429082e1864515826f0486075c35c84030c0a011c05182c5061a0c8c11f8245003e080c104818b0092343c6a181c505421e8c417877d021a29ac66f4049892a01220c5cd051a5e071415087a3105e1df40868a6b19a5012616286ff0092002c56481d501122dcc8a88a030315012616286ff022202fc04191150092062c5b981c5140740ec2ec85e715e9075e023854f0ac210a420b861901460b141378243061a15742578a2b064608fc00f82030df61be41d0839d0d7615c426a81d722a208e45458a031a122b8c8378d2a9517343c69982a10f4a200c83390709407454418682c50aba153c25780471516002c59d800d0e46280c24a83d9190a34bc33a8b889517454418682c50aba153c2578047022202fc07080490e46280c24a83d91a0a321469784791719280e37f8b73031640ec2ec83d91715062e1cb83a30aae062c37e8d0d194e31f4614867502ee280a515c26f04860e5c1c78a2b0649186603d8cf50c3233aa388cc6f08321c42542c1fd0dfe1bf41e28af903e22b64570863b17f51c462ae854f095e1bfc37e8d4b1a7e040c0fe8ba715b22e942c881f1153d00ee02383a1073a09bc00f80a3018e030c11f82030222075c005803b047107f60fe86fd0df22a12084c0470df20e8c2b0855d0a9e0e5c1c7869102121c443828325048609041378429035a101420080ef07e6008c2e5857108be04940f88a8b1a1234f46598c630dba0c4c20c8b5a95f31bf437c80af1766163c5c2471180f615842ae83a1073a33d43888cfa80fb011c137801f0146031c088807c9567063c38bc25b04811c1602385610a9e0e841ce80f114f210a4137801f014628ac11f82030016045c0ea8239007602fa03ec047074615841d0826f003e030c11e8203001601f434fc03b01d5042634885610aae153c38b8ab315c6008c0848243048209bc2148405080213bc076800b1592022438286dd092a2af462f81f1083207f2084c7171566008c571855d0a9e12bc3488561072e0e3c1928a2b01da10a4005840502122b240b38125023a45a434f87059a1e31ac61d81c5083201640018705163d1a7e37c86dd092a2af462f81f10832296434f4ab38e2e15742a784af0ac22acc1d3824309aa09bc2148af90df215842ae8bab0832318c1f98b72956715742a784af0d2215841cb838f061a0c945158429080a13545598af98dba34cc6358add88324262559c5bb0df22eac20c8afb18bd28ae023826f003e028c101913d0346303c00547178aba153c257807b07420e7467a8cfb152e1b7456e8ab28cdf09bc5c941ef80460492051c26f003e081a03dc6fb0df2028c2b6866f00f62e74693407b80f6011c0e180a30cde2d1437e856d0df219a41628667091a07bc43287a10fe21a642b686fd0df2011c333848d0cd20b146898d370542115c18684d50806172c120407b8cde028c2b681e703860e741c782e50e2e443c6a58af9006e03bc03d848d03de219440a85690bca179c5bb407b8cde028c8878d3f0ada079c1d0839d08d613ac564911300f609040eb823494532c4c14d49d78646))) (q (ReplayFast.packedGroup 6 0xaac7fd4a0f87ba0eea505c2c514070824102498b843607724bbc6750c39206640c8568929f0eec49ccaad08a524b61568ffa92371abc2b848818a2a0d3c0c7487fa05a0ea2439c7c50f3d01de065807690cf0a8c14f486587b60eea430c4751dc1216e23a83ae90b308440e6484d84120732425cb230efd2116154882a908711dc156883d88a641b47fd483b88ea205241cc0cb205e1cc403b482f855620ae7fd8821a092074240fc2a91691206e239845290332c8c2294817a00e0eea40ac4531027406c1d748118c0a4182407c1c52079203621a898a9017011c391415b836a056a404c1b314151ea619987a8900f1bcc41c480583864232040c4b701011c6637c871890071bcc65b4801896e28423a3c6f30e8d1ffe37a89388fef1bf487a47e38602430a3e4c6fd219919f637a867c830b06cc0c24181836606020c1c1b30305061e0d981868dcb1bc437246798dea19e2364c6f30d9107360e081cc839f07040e741cb8382072a06fc1b701bd036e0db80da8bf71bdc2fd412f836a04ba095c1b5025504a60da81288d971bcc36546cf8de61b3a363c6f30d8d1b3637986cc8f3b1f243ce47bb901e1f8a3bbc80f0eed000e3dd80028f4f1eec3d347538f761d4a39ac7bb0e691cb63dd872c8ecf200c3b3475190061d42399c8030e651cae401872a8fd320f43f44799907a1e623fac8590ffd1f9e43987e68f6b21cc3da47d990fe20023e5c82f10891d9641787648e9f20bc3a74731909a1cc23e3c86510411c9e43287268f8b218442147c390c2207a2b4c81b0ad1151e40885468f7f202c2a347bd900e151a3d7c8050a8d0e163e283848e2b1f0c1c240038e2a000a0cec1b10339067e0d8819e81bb06dc06e47a3838a410214fc1c5053d07b60e181ec83d3070c0f441eb838607aa0d0c1b103411e3e37c88088f0b1bf48684779837e216a3b9c1bf0ee51c860db8bce8e371bdc4bb4711801e453a383c1c121f91c1601291008ddb011c8a046eb898e43c2374c30121e51b9e00890b48db30c04864469f95222a22075c1bf01d503960df80e481d306fc07440e7837e039a0c4c1bb0311180637f8600827306f409c468f8dfa1a3a34cc6f90dd91a3637e868c8d171bf434546898dfa1a220d6c1b90359186637c86ea8c2f1be4374454f8df21b9a2a0c6fb0db10fe60df83f8878b0d2c40643c390b21e3a1dac3850a8e43643e343a78f7a0e1216ac3850f921f1a14dc1a3018107f601083d28213038404841058ad240ec40d8817100621343fb88671602115a03dc569200620aa01dc5bb173100de01b803b008e1bfc37e80ef00f501f61318242806f00ec01b807d0c122ae203ec10900f90216803877a80fb00dc03e8a2919dd01f601b838f073a0b942ae854f095e158403e8429080a246c67d8c53083207f203ec037071e0e74172855d0a9e12bc01d89db053633ec54b8cf319d6071403e84d508ae1fd441788190e3615042b4407d99d6071402386ff0dfa1bec37c86bf0d761014186856d0c0a105c2d78cf907aa0ed43ec88650f42410416a4037807601f401b8d01038a349c2dd803b19de15a440a88650f0a021462d826703d608240824085806e349c2dd8d17010a34040e28cef00762c9468f8569103220bc3d1881b10061fdc1e283a70e0e105c1318ab70f7e03b426a908f16a1021601d807d006e02121d1c1c3078500de01b810980fa00ea01bc03700760e8c67e861718de10640844617874633f401b803b078a0e9c20b826314b50e8e01b803b164a15842ab854f07420e741c783a3085209cc2008405048608fc35284d509de0c340b38105041243242dd861708322a4452b8c528c2f1bf44968cf318a633ac67c81c5159a2a2480a894e874700dc01d8047074615741ce801d0c2e03b40d18ab90ada2a8c5a54617806e0f1420b803b164a1bf437d85570a9e0e5c1c784ef064a090c1318a5b19e633ac67c8ca3038a2ac21e2c01d00760e8c2b085570a9e0e84200840509de03b40d1800b020a030403f869e874f007401d8397071e090c19280ed03462ae40058b57097104261338a5a806f00ec03e8036820710dc2a3880b107a20ec4bb407d808e1bfc37e85610aba15cc2d7913707e900de01b803b172e2a9420c8a9704ce2c8201bc55d0a9e12bc515855d0a9e12bc37f839d071e0b9403e8cfd1a26352c08182d1006e2e4459f407d871e0e74172855d0a9e12bc01d8557072e00745ec84ef064a100c1218241074e203454b84050386098c56383a7003a2f6402386fd0df6105c05e8a0f214e34cc6878cbb0ada15d426c8313155e425203dc10500f615cc2d7407b8ac2157459d83f480771bec37c807d021201f402386fd0df200ec305905e807700ec03d854f0ac210a469385bb1a36157469186dd021a333c0e0840509aa0fcc55e85690412205c409884d10c2219c3bc86ad039a0bb618682a1848a090203dc07b007633bc023801f04de080c104823f048a349c2dd810d199e07045e081cc80fb01ec01d8cef008e1bf437c82ed00fa1824171866880fb0bb401d82a118b6153c2b084291a2e34040e28d1b00f633bc2ae8d23095e101403e84d509da32ac02e85410ad2206c40c8803105e1d9c3fb87a308aa185c18687210789185e0e2829f02ae03e464045418bca176c05743c59a3e11dc64042ed8076345c68081c51a4e) (q (ReplayFast.packedGroup 6 0x172c20184d5015e336c66b87e519be01448a6866719a60b14246829d19951f9626a8243061a1bf437c86750fca338c36e890303191f9626a8243061a011c51484e91996330c6698027177e2a4416287a517c902be01b8041008e15c411f85cb0806100421182450ae61f7c405810d0dfa1be40e080af18ce30dc02c8a770cce350c3f282c517912aa643486ac8fcb011c5df87e504ce33e253bcd3b0846319c02383a1073a12341df8acf15520b145df823519f2099c53b4acf89d2351c55ec5bb20452aa626a8243061a34bc14e8d0c9447099c0f540af8082011c2b8823f0b96100c1218397071e02bc2f3c4e909d60c920c5c05d204102be01b8041008e15c411f85cb080609142b9880b0aba155c24080af0036009c5e781cd031611cc511418b874204341ce8233006e01040238571047e172c2008423031629ca057c1c109aa08fc1228047155211cc548877f03a20a8c55e85690bce17740574abd8dfa1bec5674aa99a5608fc122804714460734104820d040633ca548cb2304ca11cc41c8a5996420eb2511c77d2072090c18689558f46341241cc47308a11f7e12d823e8f5b44841d646ef8af615c232ec45b0f791586427904a83ab070c8024041806e0094020418b8ac215741d0839d04aa08cc4aa83fd031633d41338c6283171bfc37e8abd0bc22edc5548595170d0106086804080ef44bc239847919090106020856d0f5a00dc37e86f9072e0e3c121807715e225540c583250dde011c30784eb01e229e40ea827989520f420eac55d0aae0efc24584648317011c5df82430c1228a435c8cfb19ea10143f283bf14ed01de023839d071e01dc304818b04060b9203bc2c5072e15b437d86ff0b9e104c2e88243061a01043d68245080e00dc023838f064a19741e983d107fe108c1ea8077040609e40ea906b0f1609941d54077808e19741e883d5058a0e741cb82bb0df61be4104807714b201445118d051a6e334c1558ad515a21a5456940418ada1bec37f85cf08261eb42e88245080e00dc0238397071e010410487df107209541218af1061a0c94162865d07a20f5452c8a2300ee0144682882f19a501de10483d50c1e03c459d83ab0f9e1f543988781039a30846278bf300b201da32ec65d0952183a41cc0370082011c3048839177e062e16287ad0c1a15b437d86ff0b9e174401b8209048a101c023825504860c340c583d507a212345488bc919b52a461d0839d072e0e3c5488473107643845ff8c7c9523341466988451909062e52c8a23031529665718cda944711cc1d487d50f021e9c0e68be5199520e637f86fb0ada174401b839d071e0b9412a8af08fbf011c21180c321f20f3a020ca910f5a1bfc37d856d0ba200dc02389550406010430686090fbe28a42ab855d09021bf467a8cfb19f233cc629867508e6108c5d147df8aae157424086fd073a0e5c133825519d6330c67a8cfb19f233cc15d869f855619d42398b1a8083011c101803712aa15b437d86ff0b9e104c3d685d1048a0e5c1c78af3021a090c192804108461bf437c869f058a1bbe256866a8d4b016441c469f83aa099c13ccc57189e20bc63341d599d6330c4178cf88083090c54880470df215842ae83cf0d3e10140ea83fd02ce05a435280291446002c1ae80410fbe178413c8a590ddd2bce01b860f021a1bf437c839d072e0e3c15d8243064a29e42118b9704ce33ac6618cf519fa33ec67c82ab0cea1b745934af1808e2efc37f86fd07420e7411a90db07de16ba567caf115e6185456747ad8ada04343d64c038bb215a25ffc2ab17292ece0e689fd8ef640040f649878f8e166a4a8c72d0fc11bbe37e86f90dde155c1cb80af176625444c381b7086e037417b8749070a0cec0c789fc97f7135435d4bf7882610025f6c01904052fa61ec8ab697b312d41dc4ab787722adc3eb4bd587b2448a5e7cbcf180e08345fb4bcf8416084467a4bcb838e08248188cf9008e009c10282c50dfe1bec20385d5048a2f2664888451a1925562b98954978f0bfc3464bc5848610045e1c0bd17792efe0138206977b0dc40d64bb980960c1c09c45978cea165a5d7c3d50b652eb606380c1051603aa5d5c49507792ea62628138974f116c86f4ba5858a08125d0c17700f21cc48174b9f85a207b25cec48d173711b42334b99891a11b42314b91858a3ffa5c6c1dd17170e4c1cc82bc850f0d1414383a4971337e423c8e46970b30bc61683a4970732bc65683a4970319d42cd4b7f85a207a25bdc4730c3d2de61688ffa96e708240f54b6988e63bba5b0c84f0f112d162c18b4496b7046c26284ae96b30f6c6b44b57858a07b25a9c49507752d4621e83ce968b08741014b43856a451a59fc4d508a92ce62468452966b15dc11883ef0b652cbe2298b2187aa2c5624683d096270b9408d4b11804e008473e4b0184ca0eba57fd01d03992be63c081cc95ef1b0435e836f0f1d2bd627883ae95d70bfc3454ae387562b863e981cc95bb0f641d54ad984c63ffa566c46d075d2b2610781ec958f411c54b4ab98c1a11aa55bd02d07552ac62c18ab0956b41341d54ab1844a0b5c1024aafa0722f92556c47708a52a963028aa38aea15c254fd039053d1cd639a87d4952f082c0e64a8ba106115a544c0f71ff52a1689483ba94f7135422b4a6b8f6a437a52dc30d02d528ae15581d09423) (ReplayFast.packedGroup 6 0x332e80d8454958f0f5402a40c5837e06e425c823b037e06e40dd8ac7018a1b9c6654ac784de339c11d8263037206ec2038ac71997309c02d8ca5198703b40b54ac7848a06fc0dd8253011e331c0068ac6818b091466381bf0372330c20b8049018a03046738263002a2b1e5fc820b03d62b1c3c14cc3998e06fc0de8cc304c609bc6738ccb0ef6401c80081eb0d3e08241058d0717f201541ea83ef077233fa665c245037e06e46658cff19a7008421180c0999f096c6134ccb99ce06fc0de81cd0412082c5fc805507aa2ada661c1bf037212e265fc1c50382331a65dc5d10ba60d24288c5110a8132de21e828d0c0132ce1ec8599077232be8598822995716241e74ca78ad6175c651c5d1193b110c3004c99897e324629783a49913001c00290070e4e40041dd803503da123409382c502410426070800d0212023c1a590e8990b03ac640c28b047d31f617f8aeb0d1e193c32b90c498f319645754c7589861a32637c0ef0956182c23347c986121f22635c7950491319e268830b0271318e14b80ea871f083c2cd838f03d9317e26884c50cd529a626084cf024116962d28a6898b7009425683d298af0b8c13949ad89a21a3a4b3c96714fe03d44d641238aee077a08fc11f0012048a629c4e90805313e11f836504813126283850d08d1310e04a808f052203a2143c22505b2081201bc037050d1e4e01b87928fc700dc3f14565806e439a1d2c0370ac90b0601b83a4857f0b041c882be97a7003400e813317a50ede24a83b6987718041468c37849e08fa619c263047617c42fa85d0985f00dc11f8203040e093c17d83a4985341341d64c2589aa2c3a610c4071837105c2004c13861a090a504ca0914c904160e2810493db05044f64c0f80b24082605c265108d301e30f84551646211a425c1d1109611525ffc7a7053d2fce1d687d3039d2f265e483ae94370b142468842943327e4528813f16a9263e4c78a1b028e28625e9c0e1009d2f3e191824097971c743b74a0b8f8e45542cd8a0b0c8d2f260e09120976b070c5da4bc1841e07aa5dbc00d21fd2e8e1ea83b8972f407454b4b87895a0b925bbcbe50f4240048354a0996de04fc5044b758e7202aa084c00d02112cee0e08b3a96bf411c0e74b3b8c2a2f040e7407b80f600ea59cc47307592c9e01382048ac315843214b21a0962c6e81c8ffa95e709941d64ae195c20eb2578c263047d2b56011820295a7070c568d07320d52b3e36e8afa9523005487f4a7ba08e0742525c019001528ae275840294531a54525495595362a742f08a6e8f9f12341db46ff804e0f4237ec2530022078237dc6390dc91be600c800f0436014a2aec00f0ab91bb630685708c871b74321469f841a07aa2aec21b03c1155e15881ce8a431234162841716ed0e865ba829e873b08340e68397a15e07aa1c7d0ad1049043619187168083006c5d84037808200da03bc9390779014653d8404808f19d43214041808228a403b8047021a15ec028838f079e0f4c200840507aa123420385cb09aa0eac12087d50fa20c343d3908310722554669438f8aae157403b861100a21204086857b008228a40238397048a172c11d86f9080613548a883a1071e11cc548877f073a16ec67143a1808e15a44778a91208e28aa1cec70703a22d7c5e98c9c872f01042ab855d00ee18440288481021a15ec2b685730dfe1bec2ea840707fe148420b82630dda45443e78b65073a18441cb82bb07422b3c37e8d371a7e352c34f8d12959f00ec2dd8d330ad211cc58047cf8f9e40141d78473071f16ec69b4051821a15b40208a2900ee0e3c0284a77895211aa1c7c047071e09e2397c18f02d90e3e30883bf071e42721d0ccdf0076338a1c7c55d0aae001c245846680a304342b6910300a215ec0208a29008e2fdc1e78401080a29e41ea84070b9613541d582410f9e09941868763216e1cbc2dd86ad0ad21b740e08cde821b043403b8a770dfe1bec2e882450b9e101c0208a29008e2b3c1c783ab075e0f5423983cf1a6e0ffc290438f871e01dc37d86ff0b9e101c2e8824514ee2b3c3ea87d10f02420c38381d1055632746828473167e14821c7c0770df61bfc2e784070ba2091453b8047072e0e84567804114520e741c78cd319c211cc29083af07fe1f441e9908316712b3e2dd91510ad223bc1329047075e11cc515ccd31456341253bc6ff0df6174412285cf080e01dc0208a29008e04342b8860d22a212a41e883d514ee16ec8914a7799c6344c15583ab0fcb1f4c0e844b187a6117c20240af88462fda03bc0af0962010453b8037021a336c0e085bb1452105c1318047209640148418b650076350c0288d2f0fca0f541e8848d00ee114a3f2c0af096200dc0868cdb0b76070447790470ad2099437f86fb0fca0eac2ea85cf048a15cc5e581cc94ef010453b8a29006d29de05784b10b76011c53b8400951709140e64a77880e00dc1e783d5021a336c0e0912294530e841c78021004e09ca057c4b1015e351a405c30d0d791f9620383aa815f011c01b8a2919f2009c29086f907fe0f3c1ea80ae8df3010437f86fb0df217542e7823b0ada1af2290c0410dfe1bec37c86bb0a4215b483440af806e28a467c8027008e100420283d3080e1354274848d075634bc54587d08083010401b80470dfa1be40868571048608fc4058573061a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf4120834b02d63c843ba87b589d22ae23bac1c1038a3dd408b8f770a9e1b7446088bb027e239239ec393038207144798f6d1cfe10640e18f5f05c63dd416b82dd022e159c186831b0aca0c747908f770a9e1cf436e8863118222ec0a086ac8cc7090c19f823e8bcf0b04134824302c6080c2b78a71154211aa2f0c269052608fa18bc5330c310c5618d816b05eb0d2c120419d838207144798f6d1cfe070c7af80010ace123447083bd0fb61cec5b2831704c609a413681f1015a02ac5dd85f3050a14941b082f5038207147908cc9198a070c7af8cbf033a0b5c08787750eee0b043da832706360c541c288c505e6227a18bc2c5038207144798f6d091a23841de87dd109e198c18b852f210610a41218439047e0d8c201833f09aa115c2f38f6e862f07140e08e7f022e070c7af88bd11a223e404f8891062e17847ba88f50b0e112c1fc82970c0229ae1138bec8cc7123416281c1038a1b6c33186491ee923860e081c511e63db4463c4191cfd0bd624681c1038a23cc7b682c503863d7c1718f7505ea231c20b83bd0fba213c3248d1718ad231e0e081c51eda0c5e0e281c11cfe045c20c83bd11a222f43ee809f109e224432485e111ea112c14b87df01cd0bd60e081c503863d7c1718f7505ae0b7424688f31eda39fc1628cc9198a32fc000856704c609a40f882c1064e10641de8bbb15061f6c39d8b65015a02ac01d8193050a3ddc18e8d1711c2231c18b82f514d5345e29784290ab610e462984ae91e707140e081c31ebe32fc01388f31a0205c413481f11a1e0efc20e8d1b022a043c0058d170806104407380550025346e0e081c5197e070c7af8d011a1e107424684d51a361fc422b8f6f093213741d24d1b8382071465f81c31ebe3404687841d082e05c4131873d1eee137c68bc4a10749343e68784049a271b743244d0f804e10046558d0d89821e4a683c6070e453406293852f08092ace19186bf048205bc1a68ab291e707140e088f303863d7c013858908420f4a67ec2ff178e1a3c327872299f7096418e8240809708241ea81c1038a049c02580351b3523ce47984d5038a07040e18f5f004e16241e9841707a210ec65f83ff02e2098c13481f119f60e9426f84dd1eee3dbc39e87f108aa07040e284751db133ee0e081c503863d7c013858907a6105c1e8843b1cfe00042a984cd07d60fb47b88d9b01d233ec418873f0156032c0b08e1499f707140e085670be2058470a80cb1112164444a416184b61c5c049834102c243a2479c1c50382070c7af80270b120f4c20b83d108760f5473f8cbf0002100c203817104c60eac3e687390156103c1d283ed1b36032c2098e148e7b07140e081c31ebe20a401d82e31ee905c62c4802702e107e611f836305f634120b8c20305f6090c1b181639a0e090a08bc1c50382070c7af873d03f2045c0b881631eda16241e9417191e6135429a817082c733f40b188e111e6135439e836d038a07040e18f5f19f634040d680ed05c6045c7ba869911e2125447c8f6f0d462ae47bb4d0199fa058c47088f309aa07140e085310a6e23c447c86a31eee1b0c30686091ede12547ba41f98e7a058c0e281c103863d7c0fc824298af1b747bb48f399fa315c0b8853511e5315e00081c5038233ec73f819119fa058c1218263015a1cfc41881c31ebe09a439e836d0a5a06b462b84ed1eea00ec7bb4cfd8382071465f81c31ebe33ec73f841708323db42028401004e32ac2c4852d0f2613041e9473d8382071465f81c31ebe33ec73f8d0119fa34345de80ed00461cf420b841908023db46558a690f251cf665f81c50382070c7af8cfb1a0234341368bbd19fa064473f84d504c613b430c8f7709d63dbc0b18241004603b41348001015a1cf439f90831062115c01d848d1eea0484335830b04b20b02686c163048533f6680817182c607140e08cfb1cfe06440e18f5f000209041218403080a09141318bbd080e105c05680ed0e6e008c0058171207e02240ba80791c29058e0e081c5197e070c7af8cfb1cfe0644000836719fa34040d6816702c60c6c19180231eee100c2028439082e10a42c48bbf040a098c13480ad05821cfc1838831024200ec2568f749a131b7447c4cfd8382071465f81c31ebe33ec67e8d0104d20d9c5de831b05ae0b0267eccfd047d340629a852d080933f619f83670382071465f81c319fa3d7a67dc1c50382070c7af8283038207140e18f5f1a020824137801f0ace0c34684822504460c2418082fb1ee2366c103856b0ade16242c38f6d1eea0f74686882310d633ea686d0b30e560ee401984170192030a684c3670382071465f81c31ebe34041378d07847e3416147833f058134060e281c103863d7c137801f197e07fc67a8283047e0cfc67ec2d7049e0b0267dc59b0cea3dcc31786c50da23ddc36e86a899f311e41d64cf583fe33ce1b1824299d7092c11f4cbf838a070c0dd81b9037e339c65f86e719c6309c5fc8ceb01963154677c01f19ad33ae67581c50386339c63d855f037e06e40dd8559037a221c44280f51126008c076811d033205b2675c1c50386339c65f8ce317f206ec0df86e7184e31ec652802302ee337c44380cb18a9338e0df81bd0032003c10d804c99bf06fc0dc8cd699b7332c1d74cd784de02fa62dc58518b5333e23a8c7a818b031462a8059199d) (q (ReplayFast.packedGroup 6 0x3394674804b04a222943348417064e00042b3824108021014186834106360cf41a1831d080e135479781e51f4200440078e231dce36a40bb9093115a22a445588b90ec21d9c174903f205a21ac03a83ab075e1ab4215827d07c613ec29141178096094445287370096229446683c5014609443ed86690096094445981170022105c1c981c504820d0418d834311a2231c46a88d911ae223420c8db507ca3efa46cc1c51d3e39c46b48e5f1d360f740bb88ae91af032c20c8db491ab38c420c8de091a322f42e843c583ea0f12466c25111971c0c0ef48c7804e32aa462c0cb006523066518400917b111c30048b3801e086c44a45238a460d6c1da48a787b63efa44bc8cd117201ac44b48a58af6012a44ac1e1068a078a413c4ad02411f6e10e858303c21dd600282048e53009c1e9466987260e1c02581c5038609442bd86690eea0d0418d833d068607940ef85d70ba2003c20386630e5208742d582731c463cbc7738da902ee22cc457842307b63e5a3bac251048119a62bd8251002219a438b473783ca1c0e19e82408cd30cf40f243c584a208fa1a3c55d043606762b58204822f0e4c07280e9002211140f28347012902c6007898a80e307140e18fa10dba3e7a025c071038a07040e18f5f033a012c2c383c5040e09a465f826d040a1c0c6cd822305820c9c11388c1022e33246628cfb04b2090419e83430e5217442b6857901620c5c123c6690ce2130c34740b18382236445e88cb11ea23541ac827f048e0ba40584729996e30ec22188ec80e307040e287291c2a070c7af804b0b0e06741e282050e06366c113820704d232fc136822305822304203825904820d041a185d5196e232c03888b28e5307140e081c31ebe06740258587078a081c1348cbf04da08143818d9b04460b0412b800d0e2e0d0420980948e0707040e281c31ebe06740258587078a081c10282091182098c0518e7f0e061cdc0658e15082607040e281c31ebe06740258587014639fc1e2820704c6230410282090e061cdc0658e150192159c3ed87d7104e0ee42f9825b1eda1b6c04880930eea05d476c80350e521d3c07e84751ede182c25386708fb707040e281c31ebe06740258587014639fc1e2820704c6230410282090e061cdc0658e1501921c9401a877504b602423bac127033a0f1408b800702351cde00080ab00661c9439b4703838a070402583db1eda0f540e18f5f0b0e0f1425683d08c930f6c1d543c5838207140e180231ebd012e0e281c103863d7c01183c5038a07040e18f5f04da192402586898a661a62025c689038207147ba819d00961dd4381863d0c76236a3bac689038a07047ba81c31ebe0f1436e8f7704da09a40ce8117197e33ec160830b023d012e34483c5118207040e281c31ebe098c7ba819d022e159c2f988fd106223143958f6d0b120f4408f804b04091c0e46f88fb0c82240a344c649078a07040e281c31ebe09bc13682691eea067465f852f0d321a242c483bf040a1c0c7bb87750fb63dc465b88a719f60b0418382231b36231c47488a5005a225421f80e8918f163c475863d11ad229e46e89010c7a23fa3edc22519f60b02381c1c50382070c7af819d0c921a242c48205077e0f14136852f0d321234460826f1cfe098c7ba80010dba00ec4758831105a1cfc42780ab0c861c0c11382251b3600b45d488a68e0707040e28f71196e163c4804689891a0f1446081c1038a070c7af826f04c63dd47b68d17077a1c0c7bb4649878a23040e081c503863d7c13682631eea06742b388d90c92231c7b688c5077a23c43ed8b650be61b6c31e88f709861dd42b5856f0b061a243688c330d791dd62618774918f0f14460819d11b207140e081c31ebe09b47ba8589195608141e98d010d3223e431e88f70b5a0c2463a48c1838a07040e18f5f04de39fc65f841708323db445fc0270b120f4c6808d0e8eeb08141848c75154a1a2a1e2c1c50382070c7af8f750eea008c0e081c503863d7c0ce88911eda231445f83bd0fb642dc08b8cbf0ace07fc121823f02c60c3418f836906423c847bb86dd11821ab426a814108060f1445d4775838207147ba81c31ebe06744488f6d118a22fc3ba48c5833a045c0e281c103863d7c24684951ede008c52948bf838207140e18f5f033a22447b68117082e01244634775838207140e18f5f033a22447b683bd0fba420c45f8f6f0eea114a45fc19d022e07140e081c31ebe008c07781ff116b0c1c08d489f8032088c0ff48918b122efa3bac1c1038a3dd40e18f5f08da008c0ce81c50382070c7af81ff040e082411283090602088c2b5856f0b123dc43198d9b1eda3dcc1ee83bd0e7b19d4657859a83ef133c5dc419d8382071465f81c31ebe067408b826f003e335c39e81f70406058c1b1828283ef07dc11f866319ea0a44160473d838a07040e182d71ebd179e1ec83ac8acb160c552419d838207144798f6d1cfe10640e18f5f05c63dd416e819d0aca23c424a8f6f0bce19260e081c51eea3ddc2a78d088bcf03bc3da4565838207144798f6d1cfe10640e18f5f05c63dd416b819d058a045c2f38f6f092a22fc1de90990fba135442784030c9210e436d86dd08523ddc2a48ab31e4205040a688b511c60f142b28269047d179e0e281c103863d7c17182d705ba008c0ce8117197e03bc2f3866304c6) (ReplayFast.packedGroup 6 0x73a476c035220e07a2475c209000e00142af839b03720e542ac839f071a06f407a80f317e6307c0ec8b0b0906047424684a9074630aa474c029073606fc0dd839f037a243c4ae802b1362239413188e7058a07c41198c2303b207a460c89cb0f1603dc57948e7837a06e40038005023523960dd81b9133206fc4878005017e26fc04f8c1491c706fc0dd806300ce243a470c3e507b22ff246fc4130baa1acc20148dd8032088c02a88db85fa081245bc43f116d04de111813700a9236618082f9040922161f28675075a22142cd48d7802209840f248d589b2115a469c1a317ae03b4468c16b119f142c0c748cd87de006c1e74449809a014c22487789193106458f47b185ee12f409687b101b922f617d828903e208da45cc2f70cf1229600b8124913b136422a4893898e12fc1e8425f880610742108c430a1613ba12ec25f04ba0b02446c4531113406c1d6488584ca208a3bac42308011dce45e8b510c011d861468cb7117a231a37cc5830b6515762c390ca8a6f1c94019451580460b7410343758a5210a2100c51521d1067610d800f003215dc2c18b4503c61574038c20506d60be401b404b809601c444c41178032003c08b830305fa06740f14117809a1dcc37c40e587fa0f42058c3750a6e06b2038c071009632fc44e826904da09bc11d80b10582045c19e81f10af6077a058c0710096086410080b10dfa0392058c01901620be41a34201809601c40ee821904020064007804c8403012c038821904021bf62bd86fc87ef0f6c55b42018096080465f83f70bc315ec3b043f7809601c40ee8219038a22940ef82f9060a0ad410285890b0e0fdc3ba8db91c6a178474f4775838a22144448db51b7a36ec1ec8774911307142f08888910b07146aa8e311c72221471b41dd84320c0c17e81dd03be00140ce48899d363a8c750888587ba1dd633a88e88bc3032c442888d00622222100c071009632fc2bb821d0b0617842d8877504a2143c11f824b0401143e134823b0a1d0946120824304a2092c447c26d058117860258071197e178412a850e8eeb160c10e8577060a0bfc3ba81e2840309442c1821d0aee08ec5a28201000a0d8c0f182f90581143e10e8577047e09043ed812304da0be444942e984a60ba2038c04b00e2101c200888f0ace15dc65f82550bfe08fc12085d70a1e0d941a182c0911f01c4203888e8acf32dc44d407180e210042b388b9087a30ea45cc071111f012c435c2550af6174a2b3c0710802100c294804b197e15dc4358423083a159c44788b907d60e9428485ce8acf15dc2b3488f838a070c7468071009636a41fc888e917307140e18071080221ac2118e8d0b02107402585770b662cd41158da901d2223e44780cb150e388a435c04b0aee07140e180710802105c7cb8ab707b636a42b3c00f04622cda038c86b0ace14cc20b81c5038622e4038804b0c3222ec7cd88c90b0a2fa47cb48c9809601c443585670a6622e430c88c38c121bba45dc5770e11225e45c861890e315f4438486b80e2012c2b38439112e09542e0886b04810ba611f8241189e0ba2455c57f1875225e1ff8897009609542bd840f1156174245bc28b016e039a455c241047e0d9421c83ff009632fc1a18541064a15ec20986030a1e15c433482c1110e161413581e10852001c29a816c912f012c30486bb0d860d0c19082551191159e025889900e2012c20582551176159c435c1c5038608fc1b2804b197e15ec20985d10a1e388c14682c1067a0d0418d81df03ca3cbc0078ee701d608dc0bb8897164a16a44558f9d0c2a22da2b3c1c3038a3e8411f8365061a101426a85670d8a0d0c355832510d629e4773826510b63e6245dc04b04aa08fc1b288cc914711cc66d4071809601c445183651135228e451824080e3012c038889984aa0902038c40f11a2230c0e281c3009632fc12a823f11a615f428782e905ca388c08b82c10cd201c414588bb119e01ac44c48d3809615ec0258255047e234465f850f05ca045c2a082c1051a1742468c8a3119b0c74464c23f009632fc2bd850f0582221c14681df0ba21b4415e48c391721a243c7840491730dcc1b4824291670dac67948b186e61a22457c401115b10141e783d31153149c686450f8096143c17c82fb03bd228e12a804a914309542bd85d68a6314c45de489d8096226e12a823e8e6f313c13942e98022094c37e82e90e6e0792449c33d05811d8600283e3848208fc0f081e507c60cf43b0488b824e03ea39bc33d0e6d221e120823f0ec30d9439bc289058119a6289818e8a1f045c02581c503860e6417483c507c6388c6d48005000e3b9c33481d9045e0c1c7cd83e50e6e143c0658e8d038607146d48f9b07ca3b9c71181170236068c797818902ee22a4457806f14d24304458473781d61554224818f11a6228407988ae8cd3070c0e2804b07c63b9c0038005078a36a41748e2307320e240ef82a306060ad47ce84790d261cdc33480eb0aaa156c224848b1192228c01888e68e6f1cdc44e889b01fe01bc017874f0fa20eaa39bc02b005a230c1d6806b0faa1d4c0804669838a070c444888500620eb408d87d503461d4c291d0571e5d143e0ec83071116221407980f7110e224c287818e87c7079418081e0878b003c11681e0864f0f941d542e984a6004437e830103c9045e0e281c3022e))) (q (ReplayFast.packedGroup 6 0x33bc47d84eb1952328400e84b901de046c06082630a42047247dcd1507360e3417288fa920706fc0dc8cd291f7157c2a881b9037a0ec4257811e91f331742758c4a8303006c2af81bf0ac606f41f9818100a923ce2758ca891d734541ed820b15c523a61cd8395073e0e345c284eb1839239e47384eb1a2a0f6c60048e799520f6c5f748e590420a7a42ac2a9053d1ade0dc81bd01de21520f4c67f0c5d067e3058570833311d462e418387360e541cf838d08ea2e120c0c39b073e08e400c82348113157c0df81b9037615640de8005000e07a4008800d0112243c4828917030203d407989451262122c314862b0c2225244a582f7097a0cec2818183033205b44a38141030a2fbc64f876d11ea435c108867c830706e40de811c830302240038181037e06e448b81bb121e05b44a3814118e106063b481e8811307a40068011000e00141cd8395073e0e340448beb21c2067c01588e5030614fc27b84fd17e62b84199827d0d6e239c04c813d01b62f2c0c046b797d600ac1ca839b073e0e3487081b9142a1adc5274183800a001c0f48011001a02240cf88e517d600ac1ca839b073e0e3487081b9037623a40c1816d149e31c40a288e691d3001400381e900220034044819f11ca2fac015839507360e7c1c690e1037206ec0c1816d11ce04f463848e597d600ac1cd81b903760e7c0de89b1046623ac0dd81b9133206fc05f88e5137d060e0f4800d01122fac0cf802b072a0e6c008839f071a438400380050372060c50a86b78466239c0df81b911d21adc66b8c468d6f06fc0dc81bb00ba02746388a4d0d6e05aa474c1bf037202fc510809b188d060e1ca839b073e0e3487081bf037206ec4738099027a311c6388183017e05ac3b7879911d22b8c19b827d049123a60df81bb080e08ec04948e7997e06fc0dd8701156a411c20388f90399067e0f48089037a06ec4ae81b912c6067c09e813f12f200144738cbf037e08ec04984071569239e0de81b912c606fc05f896d11cb027c6234769837e15642098160833f02240cf8c71000e06e40dd84eb02d9067e00381bb037207a40448c7102d605b40de896312ba157c0df85590906260427e8183033e027c050896d12fe1ade11d83ff0125067e0dc81bb000e0224638816d09da05ac0de8963000a15440df838d188e03040cf861911f502260de81b911ca258c0dd895d03d2239c09e8011000e00140448c9f11e605b2044c8e503d2003400880890d6e0eb43ea875301fe0aa45fc46b7837a06ec35b895c811306f40dc88e512c606ec4ae81e911ce04f404c801107360e5447483ad0f9a1f543938753006a03fc1408333039225ac044897d0a0210c40c28bcb01b51ade1cd839511d1067e0de81b912c60e343b4915b033e14944c286b7062d239e00881bd0376257465f88e701f230a2473c39b072a06f447349018b062a8a47cc245012523ce0de81bb12ba0e6c0dc8395023a06644c088e981f2239e15c897091cb001400381e90022003447281b9037a23a401588e701ea03cc1d687cd2002046c16288f311fa23e47ff8bf491f306fc0dc88f9073606e41ca8099057228ba47ec1bf0372098c04d80bf17cd239e002800703d2004400688e9005623941cd81bb072a239c5fc48f999ae2f9a479ccbf037e06ec0018701156a1f548238407075a024c07b88f1848a0742474c8e5073606e40dd839f037a23d44d8823311d223ae0f8811a91d306ec0dc899911ca0e6c0df8395017e26fc04f8c5511cf0ae415489ca91cb0e6c0df81b903760e7c0de8bf10056046c4728999136208cc0f880bf11ce26fa472c1bd03722fc408d802b073606fc1cf80f311ca29f4517823303e202fc56588e7813e3132472c39b072a0ae20f4c39b037e06e40dd8395073e0e3447c81e9122e266447f8a15183203cc47a8a2f03b2307a0f4c8f9000e32fc1cd81bf037206ec1ca839f071a30640f4830d11fa05ac48788e9183a23fc5f18149001e23c438041e9983223e40df81bb03d2243c47980f5184e24041d1caf30f4907a660c88f907360e541cf838d11d623fc4728c230746239c47482c517c607a4007878311e3240c60f48e591f223fc60c839b037e0e541cf838d037a23c45f18ce300aa307c47a88e503e2239a478cc1911f232fc47488f3126e23c43d249379202309a481d02d208e0eb407b81ce920303cc7fe48ff837e06f4104802b00aa2f8a47cc1bd037625740dc896311fa23cc61388f909aa001c002811d091a0a7461684a918560eec55787dc91fb001c0dc81bb061a04fc0b58c1c91f70d844c248f1a04202644788c1491eb03d40798bf291e3001466f43a387463062475c005037e06e447843a3874623e447581bf037a01545f188f311ea001c002839b03720e3408e8199130211d46168c6f05c906662af8559033123e60de81b912c6001c0dd816d1306050460e43a391d606fc0de805517c6308c47988f5000e00142af81b90ab203d408e848d11f200ac54a83a3090612a461548f98abe0e6c0df8559071a251424188f789560b9247ac1bf037a2a044ba802b126d23ce0038005037206f447648eb9846001c00281b9037a306447588ed858a046a475c209000a06fc0dc81bd11d624144b188ed11e3098c04f80bf182923b61cd8395073e0e344768be3001e307c0f4878b0f06099482383ad01f2) (q (ReplayFast.packedGroup 6 0x15440df81b90ab206f42468495187218dc25c811f09de098c16282e3184622ec5b383d91861066604d8001082e14840df81b9037a135402d86370972098c6778c71194211d484c8455091a1fc408f90011721060e0dc81bd02d30014003892b2131029e0df81bb0022023a04cc5630aa2026c00083b108510006290844d037206ec0de84d5013200044aa80a7014a009c473891f030611543fc87a702d205ac18688ed17c905a604c800112aa02940cc816911312576131803a833302640008955123e000404c895511fe148447380a70b12009c22684d5055225740c1c19900b2060a4aec45507421fbc3fc830d208e1e9c1208ffb048a0b1450181ca91ff0e6c1ca839f071a307c02c8c4c909711543f7902d208e06fc0de82a9075e212c1d689731266073c03483d511fd25560df81b919dd000604c809b07fe06fc0dd808f000a337c0df81bb0a42113404d83ff011e0044049824509aa00046238199189a212c62a40018132026c1ff81bb037e024c06285630aa2026c214805d07fe06ec0df808f0022001c0028093048a14840dc84d5000208ec0b58c71193e11d4425c2a9109500064488c13058a06e40de800120de24ae246811c8133026c1ff8521073606fc0dd8395073e0e3426a895d0eea09cc04c8c5100b2308c373824319ce330418690bf055211d41d0409981360ffc3ba839f071a09cc290809912a9247e60c8059188d02661cf838d04e611342af839b037e06ec2ac8093011e09140028011001a08cc2418099188e31cc5f5820b152e23f68578a22813306fc0de8099189a2fc4133847514e625bc015892a813306fc04c8475123e24ac105826717cd026623a81bb037a026410589b312d225ac47a409983722f9c47e8099144925ae0de896914e600b447e495d81360ffc290895d19da11342af839b037e06ec2b18559073e06f402f808f002200341198ccd18fe120c5fe83f5041611d40448963923e00b44b4495d99da026c0df81b90376029c615805b195233fc4ae8c2b00b603b4654495d82d60c3425c81b9037a098c05d88ed20b9255612180a502d2252e1cd81b9071a06f4012811b170e0472052c0a500b2017460e40a5982a016c625409b8ed2026c0528c6100b22fdc61849499ffe2f94497c2631825029620084070136148422684d517ee029402c892f07561f44841845503063062497c39b037e0e7c0de83d507b20f946158be3118e006c48cc055009e003c11a40a58802101c2268919014a0eba48cc44d0fa2420c0528454920b0a8c186829e91f3158c2af805f001a0ff45f383e5011102960cc8c46813702945fb809a8bd7046c08f8025095d026e0df81b91282148426a809b0bd6016402e8c39183a309c0dc81bb037a03b40b5830d20a6308c011811b023a0b14246829c91c716ec56745eb813614842a881b903760e3426a8c1518d2016c62584ed0c2e31b462a80ed02d60c342f588e3073e0e3413985bb0dba2bec24684950e523162471c1bf03761b744e38061125d026e29084d504c6026c60a8c6900b6312c2768243047e31b418680c50bd616ec36e8afb091a125483b8c588bd7160c2c08c51100a029a052c57f218a135429085590aa2113430484ef17ee316c05285e9837206f401180ed05c6046a053cc2b00b23162052c1bf03720294615805912823162052c1bf03720294611805912823142052c1b903761da4052830d1985029647386090002238c04d8c6d0bd20b145f290390b76412a04dc1bf03720294053809b123117a630481b9037a31b408f848d213217a42f58afa91c7239c0dc81bd11c64174474c2c5023d239e613805918a9238e2b6857f091a193422b87f1200e40041dd81eb07aa08242da4769837e06e44a04521837e06e447489410a4223a4481876907360e541cf838d0002105c4718b8518562f8c2748c3f0b760f6c55f48e387fe016c29088e91206157c2b183f511ce238a290c8e9120623ec1ff852091d323a402d805911f123a63b48c1500ba23a247dc1bf037242c2290c52111f615fc3b4839b072a0e7c1c6890500b6243c5c2490591f614842bf88f3120a243e30590c4920b1da4474805911f206fc0dc8015017e098c6778401082e06f40008cad19e213b469a85bb0ad2295c8598209158e0ee247dc7690abe0e6c0df81b90ac60e7c0de88fb11d2016447c890319de241447d876911d2016447c890311e606fc0dc855f0ac60fec48788e307fe250600e80c0921f243c2758cb107ba2fba479c8f31a29238e0df81bb11c6250403089f0921f30041ee8d28920b005449b8235001e0fcc02748fb8ed215441cd81bf03720e542b1839f071a06f402e805b182a2e144818cef09d230ac61186190c0223ec20b8905017e098c4878937041208d40f5800f0f16013c8598ba2926f157c0df8563037a0fcc02a490f80b6308c6158c310abe0e6c0dc81bb0ac60e7c5f1823707f6083c1ee89b1027a2852482cc23185630c42af839b0ac60e7c00a80bb17c608dc1fd820f07ba255247dcc23185630c42af839b037e06e42b1839f018200545f1823707f6083c1ee8a9d1526177c54d45218ed20e6c0df81b9072a0e7c1c6852100ba016c60a8b8519de13a461f8c23187200740df81b9037a02fc0608263082e00ec41990ad1ffe0b14077811a8a431da40df81b9037a23a402c88f91206) (ReplayFast.packedGroup 6 0xb5458b82eb151a24f43e48655169e066c25d85250f7d061e0bc81bf127606f44bd85c30b9a2dac5aa806d0a02072c3b78187066603cc584433387360e540b741cb837e24ec21b817d8fd210220bcc07d0372290c09e81bf127606f44bd837d06fe0cdc0be833302f20cec5618b0916de170c5b587fb0056072c54686110db11fee0df893b086e06f44bd855f01be459c3a484b7097a20fc5ae89570bf616344e341cb95862c240df893b037a25ec65f839b073e00a4015802d151a2d3c81081d30efe08e40e585a50c46336232ec6cf08621972109c285086e084a310c1bb037e244c4f3807d04fa0a144dc85c3128d03de0de81bb12be188431189ff139e03dc63d475f8b822922363c43100da1ef43f3840881af06e40dd807d12fe298423d8141146a066c28c86f1037e245427b895b0c2206bc3128627147e28b425b80f505de035a23dc07d14c2256c4bf8611037e06e40d781bb121a265c51a851b03361bc436386250c4e27944e484f1096e0bbc07b80d79936136423d893f0ffa1fec60c875f0f7a035c09746c7837206ec4cb83610a3606fc486895b0abe0e6c0de89ed149213d4363886f10ee21f45a686e50c721a342c6871b13d216a42d38b07135d29864bf861100fa157c1cd81bf037206ec0de8147029a24244ac8a3503361a8c28c835714c226a419786c910de21dc43e8b4d0dca18e4346858d0e3626942d485a7160e2632530c1b9037a06ec4ac86250c4e267c4c98a0581ee326a4a3c1b90376281409f8a608c2f06e40dd807d0aa20e3430b819b0abe0e6c3468965037e06f42d485a700aa2cac563802b0062251a595c1b9037626d409f8a16961f2a645874b1780560bcc06f817d05a92c3e2af839b0d1a06fc49d81bd12f616a42d38a8d160f01540158ac798221b746064a998ac60e7c33f8600946b15441c686170ca21c8a4abc07d12ae2db2504c07d037206ec5044a0b86ae1b92503c55f07360e542ac80f501e60af42428b0693ab415c389870092af06e40dd8a06927b01f40dc81bb165628d40a089d4923719d450545c78b8e246a344c5870ae10aee36086bf0c121a2203ec07d0482100c2e68abf0d7d05be12a82c280fb01f458781b9037605bc15d8cb9197a16ec65f807a857706e40dd816f0abe0e6c2b1839f127a090412a8c9f0806172c15d85870afe16146508cb107e608d465483d915310aee0dc81bb02de327c2af839b072a15641cf838d0e4615c465a860b1706120465282bb08e60aac58b493d837206ec0b7824304c624f462581b9037605bc1208255193e0a0c6508cbd0b7610142118417195232fc0df81bd151e295c803820904160ee45638bee927b06e40dd816f197a15441c6861904861c5c60e839b037e0e542ac839f012e09cc2c38723194a150465a893d01962fbc6718c9f055609042018245080e172c0e885710efe182c1329075170524fe2098402927b24f434e8695127d24f649e86a312ad2cde2a8838d0c312cd62ba867f0b612c7e24a807695f70e6c1ca82bc94cf1864514ca290d3a1a5c5334a299452290a556c1bb037206f44ac84b3097a268432989a694c71d7c8958aac832f065c21b8285076a0e140bd875d0255065e14281968e430a1425e82f706761c840cbc197032a0e143a4875d14c51c8619d8503086e0a1425e82f7076a151c0c9912b0e4205dc0ad4aeb8372290c0dd836106b2066c32a8b2a955f1d743a484bb155d2b862af81b905e60bbc50b8a330c521f22559c55f073606e4441887b0dca18e434586110c4a2aca329c551071a194c34c4acf837206ec1a88357146e2b2e32a819a8d9706e40dd813f0caa066c0df891d086e0cb42af81af0e962bac5418a650d7e18446a486cb10f21b8c38f46558aa20e3432a8698957f15441c68ab78d322a8c30c4ab38d962992557c02d086a2ab6097817701bd2a8e30486c0954318a44ff4a87837e06e448a828514892a160dc81bb148e05044f549ed837206ec4f6495b837206ec0de895b02822582531c72102ee04aa503ca07027e298a541c13f0a0629924b2c1b9037606f44b2813f12bd2a060dc81bb0d461a5c5044a49837206ec34a89ed93da292253ec495155929ce4d987e1077129c644983a494a71f343e8900721060ee46128454949b0dcc13985870d3128be00483cf07a60f54512c48d11192186239886081cb262c0724a2187b22a12501c4cb027127c61378202938f0c14314868e81d70a4407549bf80ba000a4d9c1c30005262e1e8843b07a526261a282b88e47180c39149858c121b0a21cc403087210124c1c40b145525fe30286d10d8125f621e860092f3181c3774975a1461d3c81c8101028e0a7a4b7c007221925b61d687d1210606624b5c47312ed25a6138826b0581255631683050c690576003815d012924ae2a5854d1311247e15488ed83a22266176829e90970c34120452188721834624860d15723264234419988ea11520b4c00d202d029e22a90b90d55026e30286d10d821af41b9878e80031484226855f0ab2120c0004099861a0e82000c09909aa148404d83ff0002029c42580010136105c29081b9037a13540b481989097105c1cd81bf03760e541cf838d213212340c1808f183e309c15c8c1908ea212a0c1c1b9037a0014003811c814f000404d83ff082e148426a80a70132060c0cc9099089a)))) (q (q (ReplayFast.packedGroup 6 0xc441c2832b065226e44e785c902de192c17743118376036c4f3807d03721bdc3788be1128e066c35785bd05df19442b84197837a06ec06d895f05d60bbc4ec89cf0caa05ba0c3c17b0376036c4f3807d0372268c0a48355037e244c50481870a7213fc0bc8abf0336065c1a980dd0e820c4443e86fa86a706f40dd895f037e244c65f802d15690c460bc81bb01b6279c504832f0de606e44d18355037a257c2af839b035e1d0c3a4845b070a1b2417b86110d16255a0cbc1b90376061c06d8a0909f627fc4d181bf1226157c2a885630ab2025c05089fb0852009435b8482830f28240c381798d2215441c681b9037601f450480db02f2279a0c3c1bb01b6279c19786f302f606e44d18355037a257c03e855f073606bc366886f10f221ec43e82d505d60bdc17789d912ae273c32a819b0a4a1b9438f8639096e2a84345417b8376036c4f381b913460d540de895f037e244c03e81af073e151429f8431086e10ac50c894713f617142e08a09137605ec366887b05aa0bcc17b89b512ae16a44be417b80fa15440dc81bb071a1a440bcc69701eb18640cd40db80fa06e407a8965027e05e40bd80db06f20c445678957097a061c5048a830e8e21d43ac812d00fa03d409f81b9037e24744b2817902f6036c1bc8311030e2a0c504874710f22abc5278877169a0d4c5138351146e00a40158a17117a16342d5871b128d061e03e80f512ca04fc0bc817b01b606e40dd835703360d4c5138351146e06fc48e832d030e251c0cb898f0b9215441c681cb8c321a6433090ca832f10dc03582490f361e543a4883701be17ec014802b0b1a22f450b41878aa2158c1cf838d0b7a180430c87090d3105ee0df81b900fa03d409f891d03761bdc379894714ca17042e18a51012601b45ee4179837e06e403e80f5027e24742a881bb071a09f4142898f128e170c55b81bf037201f407a813f123a0a144a381bb04fa263c2e28a5100da170c50486bf14521c5c61f40db837201f407a813f065a25940d781bb072a156406d853b0a7a12cc25b84bd0976297c52e8957149e194c570819b05aa2acc3488a810c4a150206dc1b900fa03d409f89650376036c17582f705de28dc4ab8a330caa066c0b78a0915061afc540874710f221bc43e81790a3e297c32c86170d96251a0bcc1bf037201f407a813f123a06bc38f84370dca251c31c861682df157c1ca85590e96189c4c2854081b706fc0dc807d01ea04fc48e832d12ca157c0d781bb0ac61c5486f83850fd21d745578a4f02de036c0bc83b5150614040bd8a19025e1704014894707fa1634109417980fa03d409f81b902f2293a0bfc5ab0c0105e629c8097037201f407a813f037e24742a881bb0ac60e3420d8a5508520efc1e08a5f0a3e066c30c86990c121b042e38a5100da102206dc1af01ea0cb486f816f05aa21ec38a871d037e06e403e813f123a15440dd838d02fe036c29c806b00da263c50c85cd14121b343488a6682df06fc0dc807d01ea04fc48e832d037610c421b8a19128e17144c7806b18d503d603e81bf037206bc0dd8563073e06f4521897b127605e40b780f5030e255c37a84bd086625fc59b819b06c2065c0e58b6a82ff1c541da871d02fe036a219c1bd12f6061c4ab84bd0dea03d40bc81bf127606e4521807d035e06ec1ca855908662dac3908285086e065c5b7836103260d741ac854103361ec456f893d0d5e00a4015802d151a2d3c2d288bc886706e4521807d0aa206ec2b1839f071a10cc1b0819b0c02186434c85438afe13f630490c4886706f44bd818712ae12f407a816f02f206fc49d81af0ac60e7c0e5c1cb0707163430041cb8dea201c33e8b6f10be170c16a827d1585061e07a816f02f206fc49d81bd12f601f42af839b035e2bac0c38bdf0d1e16341098b6b0fee169c5468055005630220c3c07d15d603d40b78179037e24ec0de897b0372290c0d781bb12fe2cdc0cd86f1030e2dac142819705aa14f425b887b16ba1b3c3128b6e830f06e40dd807d12fe2cdc587819a81eb05bc0bc81bf127606f44bd81b9148601f40d781bb07060bac17b82ef127a255c5848655033614940c386270c5228245ae8503096e03d4367880910f201ac036871f1586286421b85c516d5061e0de897b05ee255c175893d0abe31f20b7c1bd12f6157c308816f05d60bdc49e8c7d12ad05be1ca8611037a25ec1cd816f01e60af4584416f837e24ec0b78ac304fa05e40de897b00fa06bc0c385430a7a12f421989570ee22bac1c24187872a1564308818716de15040df893b02de2b0c035827d037a25ec2af8563101a2d3c0e5853f09fa459c5ae802900562a341fe84810c1a16920e5c1bf127606f44bd816f158610cc3b687590255061e0e5818712ad0cce2af85590915072e30881bf127605bc561827d03962dac3798179037a25ec03e855f073606bc3478aeb0fee169c5468b4f05e62abc1c241878c22157c2ac861309162d720b7c611037e24ec2af839b072a061c504816f05020a145468b6b0fee255c30a9131161105be0c38a090a0606fc49d81cb16d617145aa843100da05f40df893b030e28240e58b6b0b8a2d5403681bd12f60e6c1ca876f16fa05bc58441cb8a061bcc0bc81bf127606f44bd81b9148601f42af839b035e06ec390843712ae1a3c575858d0e3620fc4208b4d0e92) (q (ReplayFast.packedGroup 6 0x10dc2a38a630d3218640148609046e08e42c386ee825306e406d8551071a145c52086990c32196c32f83110d8103de2b1839f0c01035e06d807d0abe0e6c0df81b9035e06ec0de80f7028213dc0a3891512c2291c09780d70f921a3c3fb8a390b1a04a45228a8709761bdc38d883f155e1c7c1758519159624f206bc12f01b601f407b81410372051c5238563073e035c54385a90c01035e30880f700fa036c0a381410372291c06b89ed067613dc3678877169a21bc43e81bb12fe2cdc0cd8a490a3204bc0df89150abe0e6c0a483790dca18e4346858d0b5204a42fd8a448293184407b807d01b6051c0a081b9148e035c4f6833b09ee1b3c43d8879037625fc59b819b0de204bc0d782d502920d6c49e4149837206f44b081bf122a157c1cd8aaf147216b4346865719f904be06d807d01ee05040dc8147148e06f44b081bf122a13dc0dd8a13005604bc308897f166e035c0cd89ed14920cec36788750eb2200451f8629145a03cc64d412f80fa036c07b8147037a06e40a08a470abe0e6c345868f0afe4314327864d023d04a621b8435148a169c51c40f781b601f42af839b037e06ec0bc847b02921a3c07b812f12b62434094817f086e10d44f485a713bd05fe0df81bb121a26bc015828102fe0372094c1bf037624344d7802b05020bcc0dc89970736157c347858d035e0e5404b809f0142064c4de89e3030e27a437b871b042620fc420875d160a04a410b81c7055e0b0c4e441878afe15442b1839f071a169c1398429095a1bfa0bfc1bf037624344d7802b050206e44cb851b0736157c347858d035e15640de8749225620fc2fd89e90b4e01544ef8bdb0976151c278848b13c904be1cd855f01b611ec347858d029218e403e81bf037206ec1ca81bd029a24244ac817f131a0bcc140802b030e26942d380551332302425d8435032e1e4410b8215038e072406e87450eb204bc15882c3132507260f381b903760e7c1c6809704ce09cc4c84197837606fc0dc8909086a06f44ac84bb0aa2158c3a487bb01ba0f9c04b83b1083210a44ce4187837206f40dd807d01b605344ac81bf121200ac14082f3029e32fc0d786f7086e1c6c41a883f108221f43a48b0501be085c851902f0e9e1cc40c38aad03361a8c50541878eba0bcc38f812f09e613c482b81c900f103de03e80db02f20e6c2af847b0d1e163407b87c9030e32fc0df81b9035e06ec4ad890d132e27a44ef814b0a361bdc21b871b097620fc38f84f309e2413a0c3c39b0abe036c23d868f0b1a01f465f81bf037206bc0dd81bd029e05344848959134a266437b84370e3612ec5a680030faa05fc3df84f315e905fe06d807d037206ec28c85170336194c4d04179837206ec542814d134d052606d855f073611ec34540f781b6157c1cd81bb01ee27ac23d87f681ef036c03e855f073606e40dd814d134e29843fb40db80fa157c1cd81bf0376036c4f3891301ee0a0414289b5128e05244ab87f70b522a64346414981b603dc03e81bb13ce06fc4898285128e05241c081bd12be12f409680db01ee188450481bb037e244c13e89b900fa279c14289470b8a27e427f837f0eae116c0bc86cc82f706540b7d15d025905260dd81bf12260a044da81bd12be158c1cf802d02fe27d207bc1b90376036c4d181bd12be06fc48989e700fa0e6c1ca839f030e0bbc04b809f138a0f040a4837d06560c3c19489b9139e05bc4ab84bd02f604b4014802b005a26d44fa81d304720b0c07b85a482f706ec06d818705de025c0dc89a3037e244c04f89c50782279c0a48329139e05bc4ab807d065626e42e189470336106c0ca817b06aa1d543ad887d169a10cc2fd8591165505260dc81bb00fa036c0c382ef012e268c0df8913013e27141e0819b0de2106c0ca89e706aa06f44af855f073606bc0a484b312ae065c1d38b4710fa1d64372812d0c7212dc345862513fd12ce25e82f70f810f062a8839f071a293430c83118b8e100a0a4c41b0376036c0dc89a3037e244c177809f138a01f40ca8097030e279c0a48355037a257c65f8551073606bc1cf8029005600b44da89f520420c444ab86f505ee0e9c5a3887d21ae0f04219819b0d5e29342d286ef047110ce0dd839f071a1b9431e89d903e209ca20dc1bb01b606e44d1807d13ce052465f841a85df06ec06d89e700fa06e44d18149197e0bbc20dc691166e066c350902285df06ec06d89e700fa06e44d18149037a257c0df8913197e0bbc014802b136a40843bf841b06560ca44dc81cd139e1ba40e982831899106e0de81bb01b6257c0c381bf12260bbc01589b5005a27d4188895705ee1bd44f3807d0372268c65f8149204200a41aa855f073606bc2b1839f070a2d1c3bb90d70782106c35785a507f608dc11c85890ddd106e0dd80db13ce06e44d1835500fa066c29281a0878306f40dd80db12be26d44fa831112ae0bdc25e8823037201f465f83950ab215043088b370cfa066c1a9cc030b310c460de81bb01b6257c2af87c912fe189c31289cf140a27fa177c18702f606ec06d89e70372268c1aa81bf1226157c1cd81af01ba1d24177831112ae1a2c0cb874b12fe273c5f0832907090c460dd81bf01b6244c0bd81bd0f62257a177c1bb037e036c489817b01ba1d240de895f05de1ec44ab42ef830e06ec06d89e70372268c1aa81af032e) (ReplayFast.packedGroup 6 0xb5443c828504fa1c7c4d2898f086217144cd40d981ae01f406d8081028e06e40de81bb029a256417b84bd037e242437a81af0d4614641ab80d9135213d419786cd10f221ec38f82d5086210dc13e899b134a17144c740d981020d5c06d85190d46035c03e8147037206f40dd814d12b20bdc0df89090dea157c0d7856301b213cc4cd85c10b9a26944c782850656084c16a858d0b1e220c4cc86e50bbe18ec1f9899d077e268206cc07d01b602040a3814d01be0d5c28c86a301ae06e40de81bb12b212f40a786f5035e03644cc87af10fa1f6437286390c76268407a844d09b503d60dc81bb197e157c2a884af077e26742f2902281bf06ec0df81b9121210c421b899b0b82269206cc08101b6146406b807d028e06e40de81bb029a256417b84bd037e242437a81af005a10d40b7408181ae1bd406d807d037e06e40d781bb12b612f417b80810c2225fc06c814109ee245459b819b0a32037c016843502fe03d438f837f04fa21e4367898f0b8627b206fc0db037206ec03e808112fe03640a08b37033614640df891509ee035c4ad84bd0dea06bc36380db00fa03640a081b9037602044bf8b370336146427b861101ae256c17b84bd0dea158c1cf8a3b01be03d42e089ed0706201a07ac1b9037e24540d78a45150e10dc09740df837228e40df8915097a1bd42af8563005200ac509817907f9036603e80db12b632fc0df81b9037624344cb814b01be00b406c84f31569036606d807d037206ec4cb8cbf037e24344ad80df02964084016802b010225fc59b819b06c2146c30880d705ee12f437a81af01b203d442e885f0e3e0b54218843713c227a42e285c1137503d641182f7097a32fc1a9867c81b306ec0df890d00fa036c4ad80df005a277c01589af0372265c040897f166e066c1b0851b01ae12f437a81af050a09f413b80d913d226dc4de87af0e3e16ac2e1916b10f227b43ff80f681bf06e40dd807d010225fc59b819b01b6265c28d81bf121a184406b895b05ee12f437a81af01be03d44f4812906fe09f44db85c50b86278432e89ec825306ec0d7895b037e24340dc89970a3603d44f48361032e10c4094875f13c103d61428437032d037e0dd807d01b613d427989ed13c203762e682408103035c03e80db12b60bdc25e86f5037e06bc0dd80810a36050448680df13d20a1421b80dd136e03d40cb84f509e627b42e689e081eb06ec06d807d0102050406e89b7037e243406f89e90a36035c4ad84bd0dea157c0d78563005200b44ef80f513da17344f084f3020616341fe40f581b601f404081410376256c0df890d005626bc01480dd136e037c4f48437050a146c06b82f7097a1bd41cd81af073e13d4081854701ea163416a8239066a074c4e440dd80fa036c06e8081028206ec278833313c903760df81bb01b601f40408141121a037c4f48437050a146c0a580d712b60bdc25e86f5197e06bc0e481030f5e151c38f89af0b1a45ac89580f5070a0cc406e80f7137a177481140dd82f6037207bc0db00fa052c06b895b05ee32fc1cd839f005208dc45e902103ce24f43d2829f05a503d606b807d01b6256c25e81bf037602040a0890d01be27a421b86f50a3606bc2a3912b0206163417b81c9135e0a140c9835d06b203744de893d005222f206fc1bb01b601f404081410a36035c4ad84bd0dea15440dc81af071a085410b89af01ee151c38f912b10f20abc4db80df13c2170414080f513d90abe10a81bb07360e542e189ed0ffe44c44e440df837e06ec486855f0ac609f403780df005200b44ef85ab07f90a0610a81bb0b8a17044dd86cd13d903de06d807d010205040dd8217135e06fc486843513be16ac07b421780fa036c0a08215037e06ec486851b01ae256c17b84bd0dea15440dc81af071a072421889e10b8227b410b80f58d221a5407a4217828206ec0df890d035e256c28d8215039210c44f085c113da17144dd802b0d9a21d43ac812c842b06ec27a84f313da17044f041c980560a040cbc17b0a8e44ac06e4129837e06ec48681af0a7e10c44f085c50b8226ec4f682d510f61b32040c0d700fa036c4ad82f70abe06fc0dc81bb0ab224544cb8129142600ac0e48197086210dc51d8a450b8a263c19b806b0102122c51f41c9837204a450981bf122a035c06d807d0aa20e340e48431086e28ec52286990c32170455141c992b606e40df891500560a040dd899709ee0bdc25e86f50aa206bc1ca8559071a298c43d88410a8e135c3a389ed0a821abc0a48a4501ee43140c3c57f0d3105262c8871a825306e40df891500fa06ec2b1839f02522a1c13e898f0b8a28ec218819702921802094c0db037206ec4cb84f7037e245406b807d12b60bdc25e86f5035e04a40cd851902fe28e40bc8187032e10c421b842b1476291451e85c50b8232dc4c789ed143e0cdc366835f174d065e03e80db037206ec0cd81870a32265c27b80d712b612f437a81af072a156438f88790e8e27b42a086c30c1a281c0ad4187872a15643488541149105e60dc81bf122a06bc2c685ab02f105fe0168435025f298c2a3412981b606e40dd899709ee06fc48a80d700fa256c17b84bd0dea06bc094812f0b1a05240bcc103148905262a8838d0b3e1a6427e8618825f06e40dd8997037e24542b1839f025e1804522412f8aa20e6c0d7839f071a))) (q (ReplayFast.packedGroup 6 0x152c24546cb80320812364c22304091b1e3ea83ac8d6f1c3c14f46af80322eda351c3610bf7104c2fd46a19d5a19d4754433f88ce0cfc2354695851603a2329c6531cce0aa4750433f8a0a122a049c33f012519f60e7865d96361df22d3c3730c3105d60ba809488630f6c6b743c387461e8a1b0c5c108620f0c1b08eb30382398c2d3857317ee10742dd867d1d6d0d86218865d0ae631940e0893f06c216ec760817104b61c5c35986608d1f1e043d3863a8cfb096c38b8c3b11bd197601384310ad6194c2b9865d0faa1f443c087cb039e074430f8209048a1b14101866188261d842ea465d8ca6009c2b583af075a101c1ea819b079e123432e87ef08a519762b590470f8a073c0e8861f041209143628203196e175232dc2ab0c750f0e1e18ea70ae62fdc75884170a41196666583ac87870f0c7558e670ae63ae449f83d909aa25b21e1c4870b8210c42b98413127e13541e18e611d520ac40cc87ef0b2b411c81687c5039e0eb42ca861c878707040f38653161a19641d0836108aa301c34d832f0fde13fc3669047205a1f1443a81cf03a20eb430e83c304f60f6c1ec88528cb3397c74f819907b2222232bc265164619561d7835f08a9194e15582b11cbd1936439861e8c971dfc3d2863b839e18a61048ba51ff518963f787f9208e185e3d3891e8863185c3128e831d0e396c02584308c4b079c588856b0b763a2c2b9825b0e2e1f7c134877311bd188611380528c2f3a0c0258e871cb6185c74480df086216ec745857317ee096c38b8cb711bd10c62b482650861185e1ab8e80886310c407a46158b7639aa309c1c116521e041058a9709ee295a2fdc403080213742718429087e17960b084028bc3125440c45a78562412c2b48b290f9609943c0861d075a169c2ab45dd8efe155a2e4c02507d612841e845c78efe073a2e0c5c10b79169e2ca85a68b8315cc5fb841d127e104c38b825b0fbe30ec62782730baa237c1c980dc8b7b104c5fb893f0a5210a42aa843f02c1169e2b98eb08b4b15a413290870863135421845618a0a1434201454785a20a722a2cb610b2514fe6328479188d0de61bc835b1d650de623983788a7b1354201453b824e00d229cc49d08cd14ae8598b2300a30ef420b80508a4b0f640a4452187b2147e5ec83ac8a3703bc28b451987b612d61d684b50775145e006908889f7082c54b81eb09ef09145784357892a0d5a27ac1c106c113ce20b81ae89e313a462985210809136e28283a489af006c1f783d08977129c23344b784162d7c3cf44b3895a122601283d0890f12242a984868963098c3ef447b93662ca222dd0ad16e210de4978ffe886b0a7c1d087a5086713541328431a102100a215c2c508371b6c33843fd87b6082c5f943e787b60f0652983ac870b0c4c26c829c870710441d2438189de01ba1bfc2ab06fb0c4c26c83a086f722a4202437988f2398a1bbc401080a101c26a8cda86c3421c5e4835f89aa101c201435d87aa2ad21adc47308ea399a1acc47306af114c3f887ef200e40b41d78c2107790d560e28b2086a716ec2b041038dee040a1a3c1c50e190cde0e09044866707144df41178436045a195c56f09610ca60e0902082b71bd40ad430f84da33d2177c0eb190905c60b8889085ab09a467542d38afe2cd2157c01f13e10a1e12a85e0850b12f445c428181de29da13bc57f050d085e00c8346842b15dc3ed42138a061d1a06fc02301bd072e01286b68393162439441af8b0223320cec57b11ad066e2c486fe832f338c0ce4187899a1f220bfc30b135905ee2618c7882f3112c631416f80462ac20a6c4070801052e239814996a6125449c412f87ca0eb2094c5890ae103de2be82b703bd03d623b908681bf161c171820681bb14242a040db86861ac42a040d987320e4c15c40d78a561862040c551071a061a03ec57f218901be2a881b903760e3403e80d903362adc0dc81bb00fa03640cd80db010205340a380d700de145c4d080dd166e1abc2b885c9048103762a8838d0cbe1a6206bc691166d01be0dc81bb00fa03640cd80d701b602040a381bd029a256425e81bf12121bd42a881af071a03d41bb8351132a03dc03789a90d9a21e438f842b133a0aec30c406f81ae1bd403e80db0102051c0a681b9037a06ec4ac84bd01ea0ddc06c819b06a2265407b80df0f3a0dec0df89090aa20e3406e899b00de263c2e481ca80df01bc12440f7837206ec27a84f31352266c2a8838d0c321a6433085c681eb06e40dd807d01b2066c06b80db0102051c0de814d12b20bdc25e81bf12121bd42af8551035e158c1c680f501ee263c19580df09ea13cc4d4899b0b822694109858d0b1e266430c86990b8e16141f940df90f606e40d781bb0a8e1b3406f89a881ef06ec0df81b9121206bc07b8547086210dc4cd85c5134903de0dc81bb025103d606b807d01b602040a381b9037a06ec0a6895905ee06fc48486f5035e03dc4c780f5025313d427989a90b9a266a07ac07d037606e406d8081029a06bc06b86f5028e06fc48481bd12b20bdc07b898f01b2066c25e855107360e7c1c680f51352037c3df8b4d0b8617244d28285020605241da858d131a0ca430c869913261abc0e985710b0e08d207bc32b04fa0b5207ac0d700fa036c0408147037206f40dd814d12b20bdc25e81bf12121bd40d7832f0d9a) (q (ReplayFast.packedGroup 6 0x245623c891493db04040a1829e936f03bc4db49eb827603c44db49e98ae63b3a4f3c5790ae63c4a4f2c57b1c2927863d387ac92933b14489c05b1be11d2e85687a712910576077857b02ba1d2c4898f6e82bb15ec0ae89e100b61d2c48989e381da3c924f0c1c513c2000c3d649e18af61d2c48985731f05277e15689cc82bb1d2c489815d0af638624ecc05d1c1527562bc857b1f0927264d987ac934711e42ca473581da3cca03cc73500f125d60768f4e90fb15e42b98e4c8e9703bc43e874b12ea268a4e2c0ed1e79268e3a589a313911d2e3a589c505561f6c3d649c590fa27144ea805b1371275648980ed0af23d3a4e2c913137b15e478649b781da3b323a5c9bd11da1d2c132875110fa07044db90208e97244c3a549bd90fa244c07689c500b626f44dcc2a9134b07044d2487d9226057443e89ad81de38ca444c0ef1bf121f607789ad11120704489815d11da03b46fc8e0b0316379443e8e27041a22f43bd877d200240e434f892f0f4526b6077891302ba26b2444c0ef02ba244c4dc81c101da222470549cf8a7e21d24dcc0ef137126be81088ec93470704489853f0f5a000c4d180591d3a21d443e8f989347244c0ae89af00ba268a4e4c9131351271e2b985791ea927167a685751e9d26f678685751e1526e672385751c8925d60e08913137a1dfc4dc87ad0ea6000c77b847912e926f60e0875104ca408477b89b7856226da4ddc479131d26e62b98fc6936f11e40808067075d26d62b98e34935f381c0788e32935b15cc72249a98af215cc7f449a78af215cc7e749a5a042220a444c53f1112268e43a8de510fa389a4d0c263097126763a8905693370164736499980b6201a489c44d1225265e23a899588e63bea489c5731225263e02d81c1056227524c2c0ed1e81244e4898985131e11d40ae897b0af2121c2bc857b057e3f3c7b880ed05623cfc4c9c2f512c9263e77c804b131d264602d8002931f1eb4076800300b63b224c6c5791da12616489815d1bea11d471a897b87b21d0a4bac2b10e0e0194080496d855a25960bb89cc85eb06241a082f4922715cc489495f8f161e944a4414d829a29ca489c57b12be244c4b283d90af221841e049659dbe11d40768f2700b6255a4afc91302ba257c1ec85790782258623a84731bf91d0e3a1874092bf05742bd8e1a92b70d7c1a34957838a251e82780031277101c3fc8b3f080524e60768ec6923b0aa46fe49138ae6244c48e88ed04ca24e42f3c4730bcd24e60e2815d127a24e248ec91d0af214fc49d493d80b6408249dc7bb1e2524e63dd8dfa923b071442f88830af23c4c43a88891dde21f432949138af215cc3dd80ed0ff6244c768491595e623b2489c47311da0f64579490d8f4a0a7a47cc4e908090e8e23c83a28a7f0f6485982650a7d237e4fe88bc82bb02540788200812b15cc2098bf7127e096c38b87df02ba14a465b809511be13ba1d1c2ad0745116e22d8b288403001c2b9841317ee096c38b87df196e0802476c2ab1105235e545823e919b13b420248bd8552073a45cc9fd039d22d602e902291130f6402e89bf156a1f84442c40718360ee2441c77f0f4a23b23d6c3d90fc21f5429fc3b918422b72285c2a90a7d104662984e9080e1eb204ac0070822100c285809490fb00240fc487ba04221d243cc20d039d21d6106877f0f1621be0e684f70d3d217e3d2877f123d217626a83a090a70174199853da09e1fe4203853d033121061ec8473078120fe3fc8198906f03b4764483581da3b12415c4d5053920360768ed090130f6423a83c0900f000c400c7e10ff201423ffc0ed1e411ff60768f268ff703b476747f78f9a401c3f2c419077107e666f856b04de028c15781f905051f6e3c087a711d91f665ec86488f9309bc06f47c184de08fa048c00704162a5c04880328cb311cc32c47bf809e01341ea820915c51eee23a87b18c4a066426a8403080e0ebc3ea86178f02185a3d7c2e304091eb6202841717d11e6e82588ef208e40e448f4791855a03fa0b2c00907fe05940604109800625d43fc8454811f03840038403011e04223b7c2110edb0ca42e3475f8ae63f823abc3db19f11d561ed83b88e9715cc78540c987b6147a047c50b011d024612280c901211d2623984751e091d1e2038b008e8b098c5c84743882e147a3a0c47506ed053620b814d1569144e25f8482811b0234048851321d10fe61c183a5083a10021f4cc0b0c3903a61fc80e907d216da398c4050802149c28384ee8e5310841c147218012001c1f780528e3f06ec0df808c88630f64218471d88d211ac25f848a8e371cac3bf470f880214a4277470d868a1c0a2fdc3d90f59170604283b88a7f3fec41587a1048a400456c823e869f0afc1a743618fca0eba1a7c5c106c214fc2fd8379004e15cc2b5841317ee24fc27584dd083a108438683a5000e11840cd83ed188643a41a7834b07261dcc2ea46ff8fc20eea2fdc5fb06f110361b182c0870710341c146a386c61a8a24cc56d0ad61262351c3651121198635986fe8403175404a834304010d862e086a306c215cc209893f18a61374330470d8ada15ac005870d074a126624c889308cd1c3647c8c608cc3096c38b87df0cc21bfe1a185408df7084444246e9880a10e464843a387460a7a372c02305ae22d410246d985820b6436446cf8a92) (ReplayFast.packedGroup 6 0x70c45a41f783ee037c34b8c5b085b14d45de43518d8a0c461518634819f0c4c0c640958ad615b40ae80cf012a0d440768ef51d962ab455785730dde3c0c76d82ab06fa1654784879f0fde1e8c22a830d09aa1b0418886c287c311cc550435181de3c0204ac0cf012a0574076856d0ad61bbc7918f3b0f76051607680ef1e8d0256067815d012a05142b98fbe828b057404a80cf01de3ef423a856d0ad62a6437785791eda121c15f82b10b2a1fbc0cc84d50806195c20385bf108e2acc5ca4095819e057407783510ebe02541f082ad08f2220c3128751033204040a2814702250f862b98fda86a303bc04a87bb019e05741f08af2812b15ec0ae80cf01de2c6c23a813b0af2025415f84871546385c17a896c84030ab47be41db8f3e1f144bb417590be18943a88a130331033e0678175106e033c0ba8a2d0af2265c588805d03b505d610080cf02ea15cc5144175819e08044e2847502ea002454180ed156e0ac42168a45041a211c79789770ce23d0a100c0cf01de080402d805d150602546f0420184020d4234bcc5b03ee02f406f4351819e03bc0ba81c70af228cc243847905620d42338c56d0ad612b40fb82e30161118623a904d025d10b60ba85570f022cda1a8c5790276025415f89931359080623a81db94ca05d606781750af63b620bac0cf02ea15ec3ff41758af6033c0ba847500962a0c5428e7e82eb15ec51c40cf819e05d44db80ed0af620d44f4898d08e60aac52a878115be073c106893882eb05d457180ef01da033c2b989fd03b611e40ba82a90ad6245430b83d5109212cc4bb8f5083b7033c2bc89f082eb033c2b58175089a11d459b8a45145e1d4c3d3884704021844156892d16f6121c08080ff01f60a7c30e82f706a212f40ed434f8ada15ac256866c83b70c34281832f0de6090c12081db01aa0c643488697163a06161b9831681ab1ee43d9875d0ee20e9c096818501aa017c45b893283b7076c15f4201819e15b42b586ef0af2287a0bac0cf0af6278a058c0b10ce10426003871704b60c3414f87a50ea209940808175075d033e10080cf158e15b42b586ef0402033c2398a55150604245a340cf821227d40e389e70402113409d81c50ad600242bc8095057e322c4568c8d191e37f443d88af1dde105c4f6817103ee098c1368269116e3c6403d8f1b19f60b0416b82050412088c1838d85023e0f9406583bf019e24c213ec2d70d91033e15282a700ba0714380902f12ae411c39d847108de073405680ab0326065413e8715076a1e6406782488403042457589bd0ada15ac3778b0d13f1044e0e282ad0d6d0426089820108ea07141568108840315ac5418b370c2e15b4377857906663a1a089c56b00121d6c3088479055a080450481c7141623b448a82bf0faa21243a883d508c20ebc30e80fb20ae03fc08083d1147610b428084090dea12f41a781130fce28c40ca87bc84030f841568479027607142b6856b0dde08043f4805d0e022cbc38989d5a0ae38623f4c0ef16411d6e0e289d50552220c0c580ef15e10f8615684790c2e23b448a87d510921d441ef83e107ca0ebc30e905701fe040428082f7025a10243f4875a94ef29dc22941f785c612b40fb84b2968f0ccc72d4aeb81de2baa59fc30d17c927b6541856b001206e4457817108422ef20fbc20503ee047a230c56b001211841d741098212291459b87a50ea627b259bc47514a92cbe380902d165d29763ef8a5d0e2d061e1e881870cd92cd61f28ab4965f15ac004904f08c30eb420383d5080611841e84b2b855a0d52590ca831d052c6e2bd8f78869f1844541834f1bc92c5e2bc8e4696232a0c72f4adf8f021e9c56f4b0f88f2415a586c05d135d2c2615489e6960f15e42b98eb8960b084445e4703857226243814b018e1a236415c4175880e05d23afc5790ebd2bd62038ace95e715e47ee4af18af22a0c7594aeb9506398a571ca4510bd2b8618687171c2529960e08a6495bf15ac004865a95b307048114acf89da100a36cc2690db1296640c826514b121be106886e959713dc0e64ac788e6282c52a4ac389b2421a55fc2b120ad2ade2bc8f40956718742c88b1880f716ec03d4ab18cae21d2557c5790e912ab62bc8f0495473df43dd8fc09543195c4764a998af23f0236cc26d0db12a3603c83ae950f11d449d4a85937e2952541c56b1503002452448ad8ad6002464688ad1ccd29de24684d507a241e4201493b80ba26fc49d904e94cf012c811487b80ba21ea532c00314a9298e02e8ab494c309944764a5f847e29761868b8e94ab15ac529c009148d294620287290805127e24f8a4f87da0f42526c90306f529262118903115d291e3fc87d51481291623a856b0012290e1328b2314832cbc1d64a3f8d8a18c251ec3eb093e0f42456c775084622b251dc56b00121584449848286f71dd421188c706f6072251cc0ef1edd28de23a89e6946b11dc22a4a3381de3f224e2c0ef138928b60778ef6945303b479f4a27a042257a4f1c0ef13c5287e0768f28935f07144d74a1981de3baa50bc0ef1e15284e08081450211282e15587da8f3707143cd4a098af615cc503c0ef1f0528162bd85790ae63e2a4ffc473103127f607780ed1e9903ee0d981b501f527ee2bc85731f6926f607789bc93f303bc76e49f58af615e477049d581de27524f8c0ef12e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec745847500121bd2069c0cd0b120df45ae81c50eb62452066c58916ba051c04a86910ae218141bd8487019a03ec069419584d2223a07dc2bf0b1211d400488ad0fce1e9c53b884701f60ab4496861d058a18f410388b1163903ee2c4837b06fa11d400486f51d0d034e1bd858906fa11d400486f51d11033615f858906fa11d40048993143e1cec15688ad0fce04243a987a701f603fc080892d053e0bac19682c5059e081c18c88b1116e1ee43d98b1d12661fac3788641074e20ec06680d30a0210220c9c58916ba051c0e28095144e04ec0c9819506f6033c64d8e6b02e201743b88263082e107421088631b12097c700900d01962dd2431c589001209f455b84a1149d06560a38b5d144e04ec2c4886316da071404a80090ae218141bd8c8d1cce05c445f8cfb00ba09a4136842105822ef40b782d71e26081411183071b0a047c1f2848d12b5064e0a38b5d144e04ec2c4886316da071404a800906f639a402e8f1921ca325464b8c931e3a05c418984d90b7627bc13182c5040a1dc420b841d0842224c78a90051652421c3b18b6513ea11c423781590be20a941538193032a17dc2fc83b4912705c413682690b1200241128ab705821a1c449870d170f1b543184863828e2d745138ee3170e3b9418984d90b761b7447186ad091a218c43688290f4e284c5f281bd037223a25c3c14716ba0dec5138589012a00248728ee108e61bd472d4a278b12071404a89bd106a2db440690e5141216ec8028b65144d26362dd898c96fb17d42f84107844e041c26b4a7788ea00241328b2314ed2dbe0768f1e96db0024239869d148d2dae2c48b67812a2d9a5aec09516ba16245b3c3e312061a4a429c475038a214a4bfd0cf21250da6368836912fd2d3623a84230eea101420384d516992d8625083ed07992d7e36886348d270f8c12a838d073e1a4a5aec095166f03b459b4b55992a0f8a5a8c2d120d52d3e807906a94ef29dc0cc4b4d902606625a3c313113a41b457e4b45990e0f8a083c1070e41188e31185d0966f0f8c12a81f310222cbe1c68395064a0902590c5bb1b4d2c6e7138faf08f20422486caf3121918a615480090efe1e9431488bc83e7001c0f94b1185523fec3d387e683e70f8c12a8395073607ca1bec00906f92c362dd8ff095e707148104af180b601746f24aeb8b7639ea529c5bb1eb529062dd8d9684bf001c209825e903b0d0c192469d855627d21e1ced718ee0f8a1d1c4731481051e34e858509660f540fb83a3028e071404a85710c12180c40e831307862a0452982a9053e1e943cf8265208e0eb445e8479041a082c7f483ef1b91294e5518e62878728647d78479078520761ea8fb31e223fc4154847917e608341058fed07de373234ec58509660f540fb80ed0746051c4db873505521c8c7a7847917e6083410589fd07de36421d1c1470b0a071404a85710c12180c1d184b30d3a0dfc0ce8a811cce0ccc40e469d87aa00245408a5316190dfe239837e874702542c285710c0618240a3800901da12cc0fb83d507461a745298ae3838a2b8a34ec3d51eb611cc1558bf3041a082c7ab83ef1b2d0e8e7638f350d3a3ce21bec2a913ea1f9a0cec2a908ea0df20a3c585012a03b425983d5028e15c43048603033a2bac189809515e20e8c69683e31f092bc664183e313f12bae04a8f891a6a0f8a0cec09513c632b41f141478b0a12cc1ea80950ae218243018a8115d6051c18984d90cb22bc423a819906fa1fcc3fc82a30ec60ccc8498e87033a37a2578c09515e5051e0048b0d08ea2bc415687e7075a1d4c3d387d102020a7c841814703312bc604a8af0961b3c6c735847306661b1a575c0ed038a02545758ae30d3a32d41f18f288d3b11d400482ad0fce0eb43d387d1053e420c3e581990d3a2dea575c0ed15d52bce7708c8d07c52bc66a283e31f252bae04a8f2d197a0f8e003825507c52b8e4068adf88e616ec2d24ac788e6421a3adc5bb0eb5196626c8658957b10742108aaf07490e061c68559072a0c941c04ab7874a05c4207826904da100c160850904b2175a0fbc585001203b40fb4ab384aa0792557c40f09c2100a556c5bb1de52a8e02e8abc95431b142e84a9984aa212a545c265025d2a16264848286230c440e74a838d321aea532d0ad0f0221ba52cc4750b49295623a865494a7185c3f342ed85da074232ec2a9055e028c10482c50cba22f2522cf110c0a3c3251dc0ef1e1d28e6120820d151528ce15081cc945f002452489f11ccd1dc60048770945b03b472c495b92b62ad2513ca1301da31c2509c8bf02e2105c4ae4a0981da3b524fac7a70f02002431d49f1838a017451349ed88a62c8c4af49e981da3d0a4dec0ed1da5033e26c80ce932703b4795498da09625b64278d1292af11d4529486790ce18d2058c4ad016124c61c68395064a01ba48ac0ed1e5921ee301887a91db012c3ad48ad88ea28ba441c0ed1e8921ee33f86328fd31e9c49647e788ea291a3dec1c30eb51dc639883d288b7070c22d475d8cfe199a3adc475001229642b4473b81da39b237ac333148d1b2608a82048d8703b47a9423d858225a418f823c8d830dec74146b7891a344a038cb45043a078c03881e086d31aec1b4869884a70ba4129871e8d2f03b46c842b7856e07921bdc00919be0dea338c0ed1ea11896168895e8b7f) (q (ReplayFast.packedGroup 6 0x16ec1068ff3117a11243bf893d1c91045612f8581020e079c02380cd028e0254110843705a2183c5b389e3022a367c31e85bb0b723e2231ecb7116560c341898f8501363e2212fc107008e097c314825f008e0aa404a8147019a1f6c0e28671165216ec7f9844921ca39244dd8fee8c530b4428545c794be090212fc095028e033408381e7001208841688b67149204564f189f11d05041e04a8147019a011c0e28107038e0aa408a856f0b1216043ed8b291f623eb442485bb0b2e3ecc7d78cfb01361b4418683b5053e0ae43cf8399208e23c46534115808e041c15481c7012a03340e287db022a1cd40768b290b763ecc87284491f5e0afc2438b1b05ea05ee23c8964822b011c15480cd001218a432e817b027604541628205041222f43be9039053e0c3438b8af115e5045615487db0faa02542b880091ff621143cf8245208e090445e86a30412081408a83d107aa0eac20385d70d6220720bdc1c5008e0aa43ed8b290c521d4442487d5012a15c40e380cd028e002433885bb16021b0c872844912ea11e42cb83af01fe0eb430f861d13fa101c36285c702f6100c2e786970c7a1ad40bc802d1269041e04a80cd038a097c2c4864119a2278c360817100ba098c0838d9f2042403439c856913c6017466880090b763e244578449082e2cf470c410782e209b413485890012041c13e877305820964120869d86861742320c095019a097c2c48b368c371b441da460f85a2083c56483e50f161e243958265207200d4544812e8bf311b482b45f784122eba2e3c589020d165e23c89768a8b104c2eb444984b61c5c49f84130d66175a21bcf831a520f8a175c30d04c6414a12fccf107c63d8a110cf871a620f8a023c0cd028e28ec5ae89f9008e16242c08a19142e08342a24047819a051c51d89b70012011c50c82d113e229247314047812a03342b88b5d13f2051c51d800904be16ec52286110c1e33ec023817b058a08141038225044209b464182c082f71a743ea82ab0c2202542b88009105e3fec122879f0482411c35c81cf08060824203820507560f541e8817b0b69011e34e8851109220941558009142e19d430d86c505d61df481c8ffb058a081410485970b3617641ea8b15008d0bae0e781d104120914175820284bf26dc4f581c5151e2ca4414869d148a1a44189818d1426135449841938f4a056e1328b2314a903360ad87bb02b603345ae8147032615bc21b82d10892097c2d2c4750c220ab44968487057e1e945818751164604440808199028228c212fc0cd05a2056c4f88475168e2d740a38b4d0e823a1c745842104bd1126066814716ba056c0c98581086e0b443fe8449143e0ab4496887312d511265ae8193028e056c2b78475038a16943a085bb0842097c48a443793262d344298e888327056c0668b5d028e064c16880090fce42b43d383a7886e2bf20c9c99300121f9c1998a491d11056e066814702b6064c2b7858108921514106820b05a207141d389f1019e360c7328f170b731dd4207840b08461014481800909ca2d841d245458a8a2bf418682410486091413181cd215e2dfa2a2c7a10f3e40048238acb16fd0e9e3fd83a7041a20342a285bb1412026c368830d06222bf45bf879f04c6411c46b4545838a418c280cb29061a1e045194449828e03340ad81930b023c5410684491e3211cc15586570b8d11260a380cd02b6064c2c084490b763c7467d8f15041a15bc5ae80950da20c445118e6908461014272825f076a11b4249c2b9060a18b2224cf15041a26f407681c5165222d43c087db1cd2073415582451e32090411f836504d6329c368881c862302543c587830cae411c23683108327056c066844905a207142498193019e27c404a8009149228bc8728e6a89270b440e280950012064c40690e51412292451685bb15a111260a3815b038a025400489bd03263c648728f1d14922a8c734429d8f4a2de20adc0cd16ba051c224856f0b02071441a8ee31dbe04ec16880cf1dca0a74246815b0012108c3ba8bf7079a101c1ea894915690a7677182d1053a1354202842108460da472d8ee10a8a41aa14ecee308ae0a743f8830d22aa026c2c98ee0889303345ae8147106a3b8c1688a8102b727c472d40cd82b61eec066437d8ff204263ea8a54819b056c23a80cd16ba051c0e28b6f1ed203b4084856f0b023d940678f6b0e822d342108e7d00ba097c7b382ad12ee044c423899d15c1097e04a86d101360c341da82a310ba0da2084c475012a04247b390e51ed60c4c26c889d0fe61fbc3b1902d2126384c12d8717189e0c9436a90810bad042623a8009055a1f9c084875320ae384a04dc09b0485056e0668b5d028e071404a8009000e3b5c778893904be15bc2c08eed019e0e9c7778ef319f60df43688e5d02b635ec1da82b9073216e41808303194e1f7c22443b58c6a18bc2b08a8482b701740e2833304220f94806895b0faa20941d685990b361c9c24984710bee056c01a43a788e60aac4bb87db10910df604a80090da2108c3ba84050816103c2728903074a12841e684cd098e18b212fced712723bc40e2809503263bbc87280cf1de5064e004847305561f6c52340fb84b6104c2e940d38bee17e437086df076903365ae8193019a034c12f80fa86f716ec59642eb8ec2174212fc589038a1d6a07dc58906fa) (ReplayFast.packedGroup 6 0x1aa4339846d147d0cd63448b25127221bc3fd42e9819a023c159c0ed1d95041624a8452814711d44d9853c8123125416889ec811f023c051813b0122025408280910096033415982e906fe11d416387810f4e26fc19a437f8b7a3802174c2b30096016c31e82e8866b247c75242e980b6024402580951cd610642dc901308e6125419a8f1a856704ec15982e902b7056c3bf43358d123c72174c091027609bc35382830566198c2c18587064a0d9c3bd8f171e3a012480383d9082e0eda159c0090d81023e047809102760254082c44d05d20acc3a08335020a24fa19ac6a31c410ba6048813b0096025402d863d0d463b92159cee519360ba4700408f8146024409d804b056634447d08eff08ea051c3a085b91d4a105c71d851f07aa0f6c6df8bd3011d0ace04882b30f763bca159c09105661f543fc813b0096025452a82c708e63c6c19a818b127a39ac70085450fbe1c5c36a827106490cd64af887505a23c5c5928f1c858f1f543fc8654856742b43d387810e961f6c437891f05a20aac0d0cf171e3a2c9478d40a38122033404a813b01461a8c7c040a3812203340518f08819f012c2dc40a3819a1eec7e240918b76028c04880cf09b202540d0819908aa23544cb84950d123bf20d0c04b2109028e2dd80a2820b14a432c85448147024406784d900961a14051804b012a31ec76c8569127a0ba46fa40a389b2012c34284d91dce2b1c8258a8f16523bec84190010f02235424a886f1dfa2c9477c40918b76012c0d08105012202540514155892a238a082c04b034213640258ac702aa0242051c4d9062604140259087209615a45b8846d06a2062c162856f0c06028c734415589b20c4c082804b1e32161c2b48b7103160b140518e66812316ec048837f062613640258155034311d45614155812a04143708ef0812316ec26c804b0d0a0244067837f0c22012c0aa419d968a3b7a0aac31309b2408c843904b16e222d402d84710eca40e48418869058e0b3414f88d50d561ea4248833502aa0acc0d087770f5502462dd819d019e1364189880506fe04ec02580952046421c8258569151e2ca445a805b08da40e4434872b04ca40043c08351053e1aac30182a30d8a39a4318886f1e2a1a1c64a8dff011e02446c343838a8a1c5c49f850901b50dfe2dd837f09b2012c56384d900960e0c342c475210d0e0e04a8ee1191a15a449e82e91bf90dfe2dd837f033a0c4c06784d90276012c77781d5100a408c5b8904b0ad22a3c59488b5216e3c6402d8c8d1cce0b14841872b04ca40043c086ad1bfa235436d848d10de19ac7898685011e02446c2408f801203840478383084a06ac060454584b61512048c3db0c92101c04840718b0601c2370c6030dc2421a34bc46d06a1033e34b80cd1dea03342dd869709b2012c04a8313019e2b1c843904b1e0e3c14236860306a11b86236904b06a340e44348351053d1b7e10481fe86a30d4435546898c061a22358c0090d611a9e13786630d4d1b06141826f0cc608fc1928245109a0c3a35acc3b0b9d1ac628a8c2e8d4f0a0c051836306491a8e1f18255165d1a5e26c81990fde40b409d844d08ea012c0668095075e1d0420384030a5213bc2ac850907c6175c12d85b91c62067470b467193661b1a32ecc7f07c63b6a31ec475128d0c4624a88d4828f070c54340e98b763eaa066c095089a0334074856f0b1216142c0814716ce11d40258a590e822d34210841d18760c4407d863d0b7616e471d46598a1213ba320c5bb1eed18f62dd88828bbb16ec7d0431180961d0423a80950622112431e85dd0c82195c3bf878b108e196449d8ea10ca625dc74f465990de3f42320c04b0b7238522eec4750ffe28a44c28657041a1772188c04b08ea025474684490622388a31ec3690da241f2307c6d10b9d0c4602c8946828f011c074858916d616142c088370622051a280d001208e21ba0a3c1471dce3bf476c8eff1df213642dd820d0a02063221bcdf110c216e2188c04701d22dac2c085850b1215bc76c8ee71df2083418886570efe1e2c0e68a23048a397c1208423020e1acc20243119df2083404a800908da265c36886350c5a0c441828a230f0a31d44d58e5e84431b7435341478386070476b40e9886e088402380e90c1e00245248475009618f449d8ea5028e3a3231ec009149211d4025893b1d4a3a8c62a86571062284a307c43708ea012c0238095001243940f989570ea629242248115937e3a8473f8abf1bc103a621b81150012011c524822113d210dc23a809521ca112424381f3130a1ffc15f82b112ae195c3a98781108e03fc2ab870712d618740938209048a28a433987210b622f3c2ff80e91b1a39c470380cb126516e602d8946886f10dc0258221008e002477e8c7b115e105c2dc8eff09b201ec497818c8b7310dc02380091492397c02e8095009643944cb8946886f011c41b4221812a432c0238723044210dc23a81f30966255c1ea8753075a1f448418199113a13547eb8f77127e0ac482b8e3a886f08843918047012a432c77f8efb0cb20f542594221812a432c0238221022b011c08a888284bf096418d824084430254025872321963bfc56f8efa828f16ec3de41158b7623b2083c23f04d6329a023c047022a041c31481c504be045402382a90fb62ca42c08107019a051c04a86711fd6))) (q (ReplayFast.packedGroup 6 0x4394580853d143e121c156884316f618743a0883b020203fc14f82c505920b3c37984ff0cee0cb410380d5063104b63dd808e8123024404780a30f762dba048c14d011e01c440484750146025409687fd0e1202444c9412d811e11d403880a30d220aa4163874107fa1d4c3c087a7082e040407f88bd1ff60a7c03b832d05e60b342478319025a1d643db414d811e028c06687bb092104568598884811f028c0388095011e09541f18bcf18e1023e0388cfb019a028c1598095106a0f84406860521ca1b4404789390ca2160c4de87fb09261492047c07101460f844068605019a0acc04a811508da05344de82d1092a023a0a6c0950e12273c3fd411581460f8440680cd0566025432b80910efe1e2c19a89bc814702540518071020f001c12a83e3076a07cc59b81e1073e1b442cf8ca6814716940ba814d08ea025403880a30aba041c32b837d0efe04547ba85251ee1045604a80710892012c4df84750aba041c00485b9022a3a8c24a82928b7333ec66f826f050608fc1908245049e0734160820905ae07fa0bac14d08ea028c0388107012a160c1be90e519f611240ba811580961d4c08a41758012337c0ba414d812a01c4051855d020e012c77e8449092a26646fa40a38bee0534083804b00e2025422485b91ebe028c70a45b9812a01c42248475020e113416387530b72388c82b82a30562051c7ce45b98096041c2dc8ab11c6917de03880950e1205340388741082e11d404a8449163e012c0838f9f1c72028e02d80a2829b01c408380951dce012c2248df500b6053440383d9092a3be43848efc8b4b03340838ef508ea01c404a844d1eda0b1c22487531c62415c15182b1028e3f0221bc6d1194d0ed60f981c584aa1b442e841478c0a186a083c107000e02540a384750cae1e9454c829f05462aca0a3c3b5020e11d43a08417163e051a0bac26f0d61051e0838071076a05d40a3844d08ea071404a8449086e15742dc8e1e886f3da470986090e123d941ec83ad0faa1d4c82b82a3055a186c7b343b5828e01c4226810708ea033404a86570f761e947b0855d0276112470b82f502ee169430286d1013624141da40fd81fa0644093811e82eb041c23a81c5055205d20a3c10708ea01c40a38091038a02543a087bb0b72105c28f83d90892386c3848e1e828f01c408384750276033404a844d0e82195c3dd81470f4a3a0420f84491c2e0bd402d8177086e1c2461d85a50da217442e78245080e2a322d2cf7d090e0afc4ef443780e2041c066844d1efe0b4457e85a5061a026c7be43c3882e01da0ced00720020ee42fb81ea832b11cc4a74107812a01c4224865d020e1a9c31c8195033a4394368809b0786160c186843704aa0b54653443780e21b4435a8df0833b02540388449032a10da083c19500e2025408383c30aba06720a6c05b029906765aa8ee2820f01c40ca865d012a112421b86d10cb2079c0e286c10e1206741ec810712260532083c255020e1a4a21bc09503e6071421b4659a1962cdc771414f829e115a157d047058a1b7c0e6422599be09bc14182af047e0c841128d04852701c4368809521ca181416388150f02101c20085cf0bae0a4c122897d03a216745e642318d8a1a8a0cac1c700e2025467d81950c0a1b44118849388da124c31a4231812a01c40ca865d0cb218e424a86d101360c3434281c5058e205444689bf080e0f64732823108011a1603886d1012a4394302868508da18d431682a30b3a0a7c2e8879f048a29ea342c0710da202548728605058e20543ed84070546173c2ce862e832b197432c84950d0a01c467d83e11dde065478983d9111a01c404a84490cba07144cc8960832b160c0b78c8d032a1ac232cc68500e20f8432e80950db61b04328c0710da2025487286050e12157432c8eed07b21944236863505461f6c0e887e1048a23240838e5c8ca3025403890e50c0a0b1c1d687db0fa20a8c841862f08aa19445fd46db9dde157478c46858cba1a14353c49505a21d2c4004685812a01c422483e1038a1a1435386c180e21b4404a844901360c346ff86b580e218140e28095127a16e43d2846d10cd1a9e03886d1012a43943028cfb038e11343848659076a0a8c15c81d1073209146534685812a3c643848f1310ea24f46fe46558ff21f5423986548cbb1a1432e46a3848a175a342c0cd07c23c140388605038e02542268cfb0da20ed415182b90fb60c1450682c68cbb033404a865c8cb3025403890cb0c121dfc3be8657207211b431a862d05461944405829e8c8f012c2b44521a15a0b1a174c05b1c290a7602589908463107c35a408f8c6a18b415186731ff6455c3234071811e0ba414e80cd0cb2282423a80950012001c353891504621a14038897b0d450a760768cbc8463033404782e90cb2282423a8741082e1484066808f05d2196404a86a7122a282423a88830012001c20b851f07aa0f6c0768f571b2e08c402981e3112a049c09882a3057a03fc5928751053a3d72353c08f05d228243dd88828d4703b47ab468581da3ce232cc0ed1e9515160768f3a8a7b06cc0da80fc892303b479143b780962962174c2e906ff012c2dd8a5885d3025404782e9106a03b435142e9811e20dc174808f0096025457185bb200a2a3c4778b29216e400482387db05460cd44de8495131a1b741a988190532) (q (ReplayFast.packedGroup 6 0x152025c04b181d141602585048bc3012c2f04771809627fa3b5c04b128d18f6025863c8eb7012c4c64759809624f223dc04b08f51d2e0258b348e77012c56347358096298a399c04b17a91c9e0258b488317012c0c54721809626fa380c04b144103d602580f48de3012c843407b809601ea1a9c04b06a50636025818c8dc7012c80646c180961c022d1c04b205d140e02590a287af012c594432b8096412a0c0c04b11dd054602590048253012c54740038096000a089c04b2025040e025815081030ffc052835d04aa0e6c1cf80810206060411a893706561c846394103810209541ae83ff014a330400084d5048a101c1cd81b903760e541cf838d037a06bc6668103001600346398c1f0d4a327c53c816b19a20c34663880516963372081c01706b902062e58571014a0d7412a839b073e02042bf8585046a24da040c25519ba0d741ff88fb014a101c0df81bd0b9a1714040805500960f543604081989a33041cd81bf03760e7c1c682350b461634040858104e63334133805708322bbc5768ae9125227041eb86e30a06040a052c35d0ac609542af81bf03720e3467785cb0b8a029462681130ae204a437885870b0633341f98937080a33543c7841903ea29b2089c56f04aa0d7452580a518e606fc0dc8cef001a23fc1c68395073e0e6c60f85cb048a101c08983ff0d4a327c53c87218e823342352c04b1741044e6398cc707360e5415c81b903760e34037816d061a0c94376814702263362052c25506ba292c00685c50b9600640df81b919de091420381bb0d4a0ffc037816d061a08ec05286f10ade080c1038209058a07343bf877d0e6640e45f28c2718f6406465246f1837e06e467785510ac604a421446a5809610140008395048a0e6c15c86f10d4a29e4638881f19491a9602584050002091439085710252160c35289368e43012c2028001003206e412281bb0ade1c840b5823b0d4a080a390cc710e8232b2378c405000213542af85510736156409d86f109de15740a3868b0e4215bc8968019037e06f43938055126e08141ea81c9058a0eac24687d12106115c681882f1a591c9e02586a48e4315442ac813b09de157400c81b90abe06f409484af02391bc609d8405072a0e34274832504861bc42b881290b0607d449b46f1803206e40de845f02391a961048afe86bb012c12a8245080e06fc0dc86f100020ffc12d85cb0b8a0d74390872719de309c3528c548e4f331c122804b00022e5c6734721848a0954378800107fe096c2e585c517f20d761ae872117e10d7602584070e6a1c9c36c877f10b22a5c0e682090e761d2c1ae86f88e97012c61886a518c11cee0258c510d4a308a393c04b037e06e46778b490e4e0aa463b473580960e6c0df81b9072a0e7c1c68c1f0d4a2504626472780962e5a390c04b16920aa45f546f5809640845a4878b05323ffa324c7f70c911bce1ed86da8de3096c12a86e1003a1b8420285510ac6009421443cb8aa2158c1e584288dc3004c00540318062241a36fcc5117ce311c630846118b9015e0df81b900ad1b6e0258ab48db3012c81046cb8096413a360c001156902a64708c0507b6346202bd0dd00ae249c054891680af06fc0dc80568d6b06fc0de87be8ad3012c3ea87d104ca1e9c3e58569053e1a6c30f4541804a209a27cc44b040e0dc416044b587b212d2225c2050512081a217c57715550db61b68120881b0d242a04409835a0ce600e81208663005c08d41e18af6078214bc56b0b9d06d622582968367092c11481e0836306d40d981b70362256401c890884ff08341ec8be919660ee428f87d709f2411c0e7833114e601a4217827f08121fb43ce824884f70be4206421388ee155c38390570202187c13d83390492434c109469180761b7434846b185c6008c102439784160e5c0e746ad84d230da351ca7108511a4e011811a8ca3158432846918d5a21a441646858d0a2da4775468588f211d47d7467789de141c200465d803e07fa14bc29701cd1966303846886d70dac14682c08bf700942508139023507060e085fa8caf15bc201846908d61434328c4bf0dd114161ee8aa688b3141422c85128c4310e487b84048c370be417f862e8bef0c0c15c41c3838601645a745e58f1641aa2e4c191015916e62c288708b4b0a8c0a3c579028d15161798f928a7b398402c8df689af09542e344b38b0a3e3224fc5870db111860e18460820706dc08143838ada0e0a249c0190c41045e1cc8116814715d4051427d802e09f21f1c57b07c512462c2849e891f160451e43fd8b0217221fcc58109ad0f0e2c284b2876b104c2f24335866a139c528433594a213841fc432d8c0a1daa179c5850e450b2636886ba856715e487242a1861a0a8442c42938da218b2129c01104a508961f785b483f3007c0fc41fd98420eaa0f9c583044e1b2a0f4c01f0b0608920f1c00f03c50676013847305561a3c523417590fe1fba0a6c2ad1cc104b612a82410ba6174420780da820f108c0fe40cd80422922051c60303d102465be819c811f1b442eb4071811e028c03889e9019a151424a883708ea0242038c08f014603342a2883700e2025438488091451035624a809187861d02047c071012a041c04a807101221574047847501461a44004844d029a04b44c984950a4a114c3fe87ef0ff2160c38987c50f4e) (ReplayFast.packedGroup 6 0xf2e5f5838d072a0e7c1cd90bf0abe158c2bb83f3015208dc6438473041e2a5202bc235002e00740118009000a04f4046808900da0ec40dc81bb00ae05ac0b6830d00022bec14983cb156631ca1e5c7a90f450a4e156871e80af157c2b1839f071a0a4c2bf83cb04e60fec20280010152015c36f423580e208d2149d0cb070108d609e8481037206f408d8293023a0b142468c71046a000402d893f18310a4e0dc81bd0bd508d61a386d909aa1e9459f806e827b06e40dd813d01da05b400084d5011202342f48cf7037a1b644af82c5046a047a0a0c39b037e0e7c0de8618827b0234044806d076206e40de8381196a182405f80710282199432f813d091a047400e801705263022332c56b2189197e2af856307e504f61cd81bf073e06f409e8619802e246209ecd3919ee0e6c0dc81bb073e302411b83dd041e0eec4d88a150fc204f4001429398ca0ec42a88563073e0e3469c83dd085209cc02b414180da0224046838100e202fc1d8855f0aa206e42b1839f071a06f40a0811d003a005c384842918ca09cc1fd8c091a720f7402b414180da0224046838100e202fc1d8855f0372158c0de90cb0e12199432f8d3902360cc400e83cb07f630241ee8140846b12341a340bf837206f4171869302ba1572046c06d07620a4c04683b10aa206fc0dc856319de10a2046c40500da0ec40de81b90abe1544257811f0f7e03b4162818301121354200808d061a0204120408d837e0e5405f8081011902fe1cd8395073e0e345f287a50ece2c8c05f8cad170a424c64140bf88ae115424a8d4108ee3252044c06d0762157c2a881b9037a02fc0768235017e03b40dc81bb02d60c8c05f8089002e00742f4806d0af22c942af83b10ac60fec3018551071a15c41e5861901520502044c0bf0bd2180c076806d076206e40de811b023a19942b880ed0abe0e6c0df8563073e06f42be857507e602222f5c11b023a123416287b88bbf07ac4d08c5c88c310645f341418ac60e7c300839b046e0e34139805718a22f9c6308943041e2a6c2ef8a9c817f0e0403683b10abe15440dc81bd017e050411ac7bf0bd5050603683b10abe15441cd8563073e0e340a083f3046a008c00e8017015208dc300842904e6015c6288be718c2083c54d8a6f0bc62a4a11ac5630abe01b41d8814107e60e0405f839b037e06e41cf81bd02360b8c230857d011308d402a80a9001606fc0de805501121a3602f801288c306e40de8381017e046c08e8665219505062bf85750ed102fe03683b102ba02fc0a082930afe4392149c55f0aa20e6c0dc838d037a12bc172811e8283160c87240bf8ab2157c241806d02ba18141cd80bf0d1a0a4a05fc071017d01b60a0807100d905060a0806d0abe15440dc81bb037a1ef463f8785023e1a4c08d85eb06621234676801d18b211843d9816c88c32ff4654805d164a118468c47858f7a31fc0a0806d037206f416287bf05c633b43c2811d091a19943dc83811022333415484750f551e160dc81bb003a31642f2800100ba1e123dfc55f0aa20e6c0dc838d037a12bc17280230239179636c85e48f7b050403681b9037a00944a5811b023a123416287b9065a0e023dcc1b9037605ac0b6830d10551eae0dc81bd02360474162848d1079050603681bf0372050463f8c8d004a1eac6388071129616242398a47066633bc62347ab804a32340dc81bd01da046c08e82c5091a206c0dc81bb0ff21e9c52d8be4828301b40dc81bd028203b43d582ad1a3a009408d811d058a123423a84530ff21e9c5f2830d00de1ece26a8001068d1eae076806d037206ec0de871f1a3a009408d811d058a12347fd87a51646115c26a816c8e3f03b40dc81bb08ee05ac0b6830d10b912060dc81bd0236286c08e4141872a0e6c15e85590abe12140368141196a0ab423b848107c2327a240c1bf126606ec4e686e7183a01ac12a8ac0828301b40df81bb02820aa41568cd91a3a12040bb86e71869120615682a919b215642af8485037e06e40dd839f071a11d4488899f12061b9c6328c35013e032c4e18c0919c609ca0a0c39507360af42ac855f090a11d409fc1b9037627345188141027e0e82036c1b9037a345438f806d058a011c349406d99060094023802d0e3e16240df81b900da1e942408cef18b912061cd81b903760e541cf838d0db2000402e816d170501b60dc81bb1ff62f94154830d19a205ac4088380805b157c1cd81bf03760e542ac81bd1a5a120464182bd125a0ab423c87a5139a24cc4b98265075e0eb403683d5005a30b4600800d009d1ea636c87a48ed343941c0c55107011c7e023894a8dff000c37f40bf81da32b4004800702ba15740df81b919e21ea462e8769017e105c131878f0dc6000402d806f185a08ec38f47a984ce017420c878f0dc51e760e584ab1a410e3e33a838e8f1f06e40de900720020ef47ff848d11d11e160b68ca88e6b0ee400187e08d6b005c02740a595ae24940508a1c8103091420381bf037209540408071014a03bc0768c0119a232b468180470d6a345467783db0e6a317235ac07119e2340c02388ea814b01c400480070d6a03bc66840818ac615440df81b9014a02040378405047612e44a584288eef11e4365435d8e0e11e43c2408186ba091420380010eee02023c2c7d3075d1dde0df81bd0db61b041ea9047109a)))) (q (q (ReplayFast.packedGroup 6 0x12b407241c98b762b4a072c5850392066c0138207164e002c021848501ca16b406281850cd512162a584cd018a169c3354481877e002a111c2d120a9087e10f822303a511862308d9b1b460ab46bc446188c236ec1588d7c88c30aac1548d8486d712fc257400180020daa22fc0010ca111460008620885f000437443fb8002195a13dc00104f50fce00086a287c7000427c433580020cd21e5c00115790efe00083e2847b000411e43a5800222fa1cfc001093d0e6e00084f0872b000439442518002094212ec00104b90a1e0008286871b00044b44381800222a2160c0010a1d058e0008162857b00044434293800222ba0b8c00102e108d60008c2e806f000401b41fb80021e4a0f8c0010fc5078600083a483a7000416041cb800215ac1e985291316119c24c84da837f020c07541bd875e06ee816818081cf039c3bc8c80837304740c1c2fd027105ae30684628283003c217413f87b21b6a06dc0db0ba1023e2bc808e827b11b436541198ae616d2052c263014903ce1ea86da818b182433640a984aa0782044c27311350206823855680d71c94360404d88ea2232016c7210fc21f92000c089005a01345fc808119fe157c2ac83db00d602a4236848b0c0e0eb43e687d5200e000c000840508d602fe20b87ce815301ac016808119fe01345fc83db18f604f400187d50dfe1d5c2468d0b0c0e119a035c0810ac601342af83f5005a33fc5fc83db18f60e6c0df81bb072a15640de8d03090611d44f98945130203cc0158b0b152a0ae40e986e7158a01ac6134081810200b40e58d03037a06e40128089023a123400187f9199e114a040c089005a240c62a800100ba05ac6524073815613dc039404d805a06fc0dc81bd002e31ec044811d0152015402681cb077e1d04681404d802e00b4044800b001a06fc0dc808119de239c2a88563085201342024081837e06f4054805507aa06e400b802d011204742468331058a020411f826319ce252c67f878d1ffd02a60de81b9002e0224198800b010208fc1cd838d008607c40a082e50afe2d2c86240a580de07aa040c02d010209546634081805a0204200840318f603141228017037e06e40de8089023a01341df81cb00aa340c104847515f20b1a026c1bd0372005c044811d091a0cc426a802d18f633fc0268d030f7e11d405f845119ce26cc3fc404d837a06e400b811d06620e6c1ca838d09d613a4255845f064a01341724089805a03bc0388d0280df1b643c5406da00e04a202bd0930ec6168a026c24303e207ec8628936805b013401681cb01de06e40de80570d2601b4162806f19521134479816a80df0174044830d062601bc2748d2481131ea45f2406d837e06e46778c5880af01b400e802d039601346768057011231646768551037e06e42b1839f071a09cc214826701490226026802d039601b400e8c5919da015c077844d07360e3408c82e50f6a182c692846b11e60c4c5bb406d805a03bc1cd81b9071a06f4036811c80af013401681b9037a0b14168879d023d01361cd85630abe00b40e5804d07e6015c09f8089004602a411a800103720e340de8183091a047c1728c6f08da000c36341838ac6157c01681cb009a0fcc02b813f015208d400086fe8113158c2af802d039601341f98057027e02a411a800101de022209fc1bf037a1ad2044c1b9037a04fc08e4057837206f401680ef000a046c1628235030612340e5804d000213ac02b80a90dfd01360168235009a02240c1845f0b06431202bc00f00ad013601680ef0016013411a81b9037a007415e811f091a000414942bd804600b42af80ef07360e3408c82e50c162c9419f404d805a03bc1cd81bf03720e340de80170662013408e822711ed0a4e37f811307b6118211ac39500de0e3411a802d01de0c9455c84ab0526072c2a8856315cd0a4e01680ef073606fc0dc838d037a00746778b12846b00b4077816a8467205c3d0416b837206ec0b6413f891a1bfa09ec1b903760e541c6800100de05b4234860d0649015e3d48056811b10640894089805a03bc1cd81b9071a06f4002818300db23dc08d40579ff62f94186806f09d2015c1548c9b062631c202bc39b072a0e7c1c68ce10626327a016c057011234b42af839b037e06ec1ca8559073e0e3424282bd19060ab4016806d195a1b9c0bd8b8480db022402b8d2d19060ab40dc81bb01da05ac0b6830d00022432016c08900ae34b464182ad072a0e6c15e85590abe1214036808d017e33c40dc81bd027a005c09f80ed005904fe02b806d011a02fc67885590112157c242839507360af46418d2d055a04f400b8cd1037e06e40de8cad027e08240268007005b046c162802c827f06fc0dc85570ef61dfc800818b0bbd04f6668813d180102fe2f480bf070104f61cd81bb073e06f40f3820b0466259a02bc08900da0ec42af839b037206ec1ca8559073e0e3409e82350012008c00b8057090a0af4149830d00de05ac00083cb027e42fc5f58c730556082c3b6413f873e0e6c1198477055a04fc53f8ca117de082c64f43cb8abe158c2bb83cb07e602a423b82ad16150a4e02b8235002e0074011813d011201b41d8855f073606fc0dc83950ab2121415e83fb08ee0ab4149813f12660a7c5188ca118961e84050809f0f1d0fee1cd8395073e0e3485f8beb079631cc15584b70f45) (q (ReplayFast.packedGroup 6 0x27e0fc89fb10e6281418682430482269c13182450de901d6202840109aa101c0a9807503221c2a039c9c70f6a279c37587e110ba21cc04a86c10dc640fc39c900101420ef424680170a2e21f40bb8073013e3ffc05682c52141028643986c1207e140c3b2885d012a105c202840109aa101c050851710f902860bb8153014201d23dac873140a21744fd89e70d82411c2819039003215ac3da89a6813f098c04f8243061a040a42ec6eb0faa217444289fb10de26a443388710ebd21be43986eb0faa1f8443780950ada0f6c37983ad080e11b420080bf817e119a442c85d140a21cc441c6c10dc6411c80084fa90ff1dfc3c584fa90e71bac3ea87e1012a15ac43d89c700ba016c583887d019a05a43af887310b921ee37586df13520df44f3487387b60eac610875490e30f6c51b83ac90df1d7c433c9e7004e1bac2b588638d8e1f9c4d4485d8af215cc6e746eb940a1e04375824503a22c244d346eb940a090418689a70dd6279a32bc3650cad21362228506818f00740634849808a0cc241ec303027120ee1f288c4905b10e44168402906f10940f043a785a20e9a417c07113c601c4417857f0b0620dc0778f86906f01c40778f63106a0b444af875914ba386241ac0711edd20be0388a06905b103c0f0406b80d600d2415c30711b519fe106867e904f17a4120482584fa074a3b3c0590a0519fe33f88bc8ebb33ec0e946eb85522ffa33fc3290efd191634582408bf713740f0436f973e0b4410486450ce616da06bc67f0eba19b41b780d68a1b18bc31a84c9178d111e01285fb0249109e28686eb0042109a0f7c2e303dd0b4e33f85750afe0b4c2da844707e91a8e10881ce8a9b161c3b344278a9a109a1f9c0ef07e50bde30882f6899b133435142218b760882072c1f701c903160fb80c48683005c1a0475d8c061d7235ac60d0d69121607684848367003c0d948218aea21ea36fc0f10dbd1b1e07786c68a1b131c28646618a1219823b0c58314d5124600d849086d318141b443498cfe180c2ba862d069221ea101c7610405120614384808f0b0f741078785141d207e88481ea901b130c0f0473785161cda17bc479100d0a1623a85e0825712f4095415f84023f040af8f6c82570bdc09582848403080415482ab1e0908061008eda8fef0dcc1b286bc8f5f14b41b381670359186612781d286c72bdc1b182e48abf0d9401b434589ca1012182ce3302ee3bda018c031101a157a047c7f7011e18142bc86d10c5a0c141a2824f03a60c8435e824306e600da2cec6190c01141e283852703c1023e2bc8605011e15c2268cc6709a2229429681e0811f023c30285790da218b42e8859d0887110c61d44df8a52137c20e81e082574594095464d8c9a0a7a2d6c8210f450b7e012898a818b0f0c2568581004a0b8c06f87af024a16b41b880c485b30b7c16c81d28ed31bfc3ea87688d2316ec348481d8ffe0ab41558df09033099459183a2902f182c235481589b225fc44e411587b21ccc08a8646902315ec1294317804e011c0054203804e162410140c598b612b42c280c5062e19aa178c6d105e1203610582111dd915667c282ad1edd02ce05985308063360c2ac8d78805f3d941ec8f60805700ac0188944805700bc015898090172e2c0ef4807932a3bda402cedd1e1a0aac77b47ff9c3a247471b47fd8ea621223fdc3d919f101361ec804c8fef18142bc8b5e8fe7083445c42c98c0a0b220e5c56d039510561308415011d036606c827a8fdb15ac2b786328fd7135437847e5812a15b41ec876920fd1f8e20f8400868303bc24e81330241063e2f58bd70682063a364c12118ce19b20cdc0250b121b240cd40b7887e02da3e9c5871185143e1ec850e80af016c02b47cf832225323dfc5bb0c8d1ef6342820b09e10cf601181fe84f70cf413d47b98aee431a3aec57f0eb91ed6154863a8f6706440a941db855a076c5bc40fb8fbe03ec65b8bf68f57182c234846709ba126c0f0479d8a6a29e234ac17302da0d0433440b7816e1a523c9c675130e04a23c7c589164d17061ee85c110b11c6e38d80328f1b2ef4092478592a200d23bcc2d111710e3e168838e87d30fa41d7476d8ada15ac255866c8ed312345cd83ac8dd3090411f831f06361ba23b3c025095a0b8c090817f0cd9122625083ed091107f6859826503fa0ee2394cf7905563f7238fcadd07560f946e046df8ada13ac36f846a8d8f12a436346e984d2074a373c61d0f8a06020e5c1cb08d51b7e2b684eb08be11a2363c56d08d600940e546b589d211a21cfc019073d1a8e2ad84c3033610a2345c32506ca08fa332c2d111bd197e26081e08caf0d0c0e946518612074a310c32103a5186634381e0884f0fd4213892a8bd725bc31b450d8a1a11040f041bf888a06fa049c34101250c2e268830b0d1517a619e836503a50aee46684ed06460aea2efc05b1335169e0d481a3017a090c331832487e70fec21c84a9004a108c21084650ac20fca2d1caa90655158e0d1811a8abf3b5c1078ede8ab308346bd455787ca229a2a8c20d1b71143e03683b889f30bfc17244f783a21f4c1d6436d86da06b2278c8611f0a11e476e44db88e63f3225fc2b11be912de76882a91e81127e77f82ab1e351266294892a8307047409284cb0305121600e81a3023909e6012827882bb05742b840e585c6) (ReplayFast.packedGroup 6 0x1f3480085790b1a02542b6854d02fe2d5c71141cb812a15b42368473097638ca0a5c57902fa02b40218e3902961b1c719414b9c6e15ac23986fb1aaa006c40c8e3708e6211c25f8976815b02b40be40858d46021450740ad808615e471b81cf0296072c05680431c660f642b6856b08e6179c3e687c71c721ac417182090b3619cc512866c8297010c71881cb008615e41ec8e37029638ca0e7c0431c61072e02180950ada072c4da8e3107b20eb43e6900720fe123423584e91c7616ec0e041cb88da072c2b6809508ce123402189b51c6238ec2dd87008397025435a418793660b1a056c0ad02fb010c4da40ad815a010c71140ad8086083471880ad0ef61f340e68add184209fa056d00103d61f1c80383d90a820ee2021c17d0af215cc05681cb030e08cc71582c50ad6073c1508207040a07e46f4805d1c1e010c136825f07ca087c3854043854215ac04a800b0ada1bbc009857902fa0cbc71f856b0ae602b40e58187046638ac16282a1040a08241038095001615b4377803f008637f43ff82bf079e22f45f98971196e1dfc236847511ea099458b89cb075611a44678881080e0d2c2ea432f8ad605f42bc8573015a072c0c382331c560b14150820504120f646fe88bd03fa1dfa150c573015a072c0be81870af208cc0118e2a839f05f42bc8573015a072c0c382331c56008c36090470ae602b40e5817d030e15e41198e2b058a15ac2b686ef040a082440e81ce84670b141688e5302fe273c71f41878ae602b40be8579030e38ac0e5856b0ada1bbc40e87f2830f05f42b980ad0af2061c3638e3f0dbe383c1ec823303f237a2119c0950ada01743908768830f05f40e58573015a15ac2b686ef0af208cc71f83d9030e1c2c00c81fd0ffe1d7a0c3c3d903f237a420c87350b82061c02e82450b76383c5e78e54846705f42bc8e47039615ac0138b111bf9061e1eb8b710f020a820bec1cb0ae602b4155823302fa0844106818714221e843cf91550b2a268c23684731be637e404a856d08ce12342c98d4d1bee37fc00c8152830f15cc05681cb02fa0834108820904660aac2b582c5030e0cbc4d18df2865f0b143f782330ae602b40e5817d041a15ac1048211030e38946a9801b0d8e389c1a783a2830f08143c780191aad05f62b980ad039608cc0c383df0556073c3be90390f461f2c3bf8265065e05f423c86c71bed0cbe1c78573015a072c119818707be0aac0e7877d20721e8c3e5877f04ca05f61d7861d0c3e0cbc59d869b09fe1b340be8876871f11e42398df8830f0aac0e7877f04ca1dec3e3867d058a15e42b980950ada15ac5f98b3908da0e3c1e0848d08ce38f43c78027030e2e0472443c18ae615e4155867d039e1dec3bf826516722fcc236838f19f237e41e081f91bc61b6402e86df1c110f0623680950ada119c2b584a7004e246c6ff438f858a0e3c71e8e2705a205fc724438f8d8e31bc71282d11c8108ce0e582ab0ae602b41ec834f16721fec1d6846d04660e3c16283d1041a37ca1c7c2ab012a15b4508867d0f42083480383c11c4d08ce0e58573015a0f641a783ad08da1fec59c80950ada0e3c119848d08ce37e2119c23314210e3e0e58573015a0f641a783ad08da1fec59c82ab058a0e3c1e8c1cf0ef6401c3e3859b0ce619d484880950ada15ac33684671c910f068488466871f15ac1048211040a00646a6434f94c2072e2b980ad0ad615b43778579012a38740e583d9069e1f34803907f0772123420b8401080a101c26a88a31c32119c47c846d0f690d3e3fd8df0839715ac2b686ef0ae602b470b834f0ad615b43778095071e354400d81cb1c3215e470e847307a20f5459c87d12106115452388190c8e172c001434f8ad615b43778573015a0e3c6a88e17003615e470e848d0782384c2c7834f103238640a98e1f0b2621443f48df08b1f0b14168817f1c3d0d3e42387a51c3a37c440e8479125a18744bb82c50ce60d3c70f43c18ad615b43778573015a385c2bc8e1d0782211c3638e1908e6206c3f7902d16720f544638df1057e121c40e88430c3a0b142c78891196e2c621e0c56b0ada1bbc1c78d511c2e006c2bc82651646178a1c7c56b0ada1bbc2bc8e1d071e384c04a83c10d8e385c3b6848d08ce11b409784110f6b388440e85688edb0f9437f86df1c0601740fc8ddc87830f942bc856b0ada1bbc70e8e19167211cc3e8902d2106206c22a848d0782385c36081810b9713542b5856d0dde100c08385cb1bba01742dd8e03179e38821e0c3e507810e3e1f2856d0ad6083c1c78e1f0f6a1e2c41181ed0b360b14339834f0cda1db470b848d032a38623dac3e5012a15b48598265025e2ce42368e190fca119c2538e168ebf15ac32545e38ad6385c70e83a30d8e38620a9c09502a515062f1859882ff02542a0817f069d1c2e2bc8d5a8deb12344ed46eb81e20e6a0c8c495100102b60c880ad00e61e9c04a83e11c8a0e6c72885bb07ad0646056807305560a7c0568073012a0f8472286df073638341898e5082a7129c0e540ad8ada15ac2b986ef1c3502861ed8734813f0254020407585522264393407390f61bac2b5885d00e61d7c00d886313cd01ce4e3885d10e61bac3ea87e1012a15b40398b0702d2005443e89e702ee140c3608765207e01d420b83bd091a027c02b84d5080611ac203885b1351))) (q (ReplayFast.packedGroup 6 0x21ce058805b0a061d3c36c87a50efe000c433889910f6247c226865510e521ee44c805b0006219c77c89af10f5226644c805b0db21e943bf891f0ae61c2444c805b0a061d3c0018191089a11d432a90570b4a3f5244cc05b0006064400185730e123bf44d78f19112b1f1c16340d588ea0352449c91f1bfd22463908190815b02b438448879e16140c3a782a920ae11b423c808f1fd121ee16387c71e2521ce71a8fcf1df20f4e23a85a520ad056e274860d18a6101420384170d962e6408940b190ea056c43983d3016201c4446487390e6056c43bc345070521ce0ad83d301620ff4439887700b637846f38a6507c20b1c3e38de890ef219c36c887f1add21ce02e88730db2000c32a887700e6432c8728ff50ef23f3a43bc58510fe37443bc8db887a7056c1a283d307be1dd23b5c775068a0f7e150842300362d821e9c0b107a6056a037c05d00dd0f4e1a283d307be0e0a224c01b094204cc1b643df8ab6039c248844910ee11d43b5805b1bc237ac1ef8de690ef397c6ec88811cd111261f6805d04ce1b643c581eb041204cc02a43d3868a0ff41c1c2a107a5056e058838308920acc43a887707c2057c0ad48779c7e21dc7f04875927e104c5fb87170fbe096c35985ca8707112443a8aa50706431243cc0030ca921d622484fd08922a94058887900b621d243cce3f07c238c2224c449016221e402d8e3107c238fc047846d058e1e043d3891f1bed21e605888870afe21ea0adcfbf1dea056c43c487b8006195443d488790ea02c2442c2a3028e057a43ec54b06d921ee0018867058e1f1c7f048758db2000c32a82c708da023c7e086251fc521c602e8778816302c434f88710b021614224887b0eea21d4443888490f721f4442887b110e223e023888d802640ca443c87310ee379243dc88510e60836106834505420fb443d84230942164a43dc87b1d690d162108344910b39147f5888180b61de243ecfc710ee38ca43acfc710e63a72332c20d10ea372c3328d8090eb0c9c132887490e31a7c7de869f016221f471e805b10e23f6c33f8f0090fb02c4224c56b089121c602d857f1fbe1de636c8624894b1294231c6cf08c51a7e077839a816302c455288710d3e15c486587791fba3f7c7de82ab05a228443d28751070638f45878f008ef303348658aa5089212c43bc8eb31d6a379415582d114221e943a88e6306f2415a3bcc05d0db21e2c5a88e491fde26ec787469f8ae602c2258ce331f920bdc4c78ef6816321c40588fdb041a12c42b890cb0c0a3f7c7de87290ef112c643880b11fb602547de88731d4e21dc71e81691b8212c41cb82b30e5102c606680b121961a7c7588eb51d3a083443dc6651cc51a7e86585710c0a099c43d869f03161e2a43dcfeb1f8e3fa41688b5120a22842058c0cd01623ac474e88771bca027c6b684b1072e0aa4731487780b6219a058c05d04ce02c404f88770d3e0ca43c5487780ba371c256c20b00df01bc51140b184ce017404a856d01621a7c3c5804b1c6619fc6fc40b180ba033409d8fc70bca0b1416880251fd602c4256487380ba219a438c6ed012a0e6a437cf2b0b0e3c7a433c6d910e9218e48f8ece90af0cac42b83c690bb099c01d485b8b9a191242bd039113121460368754904f209c7684843905608e241cc26d043d07de06f82e3004607dc62d84ad0a6a2f0a41bcbd10c8d1d7e36c875e904f0aac3f3c3290c951a3e3f382a90d1d208615488169037401c3aa481786560f5c81c87810c7508d6011826f0a2a198c11a465b87ae1e0419590390cb5204e1628b70844b089c11246d78dae173a406c2a90e4d0cde122872685db0aac17683368a0304a428081808fff11b4239808f1e51024641480908fe7011c79e47e9841a2ed23f2c20b17691f1e236808e8a63046c29881208a770484104853a8f6b25b43ee47ab892a219239ec73d16a51e3e09381208efb12341fc44098812047a3b6c60b0e151da60d981d28e1715dc55d46fb83761d5a2afc60712010d261a482b91041085e10d8019042e157c0ff46cd8aea215a363c12f16622f0235ac57d04a51a6e17181f28b1f163c120467d8a4e203232fc5270cbd19b6468817283db42ac0f644698c1611a422f88168ca30f748528bc08bab0b242998368895b12b409245cb8bae172c2ea45fb872609ca1b6c36d0239178e30587ab09c611a21a8c4d506a1172e2b98cb68b2b0c4c14f441f883e20da1a6c5d30b9e0d3406e41b98372049214dc01d0535164e01083cc8b1f1ebc202454d81de119a2a0c01b0799141e263848289ff3c2476583131de912fe23584650c0e1b3a027c0b50172013a25dc243047e0c8434c85cd0d750e3e078838e894f07842b087aa88a719ec4268cd2885f160455243df841a19921e9c40109be100a1e8c3cb08010f3e207840b0a0e10ba1e0c401080610741974281850212a42b79076871f13ac1fd434f89c210120bac17508a90d2e3c58bc0865f138c2fd42a1881e102c0f0427f80b201746f7423383760eaa03cc0790755073e23c81bc839711cc409883882ff0a3c328417d8c220ab4402403784d609c401b882682a701746ef414b8a5e0302021c04313ca010c2bc8e37029605f40568043039605fc6aa801b0922054c719801b0ad6073c2298455091a13541e984211059073e3f784bf0b2905fe0e58211025e) (q (ReplayFast.packedGroup 6 0xab47b346db9dae0aac77746cb801e1202360c1bb07591afe54586468d63099c03d44cf899e0db2332c26300f51296367816a81af15fc06b407580b201d2224c54b08910fce30584a485030fcc140412d8ada04b2293c07113c513f62c184fc884f131c21344cd8a96133224cc527093107162bc81c48c53025486546178b0e1ac2304c1c7009d0d8e17c836289a319f426845eb856211e408042258b02089224fc2a9093d16b636c87be8a6f11b45e44529892a20da276c80705ee11d47e444e58346121418a8131071912ce2bf890e8463101c11844b1855616b2256c4750de10d6e236808f06b509361268d8088a7181436887f6889f42b43d383a687bf40b456643d3891a0b14452424d9e0201046fc4145858a0b6c17085c7049a074a048c41904ce0242027c04f01de05121e4c52f079210a2106c60d082217e20a2c39b009f21d4027407581960f7410785370d81013e0278075028a3e0c15d8f251c32016c2278075009e08347418e19028a3e0c15d8f2500b61dd41a284070e960f7c6cf420d809e01d470c81451f060aec79283d300b621c43608f870e4a20ec6cf820d089f02c47bc420d868a12441c1414580ea013c15d8f2507a6386402d87790a863e1a03ac2bb0d3e114c0a28075009e113c7a3810b10f61dd43f9820d1e9a101c0208664841b114c0a2809700ea013c085887b0eea3d34106888e88a70aec229414590ea0aec229814500ea013c34f844f939e3d342b98ecd0e1218a47a841458576013c03a8453028a0e6c2278e74828b03bc3f98144889f12c41cd8f471c16108402c844f080620b420383fd08923d343a58d90889f0ffc22784ad1b2112c647c8f471c16316c02c87791ea1114e03a804f138a0e6c79e43c38c6e021c2f541a587560ebc1ea846d09a501f67948b251e4d013e43a82bb009e06941e18f210d4e3cac30487ff06ee105c28f83d900fa3c9a1e1c2bb009e06941e18f2308461ffc1bb43c38576013c0d2844d1cda380c02c84b286e7082c5d941a58576069214cc7810f5906960d2804f05320dcc3dd89cf1e7d0dce4e78ece853306940278543053211d406a82c70c2e3d0a14ccec90d4e3b4a0d2c1a5009e0dcc5a6829886e706940278ecb00e21dac446429988a63cea0d2c2bb009e0a646ed81a51c0e0dcc3dd827e85330aec14c81a5009e0dcc02c84b086e71a9c36c8867135e1dfc3d288630006150c44a8f5885330a6415dc4ed159e0c8c4eb8bcf0b9a0aec1b986be853306940278e71139e016479f80030caa3d0459281911e85069614c83c300e206921e1c04f078613946ed8d4f04160f845118e0f215a2252272c3c309ca14a46b1820b07c239e443f842f0e56099436c8e77064e0f9403180328a5301641f08867095a364c2178d9489cb38247398d8f09bf016425643c380e2114c227840709620f0c3dd8dee89631eec72c43c380b21b6c36583d508ea0f0c3bc8ed288a71eec765444f88061004294844909bd0a66038804f0532069656784ed0d2a06945e785cd05750a667388e071d92064e02c863c829f0f6c3a1404f90ea013a07ec2d108b5015e67d81d3071a30da027c44d11460074027801300e2002a027c44d114601d41e980fd00ae150c09d8873009e016c4a4897b1c35013e00a89b30db21f843fc880112be115424682c509aa10142018417084a0a841dc813307aa048408f8007009d015e0a78e1f1dc6016c23a8759053a05dc281895f10021d3c16280570532040207ec44d11460f4c03a80fd0326042c70b829d058e19540fdc46d011e3df20c9c075032603343ba887b080e07ec70f8da5110e12c20fdc775080e21ec03a877900b6386c6a8862504ca0c9a0c9ce1711023dfa07ec8a300ea03f40858edb08ea0b1c3a98e1702ee2214080410b8b0a033207ec8a3003a03f43ba84230cf6135427281030b261234250884d08ae114c06187f10216098c8008b7300a9040e1f681fa81fb0f4c03a8f7f05a203f44428ffa81fb064c76d405782ee1234360871300ae040c22780fc9153308439a48a390ea228a41dc20f1075229e02d805d1bb9228e03a88a71bba017445148a780ea04ec2ef88a380ea12ce0018873058d12c62598f7a87a721d403a8f6f07a6385402d84b113923dc244cc64700a32c8c859849500a1224e1ed81fc87a70f4c03a8f6f1eda222621187411db1221e02d874a90f7160406643d390ea0f4a40fc0cb103d21ce236808f09e112c614e81911eea2c942588f728bf320bc0ae43d380ea39fc70a807500ba3dbc14e85030caa1d3c7b983d31db112c614e865482b737245928dca8163000c3d640ad815a360a03ac87500e902b66c38b251b0901d6058815b00ea12c4056869f139e3912056c5f9076202b434f8e488bf30b442e382450bf20e6c42288888bf321146fc44b182b601d44d6839b1c6501d60ad80b100ea12c20a7c14f0ef101d603a87bb139e37ea03ac3b100ea053c0568dff08ea0b1c3c087a71125053e0c8849505a218943d38be51646053a03ac6d9135e1de43bf87a511262c9403a8dfc8963056c0588df5139e035471a8e39136a1c220adc0b100b621cc43384b10bf2056c02d88868bf3056c7e344b18162016c43984b10ef2016c4d785030e9e15cc384815b1fde3c3c04782a90bf112c602d815b00b6140c3a78ef70962051c04782a30bf1) (ReplayFast.packedGroup 6 0x105c20c8401080a3a2c744840709aa16ec24a87330396115c0aa8e851d0e1fc418685830aea401c8aa82410f56190c2e28d650ce644b201cc07d0072013c15d8f631e4a07a47c1807f082e020e1ec873500b621d470c407f84de08fc00f840101861114041890301d500e603e8f890b763dbc1d8801d02963d8c07181ab0072105c323845b21660b144a683bc8073407c00e84010e620304222811d00fe00e417740e38762052c7c485bb1ede068c18a828f01c6105c323832b03fa42cc81c83db077a367c246866f1149038e80f84010536038c222807f05dd0a3e7b18f6f07623e1c168828f082e109437d88b305ca0bf4242848d0f6a0ef2147cb9304c61adc7ff410d99f60c8c08688d281eb0b1416d82e10c32171a03ec3b100fa0a3c7af88b1009e3ddc32082d3164a06043238f73205a2c8c0fe847307b622741d78d9b1e42101c1a784030fc603d476c42d39eea0a3c7af804f11f23dda147c3b10f92052c7ba82bb1e421254400829d10ea385203ec28f00fa013c15d8f1f05a60e16027829d0caa22547b342d3809e21d47094291853a064203ec519003a01f409d81ab052216ec18982d3091a204c09242d389b204ec1c29099058a105c39881248523007404b890f05222534162895f0b8e1d64710825702890a4600e8801053a38845d88da71dca06561ed8475129d01f628c801d032a16ec1488f1f0fe61c043b8807c8523068c18a82d3091a276c45982db03a60e34148823e85a7068c18a901f003a200438087710e5a1e9c337811b05a61a4c5928da107b622e44a74693824e368c1ed80350f7a253a0cac097121e3cb40d18315032a12344ed82c511660b6c2e381d3071a0a4614884b8832b068c18a901f003a200439687a70cde276c08d84a3024e0654169c13100720e3425c41958762369c1ed80350f0a06541048f8f05a63e4a337c2c505b62f941c68c128a33146400e8f691f2a16ec33786930fe7123422d82c5024a06ae0d585a70e8b19dc20246939f2a3cac26c801d012e244484c805b082e23ac483466f9ed200740d1806d0cde123409287f3090919be0d1901f0762200485683bd10ca105c6d280c70e8a239a28cc6a711f23daa147c3b10f9208d42c1828f1f1a052c1ec81fd0f920aec795828306420c34137801f0f4a2f9416288751206015c32e8e1f1b4a0c1c02d86ff091a0482147c2830762052c1908495061a08d41378663047e1f2400f88010f4e2f9414f82c5054619740b1821f02fe0c1c090869303560dac3f688610a3211820a5c26f0cc608fc141814b11660b5c19281d303460a44677414b846a160c1378663047e0a0c3e491630cde1974192828f07120d9c0a58238922326cc40043cd82de160c1e6490f9ed61f24745484386663c7a39cc04f1ec5172639c85c911491396177829a8897161c17180df0c2e008c22588430a61106e2f9856d08350d3e09984a30909038e2028b9305360d3c27384e501c6128c0f04387870e0e4c13986629213016446f41a7834e10a2483c4050e6219dc2a5852d0371241644b866a92070a0c190826f0cc6087c32e82d700ad19be33784250df5240624a88010006016c71088ff89b20c4c0aa48fb9cfa016470948f980a21efa0d3c1a70d2923de027855d1ec523d64178aa4919b105c46648f187b223c2479c3db11e304a480383bb173a1b02476c8ed11e114e623e853888d725743b0445f88be11aa478c4eb03461a5451548ef88da135432c48ed89d60f0c51548eb9c3e05a474448e99cfa05a470948e78346052e00b8331114a04cc01c814b095d238e57a83aa8a77008c171853b0c2d0fde4668acf082e101c1fb46fb803a068c5ad89da8deb0b1437a407780ee367c7c286fb1db901de2788077091a12540f78ee31f221bec6d246c98b0e182c01182e309561b22470d0bd01551f3e16287ce91bf032c5ba86e291b7125408940f589aa0cbc07a8f6e91af1254689485d88322172464c419175522fe6d18a7d1b3d22c646488b08e2f22fc38b48d180b6140a2e5cbf70fbe104c12d85ca91933d7c0278640918f16ec7c748c58b763e4a461c35f037922fe5fb84130fbe24fc12d88bd8cc2172a45cc4751dbd22d623a86c091633db408a8f70915f107c15084008d63106435846518832099c32848ad87b607f432346ff87ba1bfa31fc63f0dcd1cbe18d872e8d6f1e24431884f0d6d228e1548eea911f004c18b488d85521f9a443cf8705a21d6a442c4751dc51a3e2c4868e90e716ec256470588ea12a61898814886f10dc87244278b1206721e6c1d304da145213cc6f108ea397a083c0ef095209e401087050846041c3ba83cd0ade109c2334705895209e401084230cf61c143ba4863890a276c3f9c2fd11660b923d4c2c513b51c4e1078a568db71b6c1548712844b15cc11245fb847e09041b285fb0d151c161e684e30205142e1df839a899f01642d6444180b2299a1e0c4d503190db63d48afc85bf142c76a42798fe6001c00284a904f215bc1c783fb08ce138c1b684cb07820cbc1ff844107990a060b88863052509e6003800509520b7c13c870508420a0427584cf065d218e131841700f52136003839a8fe703bc3f9483b8552165241bc3130fff0a7c81c832a8a6f14dc23247f78b762b623f9c02500151dae1c786df0ae11d2e2dd88208e8716ec39083d68e27))))) (q (q (q (ReplayFast.packedGroup 6 0x295472d804b1be1027e0d78137013e03ea112c4230eea293433d810b09aa139c0818541044a22247b74225891a0a6c22b88871ec5070e04381651f123ddc7728047008238845a68e8b00b204dc7b581c305a2000c7ca86550a8904de12f8171074a1ab413688b70796074c1f6813682cb00bc7c0802f1ef20dfc76d408782ca021a106c4411c2905961068165044a0cd42a98154844b004c01289dc82cb108c5fb867b0eea004c8198165088a0bba106c02702e20e9405b81730026223c41a800a82e70cd42a983b482db1cbc0b9408b84c6105c4844087805e3b6c7b68f811ef236742dd8475041a3a040438f6104ce1b1c7bd808b09aa066439d87f91efa113c112408b805e3d847bc80711eda3b6c2018405087210a42a4854b0a6a120c0b681730d2a022c186831f047e171c13982d1101e0e647bf83491ef9021e0178edb1ef2021c26a887285372c8c3df4087805e3de40388403080a10e4214853502da1a54043828f8046002a106c02f1db63de423a8f810b7618dc00987eb041908965928f7e841b0f0c20141ef88ea3b5a0d7c1af044a13341e5416f8992199a050c3b1018500be0178039041a00e41cd802f807203bc01781bf005e05bc73f84191eee00e41d880a111623d7c259826700f63dd2050c16f1c2a00bc73f84191eee00e41d880a11b36072c790802d07b23dc425987610cca3dd20b7c02f02de06fe1d885bc82df00bc01c816f037e16ec01780e30b7600e41d88a7909d628ac4c18407085214bc0c083df08c906fe7458e211ed601643bc89c91f2a12cc7c7416f805e00e40df85bb00720ec432381cb02de1b620e5c25f14f213ac51589830cd205b43ce8428837f3a2c710841900b202846d38ee50db21cd43d283d91f1e160c0f98d07058a24b47c940a180b202820bec3db012f07f43df402f805e3ddc01c8641076205f40418f21012e1c5c1748a6682fb0a0c11a8587061a0fec1e08f74812f181c683857907f60e3c26e84e3115e156c23e84670bc6197c33e858b0fda18b438682b906020e242db83250b860902017c03902fa06fc01785bb118a3b944768717055a3cb471088d10e9e2c3a017c01d0016072c1d880970c1612cc2558c6f067e11b41a086c1058a116c01741cb8e2e004a0dfc03903570074005826f050608d43ef8663002623b41fd832509ba138c4598341115d05f607f8038812f0cac81c81292002191c04b88ed02fa0e9c47587591e5505f678f875911d10516077901e824f10fc177411181e213ac23440ff81de181c68383fb09ba138c29c88ae818703c42758a79087210a429784be810703c44764039807201c404a808311ee3e242dd8071012a23dc7c4852713f2030c30181150bf1030e7b78559106d020e03880831f1216ec7c38f6f01da149c18990631ec6030c07f8e830e4204544198f8300fe00ea07fc0711ede3e1c0418f890b76149c18990631ec608d4417873306be0632061c41708323a0c0d58048810701c40278f631f0e001c29389f901860444741805d0e4200b404185030ff20f541ed8f8311ea1d3c45f84f10ab203fc0938492822301c40618527009e3d8c0f480831f05030e0278f630012105c20c84011d060a0c1378049063a0c8411f80c302220cf410f81be807f106403d4039807200fc7418f6f028a0aec792805d009e3d8c20c802d0a06020c1ed874f1f06367c2b285171f0a3b74278817d13a9051674184191f1216ec32390b30eaa367c28b80df8882386201fc039007e0aec0a280df10ea106431c804f02de072c865855d10de0e1470941cb8e6a000c1ec865500e5037e15d804f1cfa037c67d84fd073e112a0a2c875057605bc0a2808d0006125444282c6828b0aec7448ddd052239b2071c16f14cd00fe01c803f0c82038c70a8517115a366a071c4411cfd01fe131807e80fb161c01181ef024220ac1f140778d5a0f3201fc03900fa00fc1c380770b76038c12d893f02aa13842fd40e39d16388402c800306fa3b9203bc0e30a1e072c28b807710a2368203bc0e3164a0a3c2bf8647025242cc4148755077a3664246814500ed072e071850f05363d947428e1b04ce01640e188df12221b8c16281cb1b410a6e2bf8b250ae60a3c0948a67012223ea147ce8701d7191c23984330e7501de133841b012100fe03e80390b0e03ac01f85bb1d163cb4391805d10f2231201fc5870046037c30b82e3001609a4298882b007e038c11c8b25120e10b403b416f914e177c70140eb876203ac2dd8e8b0d5a16f412f80df083238841e6839f00b23e3c2828b2081d70ec407185bd0a1e03ac74284411c3503ae011800b0d36004a071c41708321004202840709aa1ccc39d8e85164a3a1a03ec03900fa038c2fd829b04b603aa071c3b101c616ec7ca8f2d0b7a2402071c2d30832038c0b7807f04d20a3c1e642e18a9614bc29a81b885a73a2c73688ff1d110a3e13182590ae6090432b85d10bea2eec2f8849510623a240c58f2a80fb01f4147829b8b763e543538f6a851f2abc0758155927e096c20987df0e6e0582075c0eb083205547b48e1f04ce01640e188df12221b8c1628da5039712342e441558d4e23ec53340eb9cfa1a9c744407d876201f406080e3118e16ec1ec8e8b0b7a1cd402c8e2081c7191c28780511f19030603f826904be0f3203fc16f0b0614540b18ad480fb) (q (ReplayFast.packedGroup 6 0x39c0fb41ab803606ac0138589052605c40f78041116e07de0b8826904da0d142c48cfb03a623741f6838283e301644ec41ef804e002c43a8012837701644d741ab87360aec0d581bb05521eec7538dc11e8e01744d7876f1fba15947ed41bb837616f46fb41bb8356017c009828e835700640d5839b176238f43dd8df6835706ac00c805f07360aec17a81bb03d30aec047814719f6158424185130bee21f20ddc15f057e3c147ee84871e921d244b241ab80320e6c15d8bb105ea05ec1f08e3c82f7184415f817b07c23d1a0bdc611090e0aac1f0817b1e01065667d83cc83131f24022c01f008a18342748c53080a109413784ba80df05dc2f54045803e03bc0d5801e807313541fd403183760c9a00fca4d006200e4022826f05060c844eb86630f9207a43ef8057003e06540378fcb1f8e3f2433a8f3d031213b42438305140101be13787df047e0914141830d13ae12c47ee8f4f1c8e016c02489031b91007e00f806e806301c4018401f84de08d42b782830642198c3e481f903d21b4400f406f84de0a0c1908057032a08d42b7866303f207a4368861b0c5e01bc32e4031808a240c1378030803f007c10f81ff01b214320e1c29d0f5906be57b81fe833b0a6442c419988da023c276414b80b601261ed88a90de50116526819d007209bc0a58095003e090c11f87c9046a198c122856f0b061ab40cc813b064a0e24459830f06ce08e4104804919de01140e68425208e06040d78989023e12bc1b58c750aa618cc2778b0d0806101c1ae41af8b763c420ccc9c504de08fc1228243061a007c0cc85bb0d850676038814a807300e47bc419983020abc5b8419586120bfc32e414b949a052a0c1c4ff031905d62c4819d1e35058e24a819482af0cac81c831317ca10ac2d141459042201440b413d8a1e04a440d8dc680df0c0411c81f105860a54178403d80322ec200dc03d00de006c083802f1d021bac791805d073613a42018095080a10e420386ed025f0f2409e816a80df00bc01e8107003601bc01e801b0c1a0a0c13787c9064208fc2748c53080a17342128a8281af03bc364403d803600f406b804f025e0d140a28f5f008e0aec2248382828b05c4134826d0b1233ec412412f884629347b187411dad035e01e801b005e3b6c7bc847500e23db40278f6100322ec470b82bb1e460b1c3a990570546051c100403d803600f406b81451ede3b646cd8e7f08ea0aec790805d00061fe43ea812f1ee21604027842f1ebe3dcc01383a2828b035c01e801b02ae058c0a2416588ea1b1a0b1c739009e07bc16382bb1085055e43a888e828b013c73e40f9804e162410182950ee5035e01e801b149a1ce4027887b0cf61dd46cc8f6503de135420383e502e9027e05e8694807b006c0178f6d1ef200f4037802f1d023b6c15d8f2306661fe404f84d508721014214807100460b8204fc455146a07ea01ec02f003600f4037c04f1ec100f67bc826f00e200c653a91628037006c01e8031005e041c740802f020e3c8c3a18f80806300bc00d81071eda3e0401e8f23006216ec0378f6101de0c4c08381691c2e041c76d90631efe31bc234846d09aa1d3407f820080df005401781071eda3e0418985bb04de2dc416281ff113e058c141836719de03bc424403d8036021c00d802f020e3e042dd8f6d1db600f47b081070dbe04441c78f7f0ae20b4430380f8807b0e3c11a4031805e006c0838f811eda367401e8f6100623a040438f2306260174037836d0a06083c7bf80ef20723dec30584ab08d2165406b8200806300bc00d81071eda3e0401e8f61013e3c8c18985bb0062418c7bf80ef003a31bc25581830b4e2fda04fc02f013d03e65958f7c813f16ec083811101fa3dfa01ec02f0036041c7c0803d1d02021c3a18f22810f041c061403d803609bc3ef80318026051200dc08702ca00c400d803d1ede3b647bb8f2109b201c40cc8b4d1762420c73f87671c2900f60b28031013e00f407c85bb035e070c0ab8e8283870c4c2dd84d90386396c76b82670e76417477082d105e63b8a0e1c4d9044a006c0238705176237720d7c09f01f20594018801b010e16240b8829304c6105c0d781f705023e1a0d7c313003613643488047176206bc382820c835f07dc70f40f9807a027c7c48ee51d16038e02e863c807b059401880870846101439886770b2614b4669803d008e405a04fc1650062021c7968ec50b76027c023804101c5027e79685bb1e4a108c398859307aa22d2018c08701f200c47b78ed91eee39fc790805d09b2000c41f403181f2059404380311f123a0c79285bb00ba0c4c281903917ca0b1404f81578b7e3d8a04fc0470b1205c41d2826d084206b43728446806303e40b2808702ae16ec0d7809f0386396c76b833310e201bc32a8ee300622c947704225866620fa0e1c4d90959027e18984d902e20e9413184170d22070c04f820d83ee3b8a04fc05d0626136419986d90a061fe43d28765013e22720e1c1f71d1106be043816501f2055c2dd8ec5008e11d4012800b00261fac49f41579dca3cb44298e8a81f3059404380df8042108c33d84990ced027e0ab80f90b29021e0438165038616ec112809f1ede39fc03880410419027e0438165038608942dd809f1d06011c02080de813f021c0b281c3044a16ec04f8aaf02aa0cac323908304ca) (ReplayFast.packedGroup 6 0x64e2ab802c82eb05d4592817b8e421eb46dc41759b7a22446db412b8012017c09581738e4204e2095c3b11b7616f46aa89bb1af901ae58283dd04222d4c1ee859b025601aa0b8c2ab0b290566329885681370aa4735405f8046017c00483b1013605640b88e590b7a09fa0b8c05d02fa35820acc5ad00bd026e087805f8012017c04d8e6b1b123b5419981398fc204da04dc05f00120ec44dc809b1cf6016c2de8dec81370aa402e8d9708321eec44983db0a3e11e47a9877f1eb61a8c2af8f5680bf017c004809b0272398c04285830822399209cc00900be026c6b08e590272161c2c18e691cca125437f805b10ea376209cc00900be026c72c83b10272016c2de8dd88273002402f809b0272000c32981910c0a1594734815d0895026e02f80090f7605c41d889b902b215bc04d417185521f9c0428159837e051673a805b1bc904e6001875f032226bc86590e51d7d017e00483b100be04e434f8ecd1b220aa40a285bd03e105164d7876f1e9e15947a6413980be002439087e102720512097cd81025e3c2a0a2c69f1b0204de20c8754813713a4202843908520f24299816b0d761b4436740858c1a05741cd405f8012026c02f85870b061eec6bb8ed31d9e12540eb83dd0422021426a873d096e1754202405f8f7621d4159805e8137017439087e10136161c2c181370273062c42f409b82720c340c587a50efe1c843f0805d111a18ec155809b05ae0b74120824304d209640e9413983161e9439087e100ba0a7c5f287a305520b1404d85870b0604de4648f151b0e04be20c85048137026c04a855d21ca232478c409b840e14c441581390a9613143c6405f84fe209a004c01b025e021c02f809b1d363cec02e80090b5a3f12097c09b00be3bd40048fbd1f8a16ec09784d5095904be02f809b00123f147de85bb1dea100c20384751791034e3b2903901a5026e004805f013639840878eae8213181c22f86588137017c2de81090136017c09781371c79043e154810e826f16ec06181f714cd04be2678108821f16ec42b410980be00247848e4300b226e2072c241194e0d0c34540c58b2e1ff4587409b8012017c04d85bb088207e204dc7bb1e11017e02f800901363a9408380c51d39038e77e80e31e85026e04d805f004e162408380c5050203947e540c5804e16242dd8281004e162432382651646295477e872310323bea04dc05f0012026c0838fcd004e16240878171052636fc1318417016e242471d81731e8a017428180031dfe420c084409b8012017c04d8e3b020e3f340c98efe80bf002402f80c481a7420c04540c581a6009c2c48107025e3adc14080c51d6904be01385890d1e109c0978281026e2c947334137804e1a3c73440d3804e162408380d31d6e16ec1408eb50e46196c75940d38b12009c149841702e2098c09780270d1e399462280d2825f009c3478e6a81270f9439582650066018c193408b8626136446a813717c9017e004805f021e04bc0838047021e009c2c48171052609a4005826d016e022c140801302e605142478277072a024c0e94145804e16240838f0f028a3d42045c0270b120a4c0878171016e041c0458e4b02e63d4c788814580ba2232045c08b021e162401381071b9a0a040628dca821f0fe42b9822703e60fbc0cd810f00aa1be428b81b4825f017c004812e826f1f3c0ac412f804e162409782810b12009c149842102e202dc083804700161a3c0098173177a0314769805d09b20ff41a3848d037104be097802702e209a43478e0102ea0f3436a85ca825f009c08380470d1a002a049c2570126090207dc5bb01f3016456c405f801203ec02f81070052009c2c48047008203e4126874b1c9503e60138589160203e42dd8281004e16240838821028a1c8c78740f9820e011c0208589004e0a4c0b8818501f23c4415481371ea60bd40bb89d313a21764410405f8012017c2c480270526105c0b88263020e1a3c02380411bf6305c0698e0080bf002402f8589004e0a4c210841702e209b413180f9020e1a3c1f08317025e0a0409b81ad05ea06c40698f150e463c4a069c5bb004e16243238151102e290c5b282a5054e11c423785f10be61bdc069412f804e1a3c2c48293084210740b8826904da05d42bc848904fa078415086d703a5022e2c48027011503ee04d8107111d039e6af809b81f615e438b408b82e2022c1494009813605ec04a80091d3601c47de86eb0dda3cec02e84e918a6101421c8407025d00260bd809b020e00240388e9c801305c41318589012a43940048293082e1074073810702fe2424038810710ea38ca0bfc0711b6d05ee04d817b02fe11347b68e9b05763cec02e81ab0aca1b4415981470d5a0a8c19b8ca68357017443c8fc082ff0e6c7de417b85760d140b88bbd04d209b42c486e50eb9026e00d81ab03de02540fd80950aba07bc0bf80090b7a1ab467d82bb02f618142b2809b0da210dc190823b043e074c30d81fe82f701c47ee8e3d05ea05ea0bfc09502fe07ee27486ed080a10e41e4842902d614cc16486ce82ff05fc0388ea682ff05fc2b285bd057601c47ee81f1135d05fe04a855d001216f43568cfb057607ec302809b0da210dc190823b03a6186c0ff830102fe18ba0fdc0711b823f6c39481f10edd07e63cd8df683ef017470441ef820e001c18b40e78e2e))) (q (ReplayFast.packedGroup 6 0x32ec3008c9d0aaa10344504079871a01e2058c0c7024e12e203cc079047d00b620c802c8143068c00e811a813b083c1ee881e8137092c115880a812f07c40a2408d80b611ea02ac5b50616015203cc24304960c7c0e94077820e037a036c117001101ae00f8f628003071c000404d83120022022c0450011011e0838046803f007c004403d8562084a01cca9f0ecd00ce46186f0805b01643aa80cb11c10026004802f000300f40008033001200b475285bb0c8e42cc01c856f0b063a7c1ec81c10e6611b4203840101de02fa01cc0871ce20ec40b987511cbe341c7508653161d00ce01680390c16161c01e80010066006400481110ae205745d887230086194c40b864b0eb22baa01cc009000200f4016803300320ec4043804d0ade160c2de86ad01ca091403583d706561e0443481d1055239647358e6906260dec077803880d7021c57585bb1cd637b475e82a902ee016c1ec807909ee101c236840101de119c2978e6b1bda3af41548177108a016c1ec81d111ca01e4162877f061a101c3a88bc511160cc2026c0870762013457585bd1a0e194c32587510b7639ac6f68b0f1d8101361eb88210f4e39647358e690b2a0c4c0c6865301de1354084403d80120284016c001005a3a740268ea50b760604195902d2106295472f402d807a00040198009009a01b43dd8e6b0b760cac427802d1cca07cc34d82c511ae39a2016c7bb0e66101c01684031cd21354294404d857600f60008033001200f47388e9d009a3a9426c85bb04f1013674e8e5f0d5a33ec03b8ea3092a01341e68e9e80bf026c472403d800200cc004805f007a39d475b83130b76191c5b882c503e614fc758403d80e200f400c87bb1bb239ac72c805b0b76034c195405f800200241d885bd0d5a017c73a8de500b626bc7598565011e1b441598eb108da329c1ec82450b4a13da02fc0010066006403883e10f7607a4733402d84be02c2000c0090066000401686af01e20ec40e5403f8f7e3bfa016c00100be002401983b10b7a1a7c03e86d900061dfc41888470f5a00b43b085730abe12cc131809d007e1c1c15884790eee08c430f403f9fae00fc7ea402d80fa000c3d687f71fa50006019805f000200241d885bd04be0aec3568077005a38cc07d8fcc805b10640168059012e23e471c402d8fee0232000c05f001200cc1d885bd00023cf4703841900b21cd408983d9092a038c34d8f3e80030174390800119f6096412083430f5a00b42c3872300d6089c0f98573218a175c327840701e616d2035cfc70caa3f3a016c05d08321fdc0468fcc80031c843f086ad00ee00b41ea87ad00d6160c11381f30ec215cc37c85b505fe0002058c6ad00ef161c16c8019040a20e4103405f80120ec42de80770142021c02f8003135e1eb44dc87f71e2e157c78d407780ee010c05880c11bf209fc1f082bb1bfa380434485bb113237fa060c7bb03e20aec0878e4a8163000c3f089a5055220746fc8689119237fa03bc059000626bc4d280b10576097c15487ad15b216ec03b8f1681630aa415187ad00e62b642dd80b10d12051c78e8f1105223b52058c2a90d5a127c0ca8f1281430ec430684e9010a101421c85870baa10a41e48462813b3bfc77e8ef9083211aa04bc05d00b2381c15d8e3a80fb01740ba406d9cc6043c75b405f80ba016413f810f1c2100ce004803300da017c6b48b59014205ea036c05f00da0024019813900be03c400483b1130613ac04e8a79145610a4203852f0a6d01b6019805f001201f4036800907b602c42bc80c111261dfc04b84070c91025e1ed83b10802100c2738429087610f42e98245033a073410486f9012d030604788cd08da147a058c3db07ee10642dd851f09b63f5a050c8cd0eaa1f5c81688e280fb017c0048db702fe027420c864721662eac1de8dbd091a0b8c12f807c813b0aec03f408d91b63f6203fc5bb1b7d01ae7e888c91f8d00ce0cd8033001201ac3cd88ad1ac101ae2dd8d751cd6224c42f4033814200cc02f80518c0e1daa01ac059011900ce0cd80a1001200cc4568611006a373420c813d02b601fc03d4035806a2c94323879b00a2361a01ac79b022a360a019c05f0182002402f80a100d6016430880b100b20ec420c85bb006616f4728403380b208441ee809d077209143eb87dd0dd2090439290470f8640e4173830d006600d435185990b362f940db80d1097a0a9c37b82490f2e1e5486b90df059e19e2058c5bb01cd01ae36c806b164a02c402487bf1b9902c60018191009216ec6eb406b934a0aa409780030c220644058806b00e61a242dd8ff6816302c42dd8dd2813b170442c821107ba027438d406b8dc6401c36c88230efe01aa036c06d026d028602f8009014204aa09cc3db14f228ac20b84070fb104ae02f800902560aec09c8a0b0caa35b40be8eb682733acc3dd8e668257002409587170326282c09c419387c2064a095c00903361c5c09581ab02fa39520d5c059009104ae6ad805902562b620cdc2bb00bd064e0dd8d58825716ec6af81bb1ba9017e02f812b001239c41d8819300b216f4703419380be04ac00480491b1905d602c8e06825704ac004805f02e905ee0be8ea482eb35a41d8804900b605ce2de8de08257002402f83b1025605cc2af819302e9025e04b8fd282eb017c0bd800882e7002402f817302e9) (q (ReplayFast.packedGroup 6 0x168411b4061801e01842be80fa8273023c36884e9027211fc22882c880eb1a9c6ff8d871e2a01d4734414f9dea35f477c86511cbd05161c789788283068c18a80b10cda01e411d81248273180c340847d0c59032611f864504d60322096ce351bc219446aa41258afa0ad411781de822f20cc43685ef0d5217d4550410d8afa1b4437e8261082a1744114860081f7097415b814481930e4411b80f6814b068c0584061845a2d0a01fc1e701c620442bd8061007e3bd47828df7014a09541df828704821d2432a830d06ee1e9c001844f053a2f9429e8f071d960b142128aaf021a158c44b8c5f115d0296030803f1dea079c7808255033612cc11f824105d63c1a01fc061007e3bec6fe80c91e1a01c45728287014a135c02c805b058a399c08b8ed08193018477d81e704aa066c259823f04820bac78c403f807e1b2c03080fb08e60d641638377091a000c20b80c91a9a0a7402c84d71aee1ea46b041178ac62abc072825f00f204d420f40fb889a018417b83e71af900fe3658061007e045c09288bb0a1603ea092c06103ce066c6fc8d8107ee3b3402d80a4822f018408b8d8102fa3c4208bc06104aa0efc11f8241035a098c345870d03be08240f5878b02721d640b7403f9dee35f444983bf073600fa080c1b3001e08fc12083c50bd2079207dcf0f1b02224c31240618e2e079c03080e38af6095411f824100ca09ac066867b10f619846534065847e09041b282730512202a030c0fb03ce045c2bb809b04aa0efc143823f048205041b2827300c2019471f8fc109ae0b141688fe311761c2c7f2812d0e0a17f47a4814f09c9019612a8241061a11dc0ce8e310caa00cc14e85bb1e762f3c7e2406184aa08fc08b81e70aee026c120836504e6050414383bf01f6018403286a709ae029416280e300b6049423a8100829f276c2b18aaf098a107a092c709179e3d62080c255047e079c2bb809b04820d941398481028204043458d950e1a0d0c1ed81df11420824203815a8203095414383bf0aee097c03c822f02ea077a071cd5b1ca611d41ed894f091a0ce40928c670e3219aa032c255047e079c2bb809b04820d94139830d0282163471b8dbb08ea0f6c0a4894f1faa123445d8fd7102a038c12f807905b6276a030c255047e045c2bb8241061a03ec226848708ee053c0b282ad014a0a7c1d087a509aa1d442028101116e0184032892282cb11dc12a823f03ce15dc04d824106ca09cc0ca8709179e015c11781df0546037c0b2419584aa08fc0f38577013609041b2827304c60654345870d03be08240f590ad0ca9065612a8287077e15dc12f8079045e077c17c81758606158a0a7c25504820c340a0819d08ee053c6aa416581aa3d0a08bc0fb022e05d412a8481047e003c13181951fc205946e1419584aa08fc1318481001e09042bd81a9014a016c0ca86610686100c2888bcf10123d520cac255047e15ec45085d1051a32720bac0fb08ee0954240823f0482003c131830d02ea0674069417584aa0904186823f04c612040078287077e11dc0ba82ad20ba0a7c16287a50ea214ac3c8848d0f1d05d623b87411082105c0648db8822f03ec08b8e3f1012393208bc0fb089a0954120830d033a05d471840fb822e06542bb809b0362391c7e48255077e0a1c24084d7014a050416282d100b2016c7f78eb31e9e1c2c07d800504be08f40dac30703bd06c62bb876d04aa0efc11f82410736098c1b281ad061a0c9438681df041207ac3c58789207206c43ac8f4115fa3d620d8ce3715fa394a0cac11703ce0954240823f001e098c0cd8fdd1fd206546e4419b84aa090411f83bf0af60e6c0d6819b0c8a159c34e41ad813e021a0d4cfcf1b760656449834a822f079c08b857701360954143823f048205041b2830d04e606a423c819d1c663ef46db80c90eae105c3ea8401080a06542058167175906a62bb809b04aa08fc0f3824106ca09cc13183bf073611e404f86450e1a0d0c0ef88a10412101c0c4c3af205a1e0c0f5409f89d628ac04f8a78822f045c0c48fc704aa0904186819c83130954120830d033a06247df419d88f205fe156817e8313120400783bf07363f4c0be8db8822f067423c811703123ef20cec479033a062423c8255090208fc00782630d8e36d20cec47903ce10441ec851f082e29e40cdc4050af6095411f82410bf6198413588c0828716ec389411788f21fec1ec84b50faa1f44132851f0ea61e9c3e5851d03360ab40ed85690ce2257c3c88101053e045c30e8143059a12f419d8319092e1fd43db419b84aa120411f800f04c61b1c6db4195853a3cf20c9cf3d0323016c3524189855a0954120830d02ff193414f86c50f4a1d1c45040a584aa05ec15181df0412029411f417b84aa212c48641759c6e38d44208e328187041c54880c282e70a24139416f9daa35dc0be8eca82bb35740258d7282b732243e683a8828b15ec3b440df81be234209ec4430ba104e66a6817d1c0104be22c816f091504ae75486bf1ad5049e35086e6822f11e430f411385461ffa087c48d0a8d03ee0d189db1696131441e4005800e00140d18b4a81e71f541d440e581ca1002078cb251bad039e7288b251cad039620584e481c73cfc7a08b251e85037e3a7905681a736d43638fbe81a335b44568ea6818f0c9483d40c1871a074c0d480b0817f) (ReplayFast.packedGroup 6 0x14c711806f00963a32037c08301fe3cbc0378f9c81633a5c02c8e2c800f00f40e380450162001c08388a310ad02de02c8328800f071c0228053016200f41eb86470f02001c06f80b7010e17ec12281d105523b1c0c58e5c816f389c0258e90800f00f40e3804507ae1e0417680b1000e3e8c07f8fa6800f00f41eb878105da1e9c0e3804500a602c445680b719f6001c27487db080a175436d4007838e01146d580071f5d02de0e380b701fe3eec36d859501063cd205bcfb31dd620ec42a8f33061a097c46940b18162071c0228053007a071c02280b70f3637cc07c8e5c816f108c3ba867b080e13543238b230466115c1ea848d0b2502c601e81c7008a026444c879b1de102663cd8ee880933ba44498d7a808f03940d1841712ba02c201ec1c7008a011c0248f971f3e17742dd803d0d3e3e6201ec8751c460aec7978ee7089a11d408282c70fde1d4c3c087c520ae00f415181471f3901260e380450092014e3ef85cb082624fc5fb850902c2055407080b68093033c34f80470132071c02280cf01ee037c15d82f519f6389c7758f3300b605dc0e380451dd60aa40248dab000e0afc24386851399001e00a81c7008a181404786d1028e15842898483098e132c15c83630602014c003833881ef071c02280f681bf03dc06f808509d2101421c85d508520f2425240df8576389c7758f33012e0aa44d780df0f8e3eba07bc69f1f45033e2dd81c7008a026409f8aad0552033c7d98083027e050c02d89af01fe3eea067c5bb1f663a640438059066e17ea04cc1c7008a11340a28cfb025a181404786d1028e11b42b0848305460ae42a5838906d21a6426a80990d79011e0e38045008e177443a8e2305763cbc0838f990332033a023c107038e011407b85bb1f66071c43a82bb10ee0d14023813708461dd433d90330026040c2508540826f011c0e3802508921b82057c717015e055436985ca81ef071c022813702a60d1408380470f7603dc67d8147011e0da4368802505720c0c1b184590241054e0e38045028904de0e38045026e05163dd8aac828716ec79c413f8b7638ba09bc1c7008a041c2b7856d21ca04b634281018f6203de1f08eee8193032473780591c09032602d8152813b178c23e84a6812725845c4407f915e137441640758c1200fe00d8037807e1ad412a8241061a01fc01f857d047e00dc0f3836501f6034c0a7812d04e60a240ef82a30b720a7c3d090010f4a098c080822302f607ac0ae820f028500de01f8075164a15f412a823f048204940f3836505ca040414383bf027e079c01f80fb00ea2c9412a857d047e0904092836505ca04041df826b071a00dc32b80f7063622842e885a9081e2e1c24185131406152c204407583ce00fc12a80fb00fe024c2be8101013a02b42e382d11e0e01d478740ad81f6034c2be825502020efc06480e503462abc2b3816d07fe21aa04ec093007e079c07d80d304aa08fc131857d0202184431c8145013a37ec7328f03005a02b204ec255007e15f411f809303ce03ec069814504820d94139828903be0a8c03f830d02f60a7c4f0853c812700fc0f38255047e09041b2857d013a024c10480f703be0ad40ad81d2812701fc12a809d007e15f408081370b8e0b4411f826303d61e2c36c815d0126050e72780591d75024e04988931c8104de12a803f0afa04040f380fb01a604dc11f409d80fe00fc0f380fb01a6095411f824106ca0c342be8101077e05142fd827305120a340ef886b0546101c205809d08ea0e8426a81a70809027614f87a504ca1c7c758804b1c8901fe01f81e701f6034c12a823f04c615f4080809d029e01fc6be8eff02863be20a7c255047e09041b282870afa160443d8125052617ec1c38273057a0f2c2ff83eb0b6501fe0f3803f01f6034c04e85b904aa08fc12083650a9e098c2be8101025a09cc144828b051a077c2e8862b029e11d403f8fd11c6a3f4c6dc8e9f0dba032c4a9407f83ce00fc07d80d304aa08fc131857d02021b1c03f8032829f36dc7e381431f9904b62be82550202090433d87750192059c20582ef19a5027601f81e701f6034c12a823f04c615f408083bf013a37d477a8ef71afa3bfc0968efd0f5612543ee87e1210642b446a8bc11d923be40a0802d1cbd04b601f81e701f6034c04e857d04aa04045928145029d034e12a8241047e07140a3828d056a17a204ec1e7007e095411f824106ca15f40808287077e04b404e812505ca034c09fc38704e60af42ff81df10d6174420586270b6e29a41fa40d384aa08fc120803f013a0494131857d04d60e3401b865701ee22842e882090b52101c5c3846d031102760f3803f01f604b412a823f04c615f4080824101a604fc04e84750a4207ac10481df056a17a40adc58b051a188c377409d9c6636dc7e3809d1d3904fe0f3803f04aa08fc2be8101026f0a1c1df80c904d6097c11e82b503be0c1c17d856281a73ef423a80d2825b079c01f80fb04aa08fc120836504c615f40808b25028a09cc146886b080e056c23a80d3025a059402c89b30fc204fc09b8db882cb3a940be8d6882b73ef47198db7005a3a720a2cb250c0603ec2be8255020208fc064826b155e097c11e82b50d0618cc0ef84830a260bec2a5890481f715f412a810104820efc3038d0707360514345839307221c3436a80f72296)))) (q (q (ReplayFast.packedGroup 6 0x16ec75240a58112013412f823f179e098c1c6801b04820c7c0e9805304ea0c3401a8001072e0294154861509be00d2052c035027e0e5c10582a7054a07ac3c18789208e40e454b82490f3216ec6208c3d0e2a0b345f240898112029412a86e8814b022440880370af6097c12a8079179e090415e8aad027e021c2ee830d03be0a8c14f890d0f4a01641328b2314aa3a42044c0a505f60c1c050821907320e2404440a181da028206fc963152902962bd80ed050e09545e781df056a0be4181856304aa15ec05f8064806b038401a805d817e013201ac053006a029402e80e10b7636ca01ac6cb0069029605280e1003e02fe16a82550af608fc12082c101aa195c10c81df056a02fa06ac57b04aa328c45040af80b226e477940a580ba03fc07083bf090209542bd800f047e09040d68365061a0c94386834303be228488c840b1876167c10e86cd0bba037c6bd405d806e00d202ac8bd0481010e1048054806b0354021805d01fe16ec01a80ae808700d42dd80e6806b03fc2dd80d5014a006c02680e1020e00d475780531bda273c75e84b31d862204752403581fe16ec070810701aa006c01a8dc5139e374c2598dd710e236fa01ac0ff0b760384083801b006a146c02189cf1c85010e07f85bb01aa0134070851b008639440668e5710e203e201ac0ff04ce035402e80a50b760384083813b009a006c2fd8245073a040408180ef0069040e2dd80e10966040a01ac05d03221c9c20382a908063f1426a803482073bfc4388f1c806b01743b38177006a1d943d941019fa6203478b40ff80360134070803d0bb903562dd804d01c203542ee80f1809a00f400d40d5814a013407080d501e203fc0438aea81ff016402980871c2103e607080531c7503c606a801b01c203c407380591c9638043dd8e3a81cf0384052801b1d6e039c73540f1809a014a06ac0a5003603840578107010e3d2c4e78f5709663d743bc8f44806b17941e98034815f006c06a80ae81cf1eec75240d581c218f477f83e110ce1de40d040af803603847888fcd0cfe3fb43bc80f11fe5029605280e10b7602bc0738aaf01aa020c7e640d59dfe2d343a08fc5083e03541a78fd881cf02942dd80af01ce006c07c80ed055200540b481a3062a234c186829f0f3e411c0e88245047e0e340988563058a171a07cc04d0b76039c00d80af00a6020c0708aaf04be02942dd804d1e22234c0c7830d09aa139c457834f0202043c43140e7809a038407340af8b76013407080af01cf00047b540af8b76013407080af1eee3d140298e3b1dfe016c07080e71f9a11d40c340e781c226ec07f8fd6815f013402985bb0036039c2dd80e1015e03e408384230eea1cc420381010b26113c1ea87d5075503e67218f4b11023f9a057c5bb01c203e405781010d4e1de402d8e4a820316ec0708ff30f763c72057c5bb01c202bc78e8e57137603fc7fc40af8b760384168877900b602ba07cc0e11eba0b4416f40e781c2042c07a80e71e96273c7ab84b3164a3d4c1f08a5281eb00bc7c040e7821618e407080f500b6390c4e78e5101ce12cc72a83e11c9503d607086d910ce1dfc3d280f1123e3c5a078c0e1164a127c4d240a5809a038459085bb1b7e36cc0298d5f014a290402d8867135e1de46e980f11ba9029607080a501063732052c0e1155e097c09d80f91b8a1a9c0528dd7003a03b40d180f501ca061408d8c5f083d03e6070842301ca01da070c0e1009a038407bc0cf0432226c1438255077e15ec1378bcf03ba077c17c8530819f0b5406740e180ea02542408255109a003c1208dab01a635ec1868da908ea05fc6d740df833a36ba067c251063a1882066c57f033d031613d8216814b02946cb40af806e02bc2e38a5d048a211471040af94ba380204cc037013202bc7cc8ee71f3e3e6c7ce85e7203629f2057c0370d0a00dc0578fb51f7214947d740af806e02bc0ce8eec815f0f641d687d50f4e0a7c1568eeb0a4a3bc204ccf971e623e947d48fa71dd2389415680c4809f013c04ac0010035023e20183750801001e38784028003001c04787c90001023e01e80070116041c7cc8585019a3a340478e2300b2000c17986551f39023e057808b807a3e5c042c03d00a6388c00380851f323b9c04584751f3a03ac32a82b10bba1d4c15d852281172c947cd8f991dce022c23a85dd0381021671184b302223e6c0e18f2e807b00f4083800705e6161406680530d0a04047488faf0376389a01ec03d000e014c2a18085011e3e8c1f0808b1f4d023e2a18fa5038e0aec7988e25073613a46298ee905ea02543148439080e0aa40bb813911563e9c15f847907d227442c88b94810b001c01e8053010a071c15d82f50116121c36d8685057e04b44e68e271e6605dc775408b838e33ec39185790da2023c0a3846d0ac2120c15182b90ab60e6445584370b9e09142038360810b071c04284e918a615ac20381390db60fcc416849b02d6132426587db0faa069201ec03d01d2026201ec007007a16ec067858d0966022c1f08fb2819f16ec7db85bb019e05147d940cf80a604fc08881c3028500f600381c7019e2c9401e40cf90ae0aa408a8eec81173eec5928fb680df016c045403d8db6215a003c1c7008a001c01e8ee700de3e5c08383b71f3101be00381c7008a3b9c7cf803d050a3e641eb86470ea6) (q (ReplayFast.packedGroup 6 0x7401f400984aa1f0400440ff817e142c2bd8253006a07c413f803388ea00ca07ec57b1196191207cc12f0bc50296120830d0af63ba423a80a5080e03e2052c5d708061b1426a80a481f311d406040f580020efc00d40ed92aa1c0c31a40eb8daa216a04bc2a3012d0396072800481d30014073c4730181007600e850081cb007407540e3803a0bb2070c01d022d00ce00e80328063007401840df803a073a06bc01d01f9035600e88ac81a300740ab4091803a0242067c01d0fd1032e00e86e6818b00743f240c1803a06f2054c01d08b5029e00e85be814b0074053409b803a2f22039c01d03a901b600e832a80cb00740a8405f803a1aaa01ec01d0bd9001601e80051f5d00f600e805f1f7600f47b3871704aa15ec1df8e2b047e09040cd8263061a1db47dc81ad0dba3cd414e811680bf00f47b380050a163eba01ec05f1f3900167ce80051b5e1b2c01e405f81323bba002cf9d00da3e9c1ed87171c5602840398fb5089a3bbc34281491f72150c2bf8fbb218a12a479a825f01323d9c12a84810136019411e805f0009026600e879a80ef007444c406d81c600f601e8f6680c3007442b405d803a0f5a027c5070c59011e000802f1ec1009e00e8a56801f00745b14009804e008c004857b001e013c12a8d07047e1ba40fa82b503bd003e023802700460cb40074027804e1a7c0234027804e0ec40078047817e0022013c05d004e1624004857b05aa0954120823f014a0354023865680bb01742c380090af6432c05f405d801215ec0528e611d5a3a6c00e832b0f963aa41568596808f086446c81de80330074094400f801215ec2ae800f1d4e0074756835b003201742c182b31d36008c3b8814d0c7e0d5200cc0090af602640238019054601dc011400f8182003c030806d07b60f646b980991d7501b600e835b0d8101861ad83568033002430287b90da215ec08680610032086c023806d0716114c06281ae801f00740048eb50152003c06840a9803a032c75883d9001215ec0c087c3015208243c98599004617d439984070c1d02a60548008819700242bd80a481831f4c00440bda08e02de00e818081670074323408981123a4472e8475003a02240198e90815f007427a40ab803a184a050c01d0229023600e808c8133065c0044077803a049a027c3bf006e022403b855f020e3a6c303804f1d3d01de303810700ee39cc04c804f1ced026601b855f011101de01b80890abe007434f80370112181c083857d00ee3abc189832b20721654151871100ba11b41a8865880ef007430388f30c0e1a7c03b804f1d7901de00e8037011215f418980770226011a03bc01d0c0e35bc218807711de1b02011c01d00463aac0838eb30c8e099459180988047008c75980ab01423a5400e86470e5600740598647216602ba059c0090436185a057c0711ae20f6c1dd848d0a75028600e8037014102ae00e8ebf00463acc1bc85e0814b087416a82550482085413d81de804703bc05280371d2a008c56d801d115a35c2052c01d0143006c0ac8ea0813329547334097803a0f1a044ce8d010e00740838e8f01de025c00d80891d2a181c4798ae51acd022600e869f1d3239bc1898088812f007434f8e99012e181c7468e9505560f5c3d385951cde28ac20381cf1cb9025e01a801d020e3a3c04b81151d2615cc2b8838f0e2e032204bcd07071e014c0644089901e397203bc01d07b20cac34b86c080bb0074095404f803a23c2023c21b03c500d600e8a668057388c02c8e8c80530d940b9401d812e1204015801d011200d4014802b00ba014c04b8481003a041c03b80250036002c023804f0001022602e8053006a0224057887f013216ec01a88931e950266057804f00ba014c04c805b0b76390a04cc035005e224c43f4089811200d204bc0970056017402980350052004a04bc02b00ba014c00e80350052095404b80770bf5025e01a8029002600dc044c14301d2052c09f4057893a31bc27c84d2809f220c01a404780e2025a015c075000200ac12a801a80570074023869f10ea08fc1208365061a013c2bd80d301c6019402b805f00560b6c17d82f90246026202fc303036900ae11f804700ea007434f8241009e15ec14380d300ca09ac3428487077e00d4090811b017a02cc200840507021ae4359802b0ae2035488c859f01bd011e00e804d0046033c1df825505ae077411f826f0a61007615d85bb008e022400e8245015607343bd900103d6098c121830d0142029402f80e0814b00740238089048a02ac47e81cc8113007412280350156011c0e6877f04b602840148089014a04fc2dd80b71d31011e00e825b014200d405580290112029410585bb008e1772050c0ab006a00a400e824504be096c1278aaf0182039420f813501420b140008373006902be2dd80f48157022400d40a5803e035c022401d979e08fc120830d063e007405240479d3202bc717401d8732098c044804d006a00a4139801d0b762abc02980e5083e108c09a80f501420b1482e8000803b068c00e8089009a03b401a80290bba1904557805301ca082c20f8417084607ac09a8787023a02845b2848d09460b140f68fc3008e3f12052c241063e08fc1318bcf0112013412f8035071a074c00d8289051a0a2c02980a50bba21fc105873f01c216ec71d8059019602ac2ed892081c3) (ReplayFast.packedGroup 6 0x1bc0258ecf1cca042c0158f02807b2c940369083207202dc8238001015602cc304803701c602bc0308f1b1b0a005c01c809300de012c768802310f6057c015c52b0dea02a200ac00d000a000401b801b011600043048073016e01b400c8763208e40e4841900109f6005401e802b1b0e3b4c77e8017007201bc6ff402b802a000400c900700da213c8418073216e00ac2c0887b004a0a4c20b810100f613641338e588057015c04184d9062213fc1bd401580020064800806d109e01cc5b2805d0056025477f86a716a20052015c0b3000200dc6c380391bfe012c734887b00563c1c246852a812b000404a844f1af902560008047012a0b4472f826710ba01ec2798ef4812b235c835875b0efa3982023c00b0346011c035830d031a135402684028117000401b801b0c12007478b8f151df201b400c82d1207240045f2906b0eb60c4c732848d00563b3a041ced31d96125446b83bd058a105c20287310cee14b400440579b0e35dc1888d7e807b00043048ed50002182400c9001016e411c27d8d890072023470040159cd621ec784400d800a0074000803700363c2c0068b25000200dc77b880500c100360028001006e006c0008f0f1dee0b443048f11006e03140e4875b1b02398c24680391bf200ac4408ecc800b000401b801b0c12003400280151dfd0016002803d001a3bec5928efc802b0014006801500ce3bea00ac44d003a135402b8001006e006c002801d0c12005202bc001016607f403290b70202088420b83b308021d6c1a984070596200c060400d800200dc00d8609003a00140068f171e362c9406b8f1c801b000401b801b0c1200740028015016607f4006803d800200740458d830072020c6fd808d1d9d003600080370036182400e8005002a00f4006860b164a016c2bf84d5095603440888ed0801b0004045800d1b0e00e40468dfe807b0f5400c900100da213c0328b650dba0b441b7875b0bea0ecc01e4015820e3c0c7848f0500ce2c9426a84eb03063c1a002c001020e00dc00d860900da40e40028f091dea05c40418eca800b000401b801b016e411c0718004801b020c7694005803a3be40008037003618240458d7d0166006430881fd07aa003404a856f0ada00c40488e5f002a015c2018405081e107c2d3849d0266001202bc00103ce11741978341026622cc02b400d811635f4000800d0016030c72f80a71d910256000801d1df237d4862838f011a3b22045c001006e006c0558000803b00740004089817a1c1a041c083010d01c6038809c80df01c4037408580e2027a03cc071203d01ae038866c80d301c419c406780e20422020c0710081018e03885e280b701c4234405980e2129a02ac07109a101360388694809301c41fd404780e20c52005c07102d1002603888a4800b01c408e400380e2002a000c00300120014000806a808b01c4303847d0c66130c2334031881617f41a6843880430084201402d8482103c22180da805301c412083fb0042198409e40218802015411f4009801200140838046803f01c42a9871c802301c426e856d0ad6156c07c400580e2002412a88110d9608fc1208011003e041c07d8005035a19141a188a1080e037c02480b2803f007c00180090d9636ac7d68031080e0164200401f803e097c001800904aa09041868eeb1f32067400286cb1b5620447138011047e098c0e3814f024a03bc03c802d0111007e001800904aa090418684811dd63e640ce80050d9636ac4088e270022008411f8365038e3ccc07e864505ea05dc14481d907220d0c11b80a32232053c7d8854f0b5603bc36e89f6802301c412a8241061a000c004839b1f32034c0088eea8013013407b80be80071134001801f00120aec05f4009889a007c07f800880070254038802900063e5c06a8ae51b51000e0e38002805303c40228029038e113412a824100060c34774819d000a034c0528020808b03c42038401008a01662b3886a808b101c20180f10aee09542eb886b047e09042ff8657024a1982014c0f100c6016c02c80450051018e0388ae501e10166044805900b602840748b251c5206ac6d6405b902203c202cc0f1102201dc05886f31b61011603880f10aee094c59980e5164a0504022840700b2016c1488d8b02c63b1a02dcdf302c6354a02ccf371c5a36c4778829d07b611d407940458802100c20b84d521363cdc7168ef1053a20fa010c071008a0084717808b080e100c0428f6b006a016c02c806900ce018c79c808904be2ccc12a886b119e05e44854085810a0112010c0710042145c6d94021804203547d5408b876202b41d583db1b6600d4038805901122ccc0458f6a815b0994059404580423eaa01cc0710a2d00ae02288628043041c7d98001000701c4001802100362d043ba887b080e00a607380ad000900460ce80048007006c12a801b0022000c5e780c90069000e11f824100520c34131808901ca15f42dc803903be11d4151843500563e847cf80030dba038201cc57d03be3b9c6f982a30071004600d8011047e090435a8c4f00522e34139410180f624bc0c640f584161542077cf79006e3e8a040c081016d01c607a8071020603bc08089b7011a014c6fc410181ea00dc00d80710206040404c8053135a041602d8034820301c40804103877e0132080c099138900fe1868a38803b))) (q (ReplayFast.packedGroup 5 0x138c03f855b00e100460238fbc801f00340028009001e15cc066857f01660994591801114aa3f22008c0b304ca0ac417b80cb010219cc104811907aa33e2007c02b000201d4088805b0c16138c44b807f0ab6126c00880630ae21324014866b04b20b1445983250486098c0074015813219ec26a810b10f6041c00b80b300ba09945918781007a2d3408380011f8e00fc0c64009800a00040048107001a005400b80b3003201741328b23200220a401e8a551d3a099c012803a802b002408382f3001a13b400080ab013602bc6db8407006612441e84009800a01040048023001a00042bc800503ce014c03a8037005e021c03384e30bf61354127801507121c0c02282a10802105c0188ea3014e3d0a018c00100ea00c40808ea4806301f401a402f800201d40178077002d00be7e68fcb0d623a72011c00900ae01740598781005e021c00e4009807215cc004800100ea00c404784070afe001402b801901be02440114057800a010604c80408073002401c802b000900e600081e7070e01d4043805b0c16138c25985fb01ba225c1278015071222cc12380390ab6126c03184c90cd500e602d84e305420164200843d052d005600081e7070e01d406340098002079c1c380530c0600e41208243049e09cc1c488b306e201ac004800100ea012c00a808f0a96015a01cc5790002079c1c38075007215542ad843908161ebc200843d0ba60914127805f00960c7c0e986830c06120c04b863280bf00040f3838700ea021c1928389116600262558c6f0012280c08f40398072023c59286030002079c1c3807500ae152c44b80150852101426a831f0d020c342bc8603000200dc251866b058a036416d862f03a61b1461b82631ffe1e1c85b80cf20ba017c7e94057881e15e400080370542120c02b85cd01d9015e00081e700a601d42fd805709ce013202bc5350b1d012e2aa840b000d011e23a80ae808300040369083016e40b474d8005014e3cec0438a551f7900ee0008a2314ca03d4020804b1c69009601d8417004900f6000807514aa3f32012c581004a0a4a01cc06709c601c2019cf3d014e3a72005c0b7208e00dc0e8870708c212dc005808d1c6d00be0028001006e00bc03a81e70bf609140e887070ca6062c25b402b8002017404c803314ca3f1a00ec00100ea00dc0178005016e019400c904716ca400427d8099002e01dc7e68db710ba011c74e4017813200cc7e54015800201d42148744801b0264002c00d000a007400080370036005400b8ef9164a201c0574017800200540068005003a00dc00d860900e601b405980ab0ec640e4841803d1e2e360c00b80391bf6) (q (ReplayFast.packedGroup 4 0x7400840078af200040028009002a0034007800303ce014c00580070026173c2e88017080e103c122841f003201dc0c98e3280331d047de4007800201d436980eb000d004e0018001000a002400a800d001e079c0298017002617142008403082e135400c909b1c66041479e4019800201d40808fc48027000403a80030096002c0f385790012003c11f85d70c8a09c420783cf07221c3420f848305ca10145c3805500d1002e00080750006012c2bc80050012154c2a58007080e03ac005823f0c8a1744135870d0b3a18c4236809a8017000403a8553000e03ac2bc85c50056154c343800b002618bc318856f0a0e16ba009c001006e0c04381400b8b6216dc2b7804e800700040028009002a003c03a803703ce000c2bc8d070c0e019c028858b09c601fc343847d008a18b42a6870d0e060c0426086450b8616da001c001000a0024006800f03ce014c01b805d0f02002c55786df14f228ac275838f010a013420f823f016a02e45328245000602240e68013004a3f3a005c00d000200140048075001e01743c08019200213ec0f38053006e002c122823f00421914131827107220b94011840f080a012420f80bb116e007c001856d005a004c013802587e2010a011c4e300fe000401b80790682004a007c0050012003c592802b00b6) (ReplayFast.packedGroup 1 0x200dc00d8007000200140048015001a003c00181e700a6005c008801d00ee38cc79e89bb1f91001e003800500120054006800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43263 : (runProg 6 (evenMask 217) (s43263,get4 s43263 0) p43263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s43263 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z984 u81 81),Z5175,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6002,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z2891 u119 119),(R Z6916 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z288,Z3883,Z288,Z288⟩,⟨(R u32 Z1218 32),Z5353,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2183 u98 98),(R Z6200 u74 74),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3081,Z7086,Z3081,Z3081⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4717,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5586,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2363 48),(R Z6500 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3317,(R Z7258 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z692,Z5014,Z692,Z692⟩,⟨(R u32 Z1636 32),Z5765,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2604 113),(R Z6757 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3496,Z7538,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1022,Z5225,Z1022,Z1022⟩,⟨(R u101 Z2014 101),Z6048,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2978,Z6958,Z2978,Z2978⟩⟩,⟨⟨Z309,Z4081,Z309,Z309⟩,⟨(R (R Z1280 u9 9) u57 57),Z5393,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u75 Z2224 75),Z6298,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3120,(R Z7125 u89 89),Z3120,Z3120⟩⟩,⟨⟨(R u75 Z562 75),Z4795,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u85 Z1507 85),Z5647,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2408 48),Z6594,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,(R Z7400 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z749 u11 11),Z5067,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1656 96),Z5816,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2663,Z6800,Z2663,Z2663⟩,⟨Z3555,(R Z7587 u89 89),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z182,Z3832,Z182,Z182⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5262,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2067 112),Z6099,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,Z7007,Z3018,Z3018⟩⟩,⟨⟨(R Z348 u69 69),Z4249,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5436,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),Z6350,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u117 117),Z7171,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z622,Z4859,Z622,Z622⟩,⟨(R u96 Z1548 96),Z5697,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2465 48),Z6702,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3392,(R Z7441 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5107,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1797,Z5856,Z1797,Z1797⟩,⟨(R u118 Z2774 118),Z6849,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3616,(R Z7702 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z249,Z3866,Z249,Z249⟩,⟨(R u118 Z1140 118),Z5303,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2122,Z6146,Z2122,Z2122⟩,⟨Z3043,(R Z7044 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z380,Z4521,Z380,Z380⟩,⟨(R u75 Z1405 75),Z5543,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u101 Z2330 101),Z6398,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R u55 Z3226 55),(R Z7212 u74 74),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R u32 Z1582 32),Z5736,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2484 112),(R Z6731 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3441,Z7492,Z3441,Z3441⟩⟩,⟨⟨(R Z932 u81 81),Z5139,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u34 Z1832 34),Z5951,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u55 Z2796 55),(R Z6890 u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3651,Z7784,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5185,Z989,Z989⟩,⟨(R (R Z1948 u37 37) u54 54),Z6018,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u113 Z2930 113),Z6937,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z292,Z3985,Z292,Z292⟩,⟨(R u96 Z1232 96),Z5363,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6212 u74 74),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3099,Z7093,Z3099,Z3099⟩⟩,⟨⟨(R u75 Z544 75),Z4751,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1457 96),Z5603,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2377 112),(R Z6512 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3321,(R Z7264 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R Z718 u74 74),Z5053,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1644 96),Z5771,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2617 113),(R Z6763 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3503,Z7551,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,⟨Z1027,Z5231,Z1027,Z1027⟩,⟨(R Z2028 u119 119),(R Z6060 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2988,Z6965,Z2988,Z2988⟩⟩,⟨⟨Z320,Z4129,Z320,Z320⟩,⟨Z1315,Z5399,Z1315,Z1315⟩,⟨(R u75 Z2230 75),Z6314,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3127 u57 57),Z7139,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z586 u11 11),Z4818,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u32 Z1520 32),Z5652,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2429 112),Z6630,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3355,Z7408,Z3355,Z3355⟩⟩,⟨⟨(R u75 Z767 75),Z5071,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5826,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨Z2672,(R Z6807 u89 89),Z2672,Z2672⟩,⟨Z3566,Z7603,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z186,Z3849,Z186,Z186⟩,⟨(R (R Z1119 u21 21) u54 54),Z5266,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u112 Z2074 112),(R Z6104 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7020,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z353,Z4285,Z353,Z353⟩,⟨Z1364,Z5508,Z1364,Z1364⟩,⟨(R u112 Z2280 112),(R Z6359 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3180 u54 54),(R (R Z7191 u74 74) u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z632,Z4865,Z632,Z632⟩,⟨(R u96 Z1558 96),Z5705,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2472 112),Z6710,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3397,Z7458,Z3397,Z3397⟩⟩,⟨⟨Z894,Z5116,Z894,Z894⟩,⟨Z1808,Z5861,Z1808,Z1808⟩,⟨(R u118 Z2778 118),Z6866,(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3620,(R Z7715 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z257,Z3870,Z257,Z257⟩,⟨(R u85 Z1175 85),Z5309,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2134 u97 97),Z6162,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3047,(R Z7051 u74 74),Z3047,Z3047⟩⟩,⟨⟨Z404,Z4577,Z404,Z404⟩,⟨(R u32 Z1414 32),Z5562,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u101 Z2338 101),(R Z6407 u89 89),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3260,(R Z7218 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z663,Z4945,Z663,Z663⟩,⟨(R u96 Z1602 96),Z5742,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6737 u89 89),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3451,Z7499,Z3451,Z3451⟩⟩,⟨⟨(R Z958 u51 51),Z5144,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1850,Z5960,Z1850,Z1850⟩,⟨(R u55 Z2803 55),Z6898,(R u55 Z2803 55),(R u55 Z2803 55)⟩,⟨Z3675,Z7820,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z5192,Z1005,Z1005⟩,⟨(R u101 Z1959 101),Z6026,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2946,Z6945,Z2946,Z2946⟩⟩,⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1241 96),Z5370,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2200,(R Z6224 u74 74),Z2200,Z2200⟩,⟨Z3105,Z7100,Z3105,Z3105⟩⟩,⟨⟨(R u75 Z550 75),Z4761,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1482,Z5625,Z1482,Z1482⟩,⟨(R u112 Z2388 112),(R Z6530 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R Z7277 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z724,Z5059,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5779,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2646,Z6786,Z2646,Z2646⟩,⟨Z3514,Z7564,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z161,Z3824,Z161,Z161⟩,⟨Z1031,Z5240,Z1031,Z1031⟩,⟨(R u48 Z2045 48),Z6078,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2995,(R Z6983 u89 89),Z2995,Z2995⟩⟩,⟨⟨Z333,Z4153,Z333,Z333⟩,⟨Z1327,Z5405,Z1327,Z1327⟩,⟨(R u48 Z2248 48),Z6326,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3138,Z7152,Z3138,Z3138⟩⟩,⟨⟨(R u75 Z599 75),Z4828,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1530 32),Z5669,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2434 112),Z6646,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3375,Z7414,Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5078,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,Z5834,Z1765,Z1765⟩,⟨Z2676,Z6816,Z2676,Z2676⟩,⟨Z3579,Z7616,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z190,Z3857,Z190,Z190⟩,⟨(R u85 Z1126 85),Z5280,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6118,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3030,Z7026,Z3030,Z3030⟩⟩,⟨⟨Z359,Z4389,Z359,Z359⟩,⟨Z1375,Z5516,Z1375,Z1375⟩,⟨(R u112 Z2287 112),Z6374,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3189 118),(R Z7199 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z639 u9 9),Z4882,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1573 32),Z5713,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2476 112),Z6717,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3418,Z7472,Z3418,Z3418⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5123,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1815 u97 97),Z5868,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6872,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3637,(R Z7721 u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u85 Z1188 85),Z5332,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u34 Z2141 34),(R Z6174 u74 74),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3051,(R Z7071 u89 89),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z450 65),Z4625,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1426 32),Z5569,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2349 48),Z6422,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7225 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z669 u69 69),Z4981,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1606 96),Z5746,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6745,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3456,(R Z7516 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z967,Z5148,Z967,Z967⟩,⟨Z1864,Z5974,Z1864,Z1864⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z6903 u74 74),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,⟨Z3699,Z7831,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3771,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,Z5211,Z1017,Z1017⟩,⟨(R u55 Z1996 55),(R Z6034 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2965,Z6952,Z2965,Z2965⟩⟩,⟨⟨Z302,Z4045,Z302,Z302⟩,⟨Z1255,Z5377,Z1255,Z1255⟩,⟨Z2217,(R Z6228 u74 74),Z2217,Z2217⟩,⟨Z3113,Z7106,Z3113,Z3113⟩⟩,⟨⟨(R u75 Z558 75),Z4776,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R Z1490 u21 21),Z5634,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2404 48),Z6578,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,(R Z7290 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R Z745 u11 11),Z5063,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1652 96),Z5788,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6793,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3531,(R Z7581 u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z178,Z3828,Z178,Z178⟩,⟨Z1041,Z5258,Z1041,Z1041⟩,⟨(R u112 Z2058 112),Z6094,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,(R Z6990 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z344,Z4181,Z344,Z344⟩,⟨(R (R Z1354 u74 74) u89 89),Z5413,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2259 48),Z6342,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3150,Z7160,Z3150,Z3150⟩⟩,⟨⟨(R Z617 u74 74),Z4848,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),Z5684,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2456 48),Z6662,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3384,Z7422,Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5097,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5848,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2680,(R Z6833 u89 89),Z2680,Z2680⟩,⟨Z3595,Z7630,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5289,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2110,Z6134,Z2110,Z2110⟩,⟨Z3035,(R Z7038 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z372,Z4481,Z372,Z372⟩,⟨Z1395,Z5526,Z1395,Z1395⟩,⟨Z2314,Z6390,Z2314,Z2314⟩,⟨Z3207,(R (R Z7204 u74 74) u89 89),Z3207,Z3207⟩⟩,⟨⟨(R Z644 u9 9),Z4904,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1578 32),Z5729,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2480 112),Z6724,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3434,Z7486,Z3434,Z3434⟩⟩,⟨⟨Z923,Z5133,Z923,Z923⟩,⟨(R u34 Z1821 34),Z5872,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u55 Z2789 55),(R Z6884 u74 74),(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3644,(R Z7732 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3878,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1210 32),Z5337,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u34 Z2156 34),(R Z6184 u74 74),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3075,Z7079,Z3075,Z3075⟩⟩,⟨⟨Z478,Z4645,Z478,Z478⟩,⟨(R u96 Z1440 96),Z5576,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2359 48),Z6440,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7242 u74 74) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z677,Z5002,Z677,Z677⟩,⟨(R u32 Z1628 32),Z5751,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6750 u74 74),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3488,Z7532,Z3488,Z3488⟩⟩,⟨⟨Z979,Z5160,Z979,Z979⟩,⟨(R Z1868 u98 98),(R Z5986 u89 89),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u55 Z2847 55),(R Z6910 u74 74),(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3706,Z7852,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3756,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R Z985 u81 81),Z5180,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6004,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u113 Z2921 113),Z6932,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨(R u32 Z1219 32),Z5359,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6206 u74 74),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3082,Z7088,Z3082,Z3082⟩⟩,⟨⟨(R u75 Z539 75),Z4725,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1451 96),Z5591,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2364 48),(R Z6506 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3318,(R Z7259 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z693,Z5016,Z693,Z693⟩,⟨(R u32 Z1638 32),Z5766,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2605 113),(R Z6758 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3498,Z7546,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3799,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1023,Z5227,Z1023,Z1023⟩,⟨(R u101 Z2016 101),Z6050,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2979,(R Z6960 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z310,Z4093,Z310,Z310⟩,⟨Z1307,Z5394,Z1307,Z1307⟩,⟨(R u75 Z2225 75),Z6300,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3121,(R Z7126 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u75 Z563 75),Z4806,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u85 Z1512 85),Z5648,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2409 48),Z6596,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,Z7402,Z3341,Z3341⟩⟩,⟨⟨(R u75 Z761 75),Z5068,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1657 96),Z5820,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2664,Z6803,Z2664,Z2664⟩,⟨Z3559,Z7598,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z183,Z3842,Z183,Z183⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5263,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2070 112),Z6100,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7008,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z349 u69 69),Z4253,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1359 u74 74),Z5459,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2274 112),Z6352,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3157 u117 117),Z7172,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z626,Z4860,Z626,Z626⟩,⟨(R u96 Z1549 96),Z5700,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2466 48),Z6704,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3393,(R Z7442 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5108,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1798,Z5857,Z1798,Z1798⟩,⟨(R u118 Z2775 118),Z6853,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3617,(R Z7703 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z251,Z3867,Z251,Z251⟩,⟨Z1148,Z5304,Z1148,Z1148⟩,⟨(R Z2130 u97 97),Z6148,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3044,(R Z7046 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z386,Z4529,Z386,Z386⟩,⟨(R u75 Z1406 75),Z5547,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u101 Z2332 101),Z6400,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R u55 Z3228 55),(R Z7213 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z656,Z4927,Z656,Z656⟩,⟨(R u96 Z1599 96),Z5737,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2485 112),Z6733,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3445,Z7494,Z3445,Z3445⟩⟩,⟨⟨(R Z933 u81 81),Z5140,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u34 Z1833 34),Z5954,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u55 Z2797 55),Z6892,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3658,Z7794,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3761,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z992,Z5186,Z992,Z992⟩,⟨(R u118 (R u101 Z1953 101) 118),Z6020,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u113 Z2933 113),Z6939,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z293,Z3997,Z293,Z293⟩,⟨(R u96 Z1235 96),Z5365,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6221 u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3101,Z7094,Z3101,Z3101⟩⟩,⟨⟨(R u75 Z545 75),Z4753,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1458 96),Z5610,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2378 112),(R Z6522 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3322,(R Z7272 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R Z720 u74 74),Z5056,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1645 96),Z5775,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2626 u119 119),Z6780,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3505,Z7554,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3821,Z158,Z158⟩,⟨Z1028,Z5234,Z1028,Z1028⟩,⟨(R u48 Z2039 48),Z6066,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,Z6968,Z2991,Z2991⟩⟩,⟨⟨(R Z323 u3 3),Z4137,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1316,Z5400,Z1316,Z1316⟩,⟨(R u75 Z2231 75),Z6316,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3130 u57 57),Z7142,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z588 u11 11),Z4819,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1521 32),Z5658,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2430 112),Z6632,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3357,Z7409,Z3357,Z3357⟩⟩,⟨⟨(R u75 Z768 75),Z5072,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5827,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨Z2673,Z6811,Z2673,Z2673⟩,⟨Z3569,Z7604,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z187,Z3852,Z187,Z187⟩,⟨(R u85 Z1122 85),Z5267,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2076 112),Z6110,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3026,Z7021,Z3026,Z3026⟩⟩,⟨⟨Z354,Z4337,Z354,Z354⟩,⟨Z1369,Z5511,Z1369,Z1369⟩,⟨(R u112 Z2281 112),(R Z6360 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3181,(R Z7193 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z633,Z4866,Z633,Z633⟩,⟨(R u96 Z1559 96),Z5706,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2473 112),Z6712,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3399,Z7460,Z3399,Z3399⟩⟩,⟨⟨(R Z905 u50 50),Z5117,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1810,Z5863,Z1810,Z1810⟩,⟨(R u118 Z2779 118),Z6867,(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3632,(R Z7716 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z261,Z3871,Z261,Z261⟩,⟨(R u85 Z1177 85),Z5311,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2135 u97 97),Z6164,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3048,(R Z7052 u74 74),Z3048,Z3048⟩⟩,⟨⟨Z405,Z4585,Z405,Z405⟩,⟨(R u32 Z1419 32),Z5563,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u101 Z2339 101),(R Z6408 u89 89),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R Z3261 u119 119),(R Z7220 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z665 u69 69),Z4956,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1603 96),Z5743,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2506 113),Z6739,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,Z7500,Z3452,Z3452⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5145,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1852,(R Z5962 u74 74),Z1852,Z1852⟩,⟨(R u55 Z2807 55),Z6899,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3677,Z7821,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3765,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1008,Z5197,Z1008,Z1008⟩,⟨(R u118 (R u101 Z1960 101) 118),Z6028,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨Z2958,Z6946,Z2958,Z2958⟩⟩,⟨⟨(R Z297 u69 69),Z4021,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1242 96),Z5374,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2201,(R Z6225 u74 74),Z2201,Z2201⟩,⟨Z3107,Z7101,Z3107,Z3107⟩⟩,⟨⟨(R u75 Z551 75),Z4763,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨Z1485,Z5628,Z1485,Z1485⟩,⟨(R u112 Z2389 112),(R Z6532 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,(R Z7280 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z738,Z5060,Z738,Z738⟩,⟨(R u96 Z1649 96),Z5784,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2647,Z6787,Z2647,Z2647⟩,⟨Z3515,Z7565,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3825,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1036,Z5242,Z1036,Z1036⟩,⟨(R u48 Z2047 48),Z6080,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2996,(R Z6985 u89 89),Z2996,Z2996⟩⟩,⟨⟨Z334,Z4157,Z334,Z334⟩,⟨Z1333,Z5407,Z1333,Z1333⟩,⟨(R u48 Z2249 48),Z6328,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,Z7155,Z3141,Z3141⟩⟩,⟨⟨(R u75 Z600 75),Z4831,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1531 32),Z5671,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2435 112),Z6648,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3378,Z7416,Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5081,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,Z5836,Z1770,Z1770⟩,⟨Z2677,Z6817,Z2677,Z2677⟩,⟨Z3589,Z7617,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z191,Z3858,Z191,Z191⟩,⟨(R u85 Z1127 85),Z5286,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6120,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3031,Z7034,Z3031,Z3031⟩⟩,⟨⟨Z363,Z4429,Z363,Z363⟩,⟨(R Z1381 u11 11),Z5519,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2292,Z6376,Z2292,Z2292⟩,⟨(R u118 Z3201 118),(R Z7200 u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z640 u9 9),Z4888,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1574 32),Z5714,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2477 112),Z6718,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3420,Z7473,Z3420,Z3420⟩⟩,⟨⟨Z920,Z5126,Z920,Z920⟩,⟨(R Z1817 u97 97),Z5869,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6873,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3639,(R Z7722 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3875,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1199 u119 119),Z5333,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u34 Z2144 34),(R Z6178 u74 74),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3052,Z7073,Z3052,Z3052⟩⟩,⟨⟨Z471,Z4629,Z471,Z471⟩,⟨(R u32 Z1430 32),Z5570,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2350 48),Z6424,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7226 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z670 u69 69),Z4984,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1607 96),Z5747,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6746,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3460,(R Z7519 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z968,Z5150,Z968,Z968⟩,⟨(R Z1865 u98 98),Z5976,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z6904 u74 74),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,⟨Z3701,Z7832,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z5217,Z1018,Z1018⟩,⟨(R u55 Z1997 55),(R Z6036 u74 74),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6953,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z303,Z4057,Z303,Z303⟩,⟨(R Z1275 u9 9),Z5378,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2218,(R Z6230 u74 74),Z2218,Z2218⟩,⟨Z3114,(R Z7119 u89 89),Z3114,Z3114⟩⟩,⟨⟨(R u75 Z559 75),Z4778,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u85 Z1500 85),Z5635,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2405 48),Z6580,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3333,(R Z7291 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R Z746 u11 11),Z5064,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1653 96),Z5801,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6795 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3533,(R Z7582 u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,⟨(R u85 Z1070 85),Z5259,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2061 112),Z6096,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,(R Z6991 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z345,Z4185,Z345,Z345⟩,⟨(R Z1355 u89 89),Z5414,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2260 48),Z6344,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3152 u117 117),Z7161,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z618,Z4854,Z618,Z618⟩,⟨(R u32 Z1535 32),Z5686,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2457 48),Z6664,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3385,(R Z7435 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5100,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5849,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z6836 u89 89),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3613,Z7631,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3862,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5291,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2113,Z6136,Z2113,Z2113⟩,⟨Z3037,(R Z7039 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z377,Z4489,Z377,Z377⟩,⟨(R u75 Z1396 75),Z5529,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2316 u37 37),Z6392,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3211,(R Z7206 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z645,Z4910,Z645,Z645⟩,⟨(R u32 Z1579 32),Z5731,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2481 112),Z6728,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3436,Z7487,Z3436,Z3436⟩⟩,⟨⟨Z927,Z5134,Z927,Z927⟩,⟨(R u34 Z1822 34),Z5875,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u55 Z2790 55),Z6886,(R u55 Z2790 55),(R u55 Z2790 55)⟩,⟨Z3645,Z7776,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z284,Z3879,Z284,Z284⟩,⟨(R u32 Z1212 32),Z5339,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2159,(R (R Z6190 u74 74) u89 89),Z2159,Z2159⟩,⟨Z3077,Z7081,Z3077,Z3077⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4681,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5581,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2360 48),Z6444,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7245 u74 74) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z678,Z5007,Z678,Z678⟩,⟨(R u32 Z1629 32),Z5752,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6751 u74 74),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3489,Z7533,Z3489,Z3489⟩⟩,⟨⟨Z980,Z5167,Z980,Z980⟩,⟨Z1869,(R Z5988 u89 89),Z1869,Z1869⟩,⟨(R Z2866 u54 54),(R Z6911 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z986 u81 81),Z5183,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6006,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u113 Z2924 113),Z6933,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z290,Z3973,Z290,Z290⟩,⟨(R u32 Z1221 32),Z5360,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2185 u74 74),(R Z6208 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3086,Z7089,Z3086,Z3086⟩⟩,⟨⟨(R u75 Z541 75),Z4741,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1452 96),Z5597,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2375 112),(R Z6508 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3319,(R Z7262 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z695,Z5020,Z695,Z695⟩,⟨(R u32 Z1642 32),Z5767,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2615 113),(R Z6761 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3500,Z7549,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3800,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1024,Z5228,Z1024,Z1024⟩,⟨(R u101 Z2018 101),Z6052,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2984,Z6962,Z2984,Z2984⟩⟩,⟨⟨Z314,Z4109,Z314,Z314⟩,⟨Z1309,Z5395,Z1309,Z1309⟩,⟨Z2227,(R Z6306 u89 89),Z2227,Z2227⟩,⟨Z3125,(R Z7127 u89 89),Z3125,Z3125⟩⟩,⟨⟨(R u75 Z564 75),Z4814,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R Z1515 u89 89),Z5649,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2411 48),Z6598,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3351,Z7404,Z3351,Z3351⟩⟩,⟨⟨(R u75 Z762 75),Z5069,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1658 96),Z5824,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2670,Z6804,Z2670,Z2670⟩,⟨Z3560,Z7599,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z184,Z3847,Z184,Z184⟩,⟨Z1095,Z5264,Z1095,Z1095⟩,⟨(R u112 Z2071 112),(R Z6101 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7016,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z350 u69 69),Z4269,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1360,Z5466,Z1360,Z1360⟩,⟨(R u112 Z2275 112),(R Z6357 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R Z7188 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z627,Z4861,Z627,Z627⟩,⟨(R u96 Z1556 96),Z5702,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2468 48),Z6706,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3394,(R Z7443 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5110,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,Z5859,Z1799,Z1799⟩,⟨(R u118 Z2776 118),Z6855,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3618,(R Z7704 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z255,Z3868,Z255,Z255⟩,⟨(R u55 Z1155 55),Z5305,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z2131 u97 97),Z6158,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3045,(R Z7047 u74 74),Z3045,Z3045⟩⟩,⟨⟨Z400,Z4549,Z400,Z400⟩,⟨(R Z1408 u89 89),Z5548,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u101 Z2335 101),(R Z6405 u89 89),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3234,(R Z7214 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z657,Z4932,Z657,Z657⟩,⟨(R u96 Z1600 96),Z5738,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2487 112),Z6734,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3446,Z7495,Z3446,Z3446⟩⟩,⟨⟨(R Z934 u81 81),Z5141,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u34 Z1834 34),Z5956,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u55 Z2801 55),Z6894,(R u55 Z2801 55),(R u55 Z2801 55)⟩,⟨Z3660,Z7795,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z5189,Z993,Z993⟩,⟨(R u101 Z1954 101),Z6022,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u113 Z2936 113),Z6940,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z294 u69 69),Z4009,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1236 96),Z5368,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,(R Z6222 u74 74),Z2189,Z2189⟩,⟨Z3103,(R Z7096 u89 89),Z3103,Z3103⟩⟩,⟨⟨(R u75 Z547 75),Z4757,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1466,Z5618,Z1466,Z1466⟩,⟨(R u112 Z2385 112),(R Z6524 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,(R Z7275 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z721,Z5057,Z721,Z721⟩,⟨(R u96 Z1646 96),Z5776,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2628,(R Z6782 u89 89),Z2628,Z2628⟩,⟨Z3506,Z7555,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3822,Z159,Z159⟩,⟨Z1029,Z5236,Z1029,Z1029⟩,⟨(R u48 Z2041 48),Z6074,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2993,Z6969,Z2993,Z2993⟩⟩,⟨⟨(R Z326 u3 3),Z4141,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1317,Z5401,Z1317,Z1317⟩,⟨(R u75 Z2235 75),Z6322,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3131 u57 57),Z7143,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z590 u11 11),Z4822,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1522 32),Z5661,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2431 112),Z6642,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3359,Z7410,Z3359,Z3359⟩⟩,⟨⟨Z774,Z5075,Z774,Z774⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5832,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨Z2674,Z6812,Z2674,Z2674⟩,⟨Z3572,Z7612,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z188,Z3854,Z188,Z188⟩,⟨(R u85 Z1124 85),Z5269,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨Z3028,Z7024,Z3028,Z3028⟩⟩,⟨⟨Z356,Z4361,Z356,Z356⟩,⟨Z1371,Z5513,Z1371,Z1371⟩,⟨(R u112 Z2285 112),Z6366,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3182 u54 54),(R Z7195 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z634,Z4877,Z634,Z634⟩,⟨(R u96 Z1560 96),Z5707,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2474 112),(R Z6714 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3412,Z7468,Z3412,Z3412⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5120,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1813 u97 97),Z5864,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u118 Z2780 118),Z6868,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3633,(R Z7717 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z262,Z3872,Z262,Z262⟩,⟨(R u85 Z1185 85),Z5312,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2136,Z6166,Z2136,Z2136⟩,⟨Z3049,Z7068,Z3049,Z3049⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4589,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1420 32),Z5564,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u101 Z2341 101),Z6414,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R Z3262 u119 119),(R Z7221 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z666 u69 69),Z4969,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1604 96),Z5744,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2508 113),Z6741,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R Z7513 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5146,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1853,(R Z5964 u74 74),Z1853,Z1853⟩,⟨(R u55 (R Z2808 u51 51) 55),Z6900,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,⟨Z3679,Z7822,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1014,Z5198,Z1014,Z1014⟩,⟨(R u118 Z1966 118),Z6030,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2959,(R Z6948 u89 89),Z2959,Z2959⟩⟩,⟨⟨(R Z298 u69 69),Z4037,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1245 96),Z5375,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2203,(R Z6226 u74 74),Z2203,Z2203⟩,⟨Z3108,Z7104,Z3108,Z3108⟩⟩,⟨⟨(R u75 Z554 75),Z4773,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R Z1487 u21 21),Z5629,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2390 112),Z6574,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,(R Z7281 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z739,Z5061,Z739,Z739⟩,⟨(R u96 Z1650 96),Z5785,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2648,Z6790,Z2648,Z2648⟩,⟨Z3528,Z7566,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3826,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1037,Z5247,Z1037,Z1037⟩,⟨(R u48 Z2048 48),Z6090,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2997,(R Z6986 u89 89),Z2997,Z2997⟩⟩,⟨⟨Z335,Z4165,Z335,Z335⟩,⟨Z1348,Z5408,Z1348,Z1348⟩,⟨(R u48 Z2254 48),Z6338,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3143,Z7156,Z3143,Z3143⟩⟩,⟨⟨(R u75 Z601 75),Z4837,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1532 32),Z5681,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2436 112),Z6650,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3380,Z7420,Z3380,Z3380⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5083,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5837,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2678,(R Z6830 u89 89),Z2678,Z2678⟩,⟨Z3591,Z7620,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z192,Z3859,Z192,Z192⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5287,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6126 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3032,Z7035,Z3032,Z3032⟩⟩,⟨⟨Z365,Z4437,Z365,Z365⟩,⟨(R Z1385 u11 11),Z5520,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2295,Z6378,Z2295,Z2295⟩,⟨(R u118 Z3202 118),(R Z7201 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z641 u9 9),Z4900,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1575 32),Z5720,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2478 112),(R Z6720 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3432,Z7476,Z3432,Z3432⟩⟩,⟨⟨Z921,Z5127,Z921,Z921⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6882,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3641,(R Z7730 u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3876,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1201,Z5334,Z1201,Z1201⟩,⟨(R u34 Z2145 34),(R Z6180 u74 74),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3054,Z7075,Z3054,Z3054⟩⟩,⟨⟨Z472,Z4633,Z472,Z472⟩,⟨(R u32 Z1431 32),Z5573,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2351 48),Z6428,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7239 u74 74) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z671,Z4992,Z671,Z671⟩,⟨(R u96 Z1608 96),Z5748,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2550 113),Z6747,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R Z7520 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z969,Z5152,Z969,Z969⟩,⟨(R Z1866 u98 98),Z5978,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2840,(R (R Z6906 u74 74) u89 89),Z2840,Z2840⟩,⟨Z3703,Z7840,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3774,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1019,Z5223,Z1019,Z1019⟩,⟨(R u101 Z2004 101),Z6042,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6956,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z304,Z4061,Z304,Z304⟩,⟨(R (R Z1278 u9 9) u57 57),Z5381,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u75 Z2219 75),(R Z6232 u74 74),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3115,(R Z7121 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u75 Z560 75),Z4779,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u85 Z1501 85),Z5637,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2406 48),Z6590,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3335,(R Z7292 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R Z747 u11 11),Z5065,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1654 96),Z5813,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2659,Z6797,Z2659,Z2659⟩,⟨Z3534,(R Z7585 u89 89),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z180,Z3830,Z180,Z180⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5260,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2064 112),Z6097,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,Z7002,Z3006,Z3006⟩⟩,⟨⟨Z346,Z4221,Z346,Z346⟩,⟨(R (R Z1356 u74 74) u89 89),Z5416,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),Z6346,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3153 u117 117),Z7162,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z620,Z4857,Z620,Z620⟩,⟨(R u96 Z1546 96),Z5692,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2461 48),Z6668,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3386,(R Z7437 u89 89),Z3386,Z3386⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5104,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5852,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 Z2771 118),(R Z6837 u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3614,(R Z7698 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3863,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u118 Z1134 118),Z5293,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2115,Z6142,Z2115,Z2115⟩,⟨Z3041,(R Z7040 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z378,Z4497,Z378,Z378⟩,⟨(R u75 Z1403 75),Z5531,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u101 Z2326 101),Z6394,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u55 Z3222 55),(R Z7208 u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z650,Z4911,Z650,Z650⟩,⟨(R u32 Z1580 32),Z5733,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2482 112),Z6729,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,Z7488,Z3437,Z3437⟩⟩,⟨⟨(R Z930 u81 81),Z5137,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1828,Z5879,Z1828,Z1828⟩,⟨(R u55 Z2791 55),Z6887,(R u55 Z2791 55),(R u55 Z2791 55)⟩,⟨Z3647,Z7779,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z285,Z3880,Z285,Z285⟩,⟨(R u32 Z1215 32),Z5342,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2165,(R (R Z6192 u74 74) u89 89),Z2165,Z2165⟩,⟨Z3078,Z7082,Z3078,Z3078⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4689,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5584,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2361 48),Z6448,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7246 u74 74) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z679,Z5012,Z679,Z679⟩,⟨(R u32 Z1632 32),Z5760,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2557 113),(R (R Z6753 u74 74) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,Z7536,Z3493,Z3493⟩⟩,⟨⟨Z981,Z5171,Z981,Z981⟩,⟨(R Z1870 u98 98),Z5994,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u118 Z2878 118),(R Z6914 u74 74),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z988 u81 81),Z5184,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨(R u113 Z2927 113),(R Z6935 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z291,Z3977,Z291,Z291⟩,⟨(R u96 Z1229 96),Z5362,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6210 u74 74),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3092,Z7092,Z3092,Z3092⟩⟩,⟨⟨(R u75 Z542 75),Z4744,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1456 96),Z5601,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2376 112),(R Z6510 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,(R Z7263 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z697,Z5035,Z697,Z697⟩,⟨(R u96 Z1643 96),Z5770,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2616 113),(R Z6762 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,Z7550,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z5230,Z1025,Z1025⟩,⟨Z2021,(R Z6058 u89 89),Z2021,Z2021⟩,⟨Z2985,Z6964,Z2985,Z2985⟩⟩,⟨⟨Z316,Z4117,Z316,Z316⟩,⟨Z1312,Z5396,Z1312,Z1312⟩,⟨Z2229,(R Z6308 u89 89),Z2229,Z2229⟩,⟨(R Z3126 u57 57),Z7138,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z565,Z4816,Z565,Z565⟩,⟨Z1519,Z5651,Z1519,Z1519⟩,⟨(R u112 Z2428 112),Z6600,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3352,Z7405,Z3352,Z3352⟩⟩,⟨⟨(R u75 Z763 75),Z5070,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5825,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨Z2671,Z6805,Z2671,Z2671⟩,⟨Z3561,Z7602,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z185,Z3848,Z185,Z185⟩,⟨(R (R Z1117 u21 21) u54 54),Z5265,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u112 Z2073 112),(R Z6102 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7019,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z352 u69 69),Z4281,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1362,Z5505,Z1362,Z1362⟩,⟨(R u112 Z2279 112),(R Z6358 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3179 u54 54),(R Z7189 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z628,Z4863,Z628,Z628⟩,⟨(R u96 Z1557 96),Z5704,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2471 48),Z6708,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3395,Z7454,Z3395,Z3395⟩⟩,⟨⟨Z883,Z5114,Z883,Z883⟩,⟨Z1801,Z5860,Z1801,Z1801⟩,⟨(R u118 Z2777 118),Z6863,(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3619,(R Z7712 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z256,Z3869,Z256,Z256⟩,⟨(R u55 Z1167 55),Z5306,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2133 u97 97),Z6160,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3046,(R Z7050 u74 74),Z3046,Z3046⟩⟩,⟨⟨Z403,Z4561,Z403,Z403⟩,⟨Z1413,Z5560,Z1413,Z1413⟩,⟨(R u101 Z2336 101),(R Z6406 u89 89),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R Z3259 u119 119),(R (R Z7216 u74 74) u89 89),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z660,Z4939,Z660,Z660⟩,⟨(R u96 Z1601 96),Z5741,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2501 49),Z6735,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3447,Z7498,Z3447,Z3447⟩⟩,⟨⟨Z936,Z5143,Z936,Z936⟩,⟨Z1843,Z5958,Z1843,Z1843⟩,⟨(R u55 Z2802 55),Z6895,(R u55 Z2802 55),(R u55 Z2802 55)⟩,⟨Z3672,Z7796,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5191,Z999,Z999⟩,⟨(R u118 (R u101 Z1958 101) 118),Z6024,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R Z2942 u89 89),Z6943,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z295 u69 69),Z4013,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1238 96),Z5369,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2191,(R Z6223 u74 74),Z2191,Z2191⟩,⟨Z3104,Z7098,Z3104,Z3104⟩⟩,⟨⟨(R u75 Z548 75),Z4758,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1472,Z5624,Z1472,Z1472⟩,⟨(R u112 Z2387 112),(R Z6528 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,(R Z7276 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R Z723 u74 74),Z5058,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1647 96),Z5778,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2645,Z6784,Z2645,Z2645⟩,⟨Z3510,Z7556,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z160,Z3823,Z160,Z160⟩,⟨Z1030,Z5237,Z1030,Z1030⟩,⟨(R u48 Z2044 48),Z6076,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2994,Z6970,Z2994,Z2994⟩⟩,⟨⟨Z332,Z4149,Z332,Z332⟩,⟨Z1324,Z5404,Z1324,Z1324⟩,⟨Z2236,Z6324,Z2236,Z2236⟩,⟨Z3132,Z7144,Z3132,Z3132⟩⟩,⟨⟨Z591,Z4825,Z591,Z591⟩,⟨(R u32 Z1523 32),Z5668,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2432 112),Z6644,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3372,(R Z7412 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z777,Z5077,Z777,Z777⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5833,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨Z2675,Z6815,Z2675,Z2675⟩,⟨Z3575,Z7615,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z189,Z3855,Z189,Z189⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5272,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2084,Z6116,Z2084,Z2084⟩,⟨Z3029,Z7025,Z3029,Z3029⟩⟩,⟨⟨Z357,Z4365,Z357,Z357⟩,⟨Z1373,Z5514,Z1373,Z1373⟩,⟨(R u112 Z2286 112),Z6368,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3184 u54 54),(R Z7196 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z638,Z4880,Z638,Z638⟩,⟨(R u96 Z1561 96),Z5712,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2475 112),Z6716,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3417,Z7471,Z3417,Z3417⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5122,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1814 u97 97),Z5865,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6871,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3635,(R Z7720 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z263,Z3873,Z263,Z263⟩,⟨(R u85 Z1186 85),Z5330,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u34 Z2138 34),Z6168,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3050,Z7069,Z3050,Z3050⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4617,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1425 32),Z5565,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2344,Z6416,Z2344,Z2344⟩,⟨Z3264,(R Z7224 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R Z668 u69 69),Z4972,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1605 96),Z5745,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,(R Z7515 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5147,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1854,Z5970,Z1854,Z1854⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z6902 u74 74),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,⟨Z3697,Z7830,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3769,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1015,Z5203,Z1015,Z1015⟩,⟨Z1977,(R Z6033 u74 74),Z1977,Z1977⟩,⟨Z2962,Z6950,Z2962,Z2962⟩⟩,⟨⟨Z300,Z4041,Z300,Z300⟩,⟨(R u96 Z1247 96),Z5376,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2212 u11 11),(R Z6227 u74 74),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3109,Z7105,Z3109,Z3109⟩⟩,⟨⟨(R u75 Z557 75),Z4774,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R Z1488 u21 21),Z5633,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2402 48),Z6576,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,(R Z7282 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z740,Z5062,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5787,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6792,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3530,(R Z7579 u89 89),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z177,Z3827,Z177,Z177⟩,⟨Z1040,Z5253,Z1040,Z1040⟩,⟨(R u48 Z2050 48),Z6092,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2998,(R Z6989 u89 89),Z2998,Z2998⟩⟩,⟨⟨Z336,Z4177,Z336,Z336⟩,⟨Z1351,Z5412,Z1351,Z1351⟩,⟨(R u48 Z2255 48),Z6340,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,Z7157,Z3147,Z3147⟩⟩,⟨⟨Z611,Z4839,Z611,Z611⟩,⟨(R u32 Z1533 32),Z5683,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2437 112),Z6652,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3382,Z7421,Z3382,Z3382⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5091,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5847,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2679,(R Z6832 u89 89),Z2679,Z2679⟩,⟨Z3593,Z7622,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z193,Z3860,Z193,Z193⟩,⟨(R u85 Z1129 85),Z5288,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6128 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3034,Z7036,Z3034,Z3034⟩⟩,⟨⟨Z366,Z4473,Z366,Z366⟩,⟨(R u75 Z1394 75),Z5524,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2311,Z6380,Z2311,Z2311⟩,⟨(R u118 Z3204 118),(R Z7202 u74 74),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R Z643 u9 9),Z4903,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1576 32),Z5726,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2479 112),Z6722,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3433,Z7478,Z3433,Z3433⟩⟩,⟨⟨Z922,Z5132,Z922,Z922⟩,⟨(R u34 Z1820 34),Z5871,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6883,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3642,(R Z7731 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3877,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1209 32),Z5336,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2146,(R Z6182 u74 74),Z2146,Z2146⟩,⟨Z3055,Z7076,Z3055,Z3055⟩⟩,⟨⟨Z475,Z4637,Z475,Z475⟩,⟨(R u32 Z1432 32),Z5574,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2352 48),Z6438,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7241 u74 74) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z676,Z5001,Z676,Z676⟩,⟨(R u32 Z1627 32),Z5749,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2552 113),(R Z6749 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,(R Z7521 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z971,Z5156,Z971,Z971⟩,⟨(R Z1867 u98 98),Z5980,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u55 Z2846 55),(R Z6908 u74 74),(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z3704,Z7842,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1021,Z5224,Z1021,Z1021⟩,⟨(R u101 Z2007 101),Z6046,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6957,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z308,Z4077,Z308,Z308⟩,⟨(R (R Z1279 u9 9) u57 57),Z5391,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2223,Z6294,Z2223,Z2223⟩,⟨Z3119,(R Z7122 u89 89),Z3119,Z3119⟩⟩,⟨⟨(R u75 Z561 75),Z4792,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u85 Z1506 85),Z5641,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2407 48),Z6592,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,Z7398,Z3337,Z3337⟩⟩,⟨⟨Z748,Z5066,Z748,Z748⟩,⟨(R u96 Z1655 96),Z5815,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2661,Z6799,Z2661,Z2661⟩,⟨Z3553,(R Z7586 u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z181,Z3831,Z181,Z181⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5261,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2065 112),Z6098,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,Z7006,Z3009,Z3009⟩⟩,⟨⟨(R Z347 u69 69),Z4229,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5417,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2269 112),Z6348,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3155 u117 117),Z7170,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z621,Z4858,Z621,Z621⟩,⟨(R u96 Z1547 96),Z5694,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2462 48),Z6672,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3388,(R Z7438 u89 89),Z3388,Z3388⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5105,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z5855,Z1796,Z1796⟩,⟨(R u118 Z2772 118),(R Z6838 u89 89),(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3615,(R Z7699 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R u118 Z1139 118),Z5298,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2121,Z6144,Z2121,Z2121⟩,⟨Z3042,(R (R Z7042 u74 74) u89 89),Z3042,Z3042⟩⟩,⟨⟨Z379,Z4501,Z379,Z379⟩,⟨Z1404,Z5537,Z1404,Z1404⟩,⟨(R u101 Z2329 101),Z6396,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R u55 Z3225 55),(R Z7209 u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z651,Z4916,Z651,Z651⟩,⟨(R u32 Z1581 32),Z5735,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2483 112),Z6730,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3439,(R Z7490 u89 89),Z3439,Z3439⟩⟩,⟨⟨(R Z931 u81 81),Z5138,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u34 Z1830 34),Z5943,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u55 Z2795 55),Z6888,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3649,Z7780,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z286,Z3881,Z286,Z286⟩,⟨(R u32 Z1216 32),Z5345,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2168,(R Z6198 u74 74),Z2168,Z2168⟩,⟨Z3080,(R Z7084 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4709,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5585,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2362 48),(R Z6498 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7247 u74 74) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z680,Z5013,Z680,Z680⟩,⟨(R u32 Z1633 32),Z5764,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2603 113),(R Z6755 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,Z7537,Z3495,Z3495⟩⟩,⟨⟨(R Z983 u81 81),Z5173,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u101 Z1899 101),Z5996,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u118 Z2879 118),(R Z6915 u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43263 ok43263)
