import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34910 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3195173) (lf 115459727441956) (lf 548875)) (node (lf 31338833174537) (lf 9371630615761105649680) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 8043708253324154880046) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 17248927854) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552868493) (lf 3342675) (lf 9003056058540317540434) (lf 112711552868493)) (node (lf 105015105872015) (lf 8855139800492854706200) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 9372081014206750490710) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788374734) (lf 137448081276936) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 152834129723415) (lf 3408255) (lf 152834129723415) (lf 152834129723415)) (node (lf 3825541145) (lf 7822194192156302082076) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 9529729038) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 9076897039547911536652) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 990879889489084556) (lf 878300894658461736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2089151) (lf 9150422816960100646942) (lf 2089151) (lf 2089151)) (node (lf 14832738461) (lf 1157552657918656538) (lf 14832738461) (lf 14832738461)) (node (lf 2105599) (lf 15972810772) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1188989886728896521) (lf 3195179) (lf 108862791794726) (lf 1188989886728896521)) (node (lf 128104984289445) (lf 6641539514444890226704) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769480) (lf 8043681238323460374586) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020815994978472) (lf 1099005863232700520) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 25840603750411) (lf 3260771) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288702993) (lf 9297870665461944008728) (lf 3288702993) (lf 3288702993)) (node (lf 119861130453186) (lf 137449759055994) (lf 119861130453186) (lf 119861130453186)) (node (lf 2007157) (lf 76970377510924) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107194376) (lf 963877532305375248) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624059232283) (lf 8855274910680699322396) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 90170758299668) (lf 16711885013) (lf 16711885013)) (node (lf 139105067032763) (lf 9530015758) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 87421577519247) (lf 963877534721294388) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 9371927861033094037534) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 1071946878649925665) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 91269531746326) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294652559497) (lf 3522881) (lf 15570108484) (lf 900812294652559497)) (node (lf 7181017099) (lf 8855220860888101011472) (lf 7181017099) (lf 7181017099)) (node (lf 61029271330831) (lf 9298239979323086733370) (lf 61029271330831) (lf 61029271330831)) (node (lf 16980517069) (lf 78074452492296) (lf 16980517069) (lf 16980517069))) (node (node (lf 927828394321764490) (lf 3506545) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1532085) (lf 9371783742546483036184) (lf 1532085) (lf 1532085)) (node (lf 120960776315090) (lf 9127862280) (lf 120960776315090) (lf 120960776315090)) (node (lf 1135043461982748852) (lf 9002704739286475030540) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 50031738740763) (lf 918841536568459288) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 9371927859933582409756) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844770185242) (lf 141302814277652) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 14020102025498824769596) (lf 137448483930126) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319069) (lf 1117004865827602499) (lf 1319069) (lf 1319069)) (node (lf 1597507) (lf 9150485872852442087464) (lf 1597507) (lf 1597507)) (node (lf 663585) (lf 108862456250436) (lf 663585) (lf 663585)) (node (lf 3440913) (lf 135249997512726) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42334217707533) (lf 3539273) (lf 9002956972751445442630) (lf 42334217707533)) (node (lf 12684992677) (lf 9371873810140984098832) (lf 12684992677) (lf 12684992677)) (node (lf 1071978770998018190) (lf 8043735291414593568844) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826572574799) (lf 8781388844198808289288) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316510998665) (lf 3506553) (lf 97316510998665) (lf 97316510998665)) (node (lf 2023609) (lf 7526983236581629083676) (lf 2023609) (lf 2023609)) (node (lf 119311441748119) (lf 10805673996) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393833) (lf 1098955282677530636) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 981886983952621706) (lf 954870333855924252) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12684992669) (lf 7527055295275178770462) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1044917583901630486) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889967) (lf 1071946878649925652) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 125905692565637) (lf 1144034160575987779) (lf 125905692565637) (lf 125905692565637)) (node (lf 118211393167559) (lf 8855364991469339918380) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 13288611910) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473689) (lf 135250265948186) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 135250937036836) (lf 1597579)) (node (lf 89462576903014139050622984) (lf 6420169578360718196752) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99135754527527676485861384) (lf 8855392014166615818286) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621357445551554600) (lf 16510099574) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 112711552966797) (lf 3391835) (lf 112711552966797) (lf 112711552966797)) (node (lf 855780697969049742) (lf 6346391613663047041048) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399313) (lf 9372063002007264231514) (lf 14027399313) (lf 14027399313)) (node (lf 1144045712696787118) (lf 9003083039456151584776) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 152837887868951) (lf 3539327) (lf 152837887868951) (lf 152837887868951)) (node (lf 1515689) (lf 6862972507520915324956) (lf 1515689) (lf 1515689)) (node (lf 5973401625) (lf 1044913185855119374) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 9529622542) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1302559) (lf 878300894926897196) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 8043681222930297585694) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 747687708901818404) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 1071984262045827092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110510650499205) (lf 3457325) (lf 115459861659686) (lf 110510650499205)) (node (lf 128104984289417) (lf 7822131135164449013776) (lf 128104984289417) (lf 128104984289417)) (node (lf 51132458639373) (lf 9371864826031473524794) (lf 51132458639373) (lf 51132458639373)) (node (lf 909419) (lf 1157562559563251828) (lf 909419) (lf 909419))) (node (node (lf 9961448981879765196810) (lf 3211625) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 7583703057) (lf 7600815246673852039192) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158341) (lf 88519813005320) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 1098955282677137420) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 828750302635278472) (lf 878287699444989976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8254873627) (lf 7527172387765978988572) (lf 8254873627) (lf 8254873627)) (node (lf 16711884953) (lf 141298384551956) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663447770) (lf 1107963581578117134) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 122608365592731) (lf 981891933633462330) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105535) (lf 8043555127638289121320) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 91264028819489) (lf 17114587295) (lf 17114587295)) (node (lf 3383707) (lf 9224119716864478986262) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106507) (lf 3260741) (lf 16778215492) (lf 106507)) (node (lf 1342104577880981514) (lf 8043618164838932889616) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 131405666967751) (lf 9372080998813587701818) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980418733) (lf 9076437670186895654920) (lf 16980418733) (lf 16980418733))) (node (node (lf 1187857) (lf 3309941) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 9371846792941266337816) (lf 64324987297813) (lf 64324987297813)) (node (lf 134155184308437) (lf 1071945231127920648) (lf 134155184308437) (lf 134155184308437)) (node (lf 2023543) (lf 7305658327697637818380) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769739) (lf 981891931351760920) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094074909) (lf 6346436652957855711262) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 141303753916436) (lf 138003676356819) (lf 138003676356819)) (node (lf 16980599005) (lf 9076842997451894620174) (lf 16980599005) (lf 16980599005))) (node (node (lf 29140078370853) (lf 963883583041880142) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 9150512894450206359592) (lf 1630403) (lf 1630403)) (node (lf 1827025) (lf 1056836) (lf 1827025) (lf 1827025)) (node (lf 3178773) (lf 9076843001849941131286) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9887797121271134789642) (lf 3490125) (lf 135254024044626) (lf 9887797121271134789642)) (node (lf 1433647) (lf 9372062961325334003728) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 9372062994310682837068) (lf 7583965263) (lf 7583965263)) (node (lf 69826438094895) (lf 91268592222216) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850316) (lf 3244411) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564823) (lf 8043492070646436053020) (lf 1564823) (lf 1564823)) (node (lf 135804653068499) (lf 1071933684510367756) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 9002902897670079692812) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129237069845) (lf 1144000075715338268) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 8855220868584682405918) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 738675003700289562) (lf 6241820701) (lf 6241820701)) (node (lf 140204578693311) (lf 91264028819476) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1026919682362613892) (lf 1144052856904466556) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117661570228418) (lf 7379508373079091216430) (lf 117661570228418) (lf 117661570228418)) (node (lf 1876163) (lf 1157552660871446598) (lf 1876163) (lf 1876163)) (node (lf 3293467) (lf 91270471270436) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 11074117765) (lf 3260711) (lf 8781695104366632828964) (lf 11074117765)) (node (lf 101716168335525) (lf 7822122127965194256400) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125705) (lf 9372026949020989390894) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108474212521) (lf 16778272890) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7527046286980976582794) (lf 3440993) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715618958) (lf 7379409281792660979736) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12470404365078758056002) (lf 9372081032898448162936) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 111225898279995991730552880) (lf 639588117464072204) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117658348617879) (lf 878294295977984016) (lf 117658348617879) (lf 117658348617879)) (node (lf 12416622745) (lf 8043564128240474112028) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 1157559254183215118) (lf 8120901705) (lf 8120901705)) (node (lf 69827243630651) (lf 8559964868217642598414) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 34636696870927) (lf 927848737299611694) (lf 34636696870927) (lf 34636696870927)) (node (lf 499769) (lf 8043708244528061857822) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 891802890870751265) (lf 6376054815) (lf 6376054815)) (node (lf 3227907) (lf 1126030756914511892) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92919001391241) (lf 3391797) (lf 135251071254566) (lf 92919001391241)) (node (lf 8560081976655523119240) (lf 7379454313390888255504) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027432077) (lf 8043735281518988918842) (lf 14027432077) (lf 14027432077)) (node (lf 16846282987) (lf 76974940848136) (lf 16846282987) (lf 16846282987))) (node (node (lf 96216999387275) (lf 3244399) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686383) (lf 7379472332187444281368) (lf 16174686383) (lf 16174686383)) (node (lf 51132995510293) (lf 738678858701897736) (lf 51132995510293) (lf 51132995510293)) (node (lf 1675407238955171892) (lf 7305586270103599759372) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 972878685320454280) (lf 878296495538143256) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 138001394393243) (lf 8043699236229295472668) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398278171) (lf 270356) (lf 51133398278171) (lf 51133398278171)) (node (lf 1135045110511911098) (lf 8781541969884674048014) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 8191210140627843104910) (lf 981894675969933379) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 7379508369780556333096) (lf 2105533) (lf 2105533)) (node (lf 778273) (lf 11140382753) (lf 778273) (lf 778273)) (node (lf 3326217) (lf 1098960780235669526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597722763) (lf 3211591) (lf 1099009158747635780) (lf 9597722763)) (node (lf 1342130966965370890) (lf 7896107262643771342864) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 122609439662223) (lf 9371873840927309676616) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135039063198040236) (lf 9126969352) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 9372026936926361485336) (lf 12685058213) (lf 12685058213)) (node (lf 48934106587159) (lf 1125988426656464904) (lf 48934106587159) (lf 48934106587159)) (node (lf 205616728432726) (lf 8781397853597086302220) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 120407060603019) (lf 878288799225069596) (lf 120407060603019) (lf 120407060603019)) (node (lf 8389107741) (lf 6862963501421172195358) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051474) (lf 738678859641421846) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872513900345000124) (lf 10066509844) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413531813) (lf 1080980471888609364) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459208065542299714) (lf 9372080988917983051816) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1810641) (lf 141302814277700) (lf 1810641) (lf 1810641)) (node (lf 3211543) (lf 90170288537626) (lf 3211543) (lf 3211543)))) (node (node (node (lf 95118293049483) (lf 3440975) (lf 135255500439656) (lf 95118293049483)) (node (lf 7449468967) (lf 6346382606463792283672) (lf 7449468967) (lf 7449468967)) (node (lf 5436448785) (lf 9150666037728258162766) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735787) (lf 1044909887320522760) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023575) (lf 9371657643955939688476) (lf 2023575) (lf 2023575)) (node (lf 135804116164759) (lf 141296773791758) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775325369) (lf 130851279847436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663781805736280084) (lf 878304192522305566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 8043591150937750011934) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 88521021358106) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 1098969576328445972) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 161631296618535) (lf 6420151563962208682000) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259987013) (lf 8043618181331607306286) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 17248698450) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 1044925280483311652) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 40133852274697) (lf 3424553) (lf 11140628518) (lf 40133852274697)) (node (lf 128104984289447) (lf 9371648630159615164432) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874766045382) (lf 9371864822732938641460) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835670185) (lf 1098993765584617505) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 17043571204107) (lf 3539297) (lf 17043571204107) (lf 17043571204107)) (node (lf 3288719401) (lf 7895918115857467949080) (lf 3288719401) (lf 3288719401)) (node (lf 120410953392339) (lf 1319041) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194289) (lf 9076437672385918910476) (lf 16175194289) (lf 16175194289))) (node (node (lf 31337759301641) (lf 900799095143686160) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622809) (lf 7527109337371195686940) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 88520752545812) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140443) (lf 747675608032788494) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 86441664234464075638292494) (lf 1116988373153112110) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 466977) (lf 8043744273325080887326) (lf 466977) (lf 466977)) (node (lf 14967070927) (lf 17248321572) (lf 14967070927) (lf 14967070927)) (node (lf 3318163) (lf 90170020102166) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756688309946753156) (lf 3408193) (lf 8781695105466144456742) (lf 756688309946753156)) (node (lf 3959808045) (lf 7600833256674315042832) (lf 3959808045) (lf 3959808045)) (node (lf 44535523106831) (lf 8855419042361449857082) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980467885) (lf 639585915219591176) (lf 16980467885) (lf 16980467885))) (node (node (lf 113811198713999) (lf 3408241) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879653521) (lf 7822230218754297856024) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400518164) (lf 891801246032773128) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461525) (lf 8781325796003048243212) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 50029859676187) (lf 878304192119652376) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845856923) (lf 8043744272225569259548) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195803) (lf 115454224113684) (lf 67626341195803) (lf 67626341195803)) (node (lf 14020102025499227619420) (lf 127552879132686) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270365) (lf 1144024269602144328) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 8043618178033072422952) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 1157555957258895398) (lf 729169) (lf 729169)) (node (lf 3244303) (lf 115458787917846) (lf 3244303) (lf 3244303)))) (node (node (node (lf 15944059559947) (lf 3342663) (lf 130855172161606) (lf 15944059559947)) (node (lf 97318390243469) (lf 9371846788543219826704) (lf 97318390243469) (lf 97318390243469)) (node (lf 999913480378695822) (lf 9298276015816687157320) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135039062795190444) (lf 738665110243147784) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 114908697059469) (lf 3408249) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460773) (lf 6420178592157042720796) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003799) (lf 141296639574028) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130775) (lf 891789696731480076) (lf 16712130775) (lf 16712130775))) (node (node (lf 837756402579759242) (lf 837755297094647836) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091067) (lf 7895981169550786134046) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967331868826) (lf 891795194289332246) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457138711704186634747966) (lf 10334978068) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125906229469349) (lf 1144030866671910996) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 9371729710346070769708) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 141303753916484) (lf 2105561) (lf 2105561)) (node (lf 3326231) (lf 115459056353306) (lf 3326231) (lf 3326231)))) (node (node (node (lf 95117487743109) (lf 3195219) (lf 137454926381166) (lf 95117487743109)) (node (lf 91277957943850287122137102) (lf 7379400274593406222360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 9372081013107238862932) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735727) (lf 127552476479496) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1243039680132481045) (lf 3506557) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16577257623) (lf 7379454319987958022172) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571222) (lf 1157515273717448718) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360920) (lf 9002956940865608237068) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506572230797) (lf 963877533244899358) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 7822257243650597011486) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 17248239642) (lf 14832804045) (lf 14832804045)) (node (lf 1056895) (lf 135247849619476) (lf 1056895) (lf 1056895))) (node (node (lf 11678318759) (lf 7895891089861657165840) (lf 11678318759) (lf 11678318759)) (node (lf 57729796874309) (lf 9150485876150976970798) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 17248878696) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 1125990074983940132) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 17314627594) (lf 3227941) (lf 127554355527716) (lf 17314627594)) (node (lf 57727112241161) (lf 5829873768000938803216) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 9150512897748741242926) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 16375513121) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293049477) (lf 3391829) (lf 9224444009022999085138) (lf 95118293049477)) (node (lf 131404458746023) (lf 9297861658262689251352) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948557) (lf 9298239996915272777818) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788374702) (lf 8781695088973470040072) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1252047977422454807) (lf 3441023) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639529) (lf 8043555121041219354652) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 10805690382) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 9224470992137856385036) (lf 2056315) (lf 2056315))) (node (node (lf 990895282853224602) (lf 900827139132686376) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819226783) (lf 9297996769550045495326) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 1157559254988521498) (lf 16980353181) (lf 16980353181)) (node (lf 2105597) (lf 16375513108) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1188989886728962057) (lf 3244331) (lf 7748524314949199642662) (lf 1188989886728962057)) (node (lf 101716168319113) (lf 6862900443329807499280) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045320) (lf 9298059835337991585850) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1117024664621220008) (lf 1157559260223012968) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 43432789794827) (lf 3309923) (lf 43432789794827) (lf 43432789794827)) (node (lf 7583703085) (lf 9371657641756916432920) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 725156514947497992) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 891789696731086860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101715094462601) (lf 1116971880478695440) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228341787) (lf 9150422815860589019164) (lf 4228341787) (lf 4228341787)) (node (lf 14564368537) (lf 141298250317844) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791643) (lf 945833992576860174) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 105014032031895) (lf 1144013269854871604) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564857) (lf 9372026940224896368670) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 1071946882073083940) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 7748380190965030502422) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 3547567) (lf 15972810820) (lf 1138699)) (node (lf 7181131823) (lf 9371729694952907980816) (lf 7181131823) (lf 7181131823)) (node (lf 12322848423588720590862) (lf 9372026955618059157562) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16980517037) (lf 7748272096877392019464) (lf 16980517037) (lf 16980517037))) (node (node (lf 927837190414786698) (lf 3539313) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1523892) (lf 7527172385566955733016) (lf 1523892) (lf 1523892)) (node (lf 1098999269854716114) (lf 17248092168) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982617780) (lf 90169349013516) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738707979) (lf 927825091357073432) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124061) (lf 9372026939125384740892) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 134148203487252) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599029) (lf 8560235084195285319694) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319065) (lf 1135019269370642508) (lf 1319065) (lf 1319065)) (node (lf 565315) (lf 9371846801737359360040) (lf 565315) (lf 565315)) (node (lf 106390194915959185433296928) (lf 141300532297796) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457297) (lf 137449020801046) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42334217805837) (lf 3391821) (lf 127557442535506) (lf 42334217805837)) (node (lf 11611185293) (lf 9371900831738748370960) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 9371900864724097204300) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 9076536749378697986056) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697043081) (lf 3539321) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416508055) (lf 7600770212876601507868) (lf 12416508055) (lf 12416508055)) (node (lf 135804250415303) (lf 17248124940) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393817) (lf 1107962482066489356) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1286173) (lf 963877533110681628) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 7600842271570151194654) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 1044923634303172630) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889919) (lf 1098968476816801812) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 810742502202318980) (lf 1144034165206794330) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 963883583378350274) (lf 9371873825534146887724) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 876611) (lf 17248600134) (lf 876611) (lf 876611)) (node (lf 3490073) (lf 137449289236506) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 13020250244) (lf 3162407) (lf 137449960325156) (lf 13020250244)) (node (lf 89464347826477860678582280) (lf 6862891436130552741904) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035271) (lf 9371900848231422787630) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361843598065704) (lf 17248993398) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176731410598) (lf 6420178589958019465240) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948497) (lf 9372081016405773746266) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 9076870015751124008968) (lf 1974385) (lf 1974385))) (node (node (lf 10671562903) (lf 878285499884830736) (lf 10671562903) (lf 10671562903)) (node (lf 1515673) (lf 7379481341585722294300) (lf 1515673) (lf 1515673)) (node (lf 5973385289) (lf 1157552657113350158) (lf 5973385289) (lf 5973385289)) (node (lf 68727732002907) (lf 1044913185855012878) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 17044242358287) (lf 900827139401121836) (lf 17044242358287) (lf 17044242358287)) (node (lf 516153) (lf 9150485867354883948574) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 1157516374705487908) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 1108013059601661972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001325701) (lf 3359023) (lf 127554489745446) (lf 92919001325701)) (node (lf 128105521160329) (lf 7895918111459421437968) (lf 128105521160329) (lf 128105521160329)) (node (lf 1495245659191222340) (lf 8043708259921224646714) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 1007723) (lf 1126035157578367094) (lf 1007723) (lf 1007723))) (node (node (lf 9961593097067841052682) (lf 3260777) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11879702701) (lf 7822176175558769311768) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 141296371138568) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675407239156768852) (lf 1107962482066096140) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 972865490711134344) (lf 711652308504789016) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11585104751533025091610) (lf 7822320292945868685340) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9150562459341049888920) (lf 4563673108) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1144052860663447738) (lf 108861181181966) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 105014031999119) (lf 927851487487967304) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548473) (lf 7379481348182792060968) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 91270270189606) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 10066886678) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1812062219) (lf 3293509) (lf 1044950569250865220) (lf 1812062219)) (node (lf 1342130966965370924) (lf 7527172381168909221904) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 114912858267791) (lf 9371864833728054919240) (lf 114912858267791) (lf 114912858267791)) (node (lf 15369609389) (lf 9224011622776840503304) (lf 15369609389) (lf 15369609389))) (node (node (lf 9346855575561) (lf 3342709) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716799950966136852) (lf 9371864807339775852568) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1761367) (lf 1098966828892192776) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 91268860657676) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008792731) (lf 1143997876692082712) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107765) (lf 6862945487022662680606) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066907) (lf 137449758998548) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980598973) (lf 9003083042754686468110) (lf 16980598973) (lf 16980598973))) (node (node (lf 160531650773029) (lf 1117005965339246659) (lf 160531650773029) (lf 160531650773029)) (node (lf 1728707) (lf 9298140890235679752232) (lf 1728707) (lf 1728707)) (node (lf 2105567) (lf 2105412) (lf 2105567) (lf 2105567)) (node (lf 3277077) (lf 9224416954439885979670) (lf 3277077) (lf 3277077)))) (node (node (node (lf 86321394720907) (lf 3539277) (lf 137453047332946) (lf 86321394720907)) (node (lf 3288719375) (lf 9372080975723843518480) (lf 3288719375) (lf 3288719375)) (node (lf 5436465169) (lf 9372081008709192351820) (lf 5436465169) (lf 5436465169)) (node (lf 13503584177088541573198) (lf 8560036922513145774088) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7674638256168252850312) (lf 3277179) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2023615) (lf 8855148809891132719132) (lf 2023615) (lf 2023615)) (node (lf 122609976631447) (lf 1098966829160628236) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775554793) (lf 9076689873965052117004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537051025421) (lf 878296495940796446) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 9371729702649489375262) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 738678859909857306) (lf 8389369933) (lf 8389369933)) (node (lf 140204310388927) (lf 11140382740) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1026919682631049348) (lf 5756068777307456864272) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 7600869301964008489006) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 1126008766681628705) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 891802890871013412) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 90169349832837) (lf 3309863) (lf 9076843009546522525732) (lf 90169349832837)) (node (lf 92919941079177) (lf 7895909104260166680592) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 9372062977818008420398) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 17249026170) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7527046286980775231620) (lf 3473761) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664227982) (lf 7526983234382605828120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1522263958689046594) (lf 88519813898248) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 13577380161131920359472) (lf 78074720927756) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1253401) (lf 878296495001272336) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 6862999529118679597084) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 1157560353694859278) (lf 5973286937) (lf 5973286937)) (node (lf 69827243499579) (lf 9076473702282449567758) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882915343) (lf 954870335063883822) (lf 52228882915343) (lf 52228882915343)) (node (lf 499761) (lf 8855364983772758523934) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 891802896977936420) (lf 6375989279) (lf 6375989279)) (node (lf 3252619) (lf 1126034055449444372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187435657) (lf 3359035) (lf 137450094542886) (lf 110511187435657)) (node (lf 8560118005452542083208) (lf 7895963147455695224848) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832738445) (lf 8043744288718243676218) (lf 14832738445) (lf 14832738445)) (node (lf 16980517099) (lf 8559919828922833928200) (lf 16980517099) (lf 16980517099))) (node (node (lf 113809185431691) (lf 3285391) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686313) (lf 7600842268271616311320) (lf 11879686313) (lf 11879686313)) (node (lf 64327672045589) (lf 747686057956655112) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028053) (lf 82472767504396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269787) (lf 783709902542848024) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 9371864809538799108124) (lf 12819325083) (lf 12819325083)) (node (lf 67626206978075) (lf 1318932) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052309766652090) (lf 9076689875064563744782) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 8191210140627843072142) (lf 1117002666804314179) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 7822230227550390878248) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 11141390374) (lf 761945) (lf 761945)) (node (lf 3244301) (lf 1107967979624628246) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10403029131) (lf 3227975) (lf 1108016358136594500) (lf 10403029131)) (node (lf 1417261) (lf 8043681215233716191248) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 9150539933640156676168) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080992568731861164) (lf 82472499068936) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 82209907429036952849055752) (lf 3277175) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16443220149) (lf 9372080980121890029592) (lf 16443220149) (lf 16443220149)) (node (lf 52232641470535) (lf 639588115115261964) (lf 52232641470535) (lf 52232641470535)) (node (lf 205617131085910) (lf 9002758782482003574796) (lf 205617131085910) (lf 205617131085910))) (node (node (lf 102815008776331) (lf 878294296783290396) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107381) (lf 7379472335485979164702) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867162) (lf 1157515274254319638) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2089087) (lf 945838390622994452) (lf 2089087) (lf 2089087))) (node (node (lf 95119098552453) (lf 1117009268907638868) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459212463588810818) (lf 7527055302971760164908) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2105565) (lf 134148203773985) (lf 2105565) (lf 2105565)) (node (lf 3227927) (lf 91269800181786) (lf 3227927) (lf 3227927)))) (node (node (node (lf 112710479093899) (lf 3457359) (lf 137454523727976) (lf 112710479093899)) (node (lf 7449600047) (lf 6420169582758764707864) (lf 7449600047) (lf 7449600047)) (node (lf 7583965257) (lf 9372062995410194464846) (lf 7583965257) (lf 7583965257)) (node (lf 132507192090831) (lf 1107960283043233800) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819161239) (lf 6346436651858344083484) (lf 12819161239) (lf 12819161239)) (node (lf 135804116066455) (lf 675618011645919246) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238745) (lf 134149814779916) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663781805736280076) (lf 900827138461597726) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 7379535385880762466334) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 891797393312587802) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099197104318) (lf 1125991174495322132) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 19730333735) (lf 6862873421732043227152) (lf 19730333735) (lf 19730333735)) (node (lf 40136939708425) (lf 9371783754641110941742) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 15570108449) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 1071946878650187812) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 40134926016521) (lf 3506473) (lf 945847186716393510) (lf 40134926016521)) (node (lf 101716168335497) (lf 6198817656675055681552) (lf 101716168335497) (lf 101716168335497)) (node (lf 972891882211819656) (lf 9150539922645040398388) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1117024664621449416) (lf 1157559258746617938) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 25840603766799) (lf 3162467) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 8043492068447412797464) (lf 3288719377) (lf 3288719377)) (node (lf 981902380739748034) (lf 141302814277665) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16175145169) (lf 675616911396077580) (lf 16175145169) (lf 16175145169))) (node (node (lf 84626873552489231146975240) (lf 900827137522073616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 7600896313666168111132) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 141297310679060) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140411) (lf 91268994875406) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 86441664369572614550798358) (lf 900827139937992756) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1056825) (lf 8855419026968287068190) (lf 1056825) (lf 1056825)) (node (lf 17114587355) (lf 945846087204503585) (lf 17114587355) (lf 17114587355)) (node (lf 3326211) (lf 9076536757075279380502) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900803498022609028) (lf 3440961) (lf 13288128580) (lf 900803498022609028)) (node (lf 3154485259) (lf 9371720687753653223440) (lf 3154485259) (lf 3154485259)) (node (lf 61029271330887) (lf 9150566947541339553850) (lf 61029271330887) (lf 61029271330887)) (node (lf 15772262573) (lf 5534662808028219293704) (lf 15772262573) (lf 15772262573))) (node (node (lf 96217938911371) (lf 3441009) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686377) (lf 7379535382582227583000) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771155) (lf 1157533965012746248) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664330421) (lf 9002686724887965515788) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738724379) (lf 900803493190197272) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 8855419025868775440412) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694811) (lf 115459526115348) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227619388) (lf 130851414065166) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270361) (lf 954875284275494988) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 9297996775047603634216) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 1157559255793827878) (lf 1056857) (lf 1056857)) (node (lf 3260687) (lf 127553416003606) (lf 3260687) (lf 3260687)))) (node (node (node (lf 42334217674763) (lf 3408201) (lf 134153707094086) (lf 42334217674763)) (node (lf 11879686309) (lf 7600977371862391160848) (lf 11879686309) (lf 11879686309)) (node (lf 1071971074416623758) (lf 9372062992111659581512) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1957999) (lf 7305649318299359805448) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015049) (lf 3424633) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675520925860) (lf 6641539521041959993372) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426780905495) (lf 738678858970333196) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 9395798028) (lf 17114783959) (lf 17114783959))) (node (node (lf 981871590655615114) (lf 878304192388087836) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685058221) (lf 8043555122140730982430) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 10066599958) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 90164517175316) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905424130181) (lf 981902379597906006) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468216364308684866) (lf 7896044227642150830124) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1777825) (lf 137449758998596) (lf 1777825) (lf 1777825)) (node (lf 3375385) (lf 127553684439066) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112709673787525) (lf 3227987) (lf 135256305746036) (lf 112709673787525)) (node (lf 97318524477583) (lf 7600761203478323494936) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 9298140915524447191126) (lf 14027448521) (lf 14027448521)) (node (lf 132507191861423) (lf 130851011411976) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1243039680132513813) (lf 3539325) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1107989974287171734) (lf 8043537106642709839900) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076770979996205891734) (lf 1157516373229092878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854497302812360888) (lf 9076743917160580661260) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730843) (lf 981891931754414110) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 7896044219945569435678) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 945844442769276954) (lf 16980353237) (lf 16980353237)) (node (lf 1056893) (lf 13288128532) (lf 1056893) (lf 1056893))) (node (node (lf 1384489) (lf 8043465042451602014224) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 9371846805035894243374) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 15972810785) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 108862657576996) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1138821) (lf 3260709) (lf 130852890460196) (lf 1138821)) (node (lf 26940786647049) (lf 6198808649475800924176) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 9298086850338686091310) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361844068098120) (lf 16375881844) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 112710479093893) (lf 3424597) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384938639) (lf 9371648634557661675544) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 9372026973210245202010) (lf 14027432081) (lf 14027432081)) (node (lf 1080995317913600174) (lf 9076842994153359736840) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 152837887819799) (lf 3473791) (lf 152837887819799) (lf 152837887819799)) (node (lf 8120639513) (lf 9297933718055750565916) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 9530515470) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979499) (lf 78069889138702) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8117414157133615939724) (lf 918841537642201128) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325167) (lf 9371783745845017919518) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 1157560354500165658) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 16509747220) (lf 2105593) (lf 2105593)))) (node (node (node (lf 84122371432581) (lf 3309867) (lf 8781541983078813581350) (lf 84122371432581)) (node (lf 128105521160357) (lf 7379409277394614468624) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 9371846811632964010042) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1157562558757945448) (lf 1925227) (lf 1925227))) (node (node (lf 43433863536651) (lf 3342691) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288670225) (lf 6641584554839210524696) (lf 3288670225) (lf 3288670225)) (node (lf 48933972369477) (lf 1157502079175065608) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867061) (lf 9395404812) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119307280507017) (lf 1143993478645571600) (lf 119307280507017) (lf 119307280507017)) (node (lf 8254906427) (lf 9297996768450533867548) (lf 8254906427) (lf 8254906427)) (node (lf 16711885001) (lf 91270269943828) (lf 16711885001) (lf 16711885001)) (node (lf 140204578660539) (lf 1044913185855406094) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 105014032031887) (lf 1144021519816441908) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564849) (lf 9372080983420424912926) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 1098968479837356068) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 8781397859094644441110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006739467) (lf 3178821) (lf 16375513156) (lf 1006739467)) (node (lf 7181033483) (lf 7379508356586416799760) (lf 7181033483) (lf 7181033483)) (node (lf 12322920488879407095822) (lf 9298276008120105762874) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16174915757) (lf 8559928836122088685576) (lf 16174915757) (lf 16174915757))) (node (node (lf 927837191354318991) (lf 3178869) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1482805) (lf 7822320290746845429784) (lf 1482805) (lf 1482805)) (node (lf 134154915848402) (lf 1044923633363648520) (lf 134154915848402) (lf 134154915848402)) (node (lf 1117027413064843444) (lf 8781388846397831544844) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10404224882845128286218) (lf 954870333587488792) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8389107771) (lf 9372062967922403770396) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 141303619682324) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245789) (lf 8781596013080202592270) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319057) (lf 1144026463994478659) (lf 1319057) (lf 1319057)) (node (lf 581699) (lf 9371864816135868874792) (lf 581699) (lf 581699)) (node (lf 1827037) (lf 557089) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 9002956946363166375958) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9887652997286160605194) (lf 3440973) (lf 130855977467986) (lf 9887652997286160605194)) (node (lf 12684992653) (lf 9371909838938003128336) (lf 12684992653) (lf 12684992653)) (node (lf 5436465229) (lf 9371927886321861476428) (lf 5436465229) (lf 5436465229)) (node (lf 62129856700463) (lf 747672309497905160) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114910844559497) (lf 3187075) (lf 114910844559497) (lf 114910844559497)) (node (lf 16577405095) (lf 7822131141761518780444) (lf 16577405095) (lf 16577405095)) (node (lf 119311441649815) (lf 1044912086343491596) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 108861046964236) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 981870486714081308) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298010295745849426076) (lf 7822203200455068467230) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241820749) (lf 1157552657650221078) (lf 6241820749) (lf 6241820749)) (node (lf 140204578824415) (lf 1107975676205760532) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1026919682631073957) (lf 1144046259834699888) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 113263121064130) (lf 9372026947921477763116) (lf 113263121064130) (lf 113263121064130)) (node (lf 23757406274) (lf 1044943972181000225) (lf 23757406274) (lf 23757406274)) (node (lf 3522841) (lf 9003056027753991962650) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 9463472261) (lf 3211559) (lf 8781596025174830497828) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 7379400270195359711248) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455614601) (lf 9371927869829187059758) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388489) (lf 16778215457) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7526974222789667537028) (lf 3375457) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071953480082833550) (lf 6641539518842936737816) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1728595) (lf 9372063014101892137072) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323209296) (lf 9224470989938833129480) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14429659287) (lf 878287698908119056) (lf 14429659287) (lf 14429659287)) (node (lf 2039993) (lf 7527055294175667142684) (lf 2039993) (lf 2039993)) (node (lf 8120901717) (lf 1071934784021995534) (lf 8120901717) (lf 8120901717)) (node (lf 68727731871803) (lf 675618013994729486) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696870935) (lf 918841537910636588) (lf 34636696870935) (lf 34636696870935)) (node (lf 516145) (lf 7600977379558972555294) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 90164517175329) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 1126027458379579412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110511187370117) (lf 3457327) (lf 130853024677926) (lf 110511187370117)) (node (lf 6789194545579406164104) (lf 8043492064049366286352) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1495245659191222284) (lf 9298086856935755857978) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1958123) (lf 630578715964833800) (lf 1958123) (lf 1958123))) (node (node (lf 9961593105864873598986) (lf 3309929) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879702697) (lf 7895963151853741735960) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158293) (lf 725162012505718792) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407239156768820) (lf 1125976880844013580) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 972878685320454294) (lf 878288798956634136) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107355) (lf 8043681221830785957916) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 10805084180) (lf 1794139) (lf 1794139)) (node (lf 1144052860663316666) (lf 7748524301755060109326) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7010483411371519295630) (lf 954873085252239432) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548465) (lf 8855220874082240544808) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 141298384797734) (lf 778329) (lf 778329)) (node (lf 3211529) (lf 945838390623371286) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122891) (lf 3342661) (lf 1071984262045827140) (lf 122891)) (node (lf 1342130966160048138) (lf 7600959357463881646096) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 131405666967695) (lf 8855365006862502707272) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980222125) (lf 738665108095533064) (lf 16980222125) (lf 16980222125))) (node (node (lf 44531361898509) (lf 3162487) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416622757) (lf 7896134288639582126104) (lf 12416622757) (lf 12416622757)) (node (lf 48934106587207) (lf 1157559253780561928) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684415537923154006) (lf 7748380185467472363532) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 120407194837147) (lf 1144021517937393688) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 7379454321087469649950) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356763) (lf 1157509776696098838) (lf 138003676356763) (lf 138003676356763)) (node (lf 16980549853) (lf 9224443971639603740686) (lf 16980549853) (lf 16980549853))) (node (node (lf 160532187643941) (lf 963886881576763476) (lf 160532187643941) (lf 160532187643941)) (node (lf 46734412161093) (lf 9372026945722454507560) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 115454224400417) (lf 1826977) (lf 1826977)) (node (lf 3293461) (lf 9003083047152732979222) (lf 3293461) (lf 3293461)))) (node (node (node (lf 95117487743115) (lf 3359055) (lf 130857453863016) (lf 95117487743115)) (node (lf 4228243495) (lf 5829873772398985314328) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 9298140911126400680014) (lf 5436448841) (lf 5436448841)) (node (lf 13503584177088541573166) (lf 9002758780282980319240) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 7674638256168252833928) (lf 3342715) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1368215) (lf 9150296715071022415900) (lf 1368215) (lf 1368215)) (node (lf 135804116164807) (lf 1157559254048997388) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 115458116829196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51129237069837) (lf 878297595452440606) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 6862999530218191224862) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 747686059164614682) (lf 6241755165) (lf 6241755165)) (node (lf 140204310257855) (lf 945847186716147732) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1368103) (lf 5829855753602429288464) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 9371756733043346669614) (lf 44535120453701) (lf 44535120453701)) (node (lf 15705342146) (lf 14093533217) (lf 15705342146) (lf 15705342146)) (node (lf 3391773) (lf 11006410788) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1122313) (lf 3326247) (lf 9224416962136467374116) (lf 1122313)) (node (lf 128104447402149) (lf 8043483056850111528976) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 9372080992216517935150) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 1044950569250865185) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7527046286980976582788) (lf 3490145) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1450033) (lf 7600770210677578252312) (lf 1450033) (lf 1450033)) (node (lf 1522266157712302146) (lf 88520082333708) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16175194345) (lf 8559928838321111941132) (lf 16175194345) (lf 16175194345))) (node (node (lf 13745439023113) (lf 878297594512916496) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 8043591149838238384156) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 1125977980355747854) (lf 8120901657) (lf 8120901657)) (node (lf 13946306041455445884986) (lf 84671925010446) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 52231030431771) (lf 963877534318641198) (lf 52231030431771) (lf 52231030431771)) (node (lf 499745) (lf 9371873817837565493278) (lf 499745) (lf 499745)) (node (lf 8523603999) (lf 1157533966891794468) (lf 8523603999) (lf 8523603999)) (node (lf 3260675) (lf 84672461881366) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261177481) (lf 3350935) (lf 8781596026274342125606) (lf 110512261177481)) (node (lf 8560118009301034123400) (lf 6420241635954756255760) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120960239378572) (lf 9298122885732774887482) (lf 120960239378572) (lf 120960239378572)) (node (lf 16175161549) (lf 8781280757807751200776) (lf 16175161549) (lf 16175161549))) (node (node (lf 96217938927759) (lf 3342703) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686289) (lf 9371729699350954491928) (lf 11879686289) (lf 11879686289)) (node (lf 64327135043605) (lf 88519813398536) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 7748308127873434304524) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 17044376608779) (lf 878297595049787416) (lf 17044376608779) (lf 17044376608779)) (node (lf 16845889723) (lf 8043708243428550230044) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195859) (lf 1056788) (lf 67626341195859) (lf 67626341195859)) (node (lf 2072701) (lf 9224263827654508593166) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1135017070347386952) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 7896017203845363302440) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 17248337958) (lf 761937) (lf 761937)) (node (lf 3293453) (lf 1125982378402545686) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10403045515) (lf 3260743) (lf 115462009143366) (lf 10403045515)) (node (lf 3020201997) (lf 9150485859658302554128) (lf 3020201997) (lf 3020201997)) (node (lf 131406606491791) (lf 9150548940839411433544) (lf 131406606491791) (lf 131406606491791)) (node (lf 1135039063197843628) (lf 7748308125674411048968) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 79724190736521) (lf 3309943) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443154597) (lf 6198817663272125448220) (lf 16443154597) (lf 16443154597)) (node (lf 65426781003847) (lf 725157614727577612) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 9076545758776975998988) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120409073901723) (lf 878296495806578716) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 7527046288075924013086) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967399051418) (lf 88520752922646) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 69827243729007) (lf 1098960780235292692) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 125905692598437) (lf 1135023667417153620) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463857246274) (lf 7600842279266732589100) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1810593) (lf 141303619682372) (lf 1810593) (lf 1810593)) (node (lf 3277079) (lf 10335322138) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112711552835723) (lf 3490127) (lf 134156391448686) (lf 112711552835723)) (node (lf 7449468943) (lf 6641530511643681980440) (lf 7449468943) (lf 7449468943)) (node (lf 5436416017) (lf 9372081009808703979598) (lf 5436416017) (lf 5436416017)) (node (lf 132507192090799) (lf 108860778528776) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577454247) (lf 6641584557038233780252) (lf 16577454247) (lf 16577454247)) (node (lf 9076798002144061571270) (lf 725162012908371982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238713) (lf 135249326424076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736230924) (lf 918841536971112478) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 7527109338470707314718) (lf 1564859) (lf 1564859)) (node (lf 16980353243) (lf 10335035418) (lf 16980353243) (lf 16980353243)) (node (lf 9445881518900173848766) (lf 557076) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 19730382887) (lf 7379382255796850196496) (lf 19730382887) (lf 19730382887)) (node (lf 57730333745223) (lf 7600959373956556062766) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007269) (lf 15570575464) (lf 2007269) (lf 2007269)) (node (lf 3359007) (lf 1098968476817063972) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 40134926082057) (lf 3522857) (lf 1071947978161815590) (lf 40134926082057)) (node (lf 128104447402121) (lf 6346391609265000529936) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044949476249747592) (lf 9372026952319524274228) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117024664621449384) (lf 1126015363751493665) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 43432789811215) (lf 3195235) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703087) (lf 8855148807692109463576) (lf 7583703087) (lf 7583703087)) (node (lf 117661972979906) (lf 141303619682337) (lf 117661972979906) (lf 117661972979906)) (node (lf 16175145137) (lf 693631310173995020) (lf 16175145137) (lf 16175145137))) (node (node (lf 84628054252200188107210772) (lf 918841536031588368) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124059) (lf 7822257242551085383708) (lf 4094124059) (lf 4094124059)) (node (lf 14564384921) (lf 88521021014036) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163867) (lf 7748380186566983991310) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 86441664369572614550798350) (lf 918841538447507508) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 401441) (lf 9150566932148176764958) (lf 401441) (lf 401441)) (node (lf 14967070879) (lf 1044925284308811812) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 9224110709665224228886) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294115631236) (lf 3473729) (lf 1071965570347876420) (lf 900812294115631236)) (node (lf 7181033517) (lf 7379481334988652527632) (lf 7181033517) (lf 7181033517)) (node (lf 52232104501263) (lf 9298140900131284402234) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980517093) (lf 639585918440816648) (lf 16980517093) (lf 16980517093))) (node (node (lf 113810124955787) (lf 3457393) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686353) (lf 7822257240352062128152) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206611) (lf 9127075848) (lf 134705007206611) (lf 134705007206611)) (node (lf 134705544077493) (lf 9076473701182937939980) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 32437673615371) (lf 900827138058944536) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548349) (lf 9150566931048665137180) (lf 1548349) (lf 1548349)) (node (lf 12765696389844770185298) (lf 141301337702420) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 114852675792889672658288700) (lf 134149948997646) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 963882483530252364) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 7600959370658021179432) (lf 2105505) (lf 2105505)) (node (lf 729121) (lf 1125991174495322145) (lf 729121) (lf 729121)) (node (lf 3375377) (lf 130851950936086) (lf 3375377) (lf 3375377)))) (node (node (node (lf 24740957921293) (lf 3424585) (lf 135253218738246) (lf 24740957921293)) (node (lf 11879686285) (lf 9371864802941729341456) (lf 11879686285) (lf 11879686285)) (node (lf 1071978771065200782) (lf 9372081006510169096264) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 69826572574827) (lf 90169080578056) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114908697059465) (lf 3449251) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515687) (lf 6862900449926877265948) (lf 1515687) (lf 1515687)) (node (lf 119311441748167) (lf 76970377617420) (lf 119311441748167) (lf 119311441748167)) (node (lf 139654621749462) (lf 945832893065232396) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 981886983952629915) (lf 900827138327379996) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 6862972508620426952734) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 10805755926) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186097745982) (lf 11006148628) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517413499013) (lf 1080981571400237142) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468220762355195970) (lf 8043618180232095678508) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2105553) (lf 13288128545) (lf 2105553) (lf 2105553)) (node (lf 3408153) (lf 130852219371546) (lf 3408153) (lf 3408153)))) (node (node (node (lf 95118293082253) (lf 3277139) (lf 137455329034356) (lf 95118293082253)) (node (lf 131403519221927) (lf 7895909108658213191704) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948559) (lf 9371927891819419615318) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485263) (lf 134149546344456) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 6862963500321660567580) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 78069889245198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 9003083041655174840332) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121508719730829) (lf 1144021518340046878) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564847) (lf 8043618172535514284062) (lf 1564847) (lf 1564847)) (node (lf 14832803997) (lf 1157540563290570778) (lf 14832803997) (lf 14832803997)) (node (lf 1056889) (lf 14093533204) (lf 1056889) (lf 1056889))) (node (node (lf 22542605918217) (lf 8855121781696298680336) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 9371864819434403758126) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 15973228654) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 8560181053094384680996) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1597573) (lf 3309861) (lf 134151425392676) (lf 1597573)) (node (lf 57727112224777) (lf 6346382602065745772560) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 9371873826633658515502) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361844068098088) (lf 17248977012) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 112711552835717) (lf 3359067) (lf 112711552835717) (lf 112711552835717)) (node (lf 131404458745999) (lf 6198817661073102192664) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948553) (lf 9298276025712291807322) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788145326) (lf 9224416946743304585224) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1252047977422454807) (lf 3506559) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1515701) (lf 9371720694350722990108) (lf 1515701) (lf 1515701)) (node (lf 8120901719) (lf 17248141326) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 891790796242714638) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 990895282853224588) (lf 954870334661230632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325151) (lf 7600959365160463040542) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 1157562553523453978) (lf 6376087631) (lf 6376087631)) (node (lf 2105585) (lf 16778215444) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92918464454789) (lf 3326251) (lf 9076689888258703278118) (lf 92918464454789)) (node (lf 128104447385737) (lf 7526983229984559317008) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 8043699252721969889338) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255299691) (lf 1157559260625666158) (lf 8255299691) (lf 8255299691))) (node (node (lf 43433863667727) (lf 3178857) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703081) (lf 7527028270378879615000) (lf 7583703081) (lf 7583703081)) (node (lf 51132995625029) (lf 725157614459142152) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 945832893064839180) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119309428007049) (lf 702645109250031640) (lf 119309428007049) (lf 119309428007049)) (node (lf 67624193450011) (lf 9371783744745506291740) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564270233) (lf 91268122460180) (lf 14564270233) (lf 14564270233)) (node (lf 138004481663163) (lf 1071934784022282254) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 122606218076303) (lf 954870335869190202) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564833) (lf 7895981175048344272936) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 1157559255659610148) (lf 14966972575) (lf 14966972575)) (node (lf 3547567) (lf 9076545764274534137878) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1812045835) (lf 3195205) (lf 16509747268) (lf 1812045835)) (node (lf 7181131787) (lf 9371756716550672252944) (lf 7181131787) (lf 7181131787)) (node (lf 100949364644900102929432590) (lf 9372062984415078187066) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980418765) (lf 8781289765007005958152) (lf 16980418765) (lf 16980418765))) (node (node (lf 927837191354310794) (lf 3277173) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 33538661720085) (lf 8043681219631762702360) (lf 33538661720085) (lf 33538661720085)) (node (lf 134155184283858) (lf 1157552656710696968) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135041811574325428) (lf 747674508521160716) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10404369013426366930954) (lf 963877532842246168) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094074925) (lf 9372080982320913285148) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139035) (lf 135250735710228) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245757) (lf 8781695092272004923406) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1351717) (lf 1144026468625399884) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 8855364989270316662824) (lf 680003) (lf 680003)) (node (lf 1827033) (lf 1318980) (lf 1827033) (lf 1827033)) (node (lf 3522833) (lf 8781695096670051434518) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9887797112474236461066) (lf 3457357) (lf 134154512400466) (lf 9887797112474236461066)) (node (lf 846773498580074636) (lf 9372026932528314974224) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465225) (lf 9372026965513663807564) (lf 5436465225) (lf 5436465225)) (node (lf 69826438324303) (lf 7305658325498614562824) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1564839) (lf 7895918118056491204636) (lf 1564839) (lf 1564839)) (node (lf 122609976631495) (lf 1157552656979132428) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 7748524300655548481548) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537051025429) (lf 981891931620196380) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 8043564129339985739806) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 1157559254720086038) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824383) (lf 1125990074983677972) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1026915284316102788) (lf 1144050653250650179) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117661167575234) (lf 9372080991117006307372) (lf 117661167575234) (lf 117661167575234)) (node (lf 1925349) (lf 1044943976006484038) (lf 1925349) (lf 1925349)) (node (lf 3244315) (lf 747687702660694052) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 11074084997) (lf 3227943) (lf 9002956954059747770404) (lf 11074084997)) (node (lf 97318121824421) (lf 7600761199080276983824) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906183) (lf 9150666020136072118318) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789388457) (lf 16778535034) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176731410574) (lf 6862900447727854010392) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 50033618231379) (lf 9372081028500401651824) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323012656) (lf 639588114242846732) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14429708439) (lf 878288798419763216) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 7600842270470639566876) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 1157555955648282638) (lf 5973385241) (lf 5973385241)) (node (lf 69827243630683) (lf 82472901722126) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 52228882915351) (lf 954870334929666092) (lf 52228882915351) (lf 52228882915351)) (node (lf 516129) (lf 8043699237328807100446) (lf 516129) (lf 516129)) (node (lf 8523604055) (lf 90170758561828) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 1099009158747635732) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261111941) (lf 3506479) (lf 134151559610406) (lf 110512261111941)) (node (lf 8560118009301034123428) (lf 9297870661063897497616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249052440094493409292) (lf 9371873833230728282170) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2056427) (lf 6124949611188743929864) (lf 2056427) (lf 2056427))) (node (node (lf 87420906365067) (lf 3342697) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702673) (lf 9371702677753190219800) (lf 11879702673) (lf 11879702673)) (node (lf 64327672045637) (lf 725164211529007112) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675405039931916340) (lf 675616914483101708) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7969822190145161576584) (lf 878294296514854936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845873339) (lf 7822338307344378200092) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978131) (lf 17247535124) (lf 67626206978131) (lf 67626206978131)) (node (lf 9372081034554964132026) (lf 8560181040999756775438) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843104918) (lf 963880284506996808) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548449) (lf 9150368779262130241576) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 891803990382395425) (lf 778321) (lf 778321)) (node (lf 3293449) (lf 1071939182068793366) (lf 3293449) (lf 3293449)))) (node (node (node (lf 221195) (lf 3162439) (lf 1108013059601662020) (lf 221195)) (node (lf 1342130966965354506) (lf 7822320286348798918672) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 131406606491847) (lf 9150512912042392404040) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135039063198040268) (lf 747672307484491784) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 82209907429036952849072140) (lf 3211639) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 8043735262827291246616) (lf 16443187381) (lf 16443187381)) (node (lf 65426915254355) (lf 1107974028146950152) (lf 65426915254355) (lf 65426915254355)) (node (lf 205617131094135) (lf 8560036924712169029644) (lf 205617131094135) (lf 205617131094135))) (node (node (lf 102814874558603) (lf 711654507528044572) (lf 102814874558603) (lf 102814874558603)) (node (lf 8389107757) (lf 8043537107742221467678) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855771) (lf 738672804677034006) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980549821) (lf 82467935666196) (lf 16980549821) (lf 16980549821))) (node (node (lf 160532187676709) (lf 981901280086278228) (lf 160532187676709) (lf 160532187676709)) (node (lf 11953868503918762827842) (lf 9372062974519473537064) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1810649) (lf 141301337702468) (lf 1810649) (lf 1810649)) (node (lf 3326229) (lf 9224470997635414523926) (lf 3326229) (lf 3326229)))) (node (node (node (lf 112709673787531) (lf 3408207) (lf 134155988795496) (lf 112709673787531)) (node (lf 3154436111) (lf 6198808653873847435288) (lf 3154436111) (lf 3154436111)) (node (lf 7583965261) (lf 9371927887421373104206) (lf 7583965261) (lf 7583965261)) (node (lf 13503584176538449985582) (lf 9127362568) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (node (lf 2023591) (lf 9297870667660967264284) (lf 2023591) (lf 2023591)) (node (lf 118211661586583) (lf 88520215658510) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554745) (lf 127552744914956) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127537679366701088780) (lf 878300893987373086) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228243487) (lf 7379508364282998194206) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 1157516374034399258) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106334) (lf 1071947978161569812) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 161631296618535) (lf 6346364587667236257808) (lf 161631296618535) (lf 161631296618535)) (node (lf 48933166964805) (lf 7600896323561772761134) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908965) (lf 14094180434) (lf 1908965) (lf 1908965)) (node (lf 3440925) (lf 945846087204765732) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 22541666230281) (lf 3375401) (lf 9076897052742051069988) (lf 22541666230281)) (node (lf 97318121824393) (lf 9150287701274697891856) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906121) (lf 8043618184630142189620) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 1157552661676752978) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 7822131139562495524888) (lf 3288719405) (lf 3288719405)) (node (lf 1522266157846519874) (lf 10805583892) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16175194321) (lf 9002650696090946486284) (lf 16175194321) (lf 16175194321))) (node (node (lf 48929945346069) (lf 878304191582781456) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622825) (lf 7379535384781250838556) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 1157562552718147598) (lf 14564384981) (lf 14564384981)) (node (lf 13946306040904549089338) (lf 90169483231246) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 52228882882575) (lf 981891932828155950) (lf 52228882882575) (lf 52228882882575)) (node (lf 466993) (lf 8043735266125826129950) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 11007172644) (lf 14967070935) (lf 14967070935)) (node (lf 3293443) (lf 7305649325995941199894) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110512261243017) (lf 3375425) (lf 9002956955159259398182) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 7379472327789397770256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695823) (lf 9371909862027747311674) (lf 1695823) (lf 1695823)) (node (lf 16175161517) (lf 9002641686692668473352) (lf 16175161517) (lf 16175161517))) (node (node (lf 113810124972175) (lf 3375473) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686381) (lf 7379508360984463310872) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632852) (lf 141296371531784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641074869) (lf 8559964867118130970636) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 32437673631771) (lf 878300893584719896) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610971) (lf 8043735265026314502172) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909905947) (lf 2105364) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732084797) (lf 115458251046926) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270367) (lf 1144024264971190339) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 7379535391378320605224) (lf 2105529) (lf 2105529)) (node (lf 761889) (lf 1157552658723962918) (lf 761889) (lf 761889)) (node (lf 3211535) (lf 108861718052886) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155085) (lf 3293511) (lf 127556637229126) (lf 1155085)) (node (lf 11068316686594672459788) (lf 9298059812248247402512) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1071978771065200838) (lf 9372026963314640552008) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1135035764260307116) (lf 84671522357256) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 97316511015053) (lf 3342711) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702591025317) (lf 6346391615862070296604) (lf 134702591025317) (lf 134702591025317)) (node (lf 47834326425623) (lf 88520081440780) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114800375) (lf 9224119711366920847372) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073868939) (lf 878300893853155356) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107357) (lf 7822194193255813709854) (lf 12685107357) (lf 12685107357)) (node (lf 1126020867820241050) (lf 82472029683734) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 69826975227999) (lf 747682203089190932) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 99517145063557) (lf 1144030862041055299) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 8855220876281263800364) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 135250735710276) (lf 1777873) (lf 1777873)) (node (lf 3293463) (lf 108861986488346) (lf 3293463) (lf 3293463)))) (node (node (node (lf 86321394720901) (lf 3162451) (lf 135255903092846) (lf 86321394720901)) (node (lf 61026049777679) (lf 6862891440528599253016) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965201) (lf 9372026969911710318676) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735759) (lf 115457848393736) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1243039678521868309) (lf 3473789) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16577454231) (lf 6862945485923151052828) (lf 16577454231) (lf 16577454231)) (node (lf 8191327264458147414166) (lf 738678859104550926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 137448349712396) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 103914386186381) (lf 954870333990141982) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 7600896314765679738910) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 10805788698) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 130849266237460) (lf 2105473) (lf 2105473))) (node (node (lf 11745435815) (lf 7600743184681767469072) (lf 11745435815) (lf 11745435815)) (node (lf 57729259986953) (lf 8855337970971087274030) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876133) (lf 15570313320) (lf 1876133) (lf 1876133)) (node (lf 3408159) (lf 1107975676206022692) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1188972293469110281) (lf 3162411) (lf 1098969576328691750) (lf 1188972293469110281)) (node (lf 97318121808009) (lf 6420178585559972954128) (lf 97318121808009) (lf 97318121808009)) (node (lf 1044953874296258696) (lf 9372080995515052818484) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080992018976014504) (lf 1157555961688080488) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 43433863553039) (lf 3228003) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288703017) (lf 9150296712871999160344) (lf 3288703017) (lf 3288703017)) (node (lf 119860996235458) (lf 134151224172660) (lf 119860996235458) (lf 119860996235458)) (node (lf 9445818464106941382832) (lf 747674506507747340) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107210760) (lf 954870333050617872) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8254890043) (lf 8043618171436002656284) (lf 8254890043) (lf 8254890043)) (node (lf 14564368585) (lf 141297579147284) (lf 14564368585) (lf 14564368585)) (node (lf 139105067163835) (lf 891790796243107854) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 86441664369572614550765582) (lf 954870335466537012) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 9298140884738121613342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 1157552658589745188) (lf 14967038159) (lf 14967038159)) (node (lf 3416479) (lf 7305658333195195957270) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900812294652502148) (lf 3506497) (lf 14093533252) (lf 900812294652502148)) (node (lf 3959791627) (lf 7527055287578597376016) (lf 3959791627) (lf 3959791627)) (node (lf 61028197523471) (lf 9371927876426256826426) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175112365) (lf 7305550239107557474312) (lf 16175112365) (lf 16175112365))) (node (node (lf 783713206245908618) (lf 3482023) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8855234388183685070992) (lf 8043618169236979400728) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098999269854716114) (lf 10805641224) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982748884) (lf 84671790792716) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 50029859659787) (lf 918817891968114712) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124085) (lf 9298140883638609985564) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 127554154201108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227422780) (lf 135249460641806) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319071) (lf 981896882039767116) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 7822320299542938452008) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056849) (lf 108856349327393) (lf 1056849) (lf 1056849)) (node (lf 3408145) (lf 134150485868566) (lf 3408145) (lf 3408145)))) (node (node (node (lf 42333143965709) (lf 3490121) (lf 137452242026566) (lf 42333143965709)) (node (lf 103915460010125) (lf 8855364976076177129488) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 9371873843126332932172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856929839) (lf 8560027915313891016712) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 114910844559503) (lf 3473785) (lf 114910844559503) (lf 114910844559503)) (node (lf 1515671) (lf 7379409283991684235292) (lf 1515671) (lf 1515671)) (node (lf 135804250415315) (lf 891789696731193356) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 1044912086343778316) (lf 2039929) (lf 2039929))) (node (node (lf 981886983818403978) (lf 927848736091652124) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16980091061) (lf 7379481342685233922078) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 945838390623084566) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711701987074490430) (lf 945846087204503572) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125906229502117) (lf 1144031966183538774) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762757849154) (lf 7527172396562072010796) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1712289) (lf 13288874054) (lf 1712289) (lf 1712289)) (node (lf 3424537) (lf 134150754304026) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112710479126669) (lf 3293523) (lf 137455463252086) (lf 112710479126669)) (node (lf 131403519221903) (lf 8043483061248158040088) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 9372026971011221946454) (lf 14027448465) (lf 14027448465)) (node (lf 140203773255855) (lf 135249057988616) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639541) (lf 7379472334386467536924) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 891790796242821134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302006923448) (lf 9076870017950147264524) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 846764701413228684) (lf 878296496611885096) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564831) (lf 8855274911780210950174) (lf 1564831) (lf 1564831)) (node (lf 16980353229) (lf 1044923634571608090) (lf 16980353229) (lf 16980353229)) (node (lf 1056881) (lf 15570108436) (lf 1056881) (lf 1056881))) (node (node (lf 57727112241189) (lf 9297843639466133225488) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 7822347324439237607470) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 15972966510) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 9224263839749136498724) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p34910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeec1d491810bea193c8a9862f18ca2ccc03e8a5d037a0aa423b80d3215e1f14147845d0f4a2ff462f88c10cca1a3a8c0c7830f0e19541319180a3171e143c08c690f0631ac1db83b10d421a9416d8c188fdb1fb447987dca3131e143c08c690f0631ac8c586a5231230628c5c7830f0e1954131878107760edc8c7823723162f128c7c7830f0e195402b878118ce1ddc2ee85cb07760ea42fd85ef0c9e454c3178c65166601f452e81bd055211dc34988c10f4a1f140678097051e11745fe809f18bd31963c0878318d61ddc2e985cb07620ea40dc856f06a21d0447c87a50fe605cc099833b0aaa30a409d8c64a3171e0c3c386550f0a1e046348c6b18ce1ddc18182a70bfe462c03e8b330ade0d448b687410b7223dc349918d8f4622f28c5c7850f0231a43c38c670bfe0a9c18187770bb20ef41db8a5d08ee1a4c45d87a111b61ba428a8acb82622b2a8c4c783076e1e1c32a82630762461e35082daa30b1c0c3c0878318d6174c2e583b107520cec2aa8c290e1a319232cc7830f0e19543c2878118d231ac3bb85d9077a0edc1d8918501062ccc32c800d0262461c5658c190a2a0c148b686a100220b6a32cc7850f0231a43c38c670bf617f48a78c4a8cab19642f38654a30f1e143c08c6905fe1e0c63586a50eee17641de83b7230a020c599813122da145456551858f0a1e04634878318d61e1c63387770bb2174c1de83b70762460c00781dd03a630645e28131030e1a9417f85ff15962ccc28a916ca3070eec1d88266a3030edc1d882da9b4f1e1c3c2861d006e186a65dc7870f0a388c6d382270c4532de65d8cb707e2331a8bfc7850f0617d4360517d8f0a1e0c2fa86bea2f717bc30d5179801a002a8bbc7a7103945d685e884ea2e70aa423b80d2a2e30aa423b8692a2df0d2c3a0516d86a215bc374874111b245ae47988f0a2d3201c425c88b1095459e0e882daa2cb1e9c3f25163895635128b0c5f50bd9457e0e8822ea2bb17f46fc4d499a921b846a0515b8bce1e1c3c287830bba18740e8912f0cb1361e3868d86a2b30f44422c5e5108a455e472889aa18b17e4862515580aa05828a9c7870f0618b4327487d892e1e56001887d11661e528a8c1a102b5453e2ee85d9001a108a8a6c80b0f5723943d5514b901a07d2428c7830f021ca42a7908c902b205442883dca29313bc1f4514780aa002a8a2c2c9039d450e3c085a50bc1054e1bc815303612c1630a8700869f0d3c1a2834116090d3e57e834f16490fa61e483e8a283120420d513f8752172c0d8513d829e002a89dc1c10305448e2e19123097144de2e191370eb544e62e1875f226f23f44465131838215dc898513583820d5c1ba83bea26712742a951318b321782897c5790869348e6918d21077d20e641c839ea133179484c824c970f2e1c04f809d16bd2e1e5c3809b17e944b60e88236a2570f24005512980a6022a893c7a7113144963d088daa247223c441c8f3110522563d288950b8544862e3845890d3225c43448fd91fe23f23e8c8e70fa11f9e46887e6a23f18bc32b511d8c321c0254fcaa10d4a2a7a88dc62f0ca54466159835b03a2099a097c1c3025e17641df51178bde17b288ac35b05660efa094c1c3025106b60df81aca22718bc2f651119a4a34a41df50eda1da1f42097c1c3025d443e46887b8906723fc419510d8c6217b21f1c3c907c51d7e3bc875ea21723cc3f65109873e22f445f883c90f721ec46888e8a20f17e42f6486d91fe21b287ac80d03e1227644e85e4a18720443eac8b30fa942360f687870f061e042e985cb07760ea484686310e521a04341843704d20a24229855321160f2c2f68de30bee17bc6e58df921860fc487a5105a1e60f6a42bc88b10ad1e7640a84970f3a2202881c04d04de0942880d0cd1015314e3c285d90ba61a8426484b518a543fe3ce8826a1fb1e5c41250fb8f3a205287cc81507be21463ce88588f1f1e3c1e2885107bd1ede47387b6a1ef0f143c387850c3618741f581fb21eb0f6c0f890f390ae222c40950f18f2a000a877c85121db239c43c50eb87aa1e2e422878b0f131e2400150e9878e12a487048098f3a2022873c629214112561e38494903f433440f50e5a17a21da859c0032166073a3e4c8e50f91438e0238165028d21fe445887e914322842f250e18bca1254450c8a121bf22cc43e50dd84e20932406c5e5101a239c44e50db84ee07d2846c62f0f061e04846872aa1b307fc0f950d781e6351286ac5d90ba61322869c16501f543463c7880d03e5433e45085e4a19b23943ff479191a21e42865c0d52193014406150c78bfe37e2862c7850f060b54360508d8636423470050c39b3207fc6fc508d84e24254314908d1af14306410878f101a07ba85fc791000542f64728844a1771e143c084ed0db942e60fa90a7a14e20323ccc5e511461e5e3cc8797000542de0e690b5800642ce3ff88e50f1142c60b28068a15f00342f590ad80a2002a855c3df21532144853c78f0f1b1e3400150a5913a428e4738850a143179484c82509047234441147938f26227e44f85e4a13f1b7417884f6a13b13bc250509b8bca4266411909791a2227a84ac1f521272084848c8e71019423e02782710c520942846c04f04e20942845c3c51bc542261388e1e89230f1c248508788e60a9c3008690a10b17742ec83e10831) (ReplayFast.packedGroup 6 0x46540ef44c3806200cc5e140cd911e1fdc3c187810f0e323c2b781b900de1ddc2ee83bd0776042c5d185910b86066404b80cd01d2299a037c7830f021e1c6478785191a015c2618ad103761454182806f183a1cb48cd85d3077a0ec40c187810f0e2f944f28c9c8e5b1e1c3c084c315a2467c5d1806f183a2f944f285d3077a0ec4005805100a646740778d1f031633c2037cbe50f021e1c8cf8ba300de1e1464684c315a20c1428a80570f06323c4f285d90ba6172c1de83b123420bbc6b390c5001601440298bcd03062d0c2b78351230a03c463b8d6f01fa03fc63f84f909320b04642872d188604e46c34d6f8f021e1c1d885d3077a2f944f2806f0016014c0c18b43233e2e8c17682c11a9a04dc6214d6797ca1e043c389e5234a002c3c08787233e2e8c2e983bd076201440298d110306360c0c58b431ade359a8d2c7810f0e1e0c6478785191a17642e986a3099231da8d1cd810dc236126a4cd491a892f363c387810bba0ef41dd83b7002a08dc0758bcd002e299a8d0c06f076e0ec439b82db0d4217ec5f287810f0a1e1c64684c315a20c1428a8783191e27943bb85d3077a0ec40058053030645b45a151858376461264ec0530015319e1cf811f10761f7e46e87de97cb1e043c28787191a130c568801118ce1a8418285150eee0eec00683b7193a08dc2fd86e911b61e8441d85f117ca2ff2633c7830f021e1c6478785191a17642e983b70762319a8cfcd170f021e1c4f2800b0022130c5688783191e1e1464685d90ba60edc1d88c67233e431435087810f0a1e1c64684c315a20c1428a877707760edc0068c9d046e17ec37488db0f4220ec5f2c06f0f021e143c38c8d09862b4418281bb0f06323c3bb82c103ee310c608834506d20e7c14d829714ce01e45f24c9d801a130c3c38785193a453c2f8861ca33f431468b84c30f0e1e044f287850f060eec1db86c10be2002c006914f046e32728cdcb430ade03bc8b787ed0239456e41d839ea27f020c04286549a2f0ef4028915a80df1e1c3c089e52336002c3c387830f020ef41dd83a900a2014c68b8289227e30445d1809b14ce01bc0368654a33b060c5a1519b8f021e1c2618ad10f06323c3c28c8d0bb2174c1dd83b707620044006822d193a453c30e85f118cf132416d8c7718ce307268bc7830f021e1c64785d30b960ec41d4805100a633ec846833b0aaa345c621870d190936ee2298db98c5a1a025e2c62d0d051fd60dd812101a61ea63ef88dd0f811e962f9861a898746648cb80fd00ae1e1c3c089e50ba6172c1de83bb0752002c0288053178a44fc5a18ba30986043463f85910f4a04e409b8c8518861554846872705da0a2467d8c110d0609d46dc47a58f061e043c38c8f06a215bc0dc877707620ea40b987eb0fe61ea43d287f511f2066c39e836b0e060cec6214d6f8f021e1c1de913f1746174c2e58d83027232142aa908d05da36ea261c7810f0e0ef489f8ba30f06323c4f28785191a17642e985cb0d421a8c3528c77183a130c8cd84a105da0b042aa8c43211a04dc6b7519b8f021e1c1de913f1746126464281391af146662ec83bd076e00340984bc58ba60ef41d88bc4a32f0ef41db85d9025946562ee91938ba610d2844c8970fc536de8448db69c4f1804713516f86a205d2857c6a522dd387e17f86e8996f387c65b8dc307ee37425e1c7870f022f0c2fe90ae97871e1c3c08bc318ad46468c4888ca31f170c8c5c7df11ba22423d1c7a30f85462647f87f4a30b04843f68174919f239c4675183842638a28c0c5f90d81456e029913ea1af01b40054e1f996e100470f50af8c062f32714c5f903d12f0e2ff8bc29c4f006c6634e258f061e043c28c910f0e323c2ee85d9084631742fe8019198d387e1f98de8993b1e1c3c286230f0232345688bcd18ae180c00e8cc698d31e1c3c285dd0bb2106c30d4c678d4a435a632c6a506960b2c3748831906223cc46c4c63a2d2073262fc7870f0a087430e4c4b8f4e1f1a614c18b1a15306685285e497fb1e143c186c0978b014c0c14acb8bba0ef41dd803501d9297646f86e88e6f17cc3c38785042a187232cc84507a90c9644d85e484e7141c37441df8f0e1e0c1dd83b10caa0c940ef90c504cd077e19287830f0e19541dd83b11832099c3c0878518d21e0c63586a318c6196419287870caa319c3bb83bb0752071c0e881df178a193c8a98303054e17fc317915b1936387c71287371596005410688190f4220ec45d839f0d2609cc234847717fa317c52e80b9051d2b2e19286590f0e1e0c32a81df0c9e456c3c2878118d2319c0e88bc50bfe17742ec83bd07760edc0768cc714ba005c5654c198cb20c943c187870caa1e043c28c6918ce2ccc0e881df178a17fc30e8e228cb30c9432c87830f0e1e044e3878518d231ac2ee83bd077630648bf86a519da2ccc2fb864f22a607a43178e29230a30a410980ed199a297406591471a2130a6713878107760ea41458dbb04e22ff2599c7830f0e460c32a43258cb21e0c3c386550f02271c3c28c6918d6319c3bb85d3077a0ec402b8263231200548c5918f18ca30641a582ff22fe388c64e85fd0bfe312c5e2803514ba0aa423b80d30f7e1f0c3cf87a311e220f43a0873b073e15bc1928b33030644f46144c6580ae1e0c3c3865504c6462400a918b0f02319c3bb85dd0b96)) (q (ReplayFast.packedGroup 6 0xc1462e8511002a12cc07e81bb023e1f8c44b806f08e61f944218861080e226446085dd0b96342c25785c3087a31d422f865b0d1912be03787830f02317423980150f0a324428880fd03760c1408f87e51086218420487770fc6225c47086e9005e17642e984af18fd12ce3c1878118ba005401783bd0b960ea40d98ba5232e2b4c46d8e231a1612cc6b248db8f021e0c8cb8ad318ba00543c387850c46089c64087830f0200bc2ec85d3076e0ec416d8c1f11b635140798c7e99031e043c1919715a6172c1d483bd03662e9462e8015005e32ec6a984b319f1236e3c187810b960ea41de81b3174a0b2468d8cf10967065c0db87830f021e14648851100de17f4239802f0eee17642e985cb060a03fc64084fd0d921b9c46d88e111ba225c44887e30b8604842598c7f899231e262bc45f05221e0c3c08c7500de305433287830f0231d43c38c150d0e027c6874c2991822b2e44b87c490770aa423b80ce84e706cc0cb8ba4805f00bc2fd85f50d421e0c3c0878519221e1c3bb8273185220ec56983050a2a1ba446d88dd1176315c565861c98af17ec03787830f021ddc8b88a6a907700bc41d85f51b4d312644b88c122e130a6017883b0bea1e0c3c08c291b4e2b4a614c0571076005401785fb0d421e0c3c08785192201bc3bb81bb060a145437488db11ba1f04614917314d530a63c2883b005e09cc2fa8787006a18725fec4fd19012f963c0878315a627a41de85d90ba60ec464e8183168e03c463c84c109de002c68b811090772f943c187810f0a324435083bd076e17640988ad3060a00bc2fd87770a2a1ba446d88dd107606ec2fa806f07760334583801117fa08b416081f71892305414e8369073e0d0c1a08b4701062f9a5f2c2730f061e043c28c910d420ef41db85d902622b4c182802f0bf61ddc28a86e911b6237444881bb0bea27a403785d307622f940668c2907c231d423486bf09821264645800b0b0e014c2e181830ac62d1a614cbe5019a1e043c185d90bea27a43c285dd0ba6172c1f486bf0bda130400584a100a601442aa863108b92f9613985d90bba106a139c785005e17d43c3861a805f1e0c3c08785192227a403783bd0bb2174c1db83b1005e060c0c3805304e604c45698be518ba17f4663801914d601dc0054be58f061e041de83b10ba600bc0c3818300a627a48a7800a84e70ec42e983bd005e061c0c180530f061e044f49178805f1e043c18c1d183e1e1464889e900de0ef42ee85d907760edc017813108462b4c62e8e250bfa29ac66380cd01d600740288bd1046e075c005402f8f021e0c5a381b90d421e1464889e900de1ddc1db83a9002a09cc182851517ca17f42ff8c5d17a200bc01a80cd14d6015c154847701a61ef43e287c311fe225c45f882b11c21f84372811f0d9203f40058d17174a03fc640908505f607dc63a81ed182a02741b7866504f12f963c187810f0a32441398515060a00545a381b90d4227a43bb86e911c2225c3f1811f019a003400587830f02345c0298051174a30a46c04273802a1e0c3c08b4703721a843c28c9100de1ddc1de85dd0bb20edc569812d18ae10640198037019a29ac5e88057055211dc2ff830301a62f943e284ef112e3204470827298af1e043c18c5698ef457462e4be58f061e042ec85d309822f9463c4c5798ba01bc3c187810f0a45746484c4386060c145e8803715a530762fa82c517f92f966a08dd10956385a5e6c5f10bd92e8e03787830f0217742ec83bb076e08dc2108bd11c4e31725a1c56f22de2ccc3a04b4189de0442599c8f90fe7225c3f94b2787864562583c7870f0a1872568c3c9147718bc8b0479f8f3e2d04593814115e11e7e3cf8b85027230fa4f2c5d30bba10d459948f1879242723fec7830f02174c2e585550c5e1caa3d3c7a70ff923662fa86508f434424349479f827604dc5d0472f8652093a066c0cd0f3d05c60b88a1900c628ea0b8c05f00c22c1a066c5dd225e45f2037c7870f02174c1de83b100de03340c38b42825f18bc39740cd80de1e043c385dd077a0eec1db83b10752033407e817101da04bc5338ad10f42077c02f8ca5022a33623d0c5dd00de464a0b8c06f0bba174c0b8843503bd05c6037842502e21e7e8628b3282e31e043c3801513ca033407e87830f021e1c64783510ade1e1464687770bb2174c2e583bd076e0ea4351850d02e204cc0d78ba3027232142aa85530e06123439e88f50f42221425b80f10f3d05c63c087850f0e32343c18c8f019a03f41a8856f0bb20ef41db879f0a1a06e418280f102421fb40b8479f825a2b42261c499098103363c187810f0e323c1a8856f0f0a32343bb83b7076203343cf88f1098642bc3a091871839130e3c08787019a1e7c46c84c318ed279686a8c7691b31e043c388f10f06323c1a8856f0f0a32343bb86a30e81130e2ec85d3218a1322066c7810f0e06e40378785191a1ddc2ee85d90ba60ef41dd87dd11b203345688515060a047c08e801501e203b463b8a670032315c21184c309911cb63bb83bb076e0ec416d823709871a842fd86e8819b17641de83b7025a01bc3c087850f0e32342ee83bd0776043463f85070e5a299c07684c3006200cc3118ce71a820594066472d8f021e1c0868c7f111e1e043c28787191a141c3c18c8f0ade06e4037877702162e8c2c885c308e2) (q (ReplayFast.packedGroup 6 0x193a52fc6690cca01ba52dc66314bd28fe51f8a5b014e289a5b3c09d013e2d9a5b1c7870f022e545c9866316c52f962f290a507b529365fa8c510cc631323dccb8714991e460c580ad00061e443dc4bd18ba6176426483b707620b6c3c28d371bf2382c6e58d991c0e0b2425a86e118352e8e0dc80f1060204825a3c019054201743fa46b98d7217b2569c77f054e180434941878bb6173c1ae818694d70ad4074466d8b361dd220fc66d0bfe1b3a20ec41d0bae107a533c4810ae61782348c77f0d21297624480e8917b1aec2bd8750903b1e0c18986b50df920560e081868fcb0efc16682668fc70d4439f47c7821a0c2c25747c58c5a1a223e1c3cd08da10ba3d2c5c32322067a346c68d14860a74533468d85520a6c608451183720d3402e81748a1b1dec2b386a90e8112ce18285150b86462c08e44af8a3a04b20c1c0db043e00f2017c4af0f021e0c259802f00a2060a259c00d00221432257c5d30bba10d403787810f0631ac23784af0f0a32443c383bb07620ea432a82670bee454c2598a6b0a2200d4113821318ba0a2c2fe8db7182914463c187810f0a3244037878717a2187486344b3895e005401780970f061e043c28c9100de1ddc1de85d3076206f415480d10f8a1f0c44b88bf11821f848b885fd0bfe31745e8803722322b4c60f83050a2a04840778187168d12be3c187810f0a324403785dd0bb212bc2118c76895f1e043c1919507761e1c1d883a90caa17bc13391530e6e0a2c60a8db504e238020c1c9e90015020640a81f2805f00bc0408d1103061a32040c183010212cc25784130a1b00bc3c18781077a17642e983b707620b6c098868d0992307c569850d1a8912be2598183005e1e0c3c08785192201bc2ec85d307760edc1d882db0a22307c2ff8bd1046e08bc01b84af09922b4c286c0f318f112ce259850c8a2300bc7118d9f0f061e041db83b114b9143603787830f02317423987851922144404083d70bfa101c42f889711c2060c0178777076e0ec416d868d1c3e307a259c7830f0231741de85dd077600540758a6b019612ca258cd111a161b8468942738f0e1e143d24183838e020401787830f021e14648806f0f0e0ef42ee83bb030629ac075827318ba17f465d87a50fc509ce01787830f021e14648806f082600d43f18bd10bfe388a0c1c081005e1e0c3c08785192201bc1de85d90ba60ec40c1800f04e6061c5a384b1082613243f18c791c46351467680f50bfe017460f8bd103a22f9a258c7830f02060c00a806f08ee02041eb878519221ddc62e85fd0a22101c624885e84e700540378477055206f404083d70f061e043c28c9100ae034c3e387c3108622fc44c88610fc209cc62e85fd0a22101a139c015010200bc3c187810f0a32440378777077a17642e985cb0752104c2648c790a1a1f943f18d111c4637542ff84b117a2170c01b8ad317ca0c14139811e8fc71e0c3c08785192200bc2ec85d3099231e43f284ad0fc6373c6e886e1217637623f2cd451a5e352425490bb1a79060e01787830f0227a41de85d90ba6172c1db813115a61f9400881831956351400b8bd1103a1cdc69484c91a5e31e42548d3d0016127c029908d0aa9207601787830f021e1464883bb076e3524177823483071e0c3c083bd076e17640988ad3005e174c0c1881c89671e043c183bd076e17640988ad3005e1e14648806f003212cc66687e319551f963c08783077a0edc2ec813115a600bc2e983b1030e1f9440ec81d168d02063c087830bba0eec1de808101d629ac3c387850bb2106c45e8c5d0f4a32da45ecba30bde31a23f2ccd91956032c67844b38a2a11dc15481bd0bfa006406984090f8e210c43041838f061e044f483bd0ba60ec40c140818f061e043c28c9100de17742ec80810bf617f420c8c5c830732740c144af805e1e0c3c0878519220bbc6a440818f061e043c28c91095e310c25784b30fca02043c0878318ae22f445f88df0f0a32443bb8bfd17a200dc1138ad30a2a1a343744c5780de1ddc3494bfd83f62e963c387850bde187246dc0f10ad24612040c015005e1e0c3c08785192201bc1de85dd0bb2174c1dd85b90b6a11dc2378a6b18d603a401a8033010201fc02b8bd115a62f9c5a38303069a461440ec0f118fd1f9625784b300de1e0c3c087770bba172c6858de90fca2074348846908b231d240ec4af005e388c25980150f061e043c28c91076e0ec445e88c3117e210c40e88db15a600dc5e88303041a071c52ecd4105b60b2460f48db8fc2237c64d8de90f061e043c28c910eee17642e583050a2a1b9c08f86c909b603f45fe44b380de1e0c3c082a705522f4401a8a6a895f005401787830f021e14648806f0eee31742398511095e2b4c2598e231a1637a46a087e30812217c44b88c10fca1a4484382a917a200c453547e58f061e042ee85cb0cb610fc22f8c748fc700bc3c187810bb2174c25a8c7e89671e043c184af15a61e146488c5d0a2201bc239802f0f0e1ddc1db83b10c460874113803105b629ac60f82a905fe12cc32d8691117a22fc3468a5c896717742e583bb0752315a257c4b301fa1e0c3c087851922317428880150f0e1ddc0dd8305023e1f8c44b88e10dd212bc31182270d1b00bc3c187810f0a32442ec85d3076e0ec416d84c9183e1a9c63c44af8f061e043c28c910eee) (ReplayFast.packedGroup 6 0x80c0f9509d8a8615242f0509ba19a37a284bc78b07a142360bb8158a10f215c1ee508584fa3e5e10c81f89ec7056c0e081790bc13d6e25684929c4f1bf430e4e25855e0a2a70fc305108137a60fe81ca9bb309bc0fa4dd590e6223a6e7cc1907b936de30f861b062e369e28d86fc9b3f09bc1264d8787e20f726c0c0d5007935be1fb83dc9acf07ec0f34d538426078a6a2c6e10d5d35065d185e498df31bc10982d903f20df41df4d2f87ba34a687784929a3f045468dc1051a2f1f548784d13834202fa688c32f0585342e1988d0a8e8f18c439987310ece1d1c1df4d0f890a03aa685c337077d33e62c18363102933c613e8ced841e07e2673c27d03f133661bf81b2999b0fcc1ee4cc789aa13647cb4cbb895212b47ad4cb79fea12ac7b14cab840e072a652c1fb0395326e265843707d1324685f8789104643341278c8f839e323618d8a40991721fc4034c85850a07e2641c7450e6132063458684968712ac5a14c7f8396093463ec1fb04d207e263dc6e1113a31e646786d098ef18c41e4910698eb12a42494907912a241a639c2d5175931961e38002960b0f245824bad86720b0a5d1c87f09252d1e3c690a307b92d0e24990e507a92c160088c9c95a70ce44724a6b8ea61b32520c2c5058523fe1e3879891e71a3c473d18d111d239636984970ea614b4399479d878e1e7243dc3c710f51f961ad87e491bb11d45a348db8cd22902259c1bb096523460dc8b42918f1dec63248c58ef645b245fc65b175922ce28788da9153143c5d147c38aca1f0a3f1c77b0fc5229e3be90ae912f1e14582488b861e445243ac78522390f561e183d48dd31df437446e78efa1b9a0b9c1b902e505be0dc816e82eb06e40ba475b8ef21d6a3aec7790eb91d663bc8758879f0f0c1e743d387860f4a1e8c3c307a11b963be86e48e771dec39d43dd878a0f72069c1bd01a5033e0de80ce8d271dfc34941218376048208ec1bb0239046e0dd811a823f06ec08f473d8ef61cf23a0c77b0e811ce63bd87388e7f1dec39f468f8efe1a3a42fc89710e920d644b885e8ff7225c3fd4003906a000a3ecc8350fb11f3e41a87ce8f6320d43d847e991161fa23ebc88b0fad1f3644587cc8f6b222c3da47af91161eba439c8bf10e5219e45f8866905b22fc4164829917e20a2442c8dd1109217646e885c911323cc444486391e6218a443c8ff110d228e45988c68f9722cc3e547b391a21eca44cc8e711511eb647387ac91272394462489191ca229a2f2c8a30bc9170e44c85c2911f224c2e1488d9122170a41fc88f0b8520f644685c2873f20fc1cf479b907a0e7a001c79b0005124e1e38492892f0f1c24b4199836e06620cdc1b7033506760db819c81a306f406843df878a0f7a0cfc1b7033d11ce2398ad28cdb1e0433648bd8f0622f252ec1c514d514360e28a5c895f070c257434b869614320c1c00f030520ee0de883a98e31dfc8b84c6f801e460a636c51f2281054e0df815298d7120489740ed838a03b2073c1c501cd03ae0e280ea81d307140744181838206020bfc1c102fd06160e08184836706fc0d941af837e06ba34fc7870d3d12761e5849c89370f2c24d4c698efe421a1f3c3c907cd0f961e483e4893f0f2c24f44a187961282098c1c3026104ae0e1812a825b070c09647018f0a1c023bac7810ee91bfe3c286fe8dfb1e1437e46fb8f0a1bea37cc7850df106c60df81b08ee71e043b947718f021dc23b7c7810edd1d463c187508f8f070c3e3481991ba206262fc7350e6121061cf85c3224e210244dc5e51792226a41bc837073d210e1cf8843108131760d080c098af114c1f44c1580a2035404748b183424552230c0551829116e2f2909711610a4e23085c908b50a3614683a50525296e04d8a5a98a3317c634466f8c4e19ba040c3c5010120ae47f882a989f1e143c085d90b96427a5d6cbad1a0d31361e28c188e2f189c3aa871697e7189c7004bd797ae2fd43c1878117e531260068c9c87b742a41ed4c2d899630425cac4db07bd29865ca809b14c11e46025879097f31b843684baf8f0e2ebc5fc86030bfe31325fcc7870f0a31c43008c4e977b1b0426448d39166234a475c8b311d5290e521809d16d52eae3c28baa975f1e1c3c28bbc975b2fe47004bab975a30b45d785fd17552fe621f8de297172e2c5fc809b14a9310e1e283da877b04441de80be8fff073c2f291570ffd30de16286c0986b37c429d8d7898671e1c3c1806f19061c2461c485397fa214a608c3c5182129363c38781149930be1e2910503e91e4e3c187810f262fd461b870718692ff646888b0979323943ff81ca91d3424442347938f061e045fe8c328e2f1c5c3c988e8877b46641de85dd07762f225d6c7870f0a2eb2601cc731806198c6384bcf89ae30aa5e1c7850f0201bc5e18bcf0c02316a43dc71710f6125a616c5ff0c022fe25d6cc0f175a180c5fb48ed89b630aa413c8270e2e20d44764c2b878a42aa450c8a1092d2f2601280ec978f20340f94bbd978e2f242fe8bbc979f1e143c08bc3179d19be3aa866e983f01dc40a4c158342031a608d0f903e92ff663d870918f9229645285e497eb1c4c386802e97e72f5c637870918d92f5e3c18781185630bc3838c2c96d31e040178c0d0e1a2fca520c661148202745b44bd597ae19845ea4be7849e0f0c84d4b9380ea)))) (q (q (ReplayFast.packedGroup 6 0x126403788db1a922d8c52d8ab317fe03cc5f5402f805e384a139c02f117e0f242fb91cc83bf09c40f840858bee17b2017d1c31c02470c5f988bf005e42ec8a5402f9a7a00ba03dc5dd0776077a017c703117e470c2ee83bb07620ea418f833b005e01ec8cd808503bf077c4f2800f01d9077e3c387830e59021638183a907620c7c19d88bf238600bc03d80550bb2174c05f8155093e0b048bf84c880f742ec2ee85cb08ba45242e583a9036617741dd83b705f607e41f28d0700de00d4075406f8f0201bc5218c0680df1e0452f8a60805f1c0c1d483b1063e0cec16085d30b961544017806f117e0f243c387850f061e042ec8777012e0154005827307ce0ef402b914f098217ec36181df00f60214346846f0d2631c42dc8a63148e29a450c80f505fe231a237c8c111722b2c8b5883b14c60d2c52341df80ae00bc03787870f061e0432a81df00f215ac237868d0d2623045658869107610bc6048a62877b1e1c3c185dd0bb2174c21a89e523961952139c8bf0792015400585d30b9615441d88273021e02fc60f815a84e722fc1e48055001617642e583bb076e13e417783bd07c209cc008800d045a2e943fe42738f0e1e0c2ee85d3086a279432a827303a61ff65e18df8877b22fc1e48055001617741dd83e5175e0ef43c9c02901d91dde01788bf23861e042ee85d90b9611745f183e507d21ddc27c82ef149a0ef45f680cd0d4a381a3bbcbe3005e01bc3c0877705da04340878a4d156a2dac6068bed180e06ec28a85930ac2229c2348507a2d620fa1dec3c907760edc029800b229e004400685ef045a2c1a18fc703117e0f248e187870f0617742ec85d30b96458c1de81f905da0c7c2a884f907d211743c980550586002c0af913f0a0d1e4e2e987030b9615442ec84f90f261e0461a8c3f065236146be84d91a990c7e1de82ed117e07e41e491c30f0e1e0c2ee85cb07520b0c283831f0ffa06bc5b48a5f17ae117402880bf00161cb603c807b0ca90c7e0fc85070f0e1e0c8ce913f03f2141c02985cb0752057c0ac831f0365141e3c387830bba174c21a91190ca90c7e2e987030b96155409988bf03f201bc3c287830f020eec1db83b1012e466c0eb89e500ae466400682db046e17d435f85fb09320fa48e780b7029a0c7c2838a6518e230a441d431f805e01bc3c28781188e2d14534831f23a1141e1db83bb046e17ec017806f0f02141c3968391060a2a1450091d18ade05cc638918d0fe11cb61db83bb046e17ec1d882db0d4200bc0378781118a1cb450c88df231a31c28e7c05502b201dc05f43bda2c61c0c45f91c30bba174c2e583b707520bec6da827116d215542a8914909de117402a81a1077a466a8b1c703117e174c2e590bb05de15448b18b68a39b17b43178e12a2c709c46da4c03a24e182a5f1cbe30f0e1e143c08c02a2970bbc7008df11b6a0f1c711c2712295386e13881f49c2f1b3c46990ce9a7b1d547054c0b9c2e12a47114c099812458c70d4c09895212d469e4bff8f0e1e046058c090cc22ffa8e5c1d3001e2e9421151c98cba179284cc1cb19f743444004ce3913a22643054baf8b960ea406180c500aa043c0d748bfa38622fc7004a4d84ea09c467d48bf8f0a1e1c52685ef0c3a07ec30d83eb0bba470c2e5845707760ec46f19099175e099c45f8a5f04ea341c86590c9198603240108c4317df1ec442c48bf8762293484c83bb175e099c6f185ef0bba470c2e58457117e31446da48bf8f0a1e1c30e83bb076e07b487b822d219622fa5d7ca4d213236643c287870bde186c2ee91c30b96115c3c185d90ca217ac3178e13175e09546718c51083636d4865800d04e222fc5f74baf8f0e1e045d750998f0a1e1c2f7861d0c3617742ec82270835304e0248796981f094c13191c719c53016138909898030b040f54bfba31a24125fbc21303f12fbe3c18c050f02301c1d883a90e121c1c5f78c010676055c0054be394be1e1c3c28781181e19846094a4d8bba470c2e584570bb210645ea8a4d17c337e46f183f11b952f662fb864e97ab470c7004baf975e2f545ec4baf94be1e1c3c08be10cc62f8a5d5cbab14be2eba526c7870f02293452f8bf70cc22fea8e3c049049947168ba8c42a2b30fc48ac51c38f0e1e045e251c18cfe1dd28dfc30d0dfd46f615780e9189203aa073c00501d2039c15c803ea267173c2e385230a3a44ca8ddc5710aa946e62a7849ea36f1b8430351b587d6187a847c2c30636425484751b3818e030415780eca363003c0f551af89aa0f7a8d6c5a508ad35961f583e69ac735946b183bea35745ac41c51a989b2124a8d3c7b3217d469626591a1894612728cfc54f0941359e1298d66a33b0f2c64e519b8796451a8cbc35b05560efa8cac7350d59464e35d8730a32312a435846ad8dc21ab27b8c4a91ee1462e1688d10a30f148c096481191a620428c1c4d507b945ce23e83e4a2e308540fc516f861e08d216bc2d71c5145b62968494a2bb004485651578be6089c209861ea25f124c893c3eb223b132c1f3511589961b4a884c2c91d3d0256277914907ce11ec1f384a1081e4272048c095000a0242883c49f093a137484e5105a16a072a87cc7310e560e0433650ef83ee188a86ac55d07a9431e18686fca18b112420583e4a15f0f44855d1690395200e4018823049d42961f883d0a13f) (ReplayFast.packedGroup 6 0x318e6b681651a49316e00782130071316621283d498a701340014acd83fa07c484d880a93f307140df81c3159a27e404e8a9898a31944329835f0afe1d42627cc4708fa1a7c22b8293057a169c05f4c4788fa19ec158869e988b215c4564c4182120f7c61fc7d910b130d63b086dc98670de42ce8155035d309602880d5001a280404683612275308e1868bd50e01307e36c90c6983b146c37f4c158a2e126427c4c0f8c622f32606c35b06aa0b0a43ac31710e9302e2b7916b22161cfc19481729813042c09642a385461a3a5ffc5a117fd301e06280c30b46043c1bf8055035d2ffe1c086db0ee12bfe18c8130946f2bfc02f8063146d2bfe57f806114192fd615e80ec8e0b080c305870503e52fce294812c97db18442f64beb8c7e18dc2f64bb3801a20523f6c7ed02392bd62948700954b2a945d980f115e92f962f981e497c717a430e4be18d2a2f641c2868097b31a543424bd78ae615e424f47b78d2a194a056c7b70fa202b464d810897ab18bc88b402f805e465a04ac02f01292f460178c6e8e8f00bc3a34bcb805e3d8a5e1c02f220d2eee017909c975f00bc6854a67805e299a3f2c02f0fc92eae0179130911700bc4454ba5805e44d22f0c02f0bc10efe01783be824b00340928a6497271e2c1e94a47948e2e7a592c13916492e1642588c896d721fc4644b6998c60f4a5b1c43718852d461e18798968b16541b99136964f0dcc3ae4b0796622e3c09b8c269567153c0ad4a6995ae2d6c09d8b5094cb035401d47f18f461fc2531c20303e12986006919c94bf43fc1274a5ba16a37a2526c05518b9291e61e8137167d28060068c1488b7116c33749e587d60f4a463c4a907a5228685583d29137062413480c690f7203486d47878eaa21ea3c1c4d911411e061e287988bbb42f41ea45d98e0e2e122e9c0190fe9172e25183d2877b1b243ad43b1801e176218fc7550d9903364498324805f1e0c3c0802f1c2618bc39580cd005e384c31783bd0f061e042e985cb06721ca41d88552819b00bc709862f063d00be01783c31b9500be31583bd1bf203341f5802f04d21e1c3c1889f114a208c40485dd0caa094c6078dcb13ca09346cc8401009a072c6618d0703f61e160068d808bbb18ac44f88230bba174c44d83291af210d41de8df9019a014c5f087851b95226e1de8df9019a00bc13485dd0ba6094421a8be11b96010c3c2c3c9080245e4661473783fe07c22ecc21303cd0ef606683eb0f0e1e148bd43bba1fa471a1d4c2c9039903360668df9005e09a43c387850f0617742ec83bb075217bc30e861b03f61cdc628841b0516089c31683bd22a6194421b842504a6226c8578d8b21ee365244dcc511b8643dc6d647379136109446387370bde1e1c3c2861d03f61e0c50086250ca2094c6e590af1b31280644d8425164e372a44dc7850f0e17bc30e88c70e6e07ec3c186550c9e094c3128dcb0786226c6cc40cd819a00bc13483bb07520bbc14588c7077a10dc6f18c2f1b690c7e177831f1401290e21b8c1094030bbc4638c4e936311741f248db83fe072c88081f08e0b43ec457468d89b22fe21dec7870f0236e2139c3cb22c103360668e130c5e17ec1398df107630f2c04285ed0bea2f42139c62f0f061e042e985cb091a1cac39483390aa5092e31685ec819b092c2ec85dd0bf61064463802f077a0f2421187030ba6172c1dd83b10752002c139862d051e014402a80bb13ca0cec2aa818504261c1406642738bb217742fd8419079200bc1de800b008618ac38182690f0e1e042e985cb07760ea4346805100a60a3c2aa868107c2236c2fa84a1186a09cc4128251065235e2139ce071b9609cc6f848db8f0e1e0c5c98650918f00bc3c3878107760ea41458dbb05110ef68a783bc8e0b1e1c3c287830e0a2fd43838c41188a17fc5dd47058f0630cc38285ff17961c245dc47058f0a1e0c64387091875033606687050f0205743cf91a31b051c163c2878119122fd4623468d8f0e1e0c2ee85d3086a2f644f2424b8496372c70586e118a634da125c24b1c0d0f3e346865484971e143c185f50d82092c16087048497092c46385f507ce1e143c186bf093226c41e748c78bea1e143c185d90ba6130435f470597ea1e0c3c08c250e0e308a125c24b21160f3e315802f04d20c9445290bd21fe372c70383cf04a6303c6cc8c1d0ffd0f3e3c387830caa45f421284a3079d092e705908b005e09a43c387850f061e043708c5918b61c143848325114a42f487f824b04a619542378dca917f2fec34748519a520f7a413c3f117c91ff637086cc8eef18a48e3472d90ae310a346c253039516e6413825088df10941e843b780961e5a139c87f109612a403d912707a501ee254849080df21141e9402f917e0f248e185dd0bb2174c2e583bb076e2f54139802f0c5e01bc23785b9045a2e9421185ed0bea12fc03d845d149a2eac5ff8c0b1ba101ee13988bf0f021e0c017862f0e561ca42e985cb08de154c0aa89e500a60f2405f807b193916e63c08783005e18bc39485d30b9611bc2a9827313ca22fc258c3c9189111be037802f0c5e0c7e4288db480df1e043c1802f0c5e1ca4395827313ca2f5445f83c923861e1c2ee85d30b960eec1db83a903f217b42f785f5046e003464e855321760bb4160800b035e014422e8be307ca0fa42588037006a)) (q (ReplayFast.packedGroup 6 0x21e23fcc2690cdd1c9626c87248fef1d8434047ed85aa38a23c3c0410076003c117407b8952439403d47258c4e1e1a35ec3eb03f61882261c1c5037e03020cec19d07130134681419d838a06fc021852d018205bc08c819d08a6015c2ed85df1bde377c8ce800d1b8e106c65f820587e602620cec1c5008606fc05f83a707720a2c0b781c1000237bc6fe8ab302b2383c18d871705de38220cdc1bf03862d020b7c04f1aed04d637586c08233012467040998bb607140df81c10baa070c0028ce10022003404c8a0d13ea289408c80f101de293c52284c90d6e1aec35e86a114aa295c182851506a215bc09a84c302b6294c09c81731ae232bc6b587ef23be449410386e8826b07140df8a25038627d40e08a0d076a0ebc1dc83a70222294407f8d51195a35548ef81fb040e18846b14119838a06fc04c8a25038627d40e08a0d19c200340088005076a0ebc1dc83a71952325c6968d23148205bc2618119149e15a4287819d0e4a04d40cd8d1d0b2a05641c48a58826b071448c81bf144a070c4fa81c1141a06d409a893b176e0c041028349023a1fae3ef915a8e4b1fdc3fc910b0fbe05d41c8811c87131b6c392419d87120e2c3f6817482df07140df8a25038228340ad8a530272347208cc3b519c20ebc1d383b90022348c0068ca9000a02646968a3103fa44440fd81f904d208140e281bf144a070c4fa81191482325c48c81c1141a06d42618a4f0ad205bc85f8bb710460d240e481750fe60e7c1b5824882df07040e28099141a338452084c3149e15a41da83af074e0ee40088d23001a32a40028d2d146207f488881fb03f206fc512813502de1fac8c4804d19de0a1469b8a590b2a0dcc0ce4a31838a06fc51283af076a0ee41d38d23146224ec11681f7017e28f40508cee948307140df8a25038627d40888a5101fe346249dc3c3038a07043c49097219a109458581ca8fe30f0c5c940999a66371c67080111b2e33840068cbf038606fc57c8a91038229e4670893b026a02640028a4102b22dbc1e98847109a1eb43e7802301f20a941a481c91562021c561856d08e205cc3f880ce9483070c0df8af91522070453c8ce1127604d404c80070bb617545208ab7158a0f4c2648847109a1eb43e7802301f207ec10381c91afe2ac42f885ed0c6e187a55bc1c315f207045b78a789483070c0df8a91038229e455d836b068629042518569095605cc6bd87eb093a4624419819d065616543818bff159129061e9884d0f9e290407c493b838606fc54881c114f224ec0068011000a2b1c55b8159157604dc5df4ab7800a00440068ab6977f35ac5df8bb6956f2b1c0e181c114f224ec55b8bbf81ea2e4a55bc1c3156d2ede3c490cd038a070484b81cf084a2c2e1298090958f070c49d8cb51b1e2b1c5858bb71aaa1e243d5802303fa36ac68f84cb07ce370426d82ef1bad2ede0e181c114f206fc08884c3158a2dbe07a8ab785822ada585c1c3037e2a440e08a7902b22aec09b8d70958f070c0df8a91038229e40ad8ac7027235c257ccce1001a00440df81c3161632d408a80171aaa044417684cb196a04546aa85db076a07042ea83b91b5608b40408af91b8203c427784c1177d2d362f886eb0c412c2e0028ce1002200345858017197d2c2e5a683b503820ee48ef8af9045a07dc0e081bf15be071405f8b0b0136329c08a82ed19e92d361da81c5037e07041dc8cb1002e2d3456f8af9045a07dc05f8bb716152d360df8cb1022a354400b83b5038a0ee40778b4d17622dbc11681f7017e2fa45dbc09b19ed2d360df83b503820ee417682c1045a05645db8b4d026e35aa8f0d0bd219a0f4c07981cca3bf03c40778b688987176c2ea84c2997310041f88cb8a3bb0cbc3954e0188fe38028edc4b5220d47661e18796a20f100437083d3220e182a8ebc01104c607aa8eac53b092d474e19683bea3a301540d088b1239f05648e6c5771029472e20983e4a38f00e401f848914b9470e18391a38bee07a28ccc03f0072146424485e0a32f10fc1f88c42a2ff002415c82ad01851ea615484770d2113fe1828515023e1ea406844fb89fe171c27d517d87960f242cf84590bae13d28bdc3c908f611628b9c309055a07dc11a51638b5206ca8a9c3c32075453e29d8494a297147c28b83e6a27f17142e8845c84bf098412d83be84b3096412f83bea26f124c872d0e507a544d61c085a10db61dd2898c35f1179441e42588aca2030fa434286870c622ffa6cacd9522e61a7a87ec3e507d2146421150f78562311c6ca83e4a177135c24950ab8f9e213284ec213001e17cc8b881e90762426e1be908b860e00ba7b1c42307cd384e1c385a90361382e23f80ec9c0f075c0fc4e01855e02e407447258b361c943b84d7d870a35f26fcc5a51be30e043b84a678b2e299a6f1c5811029374642383d29b9715f440a4dc3892a36ee5b58d449b6b003c11181e89b5b10041e84d998a2e13f26cac4870d3d362e00782131b0b079c1ad81e89b070d4c0f54d8188f211726a9c00f1aa51ec63d8884c9afb16948e04d79822a008a6b6c6e1188a182a6a6c3f107a5352661f81049a7b08740fc4d378db619b2692c8d31155299e28c8a669a170c348b087009a0f15cc21a4cc38612322264ec37f021e168c0d94c8985660d541df4c87896a0f4a637c2150c41316e0e281c318b5) (q (ReplayFast.packedGroup 6 0xed41d785d5112e308c61c87512406291a08ec1c3157e26a42ed83af0baa1a843518c3d0ea204741828c23173904762ea86a103862afc2ed811d01e2484208ec1c514921a945ee82a102ce070c55f91e3036a04742dd85b30a2a14445ce87f31ec60e7a08ec3af0baa1a843518c3d0ea218bc0e28a490d4a2f7402e82a103862afc4d485db0bbe2374610811d0b6a1fd400a801717722fb4211411d838a29240e18abf0d4a2f7446e8c2100ba0a843508167037e2df48f185db036a14448c287ef0fe6005c3ef8bb9023a21d40c68b9d0efa0e7a351d2130d462e7290ac5db0baa1322909c6a1038a29243528bdd0542480c61c877b02ce070c55f91e30bb60ed40da87011ec6225c3098bb918420c04715839e8d471a842ed85d50d4648462648c308d4b1a840e28a490bb60ed41d7920f148e2fac15282a9177230e444b8b9d0d4a459c60b4beba41e291c9018c3913522faa901c56f0ef6071452481c3157e06fc5be89a923c6176c1da81b503820c9c23b8b9d0e023d8c2fd8c711182230c8c68acb24062ee443a8e2918421e7c2898595111d483e31c8649135217b20b3d1e307220e4c1a6816b0692059c1a88bdd182e30f43218c39241e0714524847703862afc2ed80d30fea2b2c2878515118230c45ce86930bf62be2907cbdd0c72305c0e28a4903862afc4d483b50772005400b801917723084906c1d117da08da905c74108e2141a3d0c2a908ee1e82904c5cd074e092c3b952078c822e0a473c47711ce31c2902c47100be47fe41f8863085933460df91e315ca1ce409c8b3d0d662de40788d328e73478c5728b3d15661a840df81c112b647e43cf87390d661ad458e8b1301e634ca39cc1bf03822b741b9858b038a282c59e85db076a070c5928b830ac21ce447788f711fa46343ad875d0d92196c37f85fb18e22c8430a861323fe2bda572cab30d42478c2ed83b5038a06fc0e081c302760504501895114da47e43cf87130b120db45728aef068a1cec47788f711fa46343ad875d0d92196c37f85fb18e22bac30a861323fe2b52572c1bf0386070453686b30d6a2b9456d8b9b81e6352a59dc1bf03822cec09b8b9a94a706fc0e091e30b9a0e9c3b8879f0bb60ed437f8d51038a070c34a86150c2601049008cd1002e00745295201837e070457d8137169d47f68fe9200a407005c18080d302d6210a900c5db076a1bfc0e28a4903862afc34a86150c262ee48ffc041002e33466688ccf0eaa33228fec5df07721bac8fdc24b0d3d47e62e683a70ee630ee3169160973b478c5ce8c3a948f478c0df81c1148d47de1b6875a973b06fc0e08b9ca3eb0c9444986b0a3e706fc0e18110a3e31b8463c51ef8c5e1cc4323c62f0c8e17b2602c62918092fa644f882317d147b631686950d0547ae3169116a3d30aa434746338c6617b2479c2a908ee23ca70fc5151c3d479e1e585eca3cb1d5436948bd858622f424f51e3837e07040ae8d76a313089c0f351518be21bac30d51118be21bac30e4ba185fa22ca2ecc5d90e1a1c245d045d98bb22df2870c1c1037e25440e18a6d0a12145457386d515d937068b28c4b1b812c9e0df83e116e617f46fa483b8b9a177c22b84ed1bdd12ce2ca8b26832b065423b82a910820e7c0b4816d1596422441d818b023906561548194864f0aa428a830506a212cc0cac1950326063c1cf8acb21120c9a259c3510ade11dc1548515060a21042e18191031a312c41d816509653d8e4d481bf16fa07041b98daa9c57422456585131b9d375e2ed81bf06020bf45a78b710d6e21d25a0c5db076a06fc48488fb0eb61b2437e86a10d66375a36ac5db0b9a0ed41d386d5168136ae714879e8fd70c041528017073e1fac5658daa8eaf06fc0e0813712f638a43cf81c5145a11dc1a185db076a06d440e86ff218e35545cf812f0bf61a84715873d11ee23e48c688950eae1ea2714c5db0b9a0ed41d386d716831bfc5a090c69baf1cf45cf4dcf803211d46e0c1211b57059406947eb802e0a943f581209b3f00542104d8f8db612826bfc6b7166d35ee0df81c1028204ec3868aee9ae307140df8a2305522dfa6b1c1bf03822e0409c8b22964b06fc0e08b24967f07140df8a2308ee11ac5bf867716ed2cf60df81c1038629dc09c8a8e864f20ec0b2811c864307140da81c103862c7c59f8b3d142a29fc59d8321064e1dec18282a908ee210c461868e973b2cf409b8b9c9aab04dc2b78b9e9aa306fc0e081c3153604dc53f4d37837e07043898709148d2e0e0df81c10e0e2c965928b829a5b0c1c17d4d2389aa3d6a68ec573190534662bb913a99770fac2659136996f32ec65b4cf58f2a1252661c32d058532d6211848709021952657c2550395325e5618f6297d301346cf4bbf837206f40db8a0300662b7a5dbc59709ed2e4e1e283f11b9d2dbe0dc81bd009201920a6c14d0aee06125a0c771181e1dd2585c10f0b4606ba57cc3130d6e1c02564c04b00052b1e027800295870f9c23d83e89577297423f848b0d0d2ade3178732956718bc3a18730956322644004a59800a454252bc5a90ee129562548d4494a318a42f24a4f860e0b0a522c37503d6330c7144a4189561252518c25521a6073c402c7cb100927d600690ac8cb30f0c32c493b878e43820cec5d50b9a067424685530aa2010c0e081bf12330ce40ac478f8f1e) (ReplayFast.packedGroup 6 0x6540e0811d163e06fc574836b038a28542ed83b5036a0344565818f04ae2e7437e8167103a2acc58a8ca1067e0e7a12bc1c1038a047450a819501a22b2c0678b1f037e2ba41b581c314fe176c2e681b50efa0c1427f839f01fa03fc1a08b39160613e431c864923cd063e0e081c5023a28540ca80d10f7a23f45658b1f037e2ba41b581c314fe478c3648257173a13fc07f818f16721d6c36d879e84af033c0e0811d163e06fc574836b12ce06d40b38257073e0d0458183218c7219242f642578382047458f896723c61dfc6508b3b0c5e18f42f641678386070408e8a7f12ce0bf458a8e2902d9033e0ca81c1023a2c7c8f181bf15d204f41b581c5142a291c0b385ab0ad6095c067879f025e0c841cb80d10f7a0c9c47e83bc872f070c0e08a7f038a28544b280190687425c6ed432784ae070408e8b1f148e0d143bd81bf15d20dac0e18a7f0bb60ed40da87bf159645ac1cf873b060a1a8437e8b9c864306fc0e0811d15d2071450a85cd0bbe025c04e8b3508ba04740e081bf15d2071450a809d166a026c58891e3019e1e7c12b8195163e196c33d84b3117e2cea067c1c1037e478c52381670ad62c1c08e8ae9038a28544b385cd074e033c59a832101362c4433f91ef0ee50c8608e81c1019e2cd452381670ace2cdc0df91e30ad62c1c2d58b1f068a1dec0ca8ae906d6070c53f81c5142a259c0da8e29173a0c143cd839f0f461fec068819f002a006407f8b2d16720f8463640cf8382047452381670ace2cdc0df91e30ad62c1c58f83450ef60654574836b038629fc0e28a1512ce06d404e8e29173a0c143cd87a301a2033c00c805718d62cb212bc1c1023a2c7c19491e282cf070408e8b1f148e0d143bd8195037e2ba41b581c314fe259c8f181b504ae1c243cf8167166a164c70f8e291739059e38185cd074e06fc0e091e3148e047458f87090f3e1dcc32d89670bb60ed40b3867d22c20c8488b870084af070408e8b1f068a1dec0ca81bf15d20dac0e18a7f12ce478c2ed83b5036a1cfc47788f911f623f4421830505fa2e7458a8e290f3e16543ad88950d92143c6bf86fc832b070408e8b1f037e2ba41b581c314fe071450a896723c6176c0da85bf0b6a11c423b846b160e2cec59a86450c6a1904523834f02ce1cfc47d884306020c1457d8b9d0c2a342a0b3d1e30b9a06fc0e083a70e061c2409bc79f0cee1dca08ed1e3023a065409b832302cd04de0e281bf23c6047409b8a2d03821dfc3bd8b3b173e19043218b8f0122017c64a4195838a06fc8f1811d026e28b41548b3b03820a84534863f0c6e25ec2f64167837e478c08e813712f60d0c6a881b503820ebc2ea81670b5a16cc284850f0a2a144c5cc8b97173a2e2436a8dd70f3e210c5a087031a6e1acc3a84167837e478c08e813712f635440e08167060a0bf45ce8b711c521e7c0b68a471aaa04bc69b87e311f223bc47e81950b1e2e6436c8a530eae2cea0cac1c5037e478c08e8137145a06d444a84770eb62cec3648a5282db0ebc2ea86b502d32adc3a84167838a06fc8f1811d026e28b41a18d510bb606d40e085df0f36210c41c839f1052219c8c688fb221642247158b8902ce1fac0b68195108235542b68169160e048432080151676108c2fd87a0832b478c08e8137037e2d3c5c481c5145a0d0c2ef83b90b5606543478b3b0c2e1a7c12b8a470e7e176433b867916ce2e4212bc1c5037e478c08e8137145a0d0c6a881c10c8619045348b8f00ba095c28891df085d065604b81bf23c6047409b85cd0bbe196c220845d172105b60da811d068620e40b3884311f61e6c8c687a3038a06fc8f18137145a17340e083a702da033c2d5805d00be29a4583864d0c8a291c59d873f23d21c0c2ec865b0ee5059e0e281bf23c6047409b8a2d068607042388477160e2cec3208645148e29a402e8c0a823b478c0e281bf036a07042ef83b9038626a45be8abf1492059c08e839707362e743be8515064e17d455992090f3e0dcc0ca8c390b7617ec8fd416d8f3621043d1816d019d0c9e0e18abf07362e7428a877d072e059c0e28a49037e2df44d491e3036a0ebc2ea850718720c9c1548477032a30f40c8818d06de1d4427f8bf10c5e005400b8019177230845f691728a0f06fc5be89a923c617340e085df07720e9c283837306de1e7c5f886790d3e1a8e5ea87728a0f070c55f839b173a14543be8397023a059c0e28a49036a07042ef83b90b7617ec34f850710862fac47d8bdd00ba33ac0488641148e15bc3a0450783862afc1cd8b9d0a2a1df408e8167038a29240df8b7d23c606d40e082a105362f745f8920f0c8a19e45238c270f3e15bc3a084710b2a141a2ddc77d118a1ba461e88e30c86210c1508bdc87370e5c08e8167038a29240e18abf23c6176c1da81b51ec60e6c64f87010bf61e8461c88970c262ee4020801719950e6e8f18f63072e04740b381c51492070c55f81bf16fa26a40da81c10bea2acc904879f0ef20e6c61c82a9032a210c2d9850f11f630c43a086b318790e6e0df81c123c617d44d48ab3241247f43cf4397823a059c0e28a4903862afc0df8b7d1352478c0da81c107360c1417e8b9d182e38a43cf8595072e1ad435b8a47186215bc28780f10e82234447c805d00be22545ee8b0708ee191461c439783862afc1828b9d06022ee41cb89a90bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x59e2e683a702cd063e0df897103822b740e28a230bb606d42ef83b9031e2dfc34f816d0cb62cfc33c8b77107a170c5ae886d189645946e0809f088e373c00a83d708422dca0c7c5cd076a06d41dc83a708ee23cc2e1865b1b821dcc00a862f072d046e0df91e3019e2cf403485cd074e16bc29b85870b0a2ddc5bd811b02da2dfc0c7883b0ee9063e0df81c115ba071451183050a2a176c2ef865b164e47a446088c31c5637046cf8b7282db177c1dc86770d3d046e0df85af12e217341d385fb02361a4c5bf81678d2a1a8a08dc1bf0a72070456e856312e20ebc2ea88b922d61f8c5928bd50ea101a606791e30bb60ed40e281bf036a07040e180690272158c09d8a23151e25c45c0816702da21d4380889716e617ec08d8b7f0a261dfc63888c1112a16246d5416d82ce033c8f18069027206fc09d8b8112e2158c0e085df07721a842fa8ab3241233443cf8b250b122e0c1a8874111de23f40b6838d1ae21d7430a865b0d3d05b6350806923c6033c09d8139037e2e046688b2506a2158c3a088f7231a23bc47e81c10bea2acc4b892090f3e2e0c2c48167038a288c2ed83b502da0e2c3ad86c90dfe17ec30a811b0d262dfa0b6c6a100d2478c067813b027206fc5c08cd1164a0d442b1874111f607042fa8ab312e248243cf81670ef217d40df8971036a0ee41d3884306e22d740fb824b0515059e06791e300d204e40df813b170225c40e18a8f038a288c2b181c11696005c0b386a10bea2acc9048cd10f3e2c945c183510e8223d43ef88a916f21adc5b680ef1a95059e8f180cf00d204ec0e181bf02722a3c0e28a23002e0a945c089710bb60ed40e087010236059c069805d00be29a45ba863b222d059e0df81c51446176c0e18a8f002e17543e087df115204762648b78823711dc23a8b7f0c262dca034c0cf23c6176c1da81c5038205b439c81670e0204740348b3d1416046c0c7847708ea2c843098b16831f07140e08a0b15ee005c152818f01a1046e0e281c114162bdc00b82a5060206fc56e83b50bb61c042fd81b5075e025c0c5809d03222c6c0c98b210efe31c43d088c1118642248bb811b041a071c16382db1625064e2e681c50bbe070c30986950082117c65684f307cd063e0e281c114162bdc00b82a5037e2b742c583b50bb61c042fd81b50baa070c5658c4b11821a4c590861300822c5c64985130b8615742648b1c80d30ed42ed80cf0e721c042fd81670d92478c0e281bf03820ebc0e1814114062544536818f15aa0c04152801700d22bac309869500822b7c6648ccb0a2611d40c9881b041a082c0e3819501a21f043ef812105920b6c56d419583da06fc0e083b9074e025c13b829115b1064e0e081c5037e280c23a81c314da144c2e685df159620d40688407012e0f5c21f845f15c501a60df81c30382478c067814114da07145018017054a0c044a78143036a1dfc23b8c71116e230446188fd159645dc069820d21e242fc3e587b300d243843cf871323ed01a68448301112a04842af855d21a60724034411da3c6033c0b683b50bb61ce438085fb037e070408e8875032a05044a88192832b07140df81b503822cf4505895915ba2c8458b813f0b161dfc23b8c710a2600644608835112a10242af855d21d5064e1da85db019e1ce438085fb23c607140df81b50382070c0a181411406253c5368aeb15be1dfc23b8c710a260064460918d106a1024001884d031e223c2af90d4831f033c8f181bf038216242c2879f0daa2b9a0b6c1bf0382358c0a08aec82cf033c2ed83b50e721bf208ec0cf0bb60ed40e0811d16461ce444b411d819e478c2ed83b5037e07040a08aed15ca225a067c11d019e478c0e08b1f038a28541548b3b05422c0c31f863712ce17b209ec18b0326463c08f40cf837e070408e8ae9038629fc0e28a15163e259c8f183b50772033c0c780970316026c04e8b11166a095c09e839106820cfc5818b150c7205b45ce851502ce047c00a801700322bec9068b2c82cf070408e80cf031e025c0df8ae9038a285404d8b11013a2cd412b8b1f027a0cfc58a816d173a478c1a08b030c862cec3cf831d032606541b587db0fc223f48c6839b0d2617fc900413d837e07048f1811d019e063c04b8ae9038a285404d8b11013a2cd412b879f0ef20c740c9818b163e0dac0e18a7f0bb60ed40da813d064e2e740b3883722b623f43ef875b023e1b2428786fd0d662cda193c515060a319a12bc3b9074e19fc147413d863a070408e81bf15d2071450a91e3019e2c7c09e836b038629fc4b28967076a06d41dc8015002e006457d8b2d0f2e095c5ce877d060a0c9a1cdc3b9074e1d7432d81f705210c760e0811d037e2ba48f180cf163e04f44b28967075e175418e418f819e070408e8b1f23c606fc574813d12ca259c1d785d5031e0c7638187510bea48243cf87110f31063e0e0811d163e478c18e81c30382047453f80cf038a28540c7801715f600645968257173a0c143be8b1f23c606fc574813d12ca1e5c00a836b12ce0ed40da83b9064f20dc8ad88fd224a0c9c3178bed072f021411b43278386070408e8a7f15f62cb412b8b9d060a14544568b1f037e2ba41b5896512ce478c1d785d50ea21a842fa92090dd21e7c2ca875d2392182212bc1c30382047453f85db10ea2acc35a86b3162a2e6c59b418f819e) (ReplayFast.packedGroup 6 0x7048f1811b0f3e01a406780d30276070c0a08a6d0a2a071450189510efa17341d3811f118604f45348341054204742da85610abe2bbc570864115d61a3c32d86470ee5047647d81bf036a07042e1873f023a2bba09ec1c1038a06fc50181b5027a170c238847715c21914575413d837e070409e411f80d2478c06780d3027606fc0e181c1028229b418281c514061df40da813714d2047c09ec5610abe2bbc3268ae0823f478c0e081bf019e034c0a081b500d21df409d81c51406070c5368305026e29a44a8811f06422bba09bc3410542210a08fc06923c6033c069813b037e070c0e0814114da0c1428a81c514061df40da83450e7e210c47c82a9054222545758a6908e21914570411b80d2478c06780d3027606fc0e181c1028229b41828515038a280c3be81b50e2616241b6811b15de15841a2873f11f223ec44a884308e211dc1508ae115d61914534411b81a60db406785890e2601a48f1813b037e070c0e0814114da0c140e28a030efa176c0da85df0236157c57086410c9a2bac53482a906821e8442185fb0bfa242456f875d0eb61984365841915c60f84573411ba3c6033c069813b028204741b685890e2601a40df81c3038229b428a81430efa06d408d8adf107a23f4443875d0eb61b243658ae7023e123429e411f837e07044a785db0b9a13d41f08ae30cce1e6208ec1c1038a06fc501847108ee2b843208aea8237034c1b680cf0b121c4c3a9806923c604ec0df81c30382050453683050a2a0714501877d0bb617340da83af003211d441e85c311fa45943ad811f0d921b2c07e8ae709f22adc45e40d380d21df406791e3038a06fc0da81c1167a145418280d30d4217d4559811b0272158c511897124121e7c2c4811d003211d40c98137112a0e4c15088f90e8229a43218b24823b033c0df81c123c6034c2fa8ab3023604e44b892090f3e16240e28a230ac601a459e85150efa06d490280cf23c6046c09c81bf0382034c2fa8ab312e248243cf85890ac601a459e83050a2a1df45ba811d026e18d42f64137837e071451181b516fe35c423b818e824303c409084b911061f7208ec1bf16e6071451185150efa176c2ef8015002e2d2c0c884228237034c55991e3019e2cf40e281bf0382282c4ac8add027e046c00c811d0abe14cc1a1411d819e478c0df81c115ba07145058b3d023604fc4ac87970032005c06985f51566256c904879f06e6162c3508069060a14543be81b5023a04dc47088e3112a210c238847716322c843228641069d04de45683050a2a1df40da86e90c124724479411d8382071450591e3019e2cf408d8019162e005c57b82a905362c845848617026d046e0df81c123c6034c2fa8ab312b648243cf80cf15ba162c0e28a0b0d4201a459e83050a2a1df40da811b027a2c8408e839305422bf432286431632482c592411d838206d459e81c5141606fc56e858b027a2c841b9816708e204749038b18827b0aa423b81668237478c0698ab3019e14cc70740d3a3c6033c069811b027207042ae92151639034e0e281c1019e478c08d81391416034c5908477055225642c5813f00d22cf418285150efa06d40b488f311ce170c57b85fb189604f409b8b090cbe1e6209ec13d01a104de00a917281a707140e080cf23c6046c09c8a0b0b1601a459e83050a2a1df42e681bf036a0e9c12b813715ee05b42e18895189623e41488afd0542034c58c8641032a2c941a787030e0e21043cf836f0ee619e4584429184ae07041da83af0c862c9445391671625034e0e281c11416176c2ef82a100c2034c00a8019162e185c211419584ae07043228641069e1cfc592416d819e478c08d8139038204dc57b81c5141601a459e83050efa06fc238846b08ea2c6458d8b170c8a185c57e816d05421e7c1b98195023904de8f180cf0272095c0e281c11416162c0348b3d060a14543be85cd037e06d41d3816908e211ac58c8b1b0c822c9414887030e0e04da148c1390382071450581b5167a162c12b816908e22c643208b250c8a0d3c00b82a5023a1cfc0c688f50fbe047a12bc1c10ac2157c5928641163105a600b82a502cf04f42e18c4b01a104760e281c1141606d42da847116321914320834f164a210c47d873e823701a48f180cf167a0c142ed81c5037e07042ea8a2315ba046c5a5801702ce05a4238847716ea2dfc3228a69069a0174459811c82cf06fc08d8b4b038a288c03480cf23c617341d3816708e211dc59f8b7516fe1dcc31a86410e61059e59e81bf038a288c00b82a503822b742b18971060a14543be81b5075e17546e088fb1186170c29c85870fc62ddc592875102ce2dfc5ea816c82cf17fc638411b837e25c40e28a2323c607042ef83b9023635c4150829b14d22d743228b7508e205a40b386790d3d046e06781bf03822b742b181c5144601a48f18b3d060a14543be81b502361e7c2c4819316e606440ca816908e211dc2358b7516fe2ddc3228641188e29a45928b5d069a1cfc1b891aa82d3478c06781bf03821e7c0ca858915ba158c0348b3d0a2a1df40da83af0baa225447c87e302d22c920cac3af0baa1c0c3a88b82832306fc0e28a23036a17ec30b81908327006423a818f9b82170a08dc0cf037e070456e856312e20714511806923c62cf418285150efa06d408d818f0bf6059c0c8c8e716fd)) (q (ReplayFast.packedGroup 6 0x2f861d4880917c10c9e3be832697d70f0c5284be18956161a5eec35702fd2f6620084f2886710c421949a9822a26a25e5c62920c92ee625a8276973f12d48694b9d822a03e25cdc4011af12e662f08bbb097a126a441c40111051146228844b0bc12e0e1e18b82901b20346ec47118bce1d843888729089e11243a485e0972f17d4817445b8c4e116a5cac2c90c992e460238e92971f012475f4b8981aa02325c1c0030b0d2e061e190ea94d3315c2298285190a2dfc5348c0696ff315c2298285190a301c01a83e48f3721fc46a44e389c61e6a5bec37d0511161e440884d0fe501be25583c30b0e01ba483c4d909fd12ce48384b2881f103c27183e696f70f0c56d4b7787ee0454101802296e30c343804b6d83fe44125b5c04f16812da62fb8fec96cf219c4474b5d90ba21925a7c5f70bea401a037c4ab00dd2d2e25584fe968b12a427f4b3f87e220da442c5f7167d12de44284b696830f148548836967f17bc8014b3d8bde3eea59dc5ef1fb52ce62fa8f82966b17bc2fa906e965b0f148ac4b2796c6432a592c4b521d52c8e25a864c9643012412a90b2963f169c0d74b1d87d600fa58dc5ef0bea3f9258cc7610e652c5e0ff8cae962b220485d4b138b020602588c2c914612c2e25490ba9613011c0014b0780921e02581c3f110712bf625584a91d512bee25690ba95f345dc46148fb87e223ea57bc4a91a9902ae055910f113d2bd61be868295df0f14026879695d32244305479184ea1e42572c1fd15bf33ec0e64add80961e6256dc04d0f312b2e62f86b0876f0f141db4abf83fe073255bc26903e929a615c8a4494cb03540454a5798a62132529c2c5039929261f88e5e948f07ec01c4a4583f20c2411b4559840e156250ac03b00720fac0fd90ae900b201407c4a0b840e42da4d4c0f9100a0ea24b2c5ef20ad256e1f98c8692b320241d448fb89560f4a47cc3f3107312a441c48f587e623ce255883891cf147409548e387e6310a43acc1910e923862568cf491bb12a42558f8284af095c01e48d18b8a174422b48c5859212d407c90ab07a922fe0fb88bd905200e245cc7ad112922ce15783be915312ac453c207112f045420082770f62008a44ac3f71107081c6bc487589ae0f7a3c7c4d70f1e42ea2ddc4370b751e2e3c5827690d70e0c0d74843895620ee1f8883987a645d441bc4d707b920a6094812d0a4e00f240ec51709811fee2e285cf09ed1fde045808f0b0244ea219c4330bc11fd62cc91ba8fe744bc1e947ef8116343c04947e388021f8a3f5c62b1e811f8e1038b688f4707040e2808a8ccf0fc433340eb86ba0d6c3d183ad06ba0d6c075808a8fc342ec1f990e48fbf18ac19247dd87e21f6e1e1806e8f8310c4071808e8f7f18a445247bd8bae13f23d1c093090a022a3d0c375077d1e7e39c845e8f3710441f3477f86ae44ea3b9c5d1227e43f23a3c7210e8d1d5e26e914b09391d1e1ac87508e8318a479d473b8b8a171c26447398ba2175c26447378ec21ca2388c5e70d0218f439446d59a161b72365c30b02591a8e24e86a309411a96224869722011a8e2b884c88d1f137420783e68cff05dc1df467d82b21552132c26504ba0efa333c3f31c89197e1f88f388c9b433485e8893039a0f4c30186ae8c8f10341f2463b84e21cda2ffc6290c563d322fec3f307a5161e1f5858707cd176626a84fe89cb103c27283e68b8707f40f945bf83fe07cc4088bf88b7747141e945b987a645d41ee45b58bd245e22b3c3c30bca212c2c385668b670fc414d458b8786162c87a45ad8ae217822c5c8a50f32202411d81ca8b0f132c27f45679aca0f4a263c41307cd131626385cf098915660e686a70c15155e47483d28a73135c5c9453383fe0fc45b4451596d61aba288c51d07c5143e440914e8a1310941f584f28a0f09c484744ff878e3502279c3c3212d04862878120864f06ec19344b986ea474a238c1b7168911ae31585b888bf014c5e544418bf22912217c3c3217d0a760348746823b0a7408e4409878a000a1dec30923850e6e0068a6484670f145ca41438d6a050a09dc317027508c611983b304610e5e31887f6872718b45ec4391861630221c6c59718290e2e3168be086df17cc637436b870a47021a7c56f0fc50d3618b8896823f17dc08f434586fe2c2a1a1c52115f10d062fb91d6867f0e1c52b4323870e458a190c3c522a50c7662d909c862b149443a430586322bd2163c51b183d0a962458bf485430c645f9429b89520a468c184d51a5109de20083d284af0c54096419588fe03a20c9c3c90bd9064634a861c831f10fc13b8c1082db15642e2855682d312b449d416789b60f720a1c35f06261d442e78700828315d43a8413d85560a2209dc521112d04de0dd82fd1071047e008826303cd0476332869082370ab41be81f70511034e8bc80e8819f166c3b940698b9a06fc0e083a723c6033c069813b0282046c3cf813d023a16ac2d7858715c601a457783450e7e23dc8c6811f0ee618bc398411f838207140df8a030cb619dc8f48aea80d306fc0e091e302361e7c06780d3028204ec09e811d0b5e16ac03481c314da0c140e28a0312a21df40da811f0c5e191c2f68ae10c9229a4030842d10d60c8c09b411f875e175408f413d837e070409d814112a20ebc2ea87031af6047e8fc8750823b478c0698323037e) (q (ReplayFast.packedGroup 6 0x1b1a14ec17f03020eb42e880e880e701c403b830b037a06dc50e80730f8e05fc0c08a2b07420eb41ab836306ba15f42bb8a23145e28845148d39145a08e4354848f0e1a287c70e8e19053a0a3a039c1bd036e0a8c5138073001a149e487800a854700340de81b700e2287403b830b0a4e288c1ab8ba5058228843e3877f14560a8c2be8577143e28a424d8a2d1206123c50d81e30392366a481c1bd036e28a401b8217144a0f3467e826f1b51149e038800d037a06dc50e80770472287c08d803d0a4e06dc0de8a1d0472287c1be830b025a0a8c1d6867985da0a22151c425036a477c89d82098b061952038c1bd036e0d84104890f02fe0034038800a80ef06ec0de81b713da01dc104c36100fa483c2e8818480ef06f40db81bb13da17041ce8399071e16c40da8015151201dc54782391516046c1be82af051e0a24543865b03da0b741df835d151a072410488191aa635a448188bb06521d741518aa30cf22a7203bc1b7037606f44f6892d06ae05fc03b806b0015483e03e8a5ca41b08e454551e38b8a0602069c0d501c2034a70ac03906123d8a069c37f036217240694de58916478a6e9c1bd036e16042bb8a27145a37361e6848f1b99350e1e5800a9a731f1c0c08577093534ae6958dcd1a7212d470c4d2b9a8634ac2568dd29a8712a42558d429ac337946b084d71c29110616a84409ec70d841df82b31ec5482e15a82b903c53d8e15a80389a2f345c7b1520986c201c40bf4a9f837606dc54f8a8ca40f0d7440a520582ba480e1ae8dcaa3f312f424f4a83837606e40de81b714da00945014a7f837606e453f8a830e0e2a128a6c0490f191e8618387a09c470f1c3cb4ced8c5a1a646284b9b84f633b231bc7430c5e2acc395859b0ae2154a217c2c306122e920f0d09f040645345cd41db9f0e41240ed9033085e41ac255800f1d020f0c0088ef7000e07840248bf121e2000c83990df109a0f4c1f583f320be1fcc30f907d0c6e2f320edce0f05ba0b9c12f81db112f17dc0f241dba092003c7408f8703f6076c10a821120e6388c44b91f785da3f0a711c4a3096a12ac83e906b0d8a0bbc60e849c885f0b0c8fc8fc3085e47dc901442f85860c6c82480111dee0f2c12981e1009210bc4118e23049d480e824800f1d023e1c7b88be520fa41cc900c4b50f6147e61ba9049001e3a047c382ed05e20b7c819907f23ee47e47b88be520fa41cc8fec20323b547e6707825ea3ef41241e180111dee304e0fd81f31826204a8f7c5710b36178288bcfd5207e14ec82450379fa2402c29d9000a03f40a4819853b1fa5406e2fb86509ee30b542fc81e49a5b34b41614f6da22e04227b4cf6d2036407c2568f689edb40dc7b88f6ca06f12d42559036963f02fc58f80c2a3d3122c34f51e7867e16a417881aea3c70af4074444188820b0a8f0c7ab03fa008e8f08022a3bf0df415883bea3af08542f9863703c9474e29286f8a1cb17bc87247378c621cda8e4c5710a2e165c2f051c5a232187a8e1c307061a1b0281ac26f04ea40d28e0c5f30bd946d61f981fd01013f960088fe497a317e45e851ab878a1e5a090c569024121f61e3887c87b70f141ed44718ef211c23e0c00d0f8130862f98c20826b17c409a472f8c561cba714c5f11c510476234811c832317bc0c845118a4e14428c7d0911bb146162968160a15b0f24856517589563c228b3c625010945963a18728a2c7427c4748276a2b712a45c1515983fe42628a9c2270826188289fc4ab1f0944be2558f6aa23f0fcc5a051178fa221e424b510f84d210dc1c95105844e003c0f44c21800e308287ec743223d439634a861aa1c318a482c50d5886e21426cfd0a32122310c6cf81f0a15712a469750a9908640aa84ec3f103fe020284dc6d1212f0fac847c6df0c4142260dc81bb01ed420e31284fe9fcb07a40f5821104b13d8e0db81bb02013d360fd861e9cbf0fac41b4e2b89aa124a584c3c3161138a637586be8e5f013c3974e238c4a17b270fc227023d376e315905e903b1fec40e4dd78e86193a6e7c6290c5641e25bfc5a10edd1a962298c57050a2dfc1f285190d4a108a235c75508d5370616a83409b571a5430f4d9f83f646d26c5c4b51a8935fe1c38774989718a47114c0b8c4e312a534ca690d2a302a60bc743182e2aca6bdc7430d8d35c62e685db09f2325a6b2d0a721b5358e31490769aab12a488340ad831602b26a8c6291f013536314902c9a9704540824d418c5640ca69bc62b1d0134a60248e929a1f18ac314908299f7012c79b4cf58c5641aa2c3c4a90b0d33463158f86999312a47c747f389521fca656c4b520cd32862be84c0993f18ac7e14c95909609da649c6291f7931be29084c098db1dd43944805900a0732635c4ab120d319e3758c470d8215ec2604c658096062c62f90f08ff310dc3fc4b43884a2d0a62fc7d50211312e8678c2791a64792484cc5b184d067e0cf87a78f4e2422623c6eb0d8930f61f58d788f63100410182770f6235e25d1c4d9174530e6254890698631bac36e47458d8a1b043a284c0984f362c5fb8213076207a4155837d060e0efa611c453239530868b8821503d2426c0f34c1f890243f260bc729182b0dec3ba4c0b88a60a148804c0985b207aa5fac313183911be1f5846e97e7208c2174bd187622fdc1558bd097e312ac13b8c651099) (ReplayFast.packedGroup 6 0x1c3414e873c830f01ac038818706ae0b0a151c2a306560abc242c2ad00710cae195800a85cb003c3bf421393e227bc11c89f2830f061c0bf41518766099c00783bc81a701ac038815101a6061e0a582c282a3061c1c840d380e201ac1bf810b23c606ba035c07106fe06d4035830b0216034c06a80e10cfe06b2069c07100d6042c185800d06fe06d40de80d3035e06cc0a5817713ea245c1df882905660ab448982391229034e038806b00fb042c2e386ca80d700340dd81bd00d60354028890b001501ae038837f036a054403e806b01c201fc10983bf02ee0d8c2da80d30bd6195a109c07102a20384109806b00fa3274006837f03760c1c18481e3090a0a8c005919d0792251c498892f126e0cac0e482891b22366c17282e309ae331c7cd448581c200341bf81bb035a0b8c5be82a301a60cae498823912690a8e49c800a84270dfc0a58ba505be06b20a8c00d00e20dfc0dd81b5037a385401c89ef0612046c4f8823913e6052c5d28e1303620aec2d389fd0d0e27dc3328dfa80e70f646ee4071837601cc0db815100e2014c006892d001505460de81b7037601cc4f6892d00e20a8c00783bd06562a2415a8ba50b0206ec0db80730546003c1de81bd13da0cac54482b5036a0d841df838115462e945478077151624b403891190426054454d8713175a45546de826f1a290cae151800f036e06ec039892d00e2121489e8a8f06564832242c2530546003c1de81bd036e06ec03989ed125a01c40da81e306ba01dc5458239227a2a3a151c07105460d74661432b8916046a151c07100e606dc0dd82a3090a2a24195892d227a01c403981b703760a8c2428a89065606f44f6892d036a2a3c11c8a8b00ee0c242c0cb1d15221434245c15122a912161b08266865706dc0dd81bd13da009c5438029152200140da801516ea0cac0bd835706ba2a3c0b08a8d04720724545814f1c022a7454a848b090a2a5c8e48a9907c60f646c84485837a06dc0dd89ed079a1cfc549432b837606dc0de89ed00522a445d98de306550a8e0de81b7037601cc4f683ad056a0abc5448a8b04722a3c151802917662dd46f18a91065715f454983cd152d0a8e03881b7037601cc496913c829f0e741cc860108e62be4106407786fa22ca039c07719f201cc018802500ee01c40a782a3090a468c1954485836e15f440a83ad06c225dc02a80e91bca121432a432b829e01cc019802500ee01c43e381b70b0220541b0896b02a21274195873f890a10d22c0c7c70b0215dc0bd849b065614fe15a8266865706dc5ac8b5316aa2d6c6e68b56854701cc03b830b036a0d740c38de3025a0ba41df82b5057a19520a7c073006600c401280770f8e0c2c03881b704a6053c1ae9207030e378c8e685d10afa04b424d82a303ce17a42fc9147227a34ac8de8b64854706d40db8b7505d20b041df82af0545053e0388cc300e600c4012825303c600cc03b8071036e20546f185d10afa2dd447b8009029e01548de82a396be2d841e68b64853b23bc419832a80e701dc18581bd036e0a7450f82a306ae01ca0a8c1510015149e2fa86c685470df40da88151bc6477c1df85830556195214ec0770f8e01c40de81b70a4e0a8c512802d0539149e1b08357143a08e451142a3836e06f45158815239a15f4514849b1ba50a760db81bd0f8e28ac48781330b6e0e542d8913d144608e42938a1d02a20d8451688150afa160c5148a2f091e1c3429f888711de1cfa0c0c5f10c4105f61ba82fa80ef01c4029800d0a4e01c4185807702fa05dc0da81b701c22e941df837d189225c411c896c82fb014c0068a1a80ef01c40de81b700fa243c6244071837a06dc0388077030205f414e800d01aa02fc50e826905560d84151429d80ee06040be81bd036e05fc1b08a1d12d60094005417d830206ec0de81b713da2a2403e817c830301c4129818106ba44ec0bf85811401060603b80710302003406a852683030a740c04527837a06dc293429d8b0215f414e8077037a06dc3e38d3911ee243c5148a2b001600b46e98a2491ef094c0db8025006200cc0f18b750a7a240c1e68975001514f64b9800a853b01c40dd81bd036e27b454680db17ba2a3c11c8a8b06fa0a740c0857d0b022a5c54981b703760d8c550834b11de23dc4438867030206dc0dd8363154217042db85b10aee2a6c3868d310a7a12ac215429d836a06141df857d0b060c343618a9f1c0501de03881bb037a06dc0288077053a27b40588a8b04722f74547429d80ee094c0388051000a06dc185829d01b602c40188033174a2c4c5b0817f03020d742be81e316ca2dd41e68b5f96e608e45af4b7599ba09546c64b6596f208e45b24b6196c208e45ba429d836e06f403880510f8e0604515857d0aee28a469c8a2d091e37b203bc07100a206f40db8077143a05f61b0817e80ef482403880db037606dc544830b174a01c4028817f00e70d74161407180ee01cc0128071053a01ac070817d06162e940db8a1b047228864b8800a943706dc4bb417d80e60a74070806b00ee0094151835d02f925de4b5800a82fb01cc14e8077004a01ac070817d05470c2c0da81b7077e0df44bb417d80ee01cc012829d00d60d8c0be82a292ef25b4005477f9a2e353a151c2a30a46002c1e584c0854706dc151877f1a56240e4bb800a8eff1f1c24e42a38b6a)))) (q (q (ReplayFast.packedGroup 6 0x754363406d8be64622035c5170af6178201bc0530aa900d61af8750806711e4016c4350afe1942015c83f11121502012c1bd037201ac01a806d00e2042c012890d005a00ac01b800b141a02ec05e8c07141e0fa40398a12805b01ac01a830b00da01c41bf810b00fa009417d81b9037a2814019802d0f8e0e441508a0d1426148c27180aa806701c401a830b021601b40358829004b06e4012803301aa02dc057800b07820f241e5895d12be02a41ec89630b46147427b40a99ab2337c0248d1680fb06f40dc806b006a01b4038807d03da042c054800b005600b401287c707220a845028a0d14260f9c29180ab942e284424e86031a5606046b040a986fe025c2e0839d071e16c40dc81bd017602f402a80af14120d140d78a13141e16742d484a1143219a413c882f105a217c48284470ebe135426d8d5e80fb243401880b503f101c6036806b037206f40db8a031506254403880b1001501c60dc806b036e00d40de8a0300622b5403680dd01b62efc4a88a83012e17042de839d073216c400a8ad900e22bac0808871015202ac03e81068157254404b840710c245dc1058271088e041a054c30b0bf602a4055869f15ce2b8c32d83d9088d041e0868ae2820306dc0dc806b002a00d40368a83177e06f4501803115aa17042de8399224a21740878ae3020e040457886c90dae2bb430186e6821f06e40db8951037a280c086c0b3001502ae4a885fb0c0602aa083c85d224a01ac0dc81b715b200d40de8a0300622b540368bbf012e0c2c2e085bd07320e3c2d880150cd20404364875f120a21cc22383d915ce02a436c86e715d9040603e84070bf6180c57680d38a5246fa03ec30b07b22b9c08684ae80e306e40db8ad912a206f450180970b8216f41ce83990b621804038820b04e21a4445b886d001602cc2228ae280e3180440d8819106a22ec203811d18d20f5c571865b0cc646b4578406d806a01ac2e0839d037206f40db801500da01c45018bbf0062379456a8aeb0c0201f457181951c020ad456c8ad701a6206445d869281a70e741cc820b041a09bc12a8cd280fb18040de81b70372280c2e085bd073a0e6403e8af10702034c08e8c6915b2196c157828e81a70e0418588c1118620d48bb840704160f640f68ae7021a1b6c17d407d8c0206dc0dc894f0b8216f41ce83990376198403e86910c562304461883522ee101c10583d9219e229457387d521f604340838dd919e501f62e0839d071e16c4330869117f61d72036c03500da01f41bf810b0b4e06ca03ec06d006a01ac0dc81bd036e280c4a88bbf0062038c0708ad500fa17ec300860315d602ae576869f0a5219cc685407d837201ac0db8035037a280c01880e100662efc036801500fa07b45be8ad904de09c46848d0d0d2a187c31185e70be214a434186d7218d01f60dc81b715aa17042de839d0732082c40b881b103223f441588351176101c1eb8293037206dc56a894f086e0e741c785b1037a196c6348aeb0cf619dc56c8af104f21d74026862b015501b603e81b9036e01ac01a806d0f8e2b9a054c5fb0c062bb436c8c1c80fb132c1f4803500d606e40de81b700e2280c5df8ae3006203841ec8cff00fa2b645be8035037a01ac0db81b9140600c403e804d01521eec3ea82ed037606dc0808d5880fb09a413781f91b5d01c601a806d86fe042c03e81b2806b01ac0dd81b9036e29b41bf8071193a29f4069803503660c8c0d685c90b4e01b46ad810f07d23772087c4d7233a37b2036c1b9037629ec54281bd13d637940748a5d15020ae41578a710cc21a1c67482551b4217dc0f3403580d601c40dc81bb036e29b464e8a7d01a606f44f58929001600d453882b500da06542868a7b07c601cc53c4035837606e40358929036e29b40388c9d14fa034c00581bd13d6043c01a848914de05246f280e915020abc539823914ee054c2d485a705822a143438a7b14ea482c33081c91b4105260dc81bb037a01ac4f5810f006a06dc536807106fe038468081490cf229ca0a4c26904de07e46d8410f837606e40358929036e29b40388c9d14fa034c0058a79007e046c539823914ee054c2d38a7b07c601ca069c1b9037606f44f585c10b7a00540068027005237945378a79150218040698a71029e095467285ef0c3d034e6f28a810c020ad40ca8a7b08e60f644608835080d01c60dc81bb00d6249c0de89eb036e29b449480d5016e02bc53d8071021e06840058a7d001e00a453c83e307b235cc66f8d91009e09548d38b6e80e301ac0dc81bb036e29b40de89eb016e29ec05a8a73015e036c1bf8929036a01c4538823914ee30cc06983bf06b20cb4197800b068a479c0148a7d14fe29e41f183d91bd5034e0dc81bb00d60c1c53a807114e20c2453781c9037a27ac0db8a6d016a29cc11d80af124e24a4172800a80e306e40dd81bd00d627ac06a807107560542038c06b037206ec0db8a6d037a27ac06d837f036a30341df406b81a601ac038837f037606d40c3830706ba0efc160814d056a036c0bf8149054601c41bf818706ba06d418383bf029a0af415a806b1766378c104417f836217140c2414d829a034c038835d037606f4160837f036a0c1c1df84851ec6084a0a6c0d300e201ac1ae814d037606f44fd83070b6e0e541c7800f17660b0416d817f0b0627cc350813313fe) (ReplayFast.packedGroup 6 0x340c3ce8dd8810f0bb40ce81bf0386066c6ef8db3010e04442658541000a082465f846b07e6371a043c2ed0336377c6d983cb038a0ee41d381c30512340c13791f3099637646088813101606f442b90cd07ba0fac0438279001e01040068d9703f632bc67040879a0647ac0434541838a06fc05f8485018108162ed85df07ae081203ac1c503821e8c03a808c89f3438c3f390be840b106c102448b838a070451b8b29149601745ef446b878a2d1a210c5cd0baa15521c7c1fd216d0e261da81c50772070c3c3432b8e4e2f32104c1c5038600e401d81fb07d602020edc3c31b8d05be7028d3305ca371a0abc1c5037e055c0b781db00c628740538a3483b707140df81c11412029c501416f837e0704030809d00be2b5a0abc15700be122a0abc1c5038228e40318a0e810f32fc0438dde827b05bc17781bf0382055c195839100aa0e240ad819d0a5a056418d816f038a02fc134813d233607740e98209073a38240ed846b1bf90cae1c483cb06550e260ab8389027a0ebc0ab838902de04f4104800905390e262e681bf038217541c8855103ab01540ad4157827a05bc2ed85cd0bbe0bb41c783c902ae13e41f4840708b9055e0b7838f079204f41dc83a702ae07e4203828e82af10840b7838f079204f462d81d303aa002c0ab854103ee12842658d330712070c6818cbf1bfa15fc68f82751265160613a845a871f377c1c7842109b63822210c16f05da35721c7c16f05da357409e85db02de0bb42e684fd07120e3c2ef845918b610844fc857f997e04546994421994e347c6774157879604f40e882c302ae17b2043cdf50bb617342ef83d707ee1164210808686d70fdc3708704837b10fc6fe415782ae1c9c1c8416f827a05bc2a081c5037e17342ef836b08ae0ee41d3828b018a06f46fe45418012101a106c20d1b8d145e0048084890b09a4521416f890a145c6d9813d04a607140df81c1017e09a42bf88210a8206740ad816e8a8306fc0e0824d049218ac18d8e0f02b215022bfd09103e915062e685d504920c6c2fb80690aa614761e5910c8a2f0dac1c7813d1b66340c8c78263229a3382245c1bf03822c3c04d8ae2890b17342ef836b08ae130c1298dfd0c520e3c6d98be91a0511ce1e4910c875f0f2414e43918b9a0ebc2ea83a707210dae09e836b0792101c6fe44478792101e3168084873b07140df845301810dae1e4813d0b9a0ebc2ea83a706d606f402a80850c5e0e4619d855500d106f60de8d0286d706f41dc83a70cb60a2c0e281bf017e340a195c13d053b18bc04241bd84ea025c1c482530c520934410909121b636ca09ec39107720ebc13381c5038204f40de808d0012014c8898394837b001c19581bd033a04f400383b9075e099c002832b04a6371c0df81c10bda2f543128395053a05620dec3b9075e099c5ea81bc86570ee41d78267001a371c02b85db0bbe108c04c8df5080232fa14ec31b17cd04f66e3839107720ebc13380570bb60ed40e281c10bbe17540e185f50bde1c0409e808d001a08dc21184c905b6026414e8d9d1c42331469f82c9096a2ae400e8aa4853b0ed41d782db0382070c2008cb1199632a414e82c91836180c552413d8bde37d412983b9075e099c6e385f50bde00140218051073a176c0e285df038604f4251832b0846106401c81fb0396200470284b5095234ec24e84cb09da47c46a3432b876a0ebc16d85db0e020f0c0e283b9038600ec11b829d0656332a14ec4b51952081c2008bb10d4e2f0209ec25307720ebc1338dc70bea17bc002804300a20e740e281c308e600ec09e8ca7040e1004450413d800a07140e182531b8e0ee41d785ef04ce17d4021805300a20e74239803b072a19242e685df0baa101c22383e508ba04f46b885530e6d04f61f381c5038600ec1dc83af04ce0e542f785f50c92179c12983a706d613b409e829d080232cc13788da853b2284103829c88e7176c0e285df03860fac2118a4711410dae2e681c50772070c01d83e507ce2914276826906d61cac18d8bf30491111e2ed81c50bbe070c20c803b041a22841038cbe880f094c1dc83af04ce371c2fa85ef000a010c028839d05da45646d9439d9b3a33dc6d28d21096a0f0c0e281c30f16314c658884d0733279401d43958b9a17542aa81bc87230a8c6e3438f878a377a195d0b519550b961e18b248547177c2ea807508690a8621284f2810f07140df8086853b176c1da8701038a06fc6538cc5199e332c3708b8a84f307140e1803a842709bc0f8407584c601d20dec0690bb617340df83af0bbe0e9c0de420d997233141f98de6837b117c19d4087970e021c51e80a71449021e0e281bf0f7101d603a8087084a192c32281bc841317340e281bf0bbe02fc060828508ad06f61298d970412365c8958cbf0bb6177c20d8ddf07e642bc0fd8207037908260e281c3142906f630f8df4837309dc5c28d44832b17cc8824187856608d20c2c5f322a506061f5862082ff0fdc3058c4507b9054e16a85f90d8905461f885b8829f1f245ce414d80fa04b20a4cc3f07b9047629290c6821f166c250410d8942127c28b859f09f9041e2cb849e820313f435140bd8dfe307405dc521093902d610b80b184f607e2057c27d03f20aec88040ab8d06113c3b840a98eea19b42d084a080fb1474291849c80e70ae4076407183a2)) (q (ReplayFast.packedGroup 6 0x403c25a8f5e828f20943f481468a070acc32844b788ca1112247c585091e140c25b888c8b5b193c15b826685530e0436e40d185520342188c311025113962cc83e880eb04442918074898706840884095a29223c4277809509ca16642618ac30a8a05ba2d1c0491d9515fe2ce85a3094109463e987d51046433c00082508a8307d486181088a0f189c43d421b842e086c09f43638b060d8c89d44d18c622c62261c49d0fea128225cc3cb17a9122e1e4800d00d2089c86b8451882600f2220c0070bd910ce1a9813e884f080c8834037806e1102210c037211501de01b807680d700dc03543bf806e477a1dcc03723dd0ed601b87a0873b00dc6104399806e3f921cac03708650b9601b8bd0854700dc5cc42a1806e1142132c0370e21097e01b826484b300dc12c422d806e12e2106c03704bd081601b919883ab00dc53341c5806e3222017c037005d025601b8094838700dc5e141c1806e2eea0dfc037175d06d601b87e4833b00dc8a14171806e222a0b7c0370bc104fe01b83be823300dc1f48599158612743ab85ac811b132c5fc408780aa069c8d94075861604c2036c807195d01a6007806c806f34cc046816f033a046465f8dc70baa177c01b8435008601d42ed80690d4213242128087037e070c25a8115118a2b3c54b813f1ad505be6e38069006e10941728d3280d317542ef8037086a06fc0e0816f00a624640b785d50bbe00dc21a8053023206fc0e08159063607146e382a322520674046822d00ae0f0c21285cd1c1e32fc315820517b213cc8508ddf1bea0fac13480bf00d105be2ea85df006e10d41ca8e050bbe175401b862f1b8e0a8c21a822d22c104f61e1842521d502362ef81c50baa00dc21a800d0386371c046803b07d6010c6e382a1006d046601b85db0b9a06fc2ef85d508be10d201bc0371b8d017613890b8806f05c41068119078600dc38180870bb606d42ea816f084e10a464c8d771a6604f402e8391000613247028881237212d46f7849314821644268802a8233015c08c405d80ba07520b7c037027a0e440b7405d838a06fc0e0839915c201745134399838a06fc0e0806300c2280a106c037027a0e4409e81710bb617542648047038a07046998e0502de059425a820d14210e462fa90fc8713202452942798786000a01bc0371b8d076e26c887c83ab07140df81c116aa2b5c02f8a1c806f00dc0e281bf02e201241c881db03aa340c02a80bf04d209444128249809247620eac1db02e200dc0ea826904de04f42ed85df1b6607e40fd82491b2e316c8b88cbf1bea108c200848a8493012412a8803195d076e3158e0e83ab01241e190a082e307140e0813d01223382034d1eb136100de04385db0b9a07142ea81c3063601a40ce8249058609e40028037071207540ed839d1b8e05c466d8cd505aa335c3518ceb099612d46298d1f109a0e64651417186360e240ea839d1b8e04f40ed831b04920b0c1628069033a176c0e281c11c1e340c6cb82d51a661a8c7028bff05ca12d4629817111961c24358439d863601a413c81db0b9a175401b839d19c10e9e2f78620873b067412a8e0f0c5632421c4c31b084201a213cc5cd0baa0c6c03481bf038219f2124c0690b9a17542a8420989ae21f2046c00d04120232116c009000e1e8a043c0871ab908360308b0084130a8c3d14075802201d20eac1bf038201540ac41bd81de2b120cdc4ab226d04e60fe81cc813f07d487983dc81370f1404cd0a703e102360e281c1001a0232043c08700d20c6c17680990086026c0288db31a063764409880f0f2e208c2f191028137026c670409985e2176c2e681bf038604e404c811100160f2c27a40998272027c0df81c1010e056c04d85db0b9a47cc27a849f000e0e442ed85df0baa106c264862f01322f341064139837e026c09e81c30336044426581c5038233846f780911b8e2d0c699409f813604e41e4809e8273070c0df811105e2026c2ed85cd09ea0f2c04fc00b001a338204dc0870bb617340e281bf0baa0ee41d381c30136044409c839105da0bc404f84c3017e35f41458631073a1ca427a83cb093e1ae4264409f810e01a404d813905da027c0df81c305820bc41c88111037a176c2e683b5038a17541dc8005001209e401c822f08262fb430c861109ea1c7c5de849e827306fc0e081d4813f32fc6d9809f04d206f402b8119010e01a418d8d9704aa07f48608248813f06fc0e1809b0222132c02b8119037a04f40438069038a02fc02a82c1038a06fc062843707720ed4116809f1b1235ac2838c2b1b46114c6c9409f84aa027c65f81c50382070c0fe8c63140e005c538409f837e07045d48b4915e604e46bb409b837a04f40e283b9074e0bb4144809b1a0636cc65f8d9704de027a04dcd03038606fc08882f107720e9c17682890baa177c02b8435027a173404d917d08b211741f091eb071106f6176813d010e01a4104800f037908260df81c1010e15040ad82088a8304f40438069076a0ee400282c103d6078c2f98234841304f41da83b90412150411a88968a830e4409e85f303d6001c5ea4209810e0b04034415790aa234c5fc409f8196095451a409b838a06fc0e08157147e026c5e9805d1619026e04d809f171906f62fb8c00810f0bb429685cd037e07042ea81c3010e154c2a8891900aa04442658def1b66) (q (ReplayFast.packedGroup 6 0x181c457880907523fb2030cf751efe0f241f88f7a80bf0f2c01ec57918dd006e2c7835900360c5c15d8375027d006e2c7803d00360af40a18633000e002432186410a52149401f80ed01260d8c2e7835900be1bdc19987c280bf2eb43a8401b807a14a42928633000e00fc0a185210b1e0d6432085e90c8607ac004808f079a33e402f81bd00c20c341df86fb03f21a8400d8981122224bc4a982fd00c5018629285210a52001c004808f19f206f402f83cd007e146c28085cf06b217a40f583cb0dda1bc43a88d2b0e360efc1ba81f9027e006c14a8981130a01844bf403d807a46fa031c019024100f603185c50b1e0d6407a87510dde18cc0a183cb0d66160c1e48419000e00243218591007a2bfc320808f19f2017c0de850b0b5617a40f586d70db20efc1ba81f90f860a5434c8c4f003626044c2897f03760186488806107b1006e1e4863d0036177c738401b8036007448545ab800e00f42e283590ea20f2c35991bf0dde04c41e6c0070012023c01e85e903d60f2467c805f037a16ac35a83cd0bb6006c48e41bd800e00f42f481eb1336262c4c1891b037a005c49e4583a37e0af403185c50b1e0d6407a87510dde0dd43e140f58e862dc2031c6330012190c320800702de160c04983cb0d66050c2c883c908321d6c2d78983130e26144bf85ab12a603d40318ea08eb7002400380931336267c4ce898912ae0f340318eda8b5f18cc1e586b302de160c1e484190c82190c3ad898f131616bc4aa80f51ee91d6e31980090c861904003816f0b06024c1e586b3028617a40f581c90eb626ec4b080631d851d6e0b786330796001c2f481430c8607ac0e4874d0b611ace359857b097d164618b834d0b221bfa35ac5ab0b5e07244cf83cd133916be4c783cd131916ae4c383cd1309164618681430c6617a415d87c30c860bd4420458f82860b0a2b2c37f02c1017e003803f12c226b44a289bb133e261c48f801d00bd050e31980070bd20d7c189814306861ad446583050e02146c29286410c8606640f382da833314042e385cf0d921c0c1e583c90bd60aec34f813f0cb61d841b3837d06ea0bd417b837f0d121ccc11a87a10aa6009404b8133033215944ef859112f915962d785ab08e2163c4bc4199800e00243ad88ef0aca273448189d903322512477c007001226bc29e89b9033224f22b2c56508da0f343d389df12fa253407f8d570f491e9e3bc91388eb726f44a08975138e066607f875b0f4e066241fc2bb045d1f0e3a7813e8c7b18f42ed840107e63ff231ece591fe2080c7f34475989a059a0dec1c91c9a06f459580f314f106f607a81bc80c301842b2846d08ea1f0c55788630ef2163c41f43d9974e2ab45da863d146506ee0dd8aa915562a9c55683cd07b236fa465c3130d6a1bea420c317046a46c411743718ef20dc42c788408c7b018423a46338c7a18ca3adc3730eb5231628c851b21c913de2e485d709ed230e1648d4503fe256446547cf8f9e232a460c3f1190d066e1f8819a917717d46bd48b783fe2b7a459c521237d225e1e38324911b18bc8b24875878e21d2445c3c50bc922261f88166910f0ecc6d385e70c320aec310487b80ea1272066c0cd1a8913e602384f88bc31c842f048738bce1b12438c47b09120302430c5e7175a0ce41628aca90a714b449d483587e220ce35c8d868b8311dc45883571029113e22785c0905f0d74688482d83f62b7a081c3c7037606dc26b878d0fa2040a415c631072e1a241588b7c90430f2473a481997f204243ecc7d911ad192e0f481f90c96079a40bc37506fe0562407c3f12305200e09f82590feb08840f347e585f6083c09f47d3874a0b9c11a47bb90a60f7a3dcc3c507e22d1a3d4c13f05a20b0a3d1c04f171d1e862eb91208f3b01440d0879d027e06fc846479d80a209fc06b80be8f2b13b408c43b58c4e17921a9c35307691c6638c86dc8f0f166423c816e8eff149437e4777878e1e323aec5f3073a17b239ec37503d607a418481c48e4f1e54249471387420eb414447118dc2338a386c2710eed1c2616090f88dd3194c32b874f0cf1180605f8601018d16ee25185bb0d011a5e01f8039091210621bcc15b06f2057a1c2c69708921a141c286808dcf100410381cd1562182a35cc4cb23420f4a354c2e3027d1a9e8d28bf88d2713bc08c4691819a1aba278c4f11f8213bc82e44f189da13c47db41198232128233fc2c3149e00ba33ec68907d21d4c88a4679857619de184813e8adf1d84318868286a30cd41c0873282e715bc1a881728cdb0e841d6828e81d30abc0744385870a1dc2334c2c9095a267a02fc05f01de38b2068c7a918520342332c00918b9174e18b813e8adb0bfc37445698de605ba2b1c5630ad22cbc2ae8b308ad3157c2b28b368ac715a42b6856318c10de61bc81b28217042c2d481ae88ef29648a343198a520c6437e40d188ee034223ac0f308ea0bf42e94663a06a3c72330c35306ee04fa325c37d0841192634a8db88c33179c6db4611878a30648c1460188fe01ca2b0c5ef1b55123e2b081bb01e61aa424745e189321b1a2efc1ff1cca0fc473345db9cb6292472c41759f3e3e9c26a8fa2826f0d24077856d02ea349c88581368bab102c0b745cd87e647822e0c44902dd16f60fe809a877709541dd45b7839e45a41e941b186fe06c22d8ccb71fde) (ReplayFast.packedGroup 6 0x1d7e24f82c32406057a3adc3390a9e1cc467c815e8eb313543a3c4ad08e11cbe57788128e5b135c0844727852a1792383c49f09420b0c64e92048dff0bb475b46d98ef61df435546c3a1f607ca05ec49d0d860c3436c80bc8def0b148ca8708811b023408c4661861e1982378c055018d18fe2518c588a830e9431f421b8c5a17bc3db40a5843607e204cc04d04de0262051c0490f3102861e280a10a82042462087d5014a43c2050c3c5014221641ef80a7014642e2050d0fb081202840fa46ef8dc2385a374c43f04651aee68882dd027d1ad639882c306be0c1c09f46b3845204fa24dc4bb09be126a34fc907201119a61e388e082530c2c094463f85722c7a31ec3a919163d6a31bc62b209118ce46790df11c9185687887cb1739181e02690e68717181c1c58f188c0f09bc13a901c819f30c41c080ce8bbf0f2461d45db8d8222cc36345af8dc2300c5fc4135826a0894110813e8b570aac15787f68b43041486181f48b2b1bac2f891110c42106e243841a8b23081c0e643bb80920eea2c7c63700e10dce2f88c66836f1de40db410b86e6042a0a3c04f028d162618487e4810f172404345838c5e305a2c0c3c30f1515a6159915e87470e8c3e9456586ee0832044c30f0111006e30a801a8ac7003c48445298be2311a293c45307c914062b98786896f15d43a342d98b5235fa09ac2d90e9e04d2259d0f703f1123e1a88c6c88e30f1c393444d809e3f6a219c0491d49106608a8f74836f06dc2ca84b287b3167c2d08680879b11f4344408f8862023a1c5c2711e4d0676060845503390e1e1388f4686db12ac2ec436587e611aa1b1c2bd23d10d361019010862712dc2af8dd482eb05d418984d909b6408a189d06909ae409a12ec26f04ea40e20e8c4a300e10676226816e82e3168460a412188f21e1c0ce888c81130acc8964071947622ec1b285f50e861afc18983cb011201c40908170833f173c2eb843482e318bc398872b0b36154c2e785d10ae61bfc3278761056e1a7a090c2c11175042e2ca819f0eb101c63a188bb0bea1afc189836506b601c415b813f066a01c43a186951c5218bc87c40718e8622ec2fa86bf06260d94317864f021601c4106811f0c3e120421a85731a3a0dec446410b8e8618bc2fa864f0d7e1bcc714808906ca22ec189810b024205c430f841503a2097c21a85c50ae6305a0e8c5f50e861afc317864f11760d94379835b074a099c1ca876906a61caa0b8c3650e8618bc2fa864f0d7e1bcc45d9119069a0e52090c62f0c9e048430f817122320e541ba87690e5504861e4914082171d0c31785f50c9e0f241ad81d10a7e4464085812083a3097c12e8395071616641b1410b8c5e17d4003800906b6099c88c83a50556187c01c868307261d948bd810b017d022645d836506b617d43a186bf062618bc1b6864f079a0f641c3835b02e2074404443878bea1d0c35f88bb06260d941ad862f06da193c1e683d9070e022412f8435067234721c3c009041a047c6f1837b070e0562044c009074a0dec1c38267011205621ecc62f0e861cac44683370ae6097c21a43cd8e8618bc2fa86bf11760c4c1b2835b06da0f3419c872a879b18bc32784810862175c18983cd02e2187c36b86fe879b0c4c3b191c50dfd0db63178743056e06fc09f87310e561d9c3b487630a8e0db42eb869b0dfd0db62b4869e86cb17d43a186bf0c5e194445d82c10e621cac2cd83810dae1dd434c830486c72234559876908650d5e1e38782869b18bc3a1834d0b360b04395434d85822aca1a5c3c5087e160218bd08711150c562cb84fd0b9e1552182c2cf05a604fa17ec00d21590bd62a791b9175a0ce435d9193025e0e043188d8f015102b602580ac852b212c43f87f2828f1cbc194814683c704fc12c821f03c507160fd9110837b0fdc396888a8377014406a8b1e83334344423414389b604541fb8d4902cd04ee3dd866e824315840c884810a4a106a07ac74311b103be021878080ff030443580c280c317d4374403d807a3d547d884ab1f8900f603f8f53096a3eb200dc31700c2006c37d82ef007901fe25684a91e9d00f615d8317107e17dc420401b85761a7c01e807f0a42006c293407f98760d32030c2bb0c7e00f48fd405f800a00ea01ec2bb0d3e18b432d8317003617a41e5803d0c8a017c36383050df61c0418a86d70b9e171c280851b00c215442a9819900c70cc43954061801201841b0913b174a159409f40618d9217a436383cb0012158c030807f1a56018c4ef89b913d226944e389e3129a1dec236848e80c7001c004806301de1d7c3d3890122d603d41a589b508da270a07ac99b08da2672077c36706da0dcc0e28a2080ff001c00489ad137627544ec89cf120611b4383847080bf0aec290805f0275018e2c4859512f501861bf820d038a08bc0af82f9035d017e02f8317045e0bbc37f405f800e00da01ec3cb0bd20aec34f862d00361a2c32b805f00c200f43634061862e001c2f481eb046e210418286fb0e020c5401d82f50b9e1cfc09f807f06c9017e18b80070bd207ac11b801503f61b7c1ba813f067a0d5c02f86c7060a1c0418a803b0b9e1cfc02b8061127a266c4ae8ba1135901862f486c700c203bc031904507960f24255906107e24202031c4b500c503be4cf896101de2512031c3cb00c63fc4334904a80c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5400b816f084601cc2ad84b9072a3dd447388ad022a250c49f892b0fb2119421585930dc62d9a00bc3c3208a0fac823840b091241048e986e117f21f6449188cd002e2ba2039c3c31db60054190860309de3eac27683e1078e132c21185ef097201cc45683c30c060c8425c904907c213bc7d585e3099603b40658f210182031402a82691faa3dd419482511a9503b61e190490642180c276904717fe19244928755208501ce0768073054a0ecc71348ad878641248238189067e042432487d7208623548f240f393ae03cc07889a3240e25a23ecc1050fb21b421e3c3c3078e0c8426e903e8f27451c02a846101820abc3c948ab89b20b242568dbb1eb521ae25a91f490830b547b885f903d60c2400783a305f520466a590ed1eb51ff687d8dd88feb43b46a547b7a1ea0c9411d8bc88f4f15e4260479b89562e023c3c1f510221b4a3c1c8cf11321b843fe86050ea61a2c340477b896a1962385c7f5027d1bfe13890950e19083e1078211027d1bde16e88be8deb0954024880921fe31fa36ac2c7061a1dfc1f345298e22449c63d417d85aa054c16185290dea05f21a7c5f1210a0b74173813f060a0b0c1ac86c682e70d3c59981728ba70acc2e946b3801e079a326c5e90bce1b52301c3c7207d16ee18486b28ab3012c3c04515919e2002280c4db1725123e577888a879f12a428a8c7487731dec3d383cf091e0ee42fa82ef1da6180c0ff83c3114a07cc3db9098891f0f3c3d3848f05de3b1c0ff81f3101643343cd448f8b761e9c1e785010ab207fc3ca848f0ab219344004603a1f643622acc2ef0f2a3b32280c50109520bbc2ac86030fe6211c326d09121b1180e25482ef078638bc200820704ee1604450884b048217922acc87910ee424485e90d904ee38ba280c3c305de17ec2f485e709c60a5440988c90bca43646859109095219348c8887718ea1254265870b1dae30d43148ed0879f17d43d383cf0a0207fc2ac83b91e023b4c1768ebb09b22bf48d4913710f2180c63c45598f4e14040ff81fb079e15642dd46ab80060fac42688c68ab3156437b8ec71d420bb42568eaf17461aaa37bc4a9052a1aae37088c911aa1abc1648e9f05da2fe426c8e9a8ab30f1c7718ed51d560b24591829510ee1bfc3f98a571d3114061e787a70b761e0c2808ee317c23aaa280c5590a020bb47638ea1095a230a2acc5011d5e136431e8ea08a030a5445688d50b5d12de0218e22879f0f3c776448f87523a9a224c891219a10041038559220d0f3e3d385bb1082123c77a849f09960f3c1038edb08920f0c26e84cb0bea14040e084b68a03137426586930ba23acc75f8e3118ca103474982a107c911261e185f50f4e1c1c22443cf8f4e21042478ef5093e132c2fa83cf0a863b6c25bc3c308933bcc77b862b18f50f3e2dd884109ce13740b787a7091e3bd424f84cb0f0e1404150844908fa1aac04688cd219a224c1e7886b18f60f0c76d43cf8bea179c2aa86f7058612dc1e7486b8e0e1f563158ef68d5716ec34985f507723aec74b83c318ca1aac3838ec08f0f16ec42084e709ba05bc3d38ef509961a4c2fa83e507d61034244848710d60ee41e187d50f0e3aea435c6e1011a349430547879c6e1e1c0218d1f1d511f562fa87071be236e435587110d4e18da355cf0318163bf2353c6e10d4e182a247cef50b76210425187a70f06123c04688cd11261f546a2448f8996139c349838d091e128c5fc88cd0c9a16fc884448f87861b8425181c7011a233463d88930c9a1aac1648735091e1a4c74d8e8f18ca3a74383886a891f179c534848f10d718ac75647879d763b0403f8786908304642dd483f86ea0bec1d5833a8fa70b0c696830707420b6a3e1c4a909b211c2383c54f0e0d1eee3a591dc8b771e9c3dd87c30b760bbc77145bb8fa616ec3dd85f5107e3be41768ebb15fa20ea41fc7d30f8616ec3dd883f05de3bea41fc3f110720bb41778ebc8fa71f0c3dd82ef1dd51f0e2dd87bb0f863b9c2fa82ed1dd23b6475886e1095213648d48c7910f11f0e2dd87bb0f860ee476e84d505da3abc5fc88d510fe2bec75047c38b761eec2fa83f11de60a6c176883f1d6916ee2fa8ef30fa616ec77a46ff990a2fac77f45bb8bde1f0c3dd88410dfe0bb475883f10b76197642b884b0d720f722ddc3f105da1b842f388ad11aa222c302868b17f21b3c26587530cba12742dd8eb8908317bc77787c31dca20fe26d87e582ae361a3e1c7d30f760ee41768eaf1dc63b642f78edf09b62fe446690cd11ae0f1463d87d50f86073a3eac2c91d4105fe103817e8fa70bbc3ddc7bb0f4e17d43e98ec88d4f22b4455884b11a61a9c1e947d39d8e0fc476983c51d3e12d446082c90fba21342db87c38482000a3ddc7a70f7643642fa8ee903fe202c86683a91d451eee3d3915921b242441e2889d0f6f204c12087968ecb07d421b87648f4f17bc777479b87523a823c5cc750f362fe23c3cc651d2d1e0e2fa8ef28ef717a42f380851d851da61f585268ecb09a4230467189ce12f40b7461b860a1aea1dcc5f51dc1033e24e84a1079617c45e68c31019e1bac25d86710772105430d412f8e6204bc318913481530e841d6832f0d6a04bc31880a88ec71354445887f23a91d6e5ff875a8157179c09f80af04fa07e433c80aa8eb737e41f447078bce0ce43ad80550e0d) (ReplayFast.packedGroup 6 0x2cec2f64081831e3f6c7e984cb062e3f447ea80851fae020401b8fdf07e2361c42790bd190e3d6218bc4cb1fa6063c18b8fda8aef0ea47ac4081801e395c7ea84010406020218bc0851fae42747ea418f9faa3f4c0c78fd90be60c5c26580851fae0f2c2f68625058e15da2add0a30ab515de000888b113a215c2add09107ba1af40f9455780021a420c7c4cb1fa63f440c78fdd0a4b3f6428fc3cb23d5063e7ec80851fae46d472b83cb031e3c544fa81b11d7d0c5e18b8fd1099613a67ec80851fae0b540ca82c31cae0dd47ea83f3010207ec7b8835509720cea18bcfd9062e3f8427484df0be20f2c2f684cb010a3f5c28f84bd02de3f548da8e57082a1a6c8a8451f9c52127c2ba871d0aa90c5e18b8fd489df12e418a43179fb202147eb84cb0be20f2c2f68625062e0fac00090cf0b16234c0fd8489a11e1b42234cccd07e6213c8f08f58810b3f547ec811909de12242348fd9000213b47f084cb1fb60f2c042851e8a47462c09f408585ce0f2c2fc808505aa176c16183590e3e0cea277cfd909de046228dc0011ac913be7ec848908d200042768fe109de132c7ed83cb0a36147e7ef916718f5146e1e585f9010a0b5442086390bb5146613b88e914c5144e12883e48937230c7ac448980023f647e884691fb604643ca84cb09ba139c7f084891fbe31ec5fc88cd0892395c24d839f0a2618ac7f145138ba2070c2518b951eb1126e3148fdc891317d400087951fc2046426583cb15a23f8c605824b1fb911a67ec81190f2a0f2c8f580011fc2132c234447f89460632234cfdd08c7302c25c8fe288871cec8dd442b8002312a062c3cb179a30c42ca85cf0b8e031424d44199eb23f4c7ea8fd90b86202c8f083f302323f5a202c73d05850e8e16a85f90bb60e8c176858908070d6416143c78be2064a1e2c00118090f0e87286490dbe29aa1c6d0ab09960e3461a81050a4a26b21e0c54323f10e7e0b7844f0c8d0e363b08c350a4204121c2c2750002181a1bdc1f307e2155a01dc5230a3e00ea10cc13f04320bea12bc25700750c8679c906d087e415a180c1a701810a9e00090f4854b473c0b0425189ba0a820d8c2550dfd065e23e8682831b0fac3ed4111836204420b5c629028f00043cc40f3881a05ba065c4611c4a2932000c00101e60f0c06541178d16194a03ec07d025504165b886dc81e70f0c30140ed86fa1a1a074c27504e23c6a065c3c5023240ea062c7230aa902a628f85190939019e12a8066813b39e408a8f7e80e705bc28d80ba80cf05940a340299f7e39f408a8f82803323543eb8d4a802f09c43c3400186420f1c1e183c1078a132c30184ef09ce13b47d590470002005c00c904500ce4124039816f0ab600a482085ef0326092c30c904316fe18d43aa89c5136e252c236842b063221944f3885d0dc6100a014c4cb06420f0c30184ef1f5613b48238017003200a482240678786180c25c904100531b843ec401986420f0c30184ed09ce13bc00c85df00e20e342c140198786180c2fa8017064213b482384ef078e0f0482486cb0496410c5bf87551295005e1e183210c0613b482383c1002e00642fa84bd049601c48218b7f20921d5424f8f7513ae15dc07889688033005c2ad800107860c8430184ed208e0f041e28019208217bc25c90490326092c30c904316fe18d43aa89c5136e11b4289842b16ba100a00cc3c3208a0c8430184ed078e17ec37c801900520f0c00083210a4e3c8430184ed208e1b844d98513002e156c2778fab1b8a37242658bd713822064236819716ce10aa00cc01700020f0c190860309da13bc7d5862f0a861d2404e87290e6240647ba837b07ca04546be8e6f0152029200bc00107860c8430184ed208e13bc7d584e7078e0f04265816f002e411403390410df21b844d980730c5e0f940c982a108fe3c844918819031600647ea8e6f18921c1a04ec3c30642180c27690470782132c2df80851fd901ce1e183210c0613b400080672082139c014862d070900a61e19049208a0c8430184ed208e0f1c8218b7f0eaa00a2033c5ef0d3636da014c5fb0dc21be44f34017878e0c841e1860309ce05bc231800109da411c2778fab07820f142fa8017071a3dd408a81170496410c2c1904916fe1d544f089b7080a216c4318029138a157c215402988f20f9200bc3c30c0617d419084ed208e13bc7d584e7078201c4824849f049615547ba8b7f208604543aa8e6f189203ca000c3c30642180c276904709de3eac27383c709960f84000801702de10340148e6f1a963dd200bc4cb078e0c841e1860309ce13bc7d584ed208e0f8400080670bea12f43a686bf0d8e2fd4209801680cf0f0c30185f50fb2041436f802902de12f43a686be80531f5c46a86d30ea60f0c2438db9208647945689048802f1064737400186420f0c30184ef1f5613b482383e107d6139c1e384cb208a005c73791cb081a41048e9816f0dc220645fc855b13961f640c488d5119a044c3da88910c1618140fd830108d20a9c0398001124600e404e800501823c82000c3c31db603240148001012e029c07489988003164c1e18dc51b92180c00083c51e42110c8cd886f10be3f54431818d08560e7c0b5806680e70f0c301800d233a00e47ea80d503163c8200bc3c3208a0c8430184ef1f5613b482383e109ce37146e483c70996)) (q (ReplayFast.packedGroup 6 0x10c44d42cb8d4200fc7ac84ab05e23e5442184d71fb62c6c375855b10f242ea02dcfd50596016c7ef42cb807e12a47ac8295100e23241d482c9157e1abc0fd8fdb0dbe104c277418587d60b2a02dc00107923f5401f848d05d63d6425582ff1fb643648ac881310961e5c1ea804300b6061217fc4e30dd617c420983730c4208a418241858016003475f40b3801e089c8e5848b22ae11440598de481033f8400e8fd5007e02047ef82ff030a3f6c1a385b31fad0d1e7ea8001007e0f24007800b00863f7c355803f0792003c0058043095244742384185807e3f7c2548fe10be6065411382c5059a06147eb84d50b72425c1e74185898e369c0c242ff81023f7c7f08fd105fe00fc7ea8fd11fb63f4c254849a85ff3f540408fdf1fc20bfc7eb8f59007e0a6c1f584d505950bfe7ea8fdf003a131c20984cb1eb20b2e2fd803f059218f41e781fb1676423a040c01d01023f44100c00f006d02061658fd51fa608040408fda859700fc03b8fd4810307fc1bd8fd70792020409a42019fc200747ea85f1007e3d6425582011fae135471585b90bb2214443c83eb0c5210dc46783c31fb9080626381930996420a09ac001178d007600e8fd51cae3f4c01f81351fbe12a41008fd105e2458c7ca8fdb11f217cc7eb81930c4a0a660008726840300fc25482f11f2a23e47eb800122c607f40f99091113a189459d8192826b007472b803f1faa3f4c246813505aa0bc47ca8f59095607843f08fdb1fae103c1b941358d421b2472b8fd3007e3f441788f95026a3f6c200916322b222a445b8705094a0d1c17f86e510620b2a09ac2f11f2a3f4c72b8fd1007e08043f08fd7026a0f1a100c077007d04d63128074803b395c7e9801d1fc101de2558f58803b3f5403b8fd1007e04d47ef84a9084e3f6c2f981831fae00743128192803b000409a8fdf007e12a42138fdb00ee3f442f98d75113a179484888cf0f9a212c43f81f503e60f4c1ea829903f6080400e83eb07fe0fec3108f590dbe05a407b8f5b01f21b3c2af834906e104d603b8fd1007e3d64255813505be3e5426c87f5235104d601b80111d7e0b541618375026a10661068f70826b0004609407780ee04d47ef418387e60a6a09ac1fd007e12a48838b3b000207f401f84a903e6204c848884b113a17f431280c583263f5a03bc07500ee3f5c042c3c9010318a427e4077807e13542344075800207f45e340738bee158a01fcf59007e3f6403b82eb01020b840628fdb00ea003c01b8fdf093a12842b880851fae3f5439d8739099223048dd80730152211c8c58c35214604fc7ee919703063c5201fcfe1010a3f5c01f8f9509b63f640628fdb00ee127425181511fa900fe01f82ed1fa500fe7ec8077010201d40628fdb001e00dc24e84a10ae2128c0428fd71faa1324054837b03f600fa062c0811fb201d4007803700ee127425085710be6089c39d8739099201cc20b862080eb02147eb8e5700ea0bc41778f951fa603147ed909f10261ebc5bb8f58818b01d47ec8077010212742508571010a0f2c2f985ed018a1cec39c91bb00e61c8c36e40c585d604d4062407580ee3f64250849d01023f8403a8fdb11660cec7ef86e108323f4c0428fd71cae3f6c1fb807705da3e5426d841d18a910660428fd706d6395a19dc5f905aa0b0c2ed83750e420b1e3a7833a80eb02147eb8e5701023d6403a875d0c4a0cac1638fde8657085416e82d51ee20b0c2b2917080eb3f847e980751fbe3f6404085f31eb202147eb8e57079617b431282c79faa033e000884512b501d67ec808105aa0b0c03b84a1093a02147eb83cb09d20cac26d91bb1f2a167403a408181023f441778fd3019e3f7c1638fdb03fe436440590cd0aed0b1e7ec8077019e1274250873b097246ea067c2c71fb2020403b849d09420bbc7e984a31fa202147eb8fd50b060f2c0678bcd0e4630c2163c08105de3f4472b8077083102060408fd51fc23f6403b849d094602147eb84631fb60fc4163446380023f847ec80851fae0bb42928f951fba136c23142c78b72136c115c2ed1f2902067e88fe11fa601dc7ec849d094608ac7ef808109363f6a040cfd11fc23f4c1158fdf010207ec56f82c91eb102067f08081045617ec03b8fd9094212742c4803f0e7600348dd8ebf16761474163458981521a8a01fc3cb007e44cc351422b9fb201dc24e84a3010a3f5c7ea822b0b073f6c23fc1ff06f508ae7ea808108fe07ec115822915be0b141618375027e34447f1862b0b1511fe00085f11fb201dc250852d093a0f2c5e6862508fe188435b82c306360cac7f1871709fb30ec7ee447f9fb201dc7ea847f09390b1e0d88fdc8103395c0fe81f31026212c03b80851fae3f6424e84a30bfa3f5203bc07705de020203bcfd51fc201dc7ed84cb010a3f5c16387e51fbd0b1e04084cb00ee3f6c0428fd707e23f6417685b90946127c038831480ef02041778076831f06447ee41078bf62cea03bc0851fae02042fd8fd905da063c10e8fd500ee0b1c08384ef96761882083c4cb07d602a42dc84fd0946041a03bc00101023f5469e821d010a3f5c7ec82ed05ba3f8426583cb0be22f34277814d093e128c2dc83eb0082188430f80770d6e19d46888fdd18163f8a0c7ce571faa17ec265818e862f128c3ed418f800202147eb8fd907963334851889d0c4a) (q (ReplayFast.packedGroup 6 0x3cda3c7c19b0f211e3639e878d0f1d1e4640990d88f1f1bfc831478d8e4e415239ec73d0f12013c3888f388f131c9c7954787879245e23a7c47320d91cf60258e230c451c9e1e48bd48c7f2cd40c945ad80e218fc2d647238a5a12ac77283d51622109482d85ad956618bc2fa83910e860cbc2d6472180962e42010c021175916c625180710b611c7e182869901e915b6314856c83930fac1298ca50f0903264098e1a80cb059402384690f9611bc3d9870f095607ec1e990d301ee0fac0e4811300ca0324020471d8336188e4098dd8859f0b1416743198632188a38bc2c50a49077e0278e231026077a153c2710c520a9a2adc2550ab51c5631a84948e2307fc387ce23102607ca383c4e90b111c16027805c87d318a41f446ff83fe026237cc61503e51bbe25a8b108dcb18a40278146853718a412a829b039d1b8e16288b68dbb095424b46cf89b6167235ec6950ca1106616484188b730b242dc40cd895a0332357c27b1f2d1aae37a85888cbb0fc432e40af889e02ba06fc4e709ba05bc128827b01be301a03fc0d900fd1a8e21b83eb078519c61f98474869f431434781190ce20d3a348cc79083d19ae26580a0881705bc20580c48c8f0b24299463b9132107a2cdc80908c504162cd81048c732fbc6bc4635a1be11a230dd0bd064918560cd88128c17000c426400180021eda294c0010a51181e000886a819b000406646058002209a051c0010145180e0008a5a8bcb00043ef4099800202622f1c001216d172e00086ee8b87000440645bf8002282a2dcc0010c2916760008c7a89f3000427c43b580020ed22cac0010e21141e0008506877700041dd405d800201722c9c0012299162600087be8b0700045f44577800231922b6c00115b9159600087908ab700045b64533800242ca292c0011641144e0008ac689fb000456444ef80022942274c00118a5133e00087168993000468d449b8002347a24bc0011921122e000878c891300043c4446f800242fa234c00121e1118e00088a488b70004867432580020c92228c001113d109e00085e4883f000444e40038002000a20cc0010ffd103e2f786eb0e86163c360833501090ffe03881990b950fee138851887d318ec84990dc879f07ec847438f89aa21f2167c001071d0a6e40f90dc849b0e4c6fc91ec8457094c2b0846f0435066e0008796831f07d40f9826903f647b40c887530dbe1b3a083c3f10d4d031628983e6810b18bc03882cf060a1adc34e80f517c6097c88c408187d61e1203bc425010100fe0ff813480430b14572401d818a00fc7ea801d1fc202147ef84a900423f5c26a829b030638ac3c583eb1cae21e47ed821d020e233c24440219fbe3f8400e803f0daa00847ed878b09b208aa010c01d007e3f84010821d1cae0bb47ca84d900ed0086010818e810b3f847ea80851fae00fc26a819b007e135400e824d1cae08740108fdd190a3c54026846b06f70fac2b040218c520082126c03f09aa008417f885521be234c24b86d30a5a1d4c387888d1fc50216042802083373f6c0cd8f5880ef20447ac40219faa000400e8021007e01dc7ef90cf0bca437c1268fd716160be47ca424d852a00fa010c001007e3f8403b8fdf0952433c86f80211c563f5a010c001007e3f8403b8fdf064a42f445290ff219e228c2548021003a0f241bd8fdb04ee351472b82c5001e2fdc6a9800b04d2094c021824c86f71b5446383eb06dd01de00080210bf200fc00e85631cae0dec7ed8401064a42f403b83d286f70084195801c85970b7420c414f829e21da00cc01923c900867ea80c5004106161f987da822f0b9c30d40c585de0072010cfd1030a00847ef8001114a20242bb408184a6086a010c0011fa206147f085f501023f8c0108e5705963f7431680c51fb6229419288091122072c129837b1fae2cb41f88425022e18221bdc37b0039031600e821d01890b2e0008fe10eaa0b2c86788a511d620240e682c5078f0b0c2ed831b0e6a1c521b8c00103f209a422d8c9b181500867e88fe1030a00fc00e80211fba0dc47eb837b94d20d2478a43719116215c17f434980022b6a010c00101023f8c2fa803f076a229419288571096202444881cd03960b1412982ff1fae008420082771b5a182430584a3084a1a2c36f88730ca50bfe26a8ccc8043000401f88a51012073444f8bfd219e234c0408fe3076a1ebc3aa86a118161b3c26584cf0ada0fa41f388df086e0fac8c6866b18e2008208ec561023a06420c2c001007e3f840c28fdf219e0c9486f90bd1eb2348c3f98fd6830b00040fd801d01023f8c0c28e5705fe3f7464281f91e2a09a413e8283009a428418d8347860a0b0a17fc001003a1d54867889f11a62ff41658fdb03f607e4134841e8597000401f8c0b099613542638fd6830b02047f181fb040e3f6c0c28fdd018b15841f5862d0bea00fc30880c4830b000401f801d113e2ff405084cb09aa3f5c0fc87f907d102860008c0a810300fc56880711fae128c2ec405b89aa0fdc6b68d6e803b3f4c00e80811faa016c00780371fbe06147eb80a105fd0616000803f001e00dc7ef83c9052a459c2f2405b807e3f547e8805b1fae0b2c7ef8f59030a135c17fc2f11f29061601f84a9059214cc7ed81852155028601f84a91616135c050878f10f2220478a84370fa24244204810903ea) (ReplayFast.packedGroup 6 0xedc12988a107d60e6c207812501a60c4a20bc0570192007403887430bea28c44598c3685473dd41518015082b01947bf8417081700740278710854708ac205801d00aa0a8c02b841488170194205822a88ef417473f82fd1de911963a7905688173dec7bf8e51009e0bf47528b1704aa201c3fe884b10fe11cc3f98b388227044c2d04337866e0a2a14dc4e70815019625c806482e711dc2be85c082e3308c8e5841302e1047614d811c80ef06843c9406582e601dc03280211ced05ce03b81731cde0084032417380ee05cc032429b83fa00041228241159905ce20b84ab02662eb419c829b060e1c0c5ea87b7098a0b6c1ae874b12c205cc4ea44178042394209cc13909561fd220ac0c91ea1103e1cd8785022607ec40242a38fbe3a9203bc22b00ca01dc5d682c50536103c20b841515be3bb40fd82a31891105e5d682c51db6312441682a381aa00345d68307067201541514415975a0c1c162833900aa2b7c0fd84151892003406a82a2882b032475988f307d610ac2b08ef0881f2eb418382c5067201547528c49001a035456f81fb05471e1445e8417082a068445886651756246214dc7171759032619c8bad00aa06848e8835d123101de5d682c5002a015403b871709621c9c012c025175a0c1c162833902661c0c82a8de11dca12ac00680d5019204f445e81fb0fea073209ecbad060e0ba43ce40c9a0b218a40648adf03f622f2064c853116101de00a87df1ef63a94611804905363e02032c0c900ca01dc00e822b009e0f2c0cd813d13ea39bc207888a827b013c0cd882507963b6c12a870d0e79032600e804f00ca0f2c3cc819b027a03243c6413d80ca00741e5822b13ea066c8f5813d019241d477886ef1f0104f62f78003109a16b4038813d0a9212ec24c869b054504762078146810307ec0404065803a019481f804f0336204c06490650bde1a5409e81f503e609a40fd856f023904f631780710e86128c09e864e82e3112c06284ed0386150c2bd862f0e5205c439843b7811620bc3fb407780ee08ac00e806509e611941db852707d60f2460790c50a2621341e984a3038632b43eb43b78bf639d482a81fd076e259428e44f380ca08ac2328c230fc9119628584458e0a0072207c603047a16f2189c2c50e89063e26a84d71f650196032801d062601dc7ba804f08122204246844523d63eac0c78afb208e103c8224445809e388c06490428627019403b8f75003a013c2048881031e09e61789046831f38ac3ac81d1208901de393903a80cb00740c7804f0456025c03b84090f32388c44080c900ca394c7288cc1197a2d045e784d709560fbc1f68491170214dc1894065809e388c064870f03f610244268881088a12ac3c4827900ca0f4c7598ef507d62bec5a68ef2888b3d447c0837b168101de222846509561c9c0278e7500ba2e04301807720b111963938f7a888b013c11584450e4e08ac0018279110221343918a40888b013c7bd91cb00ba114c7c0418f803a013c0c781fd0e1d063e00e804f0a4210243878e23109a07ec064818f1ca239ec255837b07a5063e0278e230192204c38781fb0812235c426822b031e1114255827907a60dec77844458812213404b8d351a623a943c283eb07b611ac27983d30b1a119422284cd094e37520c7c0651f020bc40c78f848a4314843938e748a431c9c115801d0a42013c7bd8ee504f312ac13c8e2317022134403842507a607260e48a008a431c9c29047fd878a3e02290c48d0bf63dec2558a31058a0b244b28d1120b618bc038874305d20b7c360813f0a421a7426085790c9d18e631c88368f1313543c447f9852238ac26a83eb10f221444678437078512c681d8edb096239ba3fac495100d1f9625c90548faf12e47be4495909621fc1ea83d309261f5c24a47df9ca21e1c7bd47d9831246123ebc5850abe14143dfc46d00551cbe02688fe8d6f1c241cbc7430d6d08ae1158397003a2eb416287bf116e3ce43978dd88f7f2eb416287bf116e3ce23dfcbad058a22dc82b83c9175a0b1445b8dd90042202c73c90cd1892073c12a8eee83ab17bc3178743186222348a881d50c9d1ede31780850e860e04395422b897208aa38ed19f0a9e0bd45d68339025e0c1c35bc74b05b508ae1cb801d04561c7479b8bad058a1edc56f81fb1e4215840c883eb0d6e3cf408e883905e23c3a35bc6b700e11ede79d827103ea43ec2c48f3a8f1312ac238411b8236047238ec04d0e3908ae3c485ef072e00742988bad058a142c239903b009a13a429985e3109a08aa285c72720b10e5e30983970a1505fe370817e8f670fcc001846b109a132c8d085fc8f3307f437c479789723ce23c6d1eb1cf50f363188761079a15ba39ed1eb2085184e025871c872f12e41cb4467985a30c21dbc2a720b10e5e39e83b7072e418c67d878e872f33ec233848b0336032483285ef072e1a547a690d088cf41a467d84668a631ff42c444678812122c0cd88d7212203240c79064845707ec11543b78e7a0edc233850b9e72013c3c74467809e388c4098409109a119c79f813317aa3c84207870f1c363cf40fd8f3b06f6231a233c4d51a0a34040278e23071e30ac23584710a6e14c4233850b107a21b40648444876f0edc39e439787d60f6c235843709960e5c3098c348e3f18bc38f43b7876e188a39ec78d0e7a)))) (q (q (ReplayFast.packedGroup 6 0x41c402683850dba0c6c77a82c314c20b142df8e7e8627046426580e50e3a0c4c7de80a11f850c4e189871d0a1641e2189c1190996028429b40d38bde034c18985ec8a6f0464265871d009a09d43148f8709360eec7408a611ded13c682180a12091039600e80e51e2e11347cc40e5803a03942788f3b1e4208ac78d8f410c4e01d45a88e4100861e1c39044f181ca13c228dc707205913c6278851b0096149631581468a37012c83c851b206513c6010856d205903961eb82ef0232039479f844d09e1039608c84cb0a4a3cec0508f410e82013c0728f3d0b3a1e5a072cf0f0232137426586cb1e12039424d8e408a4b046426585250aee3ef405084b91f85149608c84cb0aee3ef46498fbb014216747e18ad11f7d148e740916320e5148631585c28a331dfc30e450b8c560d22115cf1b04563c5a071c0e304ad03b66968bff01d913ce2e887390aaa127a276cc9d02b9110e25084430939061e0f4818703d513962c18d6701310e1e20f8135212207fc1c381f4842f325421340e58232139c26e81170782085c0b7840d01ca0102258cf6701423d82227c2dd05ce0ffc09f835f0e110e7e08f8341055f0b4410742a79d12126c7c740e78b3a3f340508fce815f045c1e080ae815733c4291405f8d261e5408c84dd05ce0b7409980ab181a3274661832d0d960d7c1ae805f196a05742a2844e814b04fc13e80a480bf046427384dd0d2629841cf82af0ba20a9c073805e89330a7438e4481877204ca227c3e707ca1374227447f80224672232c5f30792085434781f90f2a0cac16e85ed218e18748eb82d1077d02ce1e4800f0166002a22ec01d089b04642658576874708541d144298ec220aa153c5c5054d08661848218884317bc326441786a21ad220ac2c91645103e156854088170eb42d543c58b8a0f121ffc2e70d750ff62cb84e487f30f2c61d40f58c5e03d2187c30f0ad1071e15686608043071c01043e984da046414dc4dd05350d3e7d380a11f490c4e2ea831283ef1a3c3ca8119069e431c0fb431387ca117423e83130c310a9e2a282a7093d0f861f08bd7078a19521f0cc0d04be099c15580a4878b15d4035849e83ef07dc1f083c50cf643ba1e2c3e103f20f14307867303250f1630c868283ef0f940fb860d0c2e064c33a81f883ef440434081f70bce1872189c2e705ba0c4a1c4c389076e02847e58e8709363e321dbcfc91f16126c74243899f8e3a0c24d8f8885670b9c21185d10902121c15982c3006a32d4210808903f10abe17382dd0232327427384dd05da10340b78545093e15f40ae8379065a08b400280a5055e1bda159c2dd065a08b43a8865505660aac0fc43138be2187c10c82d319850a9e2be837884db15148fc422f83360ed20f7c4a30cb1034e02985c502f215141bc40658b3a3fd202ec0d5149900961389004803f045400f402180420094032904080430084117871d07960194115827900ba1134136405d804208bc38e801d008e11bc3f38b09109a015c13c80650a4a3dfc16282c903de0b0c8378b350bc216b2010c025004208ac032871d003a013c82b8f7f00ba144c820906d01a621343b48c8680430084032906282e7153c0b991b884f30fc43c88857109620ca136c7b3027108be0108065004a418a03bc87100ed07be250849d0a5a128c8718c8d146105160ff80010482091446d41399dde27d473c40818092156a010c021010200963c7804f004904ce1e4824a810303f4032822b208207bc0408bad0672293c162852515be3bbc0fd8123801a035445e4081810207bc032822b003a11342898b410e1e220442683eb03f62c2c3c2906f0b5a14b4104408180ca37dc6f9822b0e06415c0408133175a0b142928eef05fa3dfc09c8e788103019482b801d089a144c02e8881109a1fcc0694025803a1b8c5d64021804a051404081ff00423eac1f8879110962bdc1ff8fbe8043048c1178e6f0042102a117c47f09561052091c79110ae0194115826d1db627d413c81ed09aa460c1ef83eb086e0e6c3c2812322fe08ba136c7911096215c0ff83f1101e2bdc178826c8547013c00e426d87fe41ea040c0651f763bbc04082f120e102060f7806504561354136906d027a1134387808108d509b631482a7010218420a2c14500921c420a2c06520823eec178804920e21e247bf4025804a051411dc2f11f55051601282a300ca411c820903b03fe0494461904500e217d42ef87431166410c36083890b11049625184ad00e24112012c2a3004a12ac032822b024a0bc47dd81ff028a3acc17e823b1ca505160ff804904aa0fa445087691f7904961788fb6804b0a8c012822b024a09b417e81451d6509b625581ef03fe09b411dc4010a322fc411d88a084db12ac115870308ee330465e88c31cfa09b4213840b02661252136c6290bbe39ea0f7c0651cf207f4010844d0e1d0516032822b1dde03240ff87a30e1d049603284ab0456015c0248255078a049400e8bad01920b147de87690b6d049612a80490956025c0b28a31058a0b24161831b01a607fc58b88a11002201c1f583f907fa42443da87e90a4e07bc5b790b121c605146ff826d085214dc3d240d3966a1192012c06509561234115905d20ae3edc46181ff20b6105c0128e75080201d428c823d11410096772805120ae4174461905b03fe009406a800d0b6a) (ReplayFast.packedGroup 6 0x126c7b741b19f52126c7b941afa03205ee03284b9008a046414d84cb05ce1d6c04681f709e2034c6e782a316a105567c3849b1f85039674080a11cf5034e02a8545065a02c60bd815e811b0b7410c80b1027d01960468fe900ca023402286a51b9e081c08c84cb01c901960468fe90e3a0a8c046804502321a940d884cb00ca2d44314900480cb3fc423f8064816f20fc3e9408d815e01140d7808d016e35041af83fd00aa034c229852718ae0fac0548423090e21c40768155062e127a069cd4108c60c94404845f08ca034c224446584aa32ac81544499da6112476740d39a82109c42580d308ca1272069cd41084e212c0698545093e119625182772055117e1928e6b1cda105472743fd9a82141a1afc1af011a02dc05780450792141c02a919b04da004c1af8c3b04da034a1afc045094212741fe84bb02de0a8406c80c106fe30cc69640d3808a015426e84e704a205bc06c80c301820dfc696828b02aa052c155849f01a6024205bc04505ce0b743528dcf0232139c26e80af040e141c8cd82b307ca03142258bd70a8a127c009857d04be117c05b80908627011417382dd0232139c26e86a500a201fc1ca825f090213cc6ca83c50ca9081e28380df808a0b9c16e811904da037c0e0c22d068d02f602282e70232014403f84810ba20f1405e408d835e406402281190d4a132c04680af008a046426586a5208639bc82480191ee906be05784650e3a0a8c0d7850680ff011402884dd09ce094403f816e835f18a40d78313205906be02286a5036239ec83690750802081c353412f808a0b7408c84e705ce06bc26e848107fe04fc160835f025e150c0e088710189120613d840f03f11196022847f08c906c602281b1023111fe314901914d2410a232c71d0a0d06c61e080df022d02be24b80af098e01140b884cb0826308c6e785ef079d005e3aa8016815f125c0d88465008a120431286290c56400c805900508a6149c62b813307d602bc265847f169d120602282fd014612042158ec488cb011417e8465004218ac77b82550a41119623190fb008a10ac86c846520d906c624b804505fa150431b851b0c6e0114231880921f615240d88b1708ca41322a4d0d91dbd150624b853780423fb2290d15920e5146e21584651fe5125e02284971846131c2658171017240b405090328173104c8e584c7008a087469e87c70171125e079804505fa3b2c7f490190b46095428d90330c56125a28dc04505fa168c8158ecb0c5e1b74314902d08a6149c62b813307d602bc265847f172d0f86164860681e7011408c8a69016a365407984e705ba0b9c2e883e0860b297c23140bd860a12f405e43cf88c643ec0f983cf0d2114466e785078546051a23fc783108d1196229862d08b6118c46990fb156e19f2226c62b20fd103610f86b287d312d42dc424984920ed2172c3e90089070e0248ef481e703cc08c412b8dca0072079c4e709ba011407980c4817302e402040af87d610341e984a3038502561bf81ac80bf12d42c04045808a017c1e4844d015e02cc2328795012a39047878f09022a01f42038f3f1e823cec087828d0eaa03a455a40af808a1e5479f80451e7211343f5805f08c643ec0578f1b213e39040a3800f0086350a057c045015e0b92022c3c9008a47ac23f8dcf0b86017c022846502561a4c7d0412b80be011405984651cd23dac08a847f0f2a03f41e484e9116a47ac8189033051a40b408780e90eaa19bc55a84370a2204aa23fc4b9008911762229076808b017c1e4840700890e8e25187f0808b01141d18dcf0b850e8e02283c90932184c00e404580be0f242038044870f09dc274884c808b0e1c2268795208e41dc02f879520fe189c231842709fa476400e804508fe3bd21c3c05f0792101c1c340ab85ba02aa1c3c44d0a360b96364805f0232132c1738dcf05960e1c050869120da1b8483a42cb85ba0b941d182ca889b0ebc02f4385809a066a0ffc4cb023107be1648f6a821f2dfc087876e81a710940f7408d9f5e02847da405f81a6017c78b808d03fe08ae7f48521201507fe80582ef0232402426584e71be207dc31585df01cb400c2ce9006811b1a4c7cc871d08b9017e06983c900be02348f580af1e363ce40ff87eb026902be17781191e7e132c5ff87eb03ee177c79c859d1e79023606983c923d6017c11582ef1e7e034c0578f3d1e423ce404688cd082a3c2202fc0d3079247ac02f80d301ca0e14839852120550e1628586ff2065017e06980e50d260bbc08c84cb17fe07dc1c2805f1f810e1606980e502322ffc0fb85df09961a4c1c2805f8aee017c00e4387a0e6167483e43859f863eec7df862b0b39039638e8021003a012c0729019062712240108473172e12e481584151ed5039638e801d079211348f5869305de3f040578fbf1f5604642658fbb17f2233420a8f50815f1d5c05740d38d26039406990051e2e0c4c7f4871d0a0e402a189c71d2016401417781190cd64022069c31301a61e5479f40d381a60c4c3ca907681a714c406983130f2a40c2189c0d301ca1c741898f3b1e363d0431380a1070e01d426584c71c810c4e383902d0a4241e2069c0e50e3a0bbc08c84cb01a63cec79f80a11e81034e17780e50e3a0c4c83b907f0c4e0e1402682ef0232139c26e83c90dba034c77a438585de41dc38e907f0c4e)) (q (ReplayFast.packedGroup 6 0x1341ed41199ff6054c08c90030c56402c8008fed07e23d742d88843052205c208cd0031fda0fc4315900b0e3a04620fbc3f109560a420f0c04708d1054e7fd900303c240047f683f10c22402429c815283c3400c0c68fec835f3fdc7b288fb202506361f880ed172505ee18b849c82e340240a9c2f11f3104be25587da82330a8c07240f387e20392076d1a50fb5039e1fb846a81cb122423590bd0d71037e7c780711f21034e62b8527095632ea016c695005a086a062c60103f102e667a8146816f028c7524091824a3dd2046c255049d021e3c58f3c80ff18ac83e404589563d72009c69300250096837907507f639f2009c7950025005e7cc807f1f41004e02281190996005c1e48025002645740624013804a01140098119053617441e28017010e411c73f90091f823e140fe808d20f60b2425a89a8811b17c417284bd0d8e0a8c1674087802e40c4022801700260464265802505360b9c04680d3054602f2012c0450026046414d868f002e02cc20980b9184605c4818802505ca1172012d0c7016e1f4c06983330b760e9a009c013002e01141e4802522ba021c04880df1cfe41c47e0907b24023e1206fcfb3209e3b8c7bc8e730856080c2c990530f5a30f429340918122009400b8045002640c416e81190d4a2e6c0bd82e71b2a1374273813f09e630340b783c517ae1952048c025008a005c0729030810f0924012405f8c6e051a012c013002e017c012809101be39fc8388fc120f6021c7c240dfa0263e6c7b28e632402405a048c025002e40c408c84cb012203160e180bd9cfe3f0424d8f848123046427384dd008a0b9c16e86a5004a004c02880bd072a0c4c12f82b307ca03142258179078a02441b18654817b1c740974087896a229a02fc017208d004e02f8017008a0f24009915d006e0b5400282c306ea01940fb82fb04da0c34818844702a6128c25d82a1010e081c265904703860edc8b1842b1d15019616a82c306ea0b2a009c0171f82005c02f80132062411c7c28e7f03c241c2009c05f002e01940098d4300863f0408c84cb1f0a126c73f406581be02f202fc201004b011400a801707ae03cc818900908ee0204838401780be07b40d78045079200948ae80170d1e17cc08c85ed0536189407390c700ca01542a280d3093e1d7c2518333031a221c33b8620813b0fac1e740658be60f242f686250a0d005e153805f035e01141e4802522ba027407680170362118c192841f21f642f446780651ca63eec7a88bb91f7d019602281ff0486132c62b842b20da019473d424397f23bbc73c82511efd005e04e82a7004a011402a83c922ba03b402f81ed035e0b54136844705860dd417d83b3061a0a2c0a984a309760a8404386f1040e062426580171ca6458c7dd40178a460b1c00b80491de1027615381af004a017c0fb80450792457400e809d1ca63eec7a891fd1f7d02760278045033611bc40987e703ea07fc0a3809d0996315c250852d0e0a090c7c090e31de102760cd88d509922fe404e41ffa0de427c73e41f783ee07fa153c0250493003c1d78d430086051c0d8c4471b9d017e02283c9004a457402f868f0be602cc08c85ed099606c415340e7897a05f202fc025008a017c0bd83c922ba03b40d78447205a3b2c124903280bf01141e4802522ba0cac02f80e703fe110c26582a79d9601247d08f6b093639a2073c04502321a942658dcf003a013c01280450d4a0b9c16583890b3a039c15380a11f26126c746405f865606bc02283c9004a457407281f71d9640bc8158f6b1cd2012402f41f7808a039419d81f709410cae0128073001e0ebc6a180430a4a40ca163cc5f08d106be02283c9004a45740d780b30232132c76d8fab1cde3dd4128c049093507fe16a85f90586176c1ba82c6835f07fc0d78045079200948ae8edb208239bc02482030df107fe0228025001e0ebc8cd803703fe4114820863709961672103c49d0942011416a84bb05860a840b78c3310e20f8a0ffc4a10676110a0fbc04501da00dc16a8c77078200141618375068a094417d80c707660a2a0d7c045004a06bc34785f3032640640d8c5f305ba08548b88b9b06561bf430e8281027e0b448eb41af804a01141e4915d035e06c40fb8ec70c6e028a0fbc04502321a9426590491f56410c7ba80191cdd06c60399018835f011407290188303168c0a3417b85ba2e6c11682e70f5103b61e4849881cb462c16e82e7015f2e6c09f407f80ea394a032c1e11f0100961e4807f23d603b408c84cb00ca02bc0728e5d1f3212c408a80250b4103966e78119099601d407240ed897201fe03281ed015e01141e4817b08a6149c62b80a90846121c273807f01da060461d80b68303121c0c0407f815e01140bd85270152108c2e8848718ae114c03281ed0e3a18c403f86810d0a1d9c13f8d2d065e1c6c1338cb483030ccc3b88db882f702bc03281811b9e06bc0bd8e5c835f01940c08dcf00ea02bc0c081ff01c90606057806500421c7400e8181035e06c424e84a30e0a458c80841b180ca02bc010871d054606bc00e84cb1f321c1424d8f60835f10ac7304181888a3fca0bdc42b069a04d2032c3c900ca47ac0bd8065015e12e46a0804502320a6c34781af03620b942a290c70fa6127c19984a305f60c242f781810fb506c608c84cb054639a40d8834f0142) (q (ReplayFast.packedGroup 6 0x8be09d8c84835f0bbc05e8019035e358c28382ef054d06be0d7862f031208bc314906d20ea0bb464988ab1f0108be26a862f0387109c22d887f11a623fc56982a2835f18bc0c482ef0bea01c43a188b30e121b020c4c2ef0d5e113a0aac513003902f67fd804500320bb41778c85027613ec02285b1098a3e6426b89cd23d6402405e8e2a827718c408b85f50e861a6428140bd90f2233c05e41298c52410a031c74b00c50246251807111ba024205ed0092006401c26a8bf8814308e44c7406d85ca4032033c16b20c900a601480f8807b18ac1a6401980ce3df400c8a6900ce419400c8a6900ce343c172806d054600f2036c2ed05de41ac83487550b120dc422d880903f623ac1d481cd20ce0b142fa8cc3078e0b9c10c4067803229a4033801d00da0bbc7c28f811f0e14ec16582ed1ea101b600c8067003a29a46e782a305de01b429d832905da02840ed846921be290482340a19f82133c7de406d85de41fc176806d1f85019e00c8a6900ce0bb41778f851f023e1c0508f5080cf00640338a691b9e29a417782ed017a04ec09482fd02aa410c635907682ab0bbc05086ab1de9028626c80a0825304ec17782ed017a04a40c48155035e13641598b4b208506be08a82ef208e12ac45490710d5e0d14262907b052a0b2440381cf157208fc183822d1579062673f8c6b1cdd05560aa84d908e208bc255904282ab0bbc82388a907d241c4171907a82770bb40378faa817b3f0c83f806d98d64122033c01914d2008e172900480330bbc00c905500320bb47bd8ddb20ba3edc48384ab207500661778019004633d4283403d96a240fa011c01902da0a8c011813b050a321400e82ed05ce07ec01e81bb00da18ac29d87631f0a019c77a406d9dee46ac036403d85da13ec64281fb007a02f426b8fc0807b135401e853b0412276c1af413b8032144201ec4d51d020bb40aa402380320a8c81b82ed04120e3c7cd401985de006401180b5050a34f402a813b007a33d40adcfb9207e41a42809062807b0b9c0e1803d031218ac0518edb1d4a210c777402385de006464281fb02b60bb40d78cf50046093673b903f0ce241a2011cf531caa3eb444583f3064a1ebc01141af80320bb414283630c5609340d7435f98760e2200cc01905da0bbc832906b1f7241a4189c4db01410b8e357834483ef095432341c185de41a200cc2ef0032373c17681c309ae07040fb853909e107de8208c6b1efd06be0d784d7038207dc29c847507ee39ba0fbd0411efe23d473c41c39f763d447e081f71f5507068388b93208d04ee171813b03f100f6839907f209207dc7c3401982b60bbc35782ed068a006469e821d04d20b740918dcf007a135c1dd81c11ded00f601e8fbc8033373c02a82ed05de1abc1b1801904d20a040d783bb03850b1e2b985508387135c17781c103130b741168189027d070677a80a11de106be7e08f511ca63eac0b9c4d502e5006617781f905ba08b417381c1043207ec00c8389031305dc0af81590a5a0624189401986be070c13481af09ae0eec00c8ef4838707e416e822d03f60e2426b82c70386012400ccef11c62006475242c7858e02f21c4cfc11ea23efc26a863c86c73a047e1904911ea3e1a1afce811dee3f0c7c381150092135c264434f81aa003401c41af87763aca0add001008a0bbc176834f02b618ac44b845b217a437c0d78e2b1eba12ac7f6434f85de0a14126415b9ece3fe480a88431f3904ee02a81a102b602fc09d803109850236024808c869b012436e434585ce0b740e0433b89b6426c0b3403d8c52116c23190df007a1bd474d41498292352a195c5190c3d00f601e8afb2176028c2558ee0807b00f42ec86f51d790c7e26a831e862f0fc41f98e788627135c7b6430d8bee0834329415b82c22e940ad42e58cb6011414d900108563fa47ae8fed0c5212ac17682ef0d3e3e62163c4d9058e1f640ed42cf89fa143a165c3290e490ace26c8018854f18bc19c8bad05ba0e5c87c42a189660aec6ca42038406026214dc0131ff509c60228ffa849f152c22b417b894612a4038900682e70fcc2558d2e8277165c2a885cf09e90116022900481db0fcc04fc41f214603b41ee4045808a3fb40b98f99013e3c5c21f82750aca0074298871d1fd2402c177900909b604ea04fc09f0e3a007438285131fd22164177900909b6361c25c9002813f0f2c127900b0c5239741f9829b1fd209c40bd84cb013d0a6e177900909b633346138854849f27d4761804923562faa121c49f1b3212820b9c2ed0485054e1e581728227093c1ef405d887e1592022d005200201740228fed02a63e640b58049009a135c7f48ec31e2e09c404f83eb02260e6a0a9c62902d601240268f990a723c5c8018ec301aa34f400686f680bb40040228fed05e204ac7ae900909aa12ac428816b086e10fc0248f1700ba3b0a065c43f18550116802804501963fb48008e5d0546447c7cc40cb808a3fb48008e5d05460fcc23584d520120be412140459fda400472e83f302a63c5c0658f99008a1f82065cfed1cba0fcc80080cb1cba0fcc15040cb89aa0a6c8048fe905ee09c4617843701950a861ee885521be0114249429b89aa0be4804425189521f6a127c85709dd04be1f9812e849318d457d424388563fa2103c049033508060248ec283ff18d48a74153887e) (ReplayFast.packedGroup 6 0x2348f58c9f01950236015805d010e1c7404283cb23d602342269047031a41c2046c3cb23d618b42f683f909b602b42288427064a208c42b90cd02ce02341dc8a61062e4114820817f1cdd02b61768013079618ac31b829520e6055c0c44087809a00ac02e80850796021c8f580ac8197109c7d5865d1f7502b61768fab01e63eea046c255191e0232043c02b00ba02141e5801d23d615dc26d804d20e203cc823405d85da00ac043871d00ba02141778fbd1f820d2c7e14087810a007402e82990c52156202ec2ef010a00ac0438085003a01742bb84db20ed021e38e8dcf091d02160158085010e004c0568ddb16f502b601580132075021e38e801d00961474009903b091225941fc905b082a3dea042c02b002605aa015c02b1e6e00ac0e080cb010a03f405680870d9200ac67a824d08ea056c10e837a810b02b4173802b009a021c1eb86c901fa13ec26d812501be2eb447684370f72418c5ea8393010a046a06fc0fd003a06b40c5846b12f20fc45ea9062815b02b4065c02b035d02b6015808706520f3a043c02b0382021c0158125009a029667a8b50810f00ac0d781250056415402683c90e4e2b4483190670dc2021c00e8bad058a1b9c73b8c491efa07dc776408789fa122c45788d7015a31f42d7402b814a037c04380a5005604943f591750bb100ae05280cb014a00ac06fc2ef1e7d00ae04384d701fa0494173870307ae029436484fb0056196c06f82a306720b7408186110bb2107c0e183ef07da129c3e881b70e59040e69482470482097c5ed40df89ae1f0c1c484708057340468287411e7618442ec887506ae1b941f783ed094e10ec0154087814a021c065c2ed1e1d021e0528125010e1fac17780cb05de3cac79f83c9187230ec79e40cb814a021c09280cb1e7d021e17780a5024a3cac79f84d90e4e2b440438f38819717fc6358f08814b0bbc05280df024a032c026844d16a1032e06582ed1f81032e02684d709d2032c42c888120ee2cfc585907120f6421408b40df814a0494177804d20ba44fc5c140a581be13540928113014a040c8fb862b05da2e4c1a68fba8207142c08140a5809a044c06f84d5024a1c0c1768103014a3efc3ac8f50814b0bb409282e7022e0eb41d980a506ca394a081c04d09aa040c274810911ae1de43be86cc821313543bb83c50fa2062c0844113809a08f406f84d5024a044c0ed829985da3ef20edc04d09aa2f3c3e1847103a20a6206fc12501be076c1f183c1024a076c0268b830a4a12ac7c343e389b20f8c02683dd08e10f8e1e4804d0f86051c14acc3b00fd076e17681db1f6e076c06f812508e60f241768b3d18763efc2548295119235141648f50878f01341e341db81be13642bb801d06722eb4162804d0c62076c2f1852d03f6339c20b43c789b21ddc319846881bf037c6e783e281bf049406f83c707c701345a8812487bf086483e43dd89563dea1e2c4d708e2076c2358c2b094e12941f6843d0055037e2748881009a1c0c3e191a90e0e128c25580de824b40fc0928f2086bf47ac820412585de0d7c1e283dd05da063c7d59047009a1ddc46790a3020611c40ed91af230615746e4843d08720fac36886df21ca04941ef904087bb01341ee80cb20850f7e1fa8bf922450f76176818e87b718a473d43cf8dd241921a6c427069a116a1e3c2ed19250d7e1af8f20878b142c824435f8a1641241af903b0e4e40fc1768fab07920bbc27488d718764104822868d208d0f061768fb687770e6c1a443b7a00613a41d4c84d10b220d21d3c045201213a4153c85911ae0a9a1cdc62b20150e3e3148ef08713128c1b8c0711e790d8e26b84d51f810d7e0948348869b215c46982a6865313a442c42e38c1617f20eac69503a90b2e18d82b384a60c12153c4d5235e1a8c8c14113887e044a14cc43f20e908f66e7814684673a041f99048845f362c3e78b9e82d701340b5905880c718bc03142198096456a0c4d07f20be41cc4448fc282b306840ac417b896a28c205ed19f2372153c0d0815309d613843cf4019803202f45348ad10c5e05ec1778727089e09ec0fc81fb20ca41a483390630c5214a20bdc0bd003229a431782ef089e09ec0fc81fb016a1c9c1768ad102f6062410c84a9053218a46b18e7b220e41b210cce7d0c7e3efc4548f82831302f400c8a690c5e0bbc227827b03f207ec3938ad103da4104822904708fe14a20bdd00920063fb472e900702f6441a09dc0d70fed02c62a381bf016102f60c482ef05da13ec05e905505de41a400c821905de3214173900105da0b740fd8fb9045e029468882c5039a2004851813a845f006410c82ed050a3ee426d90010c5e291434c8685086e08cc4278857219a08f44454189817a415400c862f031202f411782ef01fa4194314815a845f02f40d7c2ed1f7104ee8349063111240fa05ec0bd003206bc642813b04320bbc82e82ed1f6e136482b905b0f1640ea0e1c6d3119e107a0d7c0bd003218bc17782ed1f6e417487084d9038502f61778019035e0bb427d8c85050a0b9c05e822f043208e43a982a705da3f048389047160641ea153c4d50da6233446990cd08b608f664281fb195e0bb414281cd03960b1411e8bad07fe2654207910d00a20ee211cc6310d061eec33c421985da18c464282ef05ce1abc34a85ef04320ffc3a5835b0ca1))))) (q (q (q (ReplayFast.packedGroup 6 0x2e601b8007001e39bc21585932086424484f835e814b452c1b984c105f61d348e1405f814a02e402f801102d2237485681c120fa3cf41678b050039070605c805f002242b40e08cd10b863c220e0c16900be029446e805703b6109c22d893b168a19643ed87cd1146157c2c2846d0a0a08ea0b4c05f0172029431b904500823dd400883c902d2109c88b9147070a3c8202fc05f0866076202fc1c102ae017c03f8b508383029402f88dd0172070477b804922b502e605280b90022089446e82471ef63e0c668842710961f6c57b83eb07e63dfc72885f3044e13943c28f08848f029405c822511ba0a1c6ed905b1bba378482f8057168a43a412387db07131614282852f08da47fa143c225014a02e446e805703b608d4121c5d909fe41ec26b82f11f7d08d61218e111c1a0a1a0edc01103da373c2fb811f0682098c0ed8ced03f60b44166813f046a02640fb87ea850f2d445a290e90fb6196402784d3099a157c3df42438c56091c2f28b4521d21f6c3e4889309a61334297846d0477422436c91fe844b029431b903b1eea411425685d909fe411c26b823a83ef014406a8287044902e605c81f7086633445a841f783ee01fc121905a83ef029405c88dd03823bdc82f81ab160e21346e78c8711820fac11981f720e50706315877b0bca24ec27f87db0f92224c29a852f08da141484486d9111e219c0a38049085902e631b82130f0240ea052c04103820f2405c8011014a013415191471e6d02961c4804101490e26020903e8383010467a80b9002240fc82a90671efa12d406787db1cee0fac1f890630be6089c3c281c086ef0b346da4225817e06943fb41e98be60b3411281e8854f01047768207a1a2164a0ffc1ff003907666688146829f12b40a78afa817301040ad80b883673d447e08fb90eb23efa077c15f02ba0bac02a81b2808301040ec835701de0ce48dc854f233e1d7c6e582a681df004c0778ddb040d0d960248ee4843f17dc10f42078026010421382071dc90cce81d8f7b1cea3edc3d89056854f0154276424382ae1e02077c1e31b9e03bc12181d90b860a9c007919b0cbe027a153c317013d090e02082a681df0104077800f079647ac6e782a701da090a077c1d9079647ac6e785f306ae010420282cd02360dfc19980ef05490d5e1688cc28457075c1108cc3027d07867c18ef3045607821a6c2690719087e09f820d0819011e02381e108d61f2c2658165093a1284251852d01f6323427c41e38796101a0ecc2a30796459c0a3414d86ee0cc2020c3cb069a31241e5834d002200dc020811f0682087c11182d1027e0a741b24041869a004401b801305c20bc40a680410886137c08f8341044e0b441ab83a680830b84008801323160bac0f18331027e0e240ec80e1074e02a402043a78022078c19881d90d2d0d361a6839387960a721c5c38b071b18540fa4389802217cc20282cd10050dee0fd86f8869b00441a685f3080a0b44166880305d60dea0bfc01104c605fa1bdc011006e46741b2c2e9062b0d84009831508850d8624f873b02250406009810086af110c009835705d60c521abc49f0e760bac089413b80a2004412c813b027d0d362fb834c86a73c7c79782171c7d0d36008803703da101408f826303f645bc6768dcf02690cc609f825908190ca602a80bf034222f2153c2130f010a6e02a833106c2056214cc3f70b29017e109805e852b1ccc16c815c84df18bc220407783420f24293845300ed09360cf87a6848f179425a85dc84872c1c718423da14642443b288e284571f2c8694219827e00140d183530549064611381908427012476d420381be051a082c5c70b2e041200dc5f9003608320fbc2270ac1006e316876b0f8a1a0c23e864300361b020edc263068218b434a8c5083873cac4fa8e74827304e479c41918ac21dfc0c841c189ca3cda0dbc04d00923a420d7d0711cfe080c79f41ad84b2079a0d5c0490811062614381ab017d05fe1ca809282d73cdc2548f2082b70124776415780923bca092c62920d9046e106870a822f18ec30440b1875602c2089c013048504360288b88821318bc6eb41038026043206fc04d1a51032e1e58498815b29a40154019803200aa046c49d0aa5021678b8085200200ac7f4808d1ff6008c2ef808d1ff602b42989004815b0eec02690071fda12a4239819b00060864464801d110245b4430408d810a4004056808d008a0f5c01580cb04de04641d3876108ce10dc214408d810a400404680ad80563fa204ec84d15ed0236056804507ae401c7f6804d04de04642fd8885011a402426a82a7215643ec04e408d808a1d8488680df0d2a192421b808c81bf01143b090070952400c1f8838c81970e6c39740ad805608aa04ec3eb0ac207ec109408d9b3e122a043c4db013a11d2042c01304e2017600983cb23d60462015c02b1e2e0174042802b0535021601580851fd90176015805d2001021602e802b008a40041e591eb076d0176177805d00563c5a02ec02b201200ac1dd805d005602141768f99067218c41e3408580560bb47cc84d90aee007202ec02b200a0b94015c02b00ba021c38e8f21010a1fac7a080ed007a39045308e92810f017404387eb0a0d021e015801d010e01742898f2107521e5a043c02b00ba02160098f2a80bb0bbc015805d05da02141e580870e3a) (ReplayFast.packedGroup 6 0x412401e8eda8253107c09a90a3212207ec0fa878504d20fac593411180ea39ba07dc26d079627d402881a110f6132c27584e102de03645268485017d03be1e589f500a209b40d0887b09d613840b780d9033902e60b780dd033902360228fea80d300147f64067800a080402481451ddd00ce00880330bf20964604833080bf0964206828a8083014c06a8455060100ce11182d68053014453240058082017c00282d50e8646040388dc118e617dc2c78335065e09341c885d304de1fb2012c5f706ee0ba48c5821e800b07b402f8005004a04c401482a30e4e17dc1bb819100d20834174833504b618bc20b852d0066019c38a842b09563322033c87d0856063c81e403380be17dc0028377004a04c40c881d8805317dc1bb819100d20834174825b044e047c0ca800f0c5e08ac3848643117a471c2868318804b0014012802900be081c01985f706ee18bc8c5821f05d20d4429682a3028e21f46b184d9192500ce0208005004a00a415180668053017c2fb8133040e0ddc02084c50c5e462c10f833505d21d9c1a884fb0e560df43a4808d0b321a1c32186b303f60a8c37c40258bee00141bb805f0c5e0d5c5d68339043e0e04162872b0e6a00a40128033023e07ec07d81f31016224c8c881b08067017c00282070c5e17dc1bb8357043e0ba40f6851703fd009602f862f0bee00141bb8357043e0d442a6838106fa003c099803300be001410385f706ee0d5c10f838105d20df40f6822b01be0dec0124029800a01040d1805f0c5e17dc1bb8357043e0d442a6838106fa003c09980290067098c02981f70f821164344402980be17dc020837706ae087c17481ed040e0ce431783810e561cd45d682c506fa08ac01281fb03e6202c449906920ce1ab48314025801e1acc55d88bc800b00cc0778341059a0b44008800500be17dc01282a300521c9c08d82eb017100a601282a3006600140884025806603bc08f81fb06820b3416882c50022001402f862f0bee009408d82e905d61c240f987351026202c3e6889301f6464404880291f0503ee0948134804b0014077811f00be00cc1a082c504c6004431781ed22de0aec15c901b22521cd40b1805f03f607cc409880b112603ec8c88091004903ee3e6809101f63dd2077c05f01de04c43938005006604ec15180b98172122c00190a308c6358c1ed82ff21c102e621580b91eed04ee019805f01de1c9c00281310c5e07b45d6833904561c2406f8cf9052a14b409d817d1ac618a487090750eb23e020bec42b033643a43118f4a827707b41c541318c5e17dc8e08007077a462c175811a8223051c1ed8629025204945f88f8081df017c31785f7088207b42fb805f077a061c16280ef000a04c4151813b028e0f6c094812501222fc4088413b83da17dc02f83bd030e0b148c5813101de0a8c002862f05d604fc10681e703f60aec80d87350122007471181df03c223248c89042826300140208bcb0a0e03be002805f0c5e07b45d68339077a0b1401980ef04561c2406f8cf9052a14b4048817d028e06bc0128dc3024903be02f833906ae18bc2fb8041075e0bac178820d03ce19e480d911b0e9233e40cf84350e02172427b871901dd00ce02081a3000b017c31785f7000a00441a082d1059a00cc34a823a8067047c0fd8341059a0b4416282630022017c2fb813303da45bc1d2869905720ab488d8425006604c409d801d0a2602644268f211e56429479c41318ade44a40b181f310261f3404880fb02233dd47288f7f1f0606e47c2403380be047c0f6834122de1a64156856f03f6010481f90691cee419c83191db1ef9001602f85f70266010411981db000a001c8f581e902220a8c01980910365044602f823303b617dc8c580050c5e07b45d6822b03fe0b7c0ee81d70432037c34c901b22361d2439f834d057d00ce8c585f702660ba416f862f0bee04fc10686992036446c3a4819f0e7e00cc21a81310b9213d4088827f018507a602085f70266001c8f5822483b7017c31785f703b607a434a918b0477046c11cc76715e9076e11c805f046617dc099862f008207b40ed82a3012200740d98e2305d223248c583bd027e08340c3869920360b1439a86b103c1076e11c805f0bee04cc119804103da08ac1de80df012206cc174820d03b506ce1998003162a06ca11cc05f0466010481f90691cee419c83191fd1ef908961129054846717dc1258761000e462c17583bd023608340f39173047108ae19c918b23a201540ff4225a0d2419c831836b1ced081e2fb837723160bac10f41ad802206b20ffd18b175a0ce415282cd06fe0bea0edc37b03cd076602081a2838327d478441b1885641d20d1c42b20c905f67ba8669208905a61f582908173414481e875920a502960d182a480bf017c0528cd101723dc40fd8037002210cc37c40b9806e004421982d505960b0a052c05f1b82017c05c82d502d212ac01b82c306ea02947b881fb0612081c0078ef71c62458c777822b054607fa052c05f01720b54161831b006e003c12980a500920c14244862b0362376c85e823307a5029602f82d501720b0c1ba8037001e01040f68e3122c63bbc0528eb305be0832052c037001e38c416a82c306ea17e407e87e102fa029477241698082056c0b48f7103f60a9a0b4c04105aa0b0c18d8cf5056502e605c8dc11db5)) (q (ReplayFast.packedGroup 6 0xe4c814800320564064034838681372f546a040978012459a040c4611c16344a03dc5f70c4a11041de406b89b6039a01dc0451ffd00b60168739093d00b624f84a10e7601aa012c4c509f63da40ba89cc800700940028003004201ec2f785fb010a025c3128e5d0c521c9c80280fb23d6147434a8fed200208e4016803b200e054480484d5024500ee00386a10952020401d84bf0af204a2040c9d101a2247a016c5ef01ba036c06a802d0a7e06d4688407b8102009400180b7000a008404286251ff639743148013200a400409984530a4e315c5a78b6907d61044265807b118e14b442382650f064022040c0250006001401083d70231000e001862b004a3a0431b80131bb602043ea800d0156102404d83a9014502ae02682a323361faa04dc51f1b9d0206002839b1b9e0f2c04091eb0145000e3158025000a373c740839b19ea412405587d5009209540018ddb035602040cd8859109a028c40381cb03f615841f59183118e41fc04d807e80070f240018c3b0b0e41f2055c62b2092373c0558ddb07920bf46248c3b1e820f7c00e40ab80ae18ac8248cd1000a0e6c3158e0d1c22373c25580ab009e09040a284950146201c34a87f9228a072c83f81c500fd02ae25580030f361c54440884d0abe124c1e98585099a0fb48ff408785e633c4354403f85ce02aa012c02505de00fc05a810720ba43846ed8073003200ac7fd83cb07f2147438e89f520b6259400e8f7b0772021c81d4107802601cc00c40f38bee0b7410683b0816b01cc0798dcf0c4a00ac05a844e81e718ac3128073003200ac1e58273190a47ac0fd80f30c6e028c226810720f903ce312807300320f2c2f6802b13ea0ee40248c8503f647ac05a827301960ffc00e82c501e63fb412a853281e7012409080f320dd048609081071f0a05ec8044121910a1bbc7bf403f804a0bbc3128d371cfe18a41ed8121003200ac056848d04e612e46428e75007e39f40fd8e6f062e1a9a090c3db1cfe18942fb875d024220848864121872639dc7378e79062e16cc14881d11cf900966a68d411cd204d481480250ec2406403481210276177c44690210a5a124443c90a302a2361c81541518ec2075209dce6920523504090813b205e350480c806902420bc47d0883b18ea44dc810888107d613a42938f1a827740a480c80690ec240ac393864921aa4082034c4a3095201a2090cd410996048481084d705e23e82090c76108e6138c2104025a05240c409084cb09aa13648108fa10bbe1c9c62b83e7205e4064012902b010a0fac25483d31092228c0f78a54824340c48148625027617d42ef80710e86406481084a305220fac1f8902b0d2a1af42b090e50212094c0fd82270de615e40908fe9078614540e5413ba06240a40a8902b027640ba0a8d02f206240a43939021203231d42548879119e05a487286df0da104ee3c59018826b40646a08135054604ec0099021079647ac81583f10746127209dc4cb079647ac00990210f7240aa09ac3cb23d640ac80c919f099646e4251801302a24082098cfa11e36013410440c380aa030a094c7490c9d048e2fd8695027627740688920822300147ae40fb800a3fea05bc0050042400a051c62b20e5027e6ed80211ff5021e164822e80eb2d4480c406d87660ab4091406980e240ba016c62d00590006034806d0002021c04f8349084e028c03a84b70f0d01d603a8e408147037c5a8409f810e00040098147009a3cda043c06900da0004043809f00ea0f244fa80211d020f244fa80571ca2109c43f87cd095642245208cc10cb21f6c1c484fe813f0004043806900da0bf400980751ced021e000806d010e159c25580b6810f0004009815b16a201b203ac1fd0b1501b6000806900da04441e48c490a0d01b60518eda80d301a4002802280d301b4002808500020f2429383eb00d230ec128900680db0014000801300da00040098005010a0f2429383eb1fde109c4258f5f190e30ec80740018262021c000802120be027c82a80750b8600f473a8f2b1dca0f7423188090cb21f6c21281c8813f027c1e580750b86070a04fc36516a1021e00280011ff5019e0518e94807f39dc73d851f1cf1005e0fd8170800304c40b7801700ce109c42b80210b8601d401f8781054600040fd80871e12394406a81350f0a3d441f58b631499021e02b842710fe12ac71587db046a0fac12180870f0a0c5c5a68e7e810f3ce45a68f3e80cf02dc213887f0042051c255804900ce000471587db046a07ec77a83eb169a055a00bc13102de005c192802120d63df401e8eed0b9a39dc2e181291e6d005e23183cb04f203b404f858b0b860fac0fd80fb00ae063c09c8513003a021c5a68c49002d021e2318513003a015c09c8c490bde021c73e40fb8b8603b413c83cb083e42440108e1b01f600f483991eb20f103ee09c91eb1de1021e16484b5211e155a00bc5f1000a07b473f8e4101f6021c00b418f838239420c3ce3323d638d20bec00503da08c420e898282e31e142848a008137000c42c869522a244441f581fb1886443c04d416f800a04c40b7800500ba01120b7d0011eba109c43f84ab1c5642ec0b840c9827a0322098c1312076123c790416386923caa098c069026240ea09dc6950c5a23141ec84f4826304c40948110826b000420f81fb2146397c3c241318042) (q (ReplayFast.packedGroup 6 0x21c1798b2d04c21094030406b805601cc1a0809d03f638f47828f2300d63c3417c8f2909aa06dc073409f80560274108862d0bee0a0c106809f088207aa04fc02b013a0a0c157409d8056027431685f703f209f42208d85077a04fa04ec28303f1026e00181168133307c1f240978792101c015403f807e00aa048c003083d0216317802b0bee021479685ed073a01cc78f8059094612a41b840858c5e00ac2fb85ed073a01cc7908003083a0a4c33389ab0642390410b84a302d60dc2024c049003d020e866807b80060c92034c003084d008e001802305de01ea011c003004601a403d807f863a00aa034c06901023c6a034c023002600ac16e807f042a17cc195806906de02a420d40699b4e02ec37e40238006008c0408f1b00fe3cf417682ef00d23c9478686cf1e5101a600180811e360bbc009841f214600ac17382ed004603b407980688047000c0408f1b00fe3cf4015802300260f2c79a8f2f05de3ccc2e58755080e3cc2040c003000101fe001807900f7000478d407980560196177806480ef0a3c34e861c80d70fdc31c40699c76392471f88891c890176001878080b3000c1a9402380460e4c015402380463c6a023c0030319008e00280210109007e0a380038046011c0348dcf00ee01e4035887910ee1eb43e48003003e078c67a401f895618da001c003022a373c02e8d4101ee03e416283410faa037c02c8c8503f6007a035c06b000e0f241e580371bb633d457d807e80f301ac00383c9079600dc6ed8cf5049201fa035c4071b9d01a60118cd0808f008c668802300ba000c6a08dcf00ee006417780ad0a3e11346ed81430145008e023806900321c740358003002612e401182a30336122c40387ad00f23edc7fd90e120ae16441fc88830592411203cc04700d2006438e801d00d60a8c24587ad0a2621641778023016201ec03c8faa80f701a402380190972410203cc00307ee22540b3900880d7011c03480190e3a12e400982ef0046000c7bd8f511efe3e14151806a808f01a401f8d510006189403485f7032600fc870875d024a0fdc03c801d00f62f2c02382e7073e0e3a03dc079003a189403485f7032600fc870875d0006049404083f716d501e631280690bee064c3ae803f0046000c06582ef21c204940408bcb06c60fdc0a4406980ba008c0018fa11ed601e42fb8d4d026602ac03d8c73175a01a481782c5029e40a203dc0790bee01746a681330156000c7b5801d0a26213404181651d96370403d40838006008c02e8fa11ed60a8c23487cb003a144c42680790bee353409980ab022a03dc251807100f740bc4ad901880f301747f48f6b00463e8400180792052020c47a88a900f501e602e8d4d1fd2008c7d08f6b0006004c38e851f00f20a8c81588b9091502060118c9280ef008c64f406980ba353428e8d4080bb0174034802119a101a6088805d800a01a4172900500d20014315900b000601a403b800500ba40040488fed0f6223d405b87271ff501de00280231f3101a6034800303fa008467a8dcf0102376c04c863680d300840098ddb0136373a027c4a300e23da2011c02300d2000c00e862b009e0bb404f8077013a02ac00980a52066025c67a81fd0133034c04c40a580460bb4034801d009e027c03b809d0156004c2ef80a5016a456c81740b5800a00848ad9006814b40a400280212001027600183f3014a02c425184ab013a01c467a407785da334403b8f6a8163000c1f980a5234a11aa055d021000a01e2052c2e30005027e1768083a0320014041409d8fe212ac656402380460bb46a64023800a008c0108dce812f0e6c0028d40810718dc29b9018810304740014079813e408203bc021022101a6001801500ee0bb404b80ab010a0e6c02a80692256020c68980790101020e02a912b05360aac1338079010629340ac8453066d01a603b80ab010a0e6c034800304e2027407d80a5200102ae034800303fa025c1298de9100242440f88807048a066a040c05501020ad4689406980ee0bb47f482ed0006025c12980771a822eb438e82f1058a40a481881cf1002406485180690fc60bfc03d40a59fda02441f9823d1ba1026604c87ea813b054c07780bc812f01dc31280971b9e2eb417882df0d6d025e03b8097010a03241cd4097813a008404b409d80060bb46a081fd013a0f2400982f1187633d4226807f014a028c6aa8636814b18942f78192813b000c1768d4103fa376c0528cf5013a086c212863707e606641e8409d8006376c05183f703fa005431b817d187601fc361809c814b0bb46a0809b8a3e028c13c8636812f01dc00182ed175a1c7417482f1058a40a438f9019206240bc03487e3030601ee8158727204101de176809700f617dc0028003002a350403b809b04c6047c0088221037e02940bb82e9023502960ac87ee813701dc0028d41012e01ec04d80ab04b609840df80a4815700146a0807b00ee17dc04d81e7044206fc04b80ab014b17dc052811a8137001403b8007013502ae2fb862501621d2c80d86570d3610d203bc00501563c6c6a083932052025c00180b52056406481880690c5209dc816884721460bfc8108b0500ed02d600280ab1e3606846a080970bee03f400180150c4a0ebc14e8441083a1b246a08703000640ac80c8629080240b429e8761021626e2055c0051a82) (ReplayFast.packedGroup 6 0x116201fc3c90bd61a2401cc037132100ce1e583c9001217ac2e3876d025a24d41ba837f12da03fc4ca8bb700b6265a00bc03106ea000400283cb006a3c6c00a8fa104d600c41d08057002e00cc01c85c70eda04b401f81a9012900fe2e28005079600242f5803f22760104296805a8083001478d83cb009601040b6404b92f6259c4a4818b01e23d5a01fcf1b079200242f581610a5a1664344803e807300041e58035000a015c00a8fa100623c6c1e485eb04d6005c0198f69074200e466c804b227634642e787fb190604b480f894912f603fc4ed404b879600240bc81610aa201060358066807300c400488170002001400a83cb006a015c7d080311e360f242f485eb04d6005c0198f690012003401c86c50d7e0aa427b87fb095e11641028227061e024c32087430d0a407c01fc037007e04c402540398dda05fa00bc367079600242f59187098a00e415486ed194213042e28571190615e41bc80950dd60d0c80f801712ce252409b89be80730f2c1e4881c806700044d38263014100c62f48001000a0f2c01a803304b20cc403680410e2613147b48029932602844d340158bd2000400283cb006a0024006801501fa00a401c8033035a0964198806d0082089c0f5833d0e260d7437d84c51ed2022c4c989a7131e274c0188369052e0c9c4a24039800200141e5803500723c6c02fc04d003d016e3998161203d00e606a802e8053002401480d500720624020c0010bd2003412c8331008207aa01cc02900b6018401480d5005e17a400083cb006a017a014c03900020f2c2f48009001a0bdc01981ad04b20cc4036822703d60d740148105058e024a036c0010bd2003412c8d83066100a601c8001000a0f2c01a85e90012003417b803304b20cc40f5835d005100e62f580750ec201dc03680390e6501de03a80010bd201ac268873706b20bdc19840758006000400283cb006a3c6c1e48293051a406401b89910096181470f825c80db17a400083cb006a1c4c0a64067800a016201cc3cb006a00040028f1b0792019c0358293007101ae1e485eb0ec20f34344859908b1019e1e580350bd20004389837d066100a60af901f005101861e4829301aa2344004800d017e169c22b85d708f211ec6128d1304ad016e1e580350012003406a90cb01820e0c145840b149a01b202cc3c91e360a4c1468039806e00e44c8404b84ea409201cc0e9205900de810843f205900961e583c9004900a61e58f69098a273a00bc9a112de03fc49b4001800600040018039003a0f2c01a80171e36012c03a4017802e00a41d983ad074a00e4004825f01aa00343fb402980520c2c02d402986ea00345d2813f06aa00a200bc017006d01061ae8028806f0f2c01a9028805f002401740178072007416183cb006a0f247f4801705e200da00bc3cb006a0f24810830700123e8426b85771e36035400b802f86fa0dfc05f4017879600d480c82c5037600bc15180170bc500e60018039079600d404083491e3500fe1e583c90526198c4c84039807e0ecc01c800901aa344c1e58035001a0ca411483cb079201640408fa120323dac8549020807f00e400480d5017e0694006803f0586293c09f817706b600a201fc0390012035405f81a52196169c2f583c9001a0ce4196814b027e0434014847908ae191434182e1067d00e61e58035001a0df401c83b305120a2c020803f021a0e54093805b86120d3a01fc37d079600d41d9828905160104527800902f2052c05c8127069e071c217403986fa0f2c01a800d00720a2409f832d02ee19fc0144039879600d400682ad01c200e441482f1007e01660409028807f000c1e4803e806f000c01b403f810200de7b5901920620db481040358bd2158c00c401b808600d2003c02b00ce001c79e80370055001e011802b00e6006c1eb8007010a000c213884b08b6234c86f803f1e423cdc0158b0b118e0fac33383f306de38ec72586df05f20c7c724403f80063d147238f270952061201ac00316a1006e3508007003600fc1508059005617dc2b180610ee601ac03b80350682016a03bc5f70c9500fe177803e80d700ac00d80590d4217dc2b18007054201843b9806b03f2381c0e9865508061d42035c02b0cda1d4432a825b05ce0a3a033c01100b500d601a80890ca9018604c8d810b3e171c64b405b8006080a02cc3c9053a00aa01fc02b0bee08548b886d506fa01da00dc00302c5001e04b8f2b05de000c04f802b013a08540fd80730c5a001c7a48e4907ee0182003c003000e00ac04e82151e7a07ec039801b1c8a16543338e3c8037000c01f80071e7a02740fd829900560d0404e8215003500fe003803f0056027410a8f3d03f601cc31685f701123144345805900b6008c7a1405b800618ec8db405980060b140038f3d0056027410a807300b239140668e3880b31354015809d03ae0b1400382151e7a07ec039805b1e16053c3a38f110086021c07580de800f00ac16a80068037000c03340078056027404f800707f2085404b807300b2006c7228f251e163d240b98f4280b33cb47838f1f0956016200dc003005601cc04e8215013e001c1fc81fb0c5a01ac333801b1c8601860de84371902026a00dc0030056027410a80730cce018430880a2800f084431685f70bda006c00381ea8147000c29c8f1280c3000c04e862d0056)))) (q (q (ReplayFast.packedGroup 5 0xa8c02e4009a262050424f400780be001a000c62f000217dc0168081000b006400640018c5e00b45d683070672001400c8009072e1cac1c0800100420d6c0da82b705b6042412680708043195c32884831a0d00063178339175a0c1c00283970e560e04016801900420bec3848001175a0c1c12f80530c5e04f438f844101d60b6a010cbad060e097c002862f032600843b0871f00c60b6a010c339175a0c1c12f862f005a001400c82710042013c012828b068e131401485ec804b09c401083070c5e0eb416d8743072203d4395843105620af48d6916121920162002c005004a0bbc00640258c5e462c5d68307004a0b9c106820f006d00960258c73000a0092025c00505da003201bc44103cd0096012829c801318bc0168bad060e0ce455987330e620d4420b84c50e921d2c16d85f7043e0834004881500a6004408f8161023619e415682b90b520c340478395006e0bc436b86db075e0c4420e852a806f16a45d6830705b20bec0998037027a1162004c33902be057400480550b520c8c88682f10ee900b619c82f50a9e00b439840418102003201bc6310d0900ce2a581a722a9000e00182168063000c076401d80061bd200bc00308b5003601990290026408400e8fe9001a406481583f1002e370481780370062039200ed01900660074814403f847e4512019d0190066000c0a39021006200fa006c017203200346e0902e801b00340259028801b123402090212052003400b404b8026408401b8e1f002d003670f800d203101060599019001a40847b5800300de406200ec0132042000c231803f079600746248154803b000c02084631d962c2400e82f5007a40ca000c00118910106001902f1ed61064001859b000640bc7b584b500820f4c1f685fd07aa0b240e6855700060a7c25a87dd0606082c40d886907c215ac12a842c8083000c30d403f807e0034814403f800603b4734400d801a39a201cc00308c500de0018e69019e3daa019c003225e159a018c5a3009a005478d402f8546007a00bc0030301005600089f4801b000c0978f6a800317a40008377000200141e58035079217ac00a8031002e13ec0ba802f1e360034191838300660a4c2d3804080670f242f589c90d1200da006c001000a0f2c01a802f1e360f2400a801702ea13ec0188979001a2724053837d1329003600a802f079200343d0803308b245ec071403387920f2c00a801709f600d4000800502ea00c400485eb0b3216944ed837500b5005e00b802f81aa00bc018401780620df40008005079600d478d8031002a3e841e48017006600fc3b58293007100fe78d83c90bd600fc1498041832e) (ReplayFast.packedGroup 4 0x61c75c8eff043a0cea01bc02b00820bb475983131de900ce040802b000200348389073006239e4019803d00e6400a019c00120e60204006802b079604e4777834b002a41b2016c069235600ae0408001002600341778037002a043c0198a6105ce417c82c905d1cea3dec1cf82e50eaa00ac176807b00fa3edc1da87ab20760454441819b20ae1abc1a282dd045a416c560823f005900ce0068037002a004c0959058805f0cb4027802f05ba012a017c051002602fc06380d9049e040a013c2ed05ce014400a82ef00260b0c5278033068e097c06b86af04f6432422b8c4f005d00561778001079618b428f840707f20bb4015801500a2321414282dd004e0d8411b854b057637c4341405380020c5201ac00900560bb402a82e705de04fc02580350586013c05f80db0189013e2bf8c33022500d60fc8001001200ac17782c1006637c417682e70026446433c82b9018600bc5e28456805f0004009802f08f21274898865480130b9c176800100ca0d5c2fb82dd05de083410781e500120d8401a8545086a19541df81f8806f00dc00f402f8b921ef2000c001005d013610781ac809709ec140813e806f004c1b24027990a0a146a182e7081e2c7c0138a44806b17242eb8100805b020c8a24029879600d2012c01500fd0086109801e8033)) (q (ReplayFast.packedGroup 3 0x240208001006a0b4c00640098056006402082ef000201e417683f9005e009a000c00105de0102000c0010012084c016400d998600d2000c081001a0024823807b219a01a400b80230002004c1e5801522ba023417683610a5a4114824819b20863dd401f84ce802f411c040802b0002003482480150696410a004c02b008e00cc28f8041005600040188009002e0094740401780023bdc01c802b00620004009801d1d0201cc01d40098066147c02082ed005600dc00b803d008a00240294037805600c428f804105da009473d8e5300560c4c73f40178122428c00b88d3005600c4019851f00820bb42f783cb006e) (q (ReplayFast.packedGroup 2 0x104002800d00020b7417382d1015d000616e8001042a45c45f28281041900060008009001601247188eef1dda000c752400980124572005c00f0052006c005400d8082001400680110041003600f80430016002410940038956000a004c5e905ce0b741cc82d1009900160408005000300ac00c804105ba) (ReplayFast.packedGroup 0 0x41000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34910 : (runProg 6 (evenMask 217) (s34910,get4 s34910 0) p34910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h73 h74 h85 h89 h91 h98 h101 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u27 := (R u91 Z1360 91)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34910 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3489,(R (R Z7539 u37 37) u101 101),(R u1 Z14 1)⟩,⟨Z997,Z4750,Z997,Z997⟩,⟨Z1834,Z5561,Z1834,Z1834⟩,⟨Z2647,(R (R Z6616 u37 37) u101 101),Z2647,Z2647⟩⟩,⟨⟨Z289,Z3706,Z7820,Z289⟩,⟨Z1191,Z4917,Z1191,Z1191⟩,⟨(R u112 Z2067 112),Z5862,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2834 u115 115),(R (R Z6862 u37 37) u101 101),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u27 27),Z3882,(R (R (R Z533 u3 3) u9 9) u27 27),(R (R (R Z533 u3 3) u9 9) u27 27)⟩,⟨(R u32 Z1430 32),Z5095,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,(R (R Z6137 u37 37) u101 101),Z2242,Z2242⟩,⟨Z3104,Z7034,Z3104,Z3104⟩⟩,⟨⟨(R Z719 u74 74),Z4264,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 (R u91 Z1605 91) 96),Z5265,(R u96 (R u91 Z1605 91) 96),(R u96 (R u91 Z1605 91) 96)⟩,⟨(R u112 Z2389 112),Z6328,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7268 u37 37) u74 74) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3519,(R (R Z7597 u37 37) u101 101),(R (R Z164 u2 2) u3 3)⟩,⟨Z1028,Z4771,Z1028,Z1028⟩,⟨Z1869,Z5712,Z1869,Z1869⟩,⟨(R Z2678 u115 115),Z6662,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z314,Z3771,Z314,Z314⟩,⟨(R u32 Z1215 32),Z4935,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5951,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2946,(R (R Z6907 u74 74) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z591,Z4028,Z591,Z591⟩,⟨Z1476,Z5144,Z1476,Z1476⟩,⟨(R u112 Z2280 112),(R Z6178 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3141,(R (R (R Z7129 u37 37) u98 98) u101 101),Z3141,Z3141⟩⟩,⟨⟨Z761,Z4448,Z761,Z761⟩,⟨(R u96 Z1643 96),Z5306,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),Z6385,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3333,(R (R Z7324 u37 37) u101 101),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3619,(R (R (R Z7742 u37 37) u98 98) u101 101),(R Z192 u67 67)⟩,⟨(R u21 Z1052 21),Z4822,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z1997,Z5748,Z1997,Z1997⟩,⟨(R u118 Z2774 118),(R (R Z6740 u37 37) u101 101),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z348 u67 67),Z3831,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u91 (R u89 Z1281 89) 91),Z5011,(R u91 (R u89 Z1281 89) 91),(R u91 (R u89 Z1281 89) 91)⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z5999 u37 37) u101 101),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R Z2994 u121 121),Z6943,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z634,Z4088,Z634,Z634⟩,⟨(R u32 Z1521 32),Z5186,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2319 u37 37),(R Z6212 u74 74),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R Z3184 u54 54),(R (R Z7151 u37 37) u101 101),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4611,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1659,Z5379,Z1659,Z1659⟩,⟨(R u48 Z2469 48),(R Z6534 u98 98),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3394,(R (R Z7375 u37 37) u101 101),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z263,Z3660,Z7779,Z263⟩,⟨(R u118 Z1139 118),Z4882,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z2029 u101 101),Z5797,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2795,Z6802,Z2795,Z2795⟩⟩,⟨⟨Z391,Z3863,Z391,Z391⟩,⟨(R u91 (R u89 Z1390 89) 91),Z5064,(R u91 (R u89 Z1390 89) 91),(R u91 (R u89 Z1390 89) 91)⟩,⟨Z2219,(R (R Z6070 u37 37) u101 101),Z2219,Z2219⟩,⟨Z3054,(R Z6998 u98 98),Z3054,Z3054⟩⟩,⟨⟨(R Z670 u73 73),Z4164,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1559 96),Z5226,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6269,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3248,(R Z7211 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z928,Z4707,Z928,Z928⟩,⟨Z1796,Z5484,Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R (R Z6571 u37 37) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3436,(R (R Z7466 u37 37) u101 101),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,(R (R Z7544 u37 37) u101 101),(R u65 Z30 65)⟩,⟨Z1010,Z4754,Z1010,Z1010⟩,⟨Z1844,Z5568,Z1844,Z1844⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6622 u37 37) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z293,Z3735,Z293,Z293⟩,⟨(R Z1195 u85 85),Z4922,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2074 112),Z5867,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2839 u115 115),Z6878,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u27 27),Z3886,(R (R (R Z538 u3 3) u9 9) u27 27),(R (R (R Z538 u3 3) u9 9) u27 27)⟩,⟨(R u96 (R u91 Z1444 91) 96),Z5104,(R u96 (R u91 Z1444 91) 96),(R u96 (R u91 Z1444 91) 96)⟩,⟨(R u48 Z2249 48),Z6145,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,(R (R (R Z7045 u37 37) u74 74) u101 101),Z3109,Z3109⟩⟩,⟨⟨Z724,Z4320,Z724,Z724⟩,⟨(R u32 Z1627 32),Z5272,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),Z6350,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3317,(R Z7279 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z180,Z3531,(R (R Z7605 u37 37) u101 101),Z180⟩,⟨Z1034,Z4777,Z1034,Z1034⟩,⟨Z1942,Z5724,Z1942,Z1942⟩,⟨(R u49 (R u21 Z2694 21) 49),Z6708,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨(R Z321 u3 3),Z3794,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1221 32),Z4944,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2144,(R Z5962 u74 74),Z2144,Z2144⟩,⟨Z2965,(R Z6914 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R Z612 u74 74),Z4052,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u21 Z1486 21),Z5148,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2287 112),(R Z6184 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3152 u121 121),(R Z7135 u98 98),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z766,Z4536,Z766,Z766⟩,⟨(R u96 Z1647 96),Z5322,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),(R Z6409 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3341,Z7331,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3637,(R (R (R Z7747 u37 37) u98 98) u101 101),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4854,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2009,Z5752,Z2009,Z2009⟩,⟨(R u118 Z2778 118),Z6746,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z353,Z3848,Z353,Z353⟩,⟨Z1327,Z5020,Z1327,Z1327⟩,⟨(R (R Z2188 u74 74) u98 98),Z6014,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z2999,Z6962,Z2999,Z2999⟩⟩,⟨⟨Z646,Z4104,Z646,Z646⟩,⟨(R u32 Z1531 32),Z5193,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,(R Z6228 u74 74),Z2333,Z2333⟩,⟨(R u118 Z3192 118),Z7161,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z894,Z4628,Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5394,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2474 112),(R (R (R Z6539 u37 37) u98 98) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3412,Z7386,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3677,(R (R Z7801 u37 37) u101 101),(R Z272 u2 2)⟩,⟨Z1148,Z4902,Z1148,Z1148⟩,⟨(R u48 Z2038 48),Z5815,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2807,(R (R Z6810 u37 37) u101 101),Z2807,Z2807⟩⟩,⟨⟨Z403,Z3869,Z403,Z403⟩,⟨(R u91 (R u89 Z1398 89) 91),Z5068,(R u91 (R u89 Z1398 89) 91),(R u91 (R u89 Z1398 89) 91)⟩,⟨Z2227,Z6085,Z2227,Z2227⟩,⟨Z3078,Z7006,Z3078,Z3078⟩⟩,⟨⟨Z678,Z4187,Z678,Z678⟩,⟨(R u32 Z1574 32),Z5231,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),Z6293,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3253,(R (R Z7217 u74 74) u98 98),Z3253,Z3253⟩⟩,⟨⟨(R Z933 u81 81),Z4732,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5511,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2509 113),Z6580,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3447,(R (R Z7493 u37 37) u101 101),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3503,Z7553,(R u65 Z67 65)⟩,⟨Z1017,Z4761,Z1017,Z1017⟩,⟨Z1853,Z5583,Z1853,Z1853⟩,⟨Z2670,(R (R Z6627 u37 37) u101 101),Z2670,Z2670⟩⟩,⟨⟨Z297,Z3760,Z297,Z297⟩,⟨Z1199,Z4927,Z1199,Z1199⟩,⟨(R Z2105 u9 9),Z5872,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2865,(R Z6891 u98 98),Z2865,Z2865⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3988,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5110,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),Z6160,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3120,Z7062,Z3120,Z3120⟩⟩,⟨⟨Z738,Z4392,Z738,Z738⟩,⟨(R u32 Z1632 32),Z5287,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),Z6365,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3321,(R Z7289 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z184,Z3564,(R (R Z7610 u37 37) u101 101),Z184⟩,⟨Z1038,Z4789,Z1038,Z1038⟩,⟨(R u118 Z1966 118),Z5733,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2718 113),(R (R Z6723 u37 37) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z329,Z3821,Z329,Z329⟩,⟨(R u96 Z1236 96),Z4956,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2154,Z5974,Z2154,Z2154⟩,⟨(R (R Z2971 u50 50) u57 57),Z6923,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4064,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1502,Z5160,Z1502,Z1502⟩,⟨Z2302,(R (R (R Z6201 u37 37) u74 74) u101 101),Z2302,Z2302⟩,⟨(R Z3156 u121 121),Z7141,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z774,Z4571,Z774,Z774⟩,⟨(R u96 Z1651 96),Z5342,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2460 48),(R (R Z6417 u37 37) u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3359,(R Z7359 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3644,(R Z7763 u98 98),(R u65 Z221 65)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4862,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2021,Z5767,Z2021,Z2021⟩,⟨(R u118 Z2782 118),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z378,Z3854,Z378,Z378⟩,⟨(R u89 Z1338 89),Z5053,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2193,Z6026,Z2193,Z2193⟩,⟨(R (R (R Z3023 u27 27) u51 51) u57 57),Z6967,(R (R (R Z3023 u27 27) u51 51) u57 57),(R (R (R Z3023 u27 27) u51 51) u57 57)⟩⟩,⟨⟨Z653,Z4124,Z653,Z653⟩,⟨(R u32 Z1535 32),Z5211,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2342 u101 101),Z6238,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3207,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3207,Z3207⟩⟩,⟨⟨Z920,Z4660,Z920,Z920⟩,⟨(R (R Z1735 u2 2) u50 50),Z5417,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2478 112),(R Z6548 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3424,(R (R Z7403 u37 37) u101 101),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z281,Z3683,(R (R Z7806 u37 37) u101 101),Z281⟩,⟨(R u21 Z1161 21),Z4906,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2045 48),Z5832,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2815,(R Z6842 u98 98),Z2815,Z2815⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨(R u91 (R u89 Z1402 89) 91),Z5072,(R u91 (R u89 Z1402 89) 91),(R u91 (R u89 Z1402 89) 91)⟩,⟨Z2231,(R Z6104 u74 74),Z2231,Z2231⟩,⟨Z3088,(R (R Z7012 u37 37) u101 101),Z3088,Z3088⟩⟩,⟨⟨Z694,Z4212,Z694,Z694⟩,⟨(R u32 Z1581 32),Z5242,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R Z6310 u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,(R Z7224 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4737,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z5537,Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R (R Z6604 u37 37) u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,(R Z7525 u98 98),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3510,(R (R (R Z7589 u37 37) u98 98) u101 101),Z159⟩,⟨Z1022,Z4767,Z1022,Z1022⟩,⟨(R Z1865 u98 98),Z5624,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2674,Z6641,Z2674,Z2674⟩⟩,⟨⟨Z302,Z3764,Z302,Z302⟩,⟨(R u32 Z1206 32),Z4931,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2110,(R (R Z5923 u37 37) u101 101),Z2110,Z2110⟩,⟨(R u118 Z2870 118),Z6899,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z573,Z4011,Z573,Z573⟩,⟨(R u96 Z1458 96),Z5139,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),(R Z6170 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3134,(R Z7097 u98 98),Z3134,Z3134⟩⟩,⟨⟨Z746,Z4411,Z746,Z746⟩,⟨(R u32 Z1637 32),Z5298,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2429 112),(R (R Z6372 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3326,(R (R Z7312 u37 37) u101 101),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3615,Z7619,(R Z188 u67 67)⟩,⟨(R u21 Z1044 21),Z4805,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1984,Z5743,Z1984,Z1984⟩,⟨(R u118 Z2769 118),(R Z6731 u74 74),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z336,Z3827,Z336,Z336⟩,⟨(R u96 Z1244 96),Z4984,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2162,Z5994,Z2162,Z2162⟩,⟨Z2989,Z6928,Z2989,Z2989⟩⟩,⟨⟨Z622,Z4080,Z622,Z622⟩,⟨(R u89 Z1511 89),Z5178,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2311,(R Z6205 u74 74),Z2311,Z2311⟩,⟨(R Z3179 u54 54),(R (R Z7146 u37 37) u101 101),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4588,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z5368,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),Z6436,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3385,(R (R Z7370 u37 37) u101 101),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z249,Z3651,(R (R Z7772 u37 37) u101 101),Z249⟩,⟨Z1133,Z4867,Z1133,Z1133⟩,⟨(R Z2025 u101 101),Z5786,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u118 Z2786 118),(R Z6796 u98 98),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z383,Z3859,Z383,Z383⟩,⟨Z1351,Z5059,Z1351,Z1351⟩,⟨Z2205,(R Z6036 u74 74),Z2205,Z2205⟩,⟨(R u91 Z3035 91),(R Z6992 u98 98),(R u91 Z3035 91),(R u91 Z3035 91)⟩⟩,⟨⟨(R Z665 u73 73),Z4147,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1549 96),Z5216,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2347 u101 101),Z6257,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3233,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3233,Z3233⟩⟩,⟨⟨Z924,Z4672,Z924,Z924⟩,⟨Z1770,Z5430,Z1770,Z1770⟩,⟨(R u112 Z2482 112),(R Z6564 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3430,(R (R Z7461 u37 37) u101 101),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z285,Z3699,(R (R Z7814 u37 37) u101 101),Z285⟩,⟨Z1173,Z4911,Z1173,Z1173⟩,⟨(R u112 Z2058 112),Z5852,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2822,(R (R Z6857 u37 37) u101 101),Z2822,Z2822⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3878,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u91 Z1406 91),Z5078,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2238,Z6116,Z2238,Z2238⟩,⟨Z3099,Z7019,Z3099,Z3099⟩⟩,⟨⟨Z706,Z4232,Z706,Z706⟩,⟨(R u96 Z1601 96),Z5261,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R (R Z6320 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7255 u74 74) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4745,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1830,Z5548,Z1830,Z1830⟩,⟨(R u113 Z2557 113),(R (R Z6608 u37 37) u101 101),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,(R Z7530 u98 98),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3491,(R (R Z7540 u37 37) u101 101),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z999,Z4751,Z999,Z999⟩,⟨Z1839,Z5563,Z1839,Z1839⟩,⟨Z2648,(R (R Z6617 u37 37) u101 101),Z2648,Z2648⟩⟩,⟨⟨Z290,Z3708,Z7829,Z290⟩,⟨Z1192,Z4919,Z1192,Z1192⟩,⟨(R u112 Z2070 112),Z5864,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2835 u115 115),Z6870,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3883,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5097,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),(R (R Z6138 u37 37) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,Z7035,Z3105,Z3105⟩⟩,⟨⟨(R Z720 u74 74),Z4276,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1606 96),Z5266,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z6340,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3521,Z7598,(R (R Z165 u2 2) u3 3)⟩,⟨Z1029,Z4773,Z1029,Z1029⟩,⟨(R Z1870 u98 98),Z5715,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2679 u115 115),Z6664,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z315,Z3773,Z315,Z315⟩,⟨(R u32 Z1216 32),Z4936,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨Z2958,(R Z6908 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,⟨(R u21 Z1480 21),Z5145,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2281 112),(R Z6180 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3145,(R Z7130 u98 98),Z3145,Z3145⟩⟩,⟨⟨Z762,Z4467,Z762,Z762⟩,⟨(R u96 Z1644 96),Z5309,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z6386,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3335,Z7325,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z194,Z3620,(R (R (R Z7744 u37 37) u98 98) u101 101),Z194⟩,⟨(R u21 Z1057 21),Z4825,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z1999 u37 37),Z5749,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u118 Z2775 118),Z6741,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z349 u67 67),Z3832,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5012,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2185 u74 74),(R (R Z6000 u37 37) u101 101),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2995 u121 121),(R (R Z6951 u37 37) u101 101),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z638,Z4091,Z638,Z638⟩,⟨(R u32 Z1522 32),Z5189,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,(R Z6221 u74 74),Z2327,Z2327⟩,⟨(R u118 Z3189 118),Z7152,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4616,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5381,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2471 48),(R Z6536 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3395,(R (R Z7376 u37 37) u101 101),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z267,Z3672,(R (R Z7797 u37 37) u101 101),Z267⟩,⟨(R u118 Z1140 118),Z4888,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2030,Z5801,Z2030,Z2030⟩,⟨Z2796,Z6804,Z2796,Z2796⟩⟩,⟨⟨Z392,Z3864,Z392,Z392⟩,⟨(R u91 Z1394 91),Z5065,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2223,(R (R Z6072 u37 37) u101 101),Z2223,Z2223⟩,⟨Z3055,(R Z6999 u98 98),Z3055,Z3055⟩⟩,⟨⟨Z671,Z4168,Z671,Z671⟩,⟨(R u96 Z1561 96),Z5227,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),Z6270,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3250,(R Z7212 u74 74),Z3250,Z3250⟩⟩,⟨⟨(R Z930 u81 81),Z4708,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1812 u115 115),Z5487,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u49 Z2500 49),(R (R Z6572 u37 37) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3437,(R (R Z7467 u37 37) u101 101),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3498,(R (R Z7545 u37 37) u101 101),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1014,Z4757,Z1014,Z1014⟩,⟨Z1850,Z5571,Z1850,Z1850⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6624 u37 37) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z294,Z3756,Z294,Z294⟩,⟨(R Z1196 u85 85),Z4923,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2076 112),Z5868,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,Z6879,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z544 91),Z3976,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u96 (R u91 Z1445 91) 96),Z5105,(R u96 (R u91 Z1445 91) 96),(R u96 (R u91 Z1445 91) 96)⟩,⟨(R u48 Z2253 48),Z6148,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3113,(R Z7047 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z735,Z4332,Z735,Z735⟩,⟨(R u32 Z1628 32),Z5274,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),Z6352,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3318,(R Z7281 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z181,Z3536,(R (R Z7606 u37 37) u101 101),Z181⟩,⟨Z1035,Z4778,Z1035,Z1035⟩,⟨(R (R Z1945 u37 37) u54 54),Z5727,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6710,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨(R Z322 u3 3),Z3797,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1229 96),Z4945,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2145,(R Z5964 u74 74),Z2145,Z2145⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6915 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4055,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1489 u25 25),Z5150,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2292,(R (R Z6193 u74 74) u98 98),Z2292,Z2292⟩,⟨(R Z3153 u121 121),(R (R Z7137 u37 37) u101 101),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z767,Z4560,Z767,Z767⟩,⟨(R u96 Z1648 96),Z5330,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),(R Z6410 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3351,(R (R (R Z7354 u37 37) u98 98) u101 101),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3639,(R Z7748 u98 98),(R u1 Z205 1)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4859,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2010,Z5760,Z2010,Z2010⟩,⟨(R u118 Z2779 118),Z6747,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z354,Z3849,Z354,Z354⟩,⟨(R Z1330 u25 25),Z5028,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨Z3005,(R (R Z6963 u37 37) u101 101),Z3005,Z3005⟩⟩,⟨⟨Z647,Z4119,Z647,Z647⟩,⟨(R u32 Z1532 32),Z5197,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2334,(R Z6230 u74 74),Z2334,Z2334⟩,⟨(R u118 Z3193 118),Z7167,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4639,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5410,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2475 112),(R (R (R Z6540 u37 37) u98 98) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3417,Z7387,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z275,Z3679,(R (R Z7802 u37 37) u101 101),Z275⟩,⟨(R u21 Z1151 21),Z4903,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2039 48),Z5816,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2808 u51 51),Z6812,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z404,Z3870,Z404,Z404⟩,⟨(R u91 (R u89 Z1399 89) 91),Z5069,(R u91 (R u89 Z1399 89) 91),(R u91 (R u89 Z1399 89) 91)⟩,⟨Z2228,Z6090,Z2228,Z2228⟩,⟨Z3080,Z7007,Z3080,Z3080⟩⟩,⟨⟨Z679,Z4196,Z679,Z679⟩,⟨(R u32 Z1575 32),Z5234,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z6294,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3255,(R (R (R Z7219 u37 37) u74 74) u101 101),Z3255,Z3255⟩⟩,⟨⟨(R Z934 u81 81),Z4733,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,Z5513,Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z6597,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3451,(R Z7522 u98 98),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3505,Z7555,(R (R Z87 u74 74) u98 98)⟩,⟨Z1018,Z4762,Z1018,Z1018⟩,⟨Z1854,Z5585,Z1854,Z1854⟩,⟨Z2671,(R (R Z6628 u37 37) u101 101),Z2671,Z2671⟩⟩,⟨⟨Z298,Z3761,Z298,Z298⟩,⟨(R Z1200 u85 85),Z4928,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5875,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2866 u54 54),(R (R Z6893 u37 37) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z565,Z3992,Z565,Z565⟩,⟨(R u96 Z1452 96),Z5116,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z6164,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3121,Z7066,Z3121,Z3121⟩⟩,⟨⟨Z739,Z4396,Z739,Z739⟩,⟨(R u32 Z1633 32),Z5288,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),Z6366,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3322,(R Z7291 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z185,Z3589,(R (R Z7611 u37 37) u101 101),Z185⟩,⟨Z1039,Z4793,Z1039,Z1039⟩,⟨(R u118 Z1970 118),Z5738,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2762 118),Z6725,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z330,Z3823,Z330,Z330⟩,⟨(R u96 Z1238 96),Z4971,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2155,Z5978,Z2155,Z2155⟩,⟨Z2984,(R (R Z6924 u37 37) u101 101),Z2984,Z2984⟩⟩,⟨⟨Z618,Z4067,Z618,Z618⟩,⟨(R u89 Z1504 89),Z5164,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2305,(R (R (R Z6202 u37 37) u74 74) u101 101),Z2305,Z2305⟩,⟨(R Z3157 u121 121),Z7143,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z775,Z4579,Z775,Z775⟩,⟨(R u96 Z1652 96),Z5345,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),(R (R Z6418 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3375,(R Z7360 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3645,(R Z7764 u98 98),(R u65 Z225 65)⟩,⟨Z1095,Z4863,Z1095,Z1095⟩,⟨Z2022,Z5771,Z2022,Z2022⟩,⟨(R u118 Z2783 118),(R (R Z6771 u37 37) u101 101),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z379,Z3855,Z379,Z379⟩,⟨(R u89 Z1340 89),Z5056,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2200,Z6029,Z2200,Z2200⟩,⟨(R (R (R Z3025 u27 27) u51 51) u57 57),Z6968,(R (R (R Z3025 u27 27) u51 51) u57 57),(R (R (R Z3025 u27 27) u51 51) u57 57)⟩⟩,⟨⟨Z658,Z4128,Z658,Z658⟩,⟨(R u96 Z1546 96),Z5212,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2343 u101 101),Z6240,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3211,(R Z7181 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z921,Z4664,Z921,Z921⟩,⟨(R (R Z1736 u2 2) u50 50),Z5422,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6557 u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3425,(R (R Z7415 u37 37) u101 101),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z282,Z3684,(R (R Z7807 u37 37) u101 101),Z282⟩,⟨(R u21 Z1163 21),Z4907,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2047 48),Z5836,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2816,(R Z6846 u98 98),Z2816,Z2816⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨(R u91 Z1403 91),Z5073,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2235,Z6105,Z2235,Z2235⟩,⟨Z3092,(R (R Z7013 u37 37) u101 101),Z3092,Z3092⟩⟩,⟨⟨Z695,Z4216,Z695,Z695⟩,⟨(R u32 Z1582 32),Z5258,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),Z6313,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3261,(R Z7226 u74 74),Z3261,Z3261⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u27 27) u51 51),Z4740,(R (R (R (R Z960 u3 3) u17 17) u27 27) u51 51),(R (R (R (R Z960 u3 3) u17 17) u27 27) u51 51)⟩,⟨Z1822,Z5541,Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R (R Z6605 u37 37) u101 101),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,(R Z7527 u98 98),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3514,(R Z7590 u98 98),Z160⟩,⟨Z1023,Z4768,Z1023,Z1023⟩,⟨(R Z1866 u98 98),Z5635,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2675 u115 115),Z6644,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z308,Z3765,Z308,Z308⟩,⟨(R u32 Z1209 32),Z4932,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2130 u121 121),Z5930,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u118 Z2878 118),(R Z6901 u74 74),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z586,Z4012,Z586,Z586⟩,⟨Z1466,Z5140,Z1466,Z1466⟩,⟨(R u112 Z2274 112),(R Z6172 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3135,(R (R Z7099 u37 37) u101 101),Z3135,Z3135⟩⟩,⟨⟨Z747,Z4432,Z747,Z747⟩,⟨(R u32 Z1638 32),Z5303,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2430 112),Z6373,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3327,Z7318,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3616,(R (R (R Z7733 u37 37) u98 98) u101 101),(R Z189 u67 67)⟩,⟨(R u21 Z1045 21),Z4812,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1994,Z5744,Z1994,Z1994⟩,⟨(R u118 Z2770 118),Z6732,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z340,Z3828,Z340,Z340⟩,⟨(R u96 Z1245 96),Z5002,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2165,Z5996,Z2165,Z2165⟩,⟨Z2991,Z6929,Z2991,Z2991⟩⟩,⟨⟨Z628,Z4083,Z628,Z628⟩,⟨(R Z1516 u85 85),Z5183,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2314,(R Z6206 u74 74),Z2314,Z2314⟩,⟨(R Z3180 u54 54),(R (R Z7148 u37 37) u101 101),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4596,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z5371,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),Z6440,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3386,(R (R Z7371 u37 37) u101 101),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z257,Z3653,(R (R Z7773 u37 37) u101 101),Z257⟩,⟨(R u118 Z1134 118),Z4868,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2026 u101 101),Z5787,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2787,Z6797,Z2787,Z2787⟩⟩,⟨⟨Z385,Z3860,Z385,Z385⟩,⟨(R Z1359 u74 74),Z5060,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2209,Z6046,Z2209,Z2209⟩,⟨(R u91 Z3044 91),(R (R (R Z6993 u37 37) u98 98) u101 101),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨(R Z666 u73 73),Z4148,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1556 96),Z5217,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,(R (R Z6261 u37 37) u101 101),Z2348,Z2348⟩,⟨Z3234,(R (R Z7205 u74 74) u98 98),Z3234,Z3234⟩⟩,⟨⟨Z925,Z4676,Z925,Z925⟩,⟨(R (R Z1788 u3 3) u51 51),Z5458,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2483 112),(R Z6566 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3432,(R (R Z7462 u37 37) u101 101),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z286,Z3701,(R (R Z7815 u37 37) u101 101),Z286⟩,⟨Z1180,Z4913,Z1180,Z1180⟩,⟨(R u112 Z2061 112),Z5855,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2823,(R (R Z6859 u37 37) u101 101),Z2823,Z2823⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3879,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u91 Z1411 91),Z5083,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2239,Z6120,Z2239,Z2239⟩,⟨Z3100,Z7020,Z3100,Z3100⟩⟩,⟨⟨Z707,Z4236,Z707,Z707⟩,⟨(R u96 Z1602 96),Z5262,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),Z6322,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z989,Z4746,Z989,Z989⟩,⟨Z1831,Z5550,Z1831,Z1831⟩,⟨Z2628,(R (R Z6613 u37 37) u101 101),Z2628,Z2628⟩,⟨Z3465,(R (R Z7531 u37 37) u101 101),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R Z7542 u37 37) u101 101),(R u65 Z20 65)⟩,⟨Z1001,Z4752,Z1001,Z1001⟩,⟨Z1840,Z5564,Z1840,Z1840⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6618 u37 37) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z291,Z3710,Z291,Z291⟩,⟨Z1193,Z4920,Z1193,Z1193⟩,⟨(R u112 Z2071 112),Z5865,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2836 u115 115),Z6872,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u27 27),Z3884,(R (R (R Z536 u3 3) u9 9) u27 27),(R (R (R Z536 u3 3) u9 9) u27 27)⟩,⟨(R u32 Z1432 32),Z5100,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),(R (R Z6139 u37 37) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3107,(R (R Z7043 u74 74) u98 98),Z3107,Z3107⟩⟩,⟨⟨Z721,Z4280,Z721,Z721⟩,⟨(R u96 Z1607 96),Z5267,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),Z6344,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7270 u37 37) u74 74) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z178,Z3524,Z7601,Z178⟩,⟨Z1030,Z4774,Z1030,Z1030⟩,⟨Z1924,Z5716,Z1924,Z1924⟩,⟨Z2681,Z6672,Z2681,Z2681⟩⟩,⟨⟨Z316,Z3774,Z316,Z316⟩,⟨(R u32 Z1218 32),Z4939,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2138,Z5956,Z2138,Z2138⟩,⟨Z2959,(R (R (R Z6909 u37 37) u74 74) u101 101),Z2959,Z2959⟩⟩,⟨⟨Z600,Z4047,Z600,Z600⟩,⟨(R u21 Z1481 21),Z5146,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2285 112),(R Z6182 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3147,(R Z7131 u98 98),Z3147,Z3147⟩⟩,⟨⟨Z764,Z4468,Z764,Z764⟩,⟨(R u96 Z1645 96),Z5312,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z6390,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3337,Z7328,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3632,(R (R (R Z7745 u37 37) u98 98) u101 101),(R u1 Z195 1)⟩,⟨(R u21 Z1058 21),Z4828,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R Z2001 u37 37),Z5750,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R u118 Z2776 118),Z6742,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z351 u67 67),Z3842,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1307,Z5014,Z1307,Z1307⟩,⟨(R (R Z2186 u74 74) u98 98),Z6006,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z2996 u121 121),Z6955,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z639 u9 9),Z4096,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1523 32),Z5191,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,(R Z6224 u74 74),Z2328,Z2328⟩,⟨Z3190,Z7154,Z3190,Z3190⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4619,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5389,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2472 112),(R (R (R Z6537 u37 37) u98 98) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3397,Z7380,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3674,(R (R Z7799 u37 37) u101 101),(R Z268 u2 2)⟩,⟨(R u118 Z1141 118),Z4893,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2032 48),Z5810,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2797,(R Z6808 u98 98),Z2797,Z2797⟩⟩,⟨⟨Z398,Z3866,Z398,Z398⟩,⟨(R u91 Z1395 91),Z5066,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2224,Z6077,Z2224,Z2224⟩,⟨Z3075,(R (R Z7001 u37 37) u101 101),Z3075,Z3075⟩⟩,⟨⟨Z676,Z4171,Z676,Z676⟩,⟨Z1570,Z5228,Z1570,Z1570⟩,⟨(R u48 Z2359 48),Z6272,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3251,(R Z7213 u74 74),Z3251,Z3251⟩⟩,⟨⟨(R Z931 u81 81),Z4720,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5505,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6577,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3439,Z7476,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3500,Z7548,(R u65 Z62 65)⟩,⟨Z1015,Z4758,Z1015,Z1015⟩,⟨Z1851,Z5580,Z1851,Z1851⟩,⟨Z2666,(R (R Z6625 u37 37) u101 101),Z2666,Z2666⟩⟩,⟨⟨Z295,Z3758,Z295,Z295⟩,⟨(R Z1197 u85 85),Z4924,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2083,Z5870,Z2083,Z2083⟩,⟨(R Z2861 u54 54),Z6882,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R u91 Z548 91),Z3980,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u96 (R u91 Z1446 91) 96),Z5106,(R u96 (R u91 Z1446 91) 96),(R u96 (R u91 Z1446 91) 96)⟩,⟨(R u48 Z2254 48),Z6153,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,(R Z7058 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z736,Z4336,Z736,Z736⟩,⟨(R u32 Z1629 32),Z5277,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),(R Z6361 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3319,(R Z7282 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z182,Z3540,(R (R Z7608 u37 37) u101 101),Z182⟩,⟨Z1036,Z4779,Z1036,Z1036⟩,⟨(R (R Z1948 u37 37) u54 54),Z5730,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6714 u74 74),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3799,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1232 96),Z4946,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2146,Z5966,Z2146,Z2146⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6916 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4056,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u89 Z1498 89),Z5152,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2295,(R (R Z6194 u74 74) u98 98),Z2295,Z2295⟩,⟨(R Z3154 u121 121),Z7138,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z771,Z4564,Z771,Z771⟩,⟨(R u96 Z1649 96),Z5336,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),(R Z6412 u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3352,(R Z7355 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3641,(R Z7755 u98 98),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4860,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2013,Z5764,Z2013,Z2013⟩,⟨(R u118 Z2780 118),(R Z6750 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z357,Z3850,Z357,Z357⟩,⟨(R u89 Z1335 89),Z5030,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2191,Z6020,Z2191,Z2191⟩,⟨(R (R Z3020 u51 51) u57 57),Z6964,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z648,Z4120,Z648,Z648⟩,⟨(R u32 Z1533 32),Z5198,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2337,Z6236,Z2337,Z2337⟩,⟨(R u118 Z3201 118),Z7169,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4652,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1723,Z5414,Z1723,Z1723⟩,⟨(R u112 Z2476 112),(R Z6541 u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3418,Z7392,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z276,Z3680,(R (R Z7804 u37 37) u101 101),Z276⟩,⟨(R u21 Z1159 21),Z4904,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2041 48),Z5830,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2809 u51 51),Z6815,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z405,Z3872,Z405,Z405⟩,⟨(R u91 (R u89 Z1400 89) 91),Z5070,(R u91 (R u89 Z1400 89) 91),(R u91 (R u89 Z1400 89) 91)⟩,⟨Z2229,Z6092,Z2229,Z2229⟩,⟨Z3081,(R (R Z7009 u37 37) u101 101),Z3081,Z3081⟩⟩,⟨⟨Z680,Z4200,Z680,Z680⟩,⟨(R u32 Z1576 32),Z5236,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),Z6298,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3256,(R Z7220 u74 74),Z3256,Z3256⟩⟩,⟨⟨Z936,Z4734,Z936,Z936⟩,⟨Z1819,Z5520,Z1819,Z1819⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R Z6601 u37 37) u101 101),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,⟨Z3452,(R (R (R Z7523 u37 37) u98 98) u101 101),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3506,Z7556,Z141⟩,⟨Z1019,Z4763,Z1019,Z1019⟩,⟨Z1863,Z5586,Z1863,Z1863⟩,⟨Z2672,Z6629,Z2672,Z2672⟩⟩,⟨⟨Z299,Z3762,Z299,Z299⟩,⟨Z1201,Z4929,Z1201,Z1201⟩,⟨(R (R Z2108 u9 9) u57 57),Z5879,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u118 Z2867 118),Z6895,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z567,Z3996,Z567,Z567⟩,⟨(R u96 Z1456 96),Z5122,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z6165,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3127 u57 57),(R (R Z7074 u37 37) u101 101),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z740,Z4400,Z740,Z740⟩,⟨(R u32 Z1634 32),Z5291,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2411 48),Z6368,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3323,(R (R Z7299 u37 37) u101 101),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z186,Z3613,Z7614,Z186⟩,⟨Z1040,Z4799,Z1040,Z1040⟩,⟨(R (R Z1972 u98 98) u101 101),Z5741,(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨(R u118 Z2763 118),Z6727,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z334,Z3825,Z334,Z334⟩,⟨(R u96 Z1241 96),Z4978,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2156,(R Z5990 u98 98),Z2156,Z2156⟩,⟨Z2985,Z6925,Z2985,Z2985⟩⟩,⟨⟨Z620,Z4068,Z620,Z620⟩,⟨(R u89 Z1505 89),Z5167,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2307,(R (R (R Z6203 u37 37) u74 74) u101 101),Z2307,Z2307⟩,⟨Z3158,Z7144,Z3158,Z3158⟩⟩,⟨⟨Z777,Z4584,Z777,Z777⟩,⟨(R u96 Z1653 96),Z5346,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),(R (R Z6420 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3378,(R Z7361 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3647,(R (R Z7769 u37 37) u101 101),(R u65 Z231 65)⟩,⟨(R u21 Z1101 21),Z4865,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2023,Z5776,Z2023,Z2023⟩,⟨(R u118 Z2784 118),Z6772,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z380,Z3856,Z380,Z380⟩,⟨(R u89 Z1342 89),Z5057,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2203,Z6030,Z2203,Z2203⟩,⟨Z3031,Z6969,Z3031,Z3031⟩⟩,⟨⟨Z660,Z4132,Z660,Z660⟩,⟨(R u96 Z1547 96),Z5213,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2345 u101 101),(R Z6254 u98 98),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3222,(R Z7185 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z922,Z4668,Z922,Z922⟩,⟨(R (R Z1737 u2 2) u50 50),Z5423,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2480 112),(R Z6560 u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3427,(R (R (R Z7445 u37 37) u98 98) u101 101),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z283,Z3686,(R (R Z7812 u37 37) u101 101),Z283⟩,⟨(R u21 Z1164 21),Z4908,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2048 48),Z5837,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2817,(R (R Z6848 u37 37) u101 101),Z2817,Z2817⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨(R u91 Z1404 91),Z5075,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2236,Z6106,Z2236,Z2236⟩,⟨Z3093,(R (R Z7014 u37 37) u101 101),Z3093,Z3093⟩⟩,⟨⟨Z697,Z4220,Z697,Z697⟩,⟨(R u96 (R u91 Z1599 91) 96),Z5259,(R u96 (R u91 Z1599 91) 96),(R u96 (R u91 Z1599 91) 96)⟩,⟨(R u112 Z2377 112),(R (R Z6317 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3262,(R (R (R (R Z7249 u37 37) u74 74) u98 98) u101 101),Z3262,Z3262⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u27 27) u51 51),Z4741,(R (R (R (R Z962 u3 3) u17 17) u27 27) u51 51),(R (R (R (R Z962 u3 3) u17 17) u27 27) u51 51)⟩,⟨Z1826,Z5543,Z1826,Z1826⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6606 u37 37) u101 101),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3460,(R Z7528 u98 98),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3515,(R Z7593 u98 98),Z161⟩,⟨Z1025,Z4769,Z1025,Z1025⟩,⟨(R Z1867 u98 98),Z5649,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2676 u115 115),Z6649,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z309,Z3767,Z309,Z309⟩,⟨(R u32 Z1210 32),Z4933,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5942,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u118 Z2879 118),(R Z6902 u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z588,Z4016,Z588,Z588⟩,⟨(R u21 Z1474 21),Z5141,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2275 112),(R Z6174 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3139,Z7100,Z3139,Z3139⟩⟩,⟨⟨Z748,Z4436,Z748,Z748⟩,⟨(R u32 Z1639 32),Z5304,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2431 112),Z6378,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3328,Z7319,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3617,(R Z7737 u98 98),(R Z190 u67 67)⟩,⟨(R u21 Z1046 21),Z4816,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1995,Z5745,Z1995,Z1995⟩,⟨(R u118 Z2771 118),(R Z6738 u98 98),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z341,Z3829,Z341,Z341⟩,⟨(R u96 Z1247 96),Z5005,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2168,(R (R Z5997 u37 37) u101 101),Z2168,Z2168⟩,⟨Z2992,Z6930,Z2992,Z2992⟩⟩,⟨⟨Z632,Z4084,Z632,Z632⟩,⟨Z1519,Z5184,Z1519,Z1519⟩,⟨(R Z2316 u37 37),(R Z6208 u74 74),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3181,(R (R Z7149 u37 37) u101 101),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4600,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),Z5374,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2467 48),Z6445,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3392,(R (R Z7373 u37 37) u101 101),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z261,Z3654,(R (R Z7774 u37 37) u101 101),Z261⟩,⟨(R u118 Z1137 118),Z4875,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z2027 u101 101),Z5788,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2789,(R (R Z6798 u37 37) u101 101),Z2789,Z2789⟩⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,⟨(R u91 (R u89 Z1388 89) 91),Z5062,(R u91 (R u89 Z1388 89) 91),(R u91 (R u89 Z1388 89) 91)⟩,⟨Z2217,(R Z6061 u98 98),Z2217,Z2217⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z6994 u98 98),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z4152,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1557 96),Z5224,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R (R Z6262 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3235,(R (R (R Z7207 u37 37) u74 74) u101 101),Z3235,Z3235⟩⟩,⟨⟨Z926,Z4680,Z926,Z926⟩,⟨(R (R Z1789 u3 3) u51 51),Z5459,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2484 112),(R (R Z6569 u37 37) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3433,(R (R Z7464 u37 37) u101 101),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z287,Z3703,(R (R Z7816 u37 37) u101 101),Z287⟩,⟨Z1181,Z4915,Z1181,Z1181⟩,⟨(R u112 Z2064 112),Z5856,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2827,(R (R Z6860 u37 37) u101 101),Z2827,Z2827⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨(R u32 Z1425 32),Z5091,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,(R Z6129 u98 98),Z2240,Z2240⟩,⟨Z3101,Z7031,Z3101,Z3101⟩⟩,⟨⟨Z717,Z4252,Z717,Z717⟩,⟨(R u96 (R u91 Z1603 91) 96),Z5263,(R u96 (R u91 Z1603 91) 96),(R u96 (R u91 Z1603 91) 96)⟩,⟨(R u112 Z2387 112),Z6324,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7265 u37 37) u74 74) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z992,Z4747,Z992,Z992⟩,⟨Z1832,Z5558,Z1832,Z1832⟩,⟨Z2645,(R (R Z6614 u37 37) u101 101),Z2645,Z2645⟩,⟨Z3467,Z7533,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R Z7543 u37 37) u101 101),(R u65 Z23 65)⟩,⟨Z1005,Z4753,Z1005,Z1005⟩,⟨Z1843,Z5565,Z1843,Z1843⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6620 u37 37) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z292,Z3733,Z292,Z292⟩,⟨Z1194,Z4921,Z1194,Z1194⟩,⟨(R u112 Z2073 112),Z5866,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2838 u115 115),Z6873,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z537 u3 3) u27 27),Z3885,(R (R Z537 u3 3) u27 27),(R (R Z537 u3 3) u27 27)⟩,⟨(R u96 (R u91 Z1440 91) 96),Z5101,(R u96 (R u91 Z1440 91) 96),(R u96 (R u91 Z1440 91) 96)⟩,⟨(R u48 Z2248 48),(R (R Z6140 u37 37) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,(R Z7044 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R Z723 u74 74),Z4288,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1608 96),Z5269,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),Z6348,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7271 u37 37) u74 74) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z179,Z3525,Z7603,Z179⟩,⟨Z1031,Z4775,Z1031,Z1031⟩,⟨Z1937,Z5720,Z1937,Z1937⟩,⟨(R u49 Z2692 49),Z6692,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z320,Z3793,Z320,Z320⟩,⟨(R u32 Z1219 32),Z4943,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2141,Z5958,Z2141,Z2141⟩,⟨Z2962,(R Z6910 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z611,Z4051,Z611,Z611⟩,⟨Z1482,Z5147,Z1482,Z1482⟩,⟨(R u112 Z2286 112),(R Z6183 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3151,(R Z7133 u98 98),Z3151,Z3151⟩⟩,⟨⟨Z765,Z4528,Z765,Z765⟩,⟨(R u96 Z1646 96),Z5321,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),Z6392,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3339,Z7330,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3633,(R (R (R Z7746 u37 37) u98 98) u101 101),(R u1 Z199 1)⟩,⟨(R u21 Z1062 21),Z4837,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2002,Z5751,Z2002,Z2002⟩,⟨(R u118 Z2777 118),Z6744,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z352 u67 67),Z3847,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1324,Z5016,Z1324,Z1324⟩,⟨(R (R Z2187 u74 74) u98 98),Z6008,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z2997 u121 121),(R Z6961 u98 98),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z643 u9 9),Z4100,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1530 32),Z5192,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2331,(R Z6226 u74 74),Z2331,Z2331⟩,⟨Z3191,Z7159,Z3191,Z3191⟩⟩,⟨⟨Z883,Z4620,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5393,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2473 112),(R (R (R Z6538 u37 37) u98 98) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3399,Z7384,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3675,(R (R Z7800 u37 37) u101 101),(R Z269 u2 2)⟩,⟨(R Z1142 u85 85),Z4900,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2035 48),Z5813,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2801,Z6809,Z2801,Z2801⟩⟩,⟨⟨Z401,Z3868,Z401,Z401⟩,⟨(R u91 (R u89 Z1397 89) 91),Z5067,(R u91 (R u89 Z1397 89) 91),(R u91 (R u89 Z1397 89) 91)⟩,⟨Z2226,Z6080,Z2226,Z2226⟩,⟨Z3077,Z7002,Z3077,Z3077⟩⟩,⟨⟨Z677,Z4172,Z677,Z677⟩,⟨Z1572,Z5230,Z1572,Z1572⟩,⟨(R u48 Z2360 48),Z6284,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3252,(R Z7214 u74 74),Z3252,Z3252⟩⟩,⟨⟨(R Z932 u81 81),Z4727,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5508,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2507 113),Z6578,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3445,(R Z7491 u98 98),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3501,Z7549,(R u65 Z64 65)⟩,⟨Z1016,Z4760,Z1016,Z1016⟩,⟨Z1852,Z5581,Z1852,Z1852⟩,⟨Z2667,(R (R Z6626 u37 37) u101 101),Z2667,Z2667⟩⟩,⟨⟨Z296,Z3759,Z296,Z296⟩,⟨(R Z1198 u85 85),Z4926,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2084,Z5871,Z2084,Z2084⟩,⟨(R Z2864 u54 54),(R Z6884 u74 74),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u91 Z557 91),Z3984,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u96 Z1450 96),Z5107,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z6156,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3119,(R (R Z7060 u37 37) u101 101),Z3119,Z3119⟩⟩,⟨⟨Z737,Z4344,Z737,Z737⟩,⟨(R u32 Z1630 32),Z5280,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2407 48),(R Z6362 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3320,(R Z7287 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z183,Z3542,(R (R Z7609 u37 37) u101 101),Z183⟩,⟨Z1037,Z4782,Z1037,Z1037⟩,⟨(R Z1950 u54 54),Z5731,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6718,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z328,Z3800,Z328,Z328⟩,⟨(R u96 Z1235 96),Z4951,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2153,Z5970,Z2153,Z2153⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6922 u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,⟨(R u89 Z1499 89),Z5158,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2301,(R (R Z6196 u74 74) u98 98),Z2301,Z2301⟩,⟨Z3155,Z7139,Z3155,Z3155⟩⟩,⟨⟨Z773,Z4568,Z773,Z773⟩,⟨(R u96 Z1650 96),Z5337,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z6413,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3357,(R Z7358 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3642,(R Z7757 u98 98),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4861,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z2020,Z5765,Z2020,Z2020⟩,⟨(R u118 Z2781 118),(R Z6751 u74 74),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z377,Z3852,Z377,Z377⟩,⟨(R u89 Z1337 89),Z5037,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2192,Z6022,Z2192,Z2192⟩,⟨(R (R (R Z3021 u27 27) u51 51) u57 57),Z6965,(R (R (R Z3021 u27 27) u51 51) u57 57),(R (R (R Z3021 u27 27) u51 51) u57 57)⟩⟩,⟨⟨Z652,Z4123,Z652,Z652⟩,⟨(R u32 Z1534 32),Z5203,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2340,Z6237,Z2340,Z2340⟩,⟨(R u118 Z3202 118),(R (R Z7178 u74 74) u98 98),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4656,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1734 u2 2),Z5416,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2477 112),(R Z6544 u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3420,Z7396,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z277,Z3682,(R (R Z7805 u37 37) u101 101),Z277⟩,⟨(R u21 Z1160 21),Z4905,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2044 48),Z5831,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2813 u51 51),(R (R (R Z6840 u37 37) u98 98) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z471,Z3873,Z471,Z471⟩,⟨(R u91 (R u89 Z1401 89) 91),Z5071,(R u91 (R u89 Z1401 89) 91),(R u91 (R u89 Z1401 89) 91)⟩,⟨Z2230,(R Z6102 u74 74),Z2230,Z2230⟩,⟨Z3082,(R (R Z7010 u37 37) u101 101),Z3082,Z3082⟩⟩,⟨⟨Z693,Z4204,Z693,Z693⟩,⟨(R u32 Z1580 32),Z5237,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),Z6300,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3258,(R Z7223 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z958 u17 17) u27 27) u51 51),Z4736,(R (R (R Z958 u17 17) u27 27) u51 51),(R (R (R Z958 u17 17) u27 27) u51 51)⟩,⟨Z1820,Z5534,Z1820,Z1820⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6602 u37 37) u101 101),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3454,(R Z7524 u98 98),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3508,Z7564,Z158⟩,⟨Z1021,Z4765,Z1021,Z1021⟩,⟨Z1864,Z5603,Z1864,Z1864⟩,⟨Z2673,Z6632,Z2673,Z2673⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R u32 Z1203 32),Z4930,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z5887 u74 74),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u118 Z2869 118),Z6898,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z569,Z4008,Z569,Z569⟩,⟨(R u96 Z1457 96),Z5138,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6168,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3131 u57 57),(R (R Z7087 u37 37) u101 101),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z742,Z4404,Z742,Z742⟩,⟨(R u32 Z1636 32),Z5293,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),(R (R Z6370 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3325,Z7311,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z187,Z3614,Z7615,Z187⟩,⟨Z1041,Z4803,Z1041,Z1041⟩,⟨Z1977,Z5742,Z1977,Z1977⟩,⟨(R u118 Z2764 118),Z6728,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z335,Z3826,Z335,Z335⟩,⟨(R u96 Z1242 96),Z4981,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2159,(R Z5992 u98 98),Z2159,Z2159⟩,⟨Z2988,Z6926,Z2988,Z2988⟩⟩,⟨⟨Z621,Z4072,Z621,Z621⟩,⟨Z1508,Z5173,Z1508,Z1508⟩,⟨Z2308,(R (R (R Z6204 u37 37) u74 74) u101 101),Z2308,Z2308⟩,⟨Z3165,(R (R Z7145 u37 37) u101 101),Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4587,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z5363,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2464 48),Z6428,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3384,(R (R Z7362 u37 37) u101 101),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z247,Z3649,(R (R Z7770 u37 37) u101 101),Z247⟩,⟨(R Z1121 u54 54),Z4866,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2024 u101 101),Z5785,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u118 Z2785 118),(R (R Z6785 u37 37) u101 101),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z382,Z3857,Z382,Z382⟩,⟨Z1348,Z5058,Z1348,Z1348⟩,⟨Z2204,(R Z6034 u74 74),Z2204,Z2204⟩,⟨(R u91 Z3032 91),Z6970,(R u91 Z3032 91),(R u91 Z3032 91)⟩⟩,⟨⟨Z664,Z4140,Z664,Z664⟩,⟨(R u96 Z1548 96),Z5215,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2346 u101 101),(R Z6255 u98 98),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3228,(R Z7189 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z923,Z4671,Z923,Z923⟩,⟨Z1765,Z5427,Z1765,Z1765⟩,⟨(R u112 Z2481 112),(R Z6562 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3428,(R (R Z7453 u37 37) u101 101),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z284,Z3697,(R (R Z7813 u37 37) u101 101),Z284⟩,⟨Z1167,Z4910,Z1167,Z1167⟩,⟨(R u48 Z2050 48),Z5849,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2821,(R (R Z6856 u37 37) u101 101),Z2821,Z2821⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3877,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u91 Z1405 91),Z5077,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2237,Z6114,Z2237,Z2237⟩,⟨Z3094,(R (R Z7015 u37 37) u101 101),Z3094,Z3094⟩⟩,⟨⟨Z705,Z4228,Z705,Z705⟩,⟨(R u96 Z1600 96),Z5260,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3264,(R (R Z7253 u74 74) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z967 91),Z4743,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1828,Z5547,Z1828,Z1828⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6607 u37 37) u101 101),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3462,(R Z7529 u98 98),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3517,(R Z7594 u98 98),(R (R Z162 u2 2) u3 3)⟩,⟨Z1027,Z4770,Z1027,Z1027⟩,⟨(R Z1868 u98 98),Z5652,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2677 u115 115),Z6660,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z310,Z3769,Z310,Z310⟩,⟨(R u32 Z1212 32),Z4934,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5943,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2891,(R Z6904 u74 74),Z2891,Z2891⟩⟩,⟨⟨Z590,Z4024,Z590,Z590⟩,⟨(R u21 Z1475 21),Z5143,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2279 112),(R Z6176 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3140,(R Z7128 u98 98),Z3140,Z3140⟩⟩,⟨⟨Z749,Z4444,Z749,Z749⟩,⟨(R u32 Z1642 32),Z5305,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),Z6380,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3331,Z7323,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3618,(R (R (R Z7741 u37 37) u98 98) u101 101),(R Z191 u67 67)⟩,⟨(R u21 Z1050 21),Z4817,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1996,Z5746,Z1996,Z1996⟩,⟨(R u118 Z2773 118),Z6739,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z347 u67 67),Z3830,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1250,Z5007,Z1250,Z1250⟩,⟨(R Z2183 u98 98),(R (R Z5998 u37 37) u101 101),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2993 u121 121),(R (R Z6938 u37 37) u101 101),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z633,Z4087,Z633,Z633⟩,⟨(R u32 Z1520 32),Z5185,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2318,(R Z6210 u74 74),Z2318,Z2318⟩,⟨(R Z3182 u54 54),(R (R Z7150 u37 37) u101 101),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4604,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z5375,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2468 48),(R Z6533 u98 98),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3393,(R (R Z7374 u37 37) u101 101),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z262,Z3658,(R (R Z7775 u37 37) u101 101),Z262⟩,⟨Z1138,Z4879,Z1138,Z1138⟩,⟨Z2028,Z5795,Z2028,Z2028⟩,⟨Z2791,Z6800,Z2791,Z2791⟩⟩,⟨⟨Z389,Z3862,Z389,Z389⟩,⟨(R u91 (R u89 Z1389 89) 91),Z5063,(R u91 (R u89 Z1389 89) 91),(R u91 (R u89 Z1389 89) 91)⟩,⟨Z2218,Z6065,Z2218,Z2218⟩,⟨Z3052,(R Z6995 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R Z669 u73 73),Z4160,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1558 96),Z5225,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z6265,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3236,(R Z7208 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z927,Z4692,Z927,Z927⟩,⟨(R (R Z1791 u3 3) u51 51),Z5464,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2485 112),(R (R Z6570 u37 37) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3434,(R (R Z7465 u37 37) u101 101),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z288,Z3704,(R (R Z7817 u37 37) u101 101),Z288⟩,⟨Z1184,Z4916,Z1184,Z1184⟩,⟨(R u112 Z2065 112),Z5859,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2833,(R (R Z6861 u37 37) u101 101),Z2833,Z2833⟩⟩,⟨⟨Z519,Z3881,Z519,Z519⟩,⟨(R u32 Z1426 32),Z5092,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2241,Z6133,Z2241,Z2241⟩,⟨Z3103,Z7032,Z3103,Z3103⟩⟩,⟨⟨(R Z718 u74 74),Z4256,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 (R u91 Z1604 91) 96),Z5264,(R u96 (R u91 Z1604 91) 96),(R u96 (R u91 Z1604 91) 96)⟩,⟨(R u112 Z2388 112),Z6326,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z993,Z4749,Z993,Z993⟩,⟨Z1833,Z5559,Z1833,Z1833⟩,⟨Z2646,(R (R Z6615 u37 37) u101 101),Z2646,Z2646⟩,⟨Z3488,Z7538,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34910 ok34910)
